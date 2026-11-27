/*
 * ARM64EC: x64 fast paths for hot ntdll/kernelbase exports
 *
 * Copyright 2026 meshoklv
 *
 * This library is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2.1 of the License, or (at your option) any later version.
 *
 * This library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with this library; if not, write to the Free Software
 * Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301, USA
 */

/* Included by loader.c (ARM64EC only).
 *
 * Every x64 call of an ARM64EC export goes through the export's x64 "fast
 * forward sequence" (FFS, in .hexpthk: mov rax,rsp; mov [rax+20h],rbx;
 * push rbp; pop rbp; jmp <EC>) and then leaves the emulator's JIT code for
 * native code and comes back: ~100 cycles of glue per call. Games call
 * EnterCriticalSection/LeaveCriticalSection millions of times a second
 * (Dark Souls III: ~3.3 M/s on the main thread), almost always uncontended.
 *
 * With MADEIRA_CS_X64=1 the FFS of RtlEnterCriticalSection,
 * RtlLeaveCriticalSection and RtlTryEnterCriticalSection is overwritten with
 * `jmp [rip]` to small x64 routines that do the uncontended / recursive cases
 * in x64 (translated once by the JIT, run inline) and jump to the original EC
 * function (the FFS's own target) for everything else: contention, waking a
 * waiter (RtlpUnWaitCriticalSection), errors. They use Wine's lock protocol
 * (LockCount -1 = free, +1 per owner and waiter), so x64 and EC callers can
 * share one section. ARM64EC callers are unaffected (they bind through the
 * redirection metadata, not the FFS bytes).
 *
 * With MADEIRA_TLS_X64=1 kernelbase's TlsGetValue FFS gets the same
 * treatment: index < 64 is read from TEB->TlsSlots in x64, the rest goes to
 * the EC function.
 *
 * Installed once, from load_arm64ec_module() after arm64ec_process_init():
 * the emulator is up and no x64 code has run yet. Any FFS whose bytes are not
 * the linker's pattern (someone hooked it already) is left alone.
 */

#include <stdbool.h>

/* The stubs hard-code the x64 layouts. */
C_ASSERT( offsetof(RTL_CRITICAL_SECTION, LockCount) == 0x08 );
C_ASSERT( offsetof(RTL_CRITICAL_SECTION, RecursionCount) == 0x0c );
C_ASSERT( offsetof(RTL_CRITICAL_SECTION, OwningThread) == 0x10 );
C_ASSERT( offsetof(TEB, ClientId.UniqueThread) == 0x48 );
C_ASSERT( offsetof(TEB, LastErrorValue) == 0x68 );
C_ASSERT( offsetof(TEB, TlsSlots) == 0x1480 );

/* lld's x64 entry for an ARM64EC export, up to the rel32 of the final jmp. */
static const BYTE x64_ffs_prefix[10] = { 0x48,0x8b,0xc4, 0x48,0x89,0x58,0x20, 0x55, 0x5d, 0xe9 };
#define X64_FFS_SIZE 14

/* RtlEnterCriticalSection, rcx = crit. Slot at +0x3c: EC RtlEnterCriticalSection. */
static const BYTE cs_enter_x64[] =
{
    0x65,0x8b,0x14,0x25,0x48,0x00,0x00,0x00,  /* mov edx, gs:[48h]  (TEB ClientId.UniqueThread) */
    0xb8,0xff,0xff,0xff,0xff,                 /* mov eax, -1 */
    0x45,0x31,0xc0,                           /* xor r8d, r8d */
    0xf0,0x44,0x0f,0xb1,0x41,0x08,            /* lock cmpxchg [rcx+8], r8d   LockCount -1 -> 0 */
    0x75,0x0e,                                /* jne recur */
    0x48,0x89,0x51,0x10,                      /* mov [rcx+10h], rdx          OwningThread */
    0xc7,0x41,0x0c,0x01,0x00,0x00,0x00,       /* mov dword [rcx+0Ch], 1      RecursionCount */
    0x31,0xc0, 0xc3,                          /* xor eax, eax; ret           STATUS_SUCCESS */
    0x48,0x39,0x51,0x10,                      /* recur: cmp [rcx+10h], rdx */
    0x75,0x0a,                                /* jne slow */
    0xf0,0xff,0x41,0x08,                      /* lock inc dword [rcx+8] */
    0xff,0x41,0x0c,                           /* inc dword [rcx+0Ch] */
    0x31,0xc0, 0xc3,                          /* xor eax, eax; ret */
    0xff,0x25,0x00,0x00,0x00,0x00,            /* slow: jmp [rip] */
    0,0,0,0,0,0,0,0,
};
#define CS_ENTER_SLOT 0x3c

/* RtlLeaveCriticalSection. Slots: +0x34 EC RtlpUnWaitCriticalSection, +0x42 EC RtlLeaveCriticalSection. */
static const BYTE cs_leave_x64[] =
{
    0x8b,0x41,0x0c,                           /* mov eax, [rcx+0Ch] */
    0x83,0xf8,0x01,                           /* cmp eax, 1 */
    0x7c,0x34,                                /* jl slow     (not acquired: Wine's ERR path) */
    0x75,0x18,                                /* jne recur   (> 1) */
    0x48,0xc7,0x41,0x10,0,0,0,0,              /* mov qword [rcx+10h], 0 */
    0xc7,0x41,0x0c,0,0,0,0,                   /* mov dword [rcx+0Ch], 0 */
    0xf0,0xff,0x49,0x08,                      /* lock dec dword [rcx+8] */
    0x79,0x0f,                                /* jns wake    (>= 0: someone is waiting) */
    0x31,0xc0, 0xc3,                          /* xor eax, eax; ret */
    0xff,0xc8,                                /* recur: dec eax */
    0x89,0x41,0x0c,                           /* mov [rcx+0Ch], eax */
    0xf0,0xff,0x49,0x08,                      /* lock dec dword [rcx+8] */
    0x31,0xc0, 0xc3,                          /* xor eax, eax; ret */
    0xff,0x25,0x00,0x00,0x00,0x00,            /* wake: jmp [rip] */
    0,0,0,0,0,0,0,0,
    0xff,0x25,0x00,0x00,0x00,0x00,            /* slow: jmp [rip] */
    0,0,0,0,0,0,0,0,
};
#define CS_LEAVE_WAKE_SLOT 0x34
#define CS_LEAVE_SLOW_SLOT 0x42

/* RtlTryEnterCriticalSection: complete in x64 (same logic as Wine's). */
static const BYTE cs_tryenter_x64[] =
{
    0x65,0x8b,0x14,0x25,0x48,0x00,0x00,0x00,  /* mov edx, gs:[48h] */
    0xb8,0xff,0xff,0xff,0xff,                 /* mov eax, -1 */
    0x45,0x31,0xc0,                           /* xor r8d, r8d */
    0xf0,0x44,0x0f,0xb1,0x41,0x08,            /* lock cmpxchg [rcx+8], r8d */
    0x75,0x11,                                /* jne recur */
    0x48,0x89,0x51,0x10,                      /* mov [rcx+10h], rdx */
    0xc7,0x41,0x0c,0x01,0x00,0x00,0x00,       /* mov dword [rcx+0Ch], 1 */
    0xb8,0x01,0x00,0x00,0x00, 0xc3,           /* mov eax, 1; ret */
    0x48,0x39,0x51,0x10,                      /* recur: cmp [rcx+10h], rdx */
    0x75,0x0d,                                /* jne fail */
    0xf0,0xff,0x41,0x08,                      /* lock inc dword [rcx+8] */
    0xff,0x41,0x0c,                           /* inc dword [rcx+0Ch] */
    0xb8,0x01,0x00,0x00,0x00, 0xc3,           /* mov eax, 1; ret */
    0x31,0xc0, 0xc3,                          /* fail: xor eax, eax; ret */
};

/* kernelbase TlsGetValue, ecx = index. Slot at +0x23: EC TlsGetValue. */
static const BYTE tls_get_x64[] =
{
    0x65,0xc7,0x04,0x25,0x68,0,0,0, 0,0,0,0,  /* mov dword gs:[68h], 0      SetLastError(0) */
    0x83,0xf9,0x40,                           /* cmp ecx, 64 */
    0x73,0x0c,                                /* jae slow */
    0x89,0xc8,                                /* mov eax, ecx */
    0x65,0x48,0x8b,0x04,0xc5,0x80,0x14,0,0,   /* mov rax, gs:[1480h + rax*8]  TlsSlots[index] */
    0xc3,                                     /* ret */
    0xff,0x25,0x00,0x00,0x00,0x00,            /* slow: jmp [rip] */
    0,0,0,0,0,0,0,0,
};
#define TLS_GET_SLOT 0x23

/* ml1329: SRW lock fast paths (Wine's protocol, sync.c: low 16 bits =
 * exclusive_waiters, bit 0 = held exclusive; high 16 bits = owners).
 * RtlInitializeSRWLock: zero the word. */
static const BYTE srw_init_x64[] =
{
    0x48,0xc7,0x01,0x00,0x00,0x00,0x00,  /* mov qword [rcx], 0 */
    0xc3,                                /* ret */
};

/* RtlAcquireSRWLockExclusive, rcx = lock. owners == 0 -> claim:
 * owners = 1 and set the held-exclusive bit (the EC path's +2/-2 waiter
 * bookkeeping cancels out on the uncontended grab). Anything else -> the
 * EC function, which publishes a waiter and parks. */
static const BYTE srw_acquire_excl_x64[] =
{
    0x8b,0x01,                            /* mov eax, [rcx] */
    0xa9,0x00,0x00,0xff,0xff,             /* test eax, 0xffff0000  owners? */
    0x75,0x0f,                            /* jnz slow */
    0x89,0xc2,                            /* mov edx, eax */
    0x81,0xca,0x01,0x00,0x01,0x00,        /* or edx, 0x00010001    owners=1 | held-exclusive */
    0xf0,0x0f,0xb1,0x11,                  /* lock cmpxchg [rcx], edx */
    0x75,0x01,                            /* jnz slow */
    0xc3,                                 /* ret */
    0xff,0x25,0x00,0x00,0x00,0x00,        /* slow: jmp [rip] */
    0,0,0,0,0,0,0,0,
};
#define SRW_ACQ_X_SLOT 30

/* RtlAcquireSRWLockShared: no exclusive waiter and not held exclusive
 * (low 16 bits zero) -> owners++. */
static const BYTE srw_acquire_shared_x64[] =
{
    0x8b,0x01,                            /* mov eax, [rcx] */
    0xa9,0xff,0xff,0x00,0x00,             /* test eax, 0xffff      any exclusive? */
    0x75,0x0f,                            /* jnz slow */
    0x89,0xc2,                            /* mov edx, eax */
    0x81,0xc2,0x00,0x00,0x01,0x00,        /* add edx, 0x00010000   owners++ */
    0xf0,0x0f,0xb1,0x11,                  /* lock cmpxchg [rcx], edx */
    0x75,0x01,                            /* jnz slow */
    0xc3,                                 /* ret */
    0xff,0x25,0x00,0x00,0x00,0x00,        /* slow: jmp [rip] */
    0,0,0,0,0,0,0,0,
};
#define SRW_ACQ_S_SLOT 30

/* ml1329 - release stubs: mirror sync.c's conditional-wake protocol (the
 * shared-waiter marker lives in bit 15 of the exclusive-waiter field), so an
 * uncontended release retires entirely inside x64: no wake, no thunk. */
static const BYTE srw_release_excl_x64[] =
{
    0x8b,0x01,                            /* mov eax, [rcx]        eax = old */
    0x41,0x89,0xc0,                       /* mov r8d, eax          r8d = old (marker test) */
    0x89,0xc2,                            /* mov edx, eax */
    0x81,0xe2,0xfe,0xff,0xfe,0xff,        /* and edx, 0xfffefffe   owners=0, held=0 */
    0x81,0xe0,0xfe,0x7f,0x00,0x00,        /* and eax, 0x7ffe       old exclusive-waiter count */
    0x75,0x06,                            /* jnz 27                count -> keep the marker */
    0x81,0xe2,0xff,0x7f,0xff,0xff,        /* and edx, 0xffff7fff   count==0 -> drop marker with this CAS */
    0xf0,0x0f,0xb1,0x11,              /* 27: lock cmpxchg [rcx], edx */
    0x75,0x24,                            /* jnz 69                CAS failed -> slow (state intact) */
    0x89,0xd0,                            /* mov eax, edx */
    0x81,0xe0,0xfe,0x7f,0x00,0x00,        /* and eax, 0x7ffe       new count */
    0x75,0x0f,                            /* jnz 58                exclusive waiter -> wake single */
    0x41,0xf7,0xc0,0x00,0x80,0x00,0x00,   /* test r8d, 0x8000      shared waiters parked? */
    0x74,0x10,                            /* jz 68                 nobody parked -> ret (the win) */
    0xff,0x25,0x11,0x00,0x00,0x00,    /* 52: jmp [rip+0x11]    -> 75 wake all */
    0x48,0x83,0xc1,0x02,              /* 58: add rcx, 2        &owners */
    0xff,0x25,0x0f,0x00,0x00,0x00,    /* 62: jmp [rip+0x0f]    -> 83 wake single */
    0xc3,                             /* 68: ret */
    0xff,0x25,0x10,0x00,0x00,0x00,    /* 69: jmp [rip+0x10]    -> 91 slow */
    /* 75 */ 0,0,0,0,0,0,0,0,
    /* 83 */ 0,0,0,0,0,0,0,0,
    /* 91 */ 0,0,0,0,0,0,0,0,
};
#define SRW_RELX_WA_SLOT   75
#define SRW_RELX_WS_SLOT   83
#define SRW_RELX_SLOW_SLOT 91

static const BYTE srw_release_shared_x64[] =
{
    0x8b,0x11,                            /* mov edx, [rcx]        old */
    0x81,0xea,0x00,0x00,0x01,0x00,        /* sub edx, 0x10000      owners-- */
    0xf0,0x0f,0xb1,0x11,                  /* lock cmpxchg [rcx], edx */
    0x75,0x18,                            /* jnz 38                CAS failed -> slow */
    0xf7,0xc2,0x00,0x00,0xff,0xff,        /* test edx, 0xffff0000  new owners? */
    0x75,0x16,                            /* jnz 44                owners remain -> ret */
    0x89,0xd0,                            /* mov eax, edx */
    0x81,0xe0,0xfe,0x7f,0x00,0x00,        /* and eax, 0x7ffe       exclusive waiters? */
    0x74,0x0c,                            /* jz 44                 nobody parked -> ret (the win) */
    0xff,0x25,0x07,0x00,0x00,0x00,    /* 32: jmp [rip+0x07]    -> 45 wake single */
    0xff,0x25,0x09,0x00,0x00,0x00,    /* 38: jmp [rip+0x09]    -> 53 slow */
    0xc3,                             /* 44: ret */
    /* 45 */ 0,0,0,0,0,0,0,0,
    /* 53 */ 0,0,0,0,0,0,0,0,
};
#define SRW_RELS_WS_SLOT   45
#define SRW_RELS_SLOW_SLOT 53

/* ml1329: ucrtbase memcpy/memset. The EC round trip (~100 cycles of glue)
 * costs more than the copy for the small sizes games call at thousands of
 * calls a second; `rep movsb/stosb` stays inside the JIT. >= 4 KiB goes to
 * the native vectorised copy. rdi/rsi are non-volatile in the x64 ABI. */
static const BYTE mem_memcpy_x64[] =
{
    0x48,0x89,0xc8,                       /* mov rax, rcx          return dst */
    0x49,0x81,0xf8,0x00,0x10,0x00,0x00,   /* cmp r8, 4096 */
    0x73,0x10,                            /* jae slow */
    0x57,                                 /* push rdi */
    0x56,                                 /* push rsi */
    0x48,0x89,0xcf,                       /* mov rdi, rcx */
    0x48,0x89,0xd6,                       /* mov rsi, rdx */
    0x4c,0x89,0xc1,                       /* mov rcx, r8 */
    0xf3,0xa4,                            /* rep movsb */
    0x5e,                                 /* pop rsi */
    0x5f,                                 /* pop rdi */
    0xc3,                                 /* ret */
    0xff,0x25,0x00,0x00,0x00,0x00,        /* slow: jmp [rip] */
    0,0,0,0,0,0,0,0,
};
#define MEMCPY_SLOT 34

static const BYTE mem_memset_x64[] =
{
    0x49,0x89,0xc9,                       /* mov r9, rcx           return dst (al is used by stosb) */
    0x49,0x81,0xf8,0x00,0x10,0x00,0x00,   /* cmp r8, 4096 */
    0x73,0x10,                            /* jae slow */
    0x88,0xd0,                            /* mov al, dl */
    0x57,                                 /* push rdi */
    0x48,0x89,0xcf,                       /* mov rdi, rcx */
    0x4c,0x89,0xc1,                       /* mov rcx, r8 */
    0xf3,0xaa,                            /* rep stosb */
    0x5f,                                 /* pop rdi */
    0x4c,0x89,0xc8,                       /* mov rax, r9 */
    0xc3,                                 /* ret */
    0xff,0x25,0x00,0x00,0x00,0x00,        /* slow: jmp [rip] */
    0,0,0,0,0,0,0,0,
};
#define MEMSET_SLOT 34

/* Byte counts checked against an assembler listing (clang -c, llvm-objdump). */
C_ASSERT( sizeof(cs_enter_x64) == 0x44 && CS_ENTER_SLOT + 8 == sizeof(cs_enter_x64) );
C_ASSERT( sizeof(cs_leave_x64) == 0x4a && CS_LEAVE_SLOW_SLOT + 8 == sizeof(cs_leave_x64) );
C_ASSERT( sizeof(cs_tryenter_x64) == 0x3f );
C_ASSERT( sizeof(tls_get_x64) == 0x2b && TLS_GET_SLOT + 8 == sizeof(tls_get_x64) );
C_ASSERT( sizeof(srw_init_x64) == 8 );
C_ASSERT( sizeof(srw_acquire_excl_x64) == 38 && SRW_ACQ_X_SLOT + 8 == sizeof(srw_acquire_excl_x64) );
C_ASSERT( sizeof(srw_acquire_shared_x64) == 38 && SRW_ACQ_S_SLOT + 8 == sizeof(srw_acquire_shared_x64) );
C_ASSERT( sizeof(mem_memcpy_x64) == 42 && MEMCPY_SLOT + 8 == sizeof(mem_memcpy_x64) );
C_ASSERT( sizeof(mem_memset_x64) == 42 && MEMSET_SLOT + 8 == sizeof(mem_memset_x64) );
C_ASSERT( sizeof(srw_release_excl_x64) == 99 &&
          SRW_RELX_WA_SLOT + 8 == SRW_RELX_WS_SLOT &&
          SRW_RELX_WS_SLOT + 8 == SRW_RELX_SLOW_SLOT &&
          SRW_RELX_SLOW_SLOT + 8 == sizeof(srw_release_excl_x64) );
C_ASSERT( sizeof(srw_release_shared_x64) == 61 &&
          SRW_RELS_WS_SLOT + 8 == SRW_RELS_SLOW_SLOT &&
          SRW_RELS_SLOW_SLOT + 8 == sizeof(srw_release_shared_x64) );

/* Read once at startup. Unset means `dflt`; "1" on, anything else off.
 * ml1329: the query status is kept for the install's diagnostic line, and a
 * failed query falls back to scanning the PEB environment block directly (the
 * iOS cfg sets the variable in the app's environ before wine boots; if the
 * ntdll environment lookup ever misses it the scan still sees it). */
static NTSTATUS flag_last_status;

static BOOL flag( const WCHAR *name, BOOL dflt )
{
    UNICODE_STRING nm, val;
    WCHAR buf[8];

    RtlInitUnicodeString( &nm, name );
    val.Buffer = buf; val.Length = 0; val.MaximumLength = sizeof(buf);
    flag_last_status = RtlQueryEnvironmentVariable_U( NULL, &nm, &val );
    if (!flag_last_status) return val.Length && buf[0] == '1';
    {
        RTL_USER_PROCESS_PARAMETERS *params = NtCurrentTeb()->Peb->ProcessParameters;
        const WCHAR *p = params->Environment, *end;
        size_t namelen = 0;

        if (!p) return dflt;
        end = p + params->EnvironmentSize / sizeof(WCHAR);
        while (name[namelen]) namelen++;
        while (p < end && *p)
        {
            const WCHAR *eq = p;
            while (eq < end && *eq && *eq != '=') eq++;
            if (eq < end && *eq == '=' && (SIZE_T)(eq - p) == namelen)
            {
                size_t i;
                for (i = 0; i < namelen; i++)
                {
                    WCHAR a = name[i], b = p[i];
                    if (a >= 'a' && a <= 'z') a -= 32;
                    if (b >= 'a' && b <= 'z') b -= 32;
                    if (a != b) break;
                }
                if (i == namelen) return eq[1] == '1';
            }
            while (p < end && *p) p++;
            p++;
        }
    }
    return dflt;
}

/* ml1329: unfiltered output (ERR() lines are dropped by the channel filters),
 * so one run tells us exactly where the installer bails. */
static void fp_bang( const char *prefix, unsigned long v )
{
    char buf[160];
    unsigned int n = 0, i = 0;
    while (prefix[i] && n < sizeof(buf) - 12) buf[n++] = prefix[i++];
    for (i = 0; i < 8; i++) buf[n++] = "0123456789ABCDEF"[(v >> (28 - i * 4)) & 0xf];
    buf[n++] = '\n';
    buf[n] = 0;
    __wine_dbg_output( buf );
}

static BOOL x64_fp_in_section( HMODULE module, const void *p, const char *name )
{
    const IMAGE_NT_HEADERS *nt = RtlImageNtHeader( module );
    const IMAGE_SECTION_HEADER *sec;
    ULONG_PTR rva = (const BYTE *)p - (const BYTE *)module;
    unsigned int i;

    if (!nt) return FALSE;
    sec = IMAGE_FIRST_SECTION( nt );
    for (i = 0; i < nt->FileHeader.NumberOfSections; i++, sec++)
        if (!strncmp( (const char *)sec->Name, name, IMAGE_SIZEOF_SHORT_NAME ) &&
            rva >= sec->VirtualAddress && rva < sec->VirtualAddress + sec->Misc.VirtualSize)
            return TRUE;
    return FALSE;
}

/* The export's own address (no forwarders, no EC redirection): what an x64
 * importer is bound to. NULL unless it is an unmodified FFS. */
static BYTE *x64_fp_find_ffs( HMODULE module, const char *name, void **ec_target )
{
    const IMAGE_EXPORT_DIRECTORY *exp;
    const DWORD *names, *functions;
    const WORD *ordinals;
    ULONG size;
    DWORD i;

    if (!module) return NULL;
    if (!(exp = RtlImageDirectoryEntryToData( module, TRUE, IMAGE_DIRECTORY_ENTRY_EXPORT, &size ))) return NULL;
    names = (const DWORD *)((const BYTE *)module + exp->AddressOfNames);
    ordinals = (const WORD *)((const BYTE *)module + exp->AddressOfNameOrdinals);
    functions = (const DWORD *)((const BYTE *)module + exp->AddressOfFunctions);
    for (i = 0; i < exp->NumberOfNames; i++)
    {
        BYTE *ffs;
        DWORD rva;
        LONG rel;

        if (strcmp( (const char *)module + names[i], name )) continue;
        if (ordinals[i] >= exp->NumberOfFunctions) return NULL;
        rva = functions[ordinals[i]];
        if (rva >= (const BYTE *)exp - (const BYTE *)module &&
            rva < (const BYTE *)exp - (const BYTE *)module + size)
        {
            ERR( "[cs-x64] %s is a forwarder, not patched\n", name );
            fp_bang( "[cs-x64] ml1329 bail: forwarder, rva=", rva );
            return NULL;
        }
        ffs = (BYTE *)module + rva;
        if (!x64_fp_in_section( module, ffs, ".hexpthk" ) || memcmp( ffs, x64_ffs_prefix, sizeof(x64_ffs_prefix) ))
        {
            ERR( "[cs-x64] %s at %p is not the linker's x64 entry (%02x %02x %02x %02x %02x %02x): "
                 "already hooked? not patched\n", name, ffs, ffs[0], ffs[1], ffs[2], ffs[3], ffs[4], ffs[5] );
            fp_bang( "[cs-x64] ml1329 bail: not the linker FFS, head=", ffs[0] | (ffs[1] << 8) | (ffs[2] << 16) );
            return NULL;
        }
        memcpy( &rel, ffs + 10, sizeof(rel) );
        *ec_target = ffs + X64_FFS_SIZE + rel;
        if (!x64_fp_in_section( module, *ec_target, ".text" ))
        {
            ERR( "[cs-x64] %s: FFS target %p is not in .text, not patched\n", name, *ec_target );
            fp_bang( "[cs-x64] ml1329 bail: FFS target not in .text, rva=", rva );
            return NULL;
        }
        return ffs;
    }
    return NULL;
}

/* Overwrite an FFS with `jmp qword ptr [rip+0]; dq stub` (14 bytes, the FFS's size). */
static BOOL x64_fp_redirect( BYTE *ffs, const void *stub )
{
    BYTE code[X64_FFS_SIZE] = { 0xff, 0x25, 0, 0, 0, 0 };
    void *addr = ffs;
    SIZE_T size = X64_FFS_SIZE;
    ULONG old, tmp;
    NTSTATUS status;

    memcpy( code + 6, &stub, sizeof(stub) );
    if ((status = NtProtectVirtualMemory( GetCurrentProcess(), &addr, &size, PAGE_EXECUTE_READWRITE, &old )))
    {
        ERR( "[cs-x64] protect %p -> rwx failed %lx\n", ffs, status );
        return FALSE;
    }
    memcpy( ffs, code, sizeof(code) );
    addr = ffs; size = X64_FFS_SIZE;
    NtProtectVirtualMemory( GetCurrentProcess(), &addr, &size, old, &tmp );  /* iOS: syncs the pool copy */
    NtFlushInstructionCache( GetCurrentProcess(), ffs, X64_FFS_SIZE );      /* the emulator drops its blocks */
    return TRUE;
}

/* `slot`: offset of the 8-byte address after a `jmp [rip]`. */
static void x64_fp_fill_slot( BYTE *stub, unsigned int slot, void *target )
{
    memcpy( stub + slot, &target, sizeof(target) );
}

/* ml1329: ucrtbase's memcpy/memset stubs install when ucrtbase loads (see below). */
static BOOL mem_want;
static void madeira_x64_fastpath_late(void);

static void madeira_x64_fastpath_install(void)
{
    /* x64 fast path for EnterCriticalSection/LeaveCriticalSection/TryEnterCriticalSection.
     * Default off (experimental). 1: an uncontended or recursive critical section is taken and
     * released inside the x64 JIT code instead of a round trip into native ntdll (~100 cycles each,
     * millions of calls a second in Dark Souls III); contention still goes to Wine's code. Read when a 64-bit program starts. */
    BOOL cs = flag( L"MADEIRA_CS_X64", false );
    NTSTATUS cs_status = flag_last_status;
    /* x64 fast path for TlsGetValue (kernelbase). Default off (experimental). 1: a TLS
     * index below 64 is read in the x64 JIT code, without a round trip into native code. Read when a 64-bit program starts. */
    BOOL tls = flag( L"MADEIRA_TLS_X64", false );
    NTSTATUS tls_status = flag_last_status;
    /* ml1329: x64 fast paths for the SRW lock acquires (uncontended grab inside the JIT;
     * releases keep Wine's code because the wake runs natively) and for ucrtbase's
     * memcpy/memset (inline below 4 KiB). Default off. */
    BOOL srw = flag( L"MADEIRA_SRW_X64", false );
    mem_want = flag( L"MADEIRA_MEM_X64", false );
    BYTE *enter_ffs = NULL, *leave_ffs = NULL, *try_ffs = NULL, *unwait_ffs = NULL, *tls_ffs = NULL;
    void *enter_ec = NULL, *leave_ec = NULL, *try_ec = NULL, *unwait_ec = NULL, *tls_ec = NULL;
    BYTE *srw_init_ffs = NULL, *srw_ax_ffs = NULL, *srw_as_ffs = NULL;
    BYTE *srw_rx_ffs = NULL, *srw_rs_ffs = NULL;
    void *srw_ax_ec = NULL, *srw_as_ec = NULL, *srw_rx_ec = NULL, *srw_rs_ec = NULL;
    void *wake_all_ec = NULL, *wake_single_ec = NULL;
    BYTE *page = NULL;
    SIZE_T size = 0x1000;
    ULONG old;
    HMODULE ntdll = NULL, kernelbase = NULL, kernel32 = NULL;
    UNICODE_STRING us;

    fp_bang( "[cs-x64] ml1329 install: cs query=", (unsigned long)cs_status );
    fp_bang( "[cs-x64] ml1329 install: tls query=", (unsigned long)tls_status );
    fp_bang( "[cs-x64] ml1329 install: cs/tls flags=", (cs ? 1 : 0) | ((tls ? 2 : 0)) );
    fp_bang( "[cs-x64] ml1329 install: srw/mem flags=", (srw ? 1 : 0) | ((mem_want ? 2 : 0)) );
    if (!cs && !tls && !srw && !mem_want) return;

    RtlInitUnicodeString( &us, L"ntdll.dll" );
    LdrGetDllHandle( NULL, 0, &us, &ntdll );
    if (cs)
    {
        enter_ffs  = x64_fp_find_ffs( ntdll, "RtlEnterCriticalSection", &enter_ec );
        leave_ffs  = x64_fp_find_ffs( ntdll, "RtlLeaveCriticalSection", &leave_ec );
        try_ffs    = x64_fp_find_ffs( ntdll, "RtlTryEnterCriticalSection", &try_ec );
        unwait_ffs = x64_fp_find_ffs( ntdll, "RtlpUnWaitCriticalSection", &unwait_ec );
        /* All or nothing, so the log line describes one state. */
        if (!enter_ffs || !leave_ffs || !try_ffs || !unwait_ffs)
        {
            ERR( "[cs-x64] v1 not installed: enter=%p leave=%p try=%p unwait=%p\n",
                 enter_ffs, leave_ffs, try_ffs, unwait_ffs );
            fp_bang( "[cs-x64] ml1329 bail: find_ffs incomplete, mask=",
                     (enter_ffs ? 1 : 0) | (leave_ffs ? 2 : 0) | (try_ffs ? 4 : 0) | (unwait_ffs ? 8 : 0) );
            cs = FALSE;
        }
    }
    if (tls)
    {
        RtlInitUnicodeString( &us, L"kernelbase.dll" );
        LdrGetDllHandle( NULL, 0, &us, &kernelbase );
        if (!(tls_ffs = x64_fp_find_ffs( kernelbase, "TlsGetValue", &tls_ec )))
        {
            ERR( "[tls-x64] v1 not installed: kernelbase=%p\n", kernelbase );
            fp_bang( "[cs-x64] ml1329 bail: kernelbase TlsGetValue, base=", (unsigned long)(ULONG_PTR)kernelbase );
            tls = FALSE;
        }
    }
    if (srw)
    {
        void *srw_init_ec = NULL;
        srw_init_ffs = x64_fp_find_ffs( ntdll, "RtlInitializeSRWLock", &srw_init_ec );
        srw_ax_ffs   = x64_fp_find_ffs( ntdll, "RtlAcquireSRWLockExclusive", &srw_ax_ec );
        srw_as_ffs   = x64_fp_find_ffs( ntdll, "RtlAcquireSRWLockShared", &srw_as_ec );
        /* ml1329: the release stubs tail-jump to the EC wake functions when
         * (and only when) somebody is actually parked. Missing pieces only
         * skip the releases, the acquires still install. */
        srw_rx_ffs   = x64_fp_find_ffs( ntdll, "RtlReleaseSRWLockExclusive", &srw_rx_ec );
        srw_rs_ffs   = x64_fp_find_ffs( ntdll, "RtlReleaseSRWLockShared", &srw_rs_ec );
        x64_fp_find_ffs( ntdll, "RtlWakeAddressAll", &wake_all_ec );
        x64_fp_find_ffs( ntdll, "RtlWakeAddressSingle", &wake_single_ec );
        if (!srw_init_ffs || !srw_ax_ffs || !srw_as_ffs)
        {
            ERR( "[cs-x64] srw not installed: init=%p ax=%p as=%p\n", srw_init_ffs, srw_ax_ffs, srw_as_ffs );
            fp_bang( "[cs-x64] ml1329 bail: srw find incomplete, mask=",
                     (srw_init_ffs ? 1 : 0) | (srw_ax_ffs ? 2 : 0) | (srw_as_ffs ? 4 : 0) );
            srw = FALSE;
        }
    }
    if (!cs && !tls && !srw) { madeira_x64_fastpath_late(); return; }

    if (NtAllocateVirtualMemory( GetCurrentProcess(), (void **)&page, 0, &size,
                                 MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE ))
    {
        ERR( "[cs-x64] v1 not installed: no memory for the stubs\n" );
        fp_bang( "[cs-x64] ml1329 bail: no memory for stubs, flags=", (cs ? 1 : 0) | (tls ? 2 : 0) );
        return;
    }
    memset( page, 0xcc, size );
    memcpy( page + 0x000, cs_enter_x64, sizeof(cs_enter_x64) );
    x64_fp_fill_slot( page + 0x000, CS_ENTER_SLOT, enter_ec );
    memcpy( page + 0x080, cs_leave_x64, sizeof(cs_leave_x64) );
    x64_fp_fill_slot( page + 0x080, CS_LEAVE_WAKE_SLOT, unwait_ec );
    x64_fp_fill_slot( page + 0x080, CS_LEAVE_SLOW_SLOT, leave_ec );
    memcpy( page + 0x100, cs_tryenter_x64, sizeof(cs_tryenter_x64) );
    memcpy( page + 0x180, tls_get_x64, sizeof(tls_get_x64) );
    x64_fp_fill_slot( page + 0x180, TLS_GET_SLOT, tls_ec );
    memcpy( page + 0x200, srw_init_x64, sizeof(srw_init_x64) );
    memcpy( page + 0x280, srw_acquire_excl_x64, sizeof(srw_acquire_excl_x64) );
    x64_fp_fill_slot( page + 0x280, SRW_ACQ_X_SLOT, srw_ax_ec );
    memcpy( page + 0x300, srw_acquire_shared_x64, sizeof(srw_acquire_shared_x64) );
    x64_fp_fill_slot( page + 0x300, SRW_ACQ_S_SLOT, srw_as_ec );
    if (srw_rx_ffs && srw_rs_ffs && wake_all_ec && wake_single_ec)
    {
        memcpy( page + 0x380, srw_release_excl_x64, sizeof(srw_release_excl_x64) );
        x64_fp_fill_slot( page + 0x380, SRW_RELX_WA_SLOT, wake_all_ec );
        x64_fp_fill_slot( page + 0x380, SRW_RELX_WS_SLOT, wake_single_ec );
        x64_fp_fill_slot( page + 0x380, SRW_RELX_SLOW_SLOT, srw_rx_ec );
        memcpy( page + 0x420, srw_release_shared_x64, sizeof(srw_release_shared_x64) );
        x64_fp_fill_slot( page + 0x420, SRW_RELS_WS_SLOT, wake_single_ec );
        x64_fp_fill_slot( page + 0x420, SRW_RELS_SLOW_SLOT, srw_rs_ec );
    }
    NtProtectVirtualMemory( GetCurrentProcess(), (void **)&page, &size, PAGE_EXECUTE_READ, &old );
    NtFlushInstructionCache( GetCurrentProcess(), page, size );

    if (cs)
    {
        /* Leave and TryEnter first: an Enter that took the new path must never meet the old Leave
         * (both protocols are the same, so this is belt and braces; no x64 code runs yet). */
        BOOL ok = x64_fp_redirect( leave_ffs, page + 0x080 ) &&
                  x64_fp_redirect( try_ffs, page + 0x100 ) &&
                  x64_fp_redirect( enter_ffs, page + 0x000 );
        ERR( "[cs-x64] v1 %s enter=%p->%p leave=%p->%p try=%p->%p (ec %p %p %p unwait %p) stubs=%p\n",
             ok ? "installed" : "PARTIAL", enter_ffs, page, leave_ffs, page + 0x80, try_ffs, page + 0x100,
             enter_ec, leave_ec, try_ec, unwait_ec, page );
        fp_bang( "[cs-x64] ml1329 cs stubs ", ok ? 1 : 0 );
    }
    if (tls)
    {
        BOOL ok = x64_fp_redirect( tls_ffs, page + 0x180 );
        void *k32_thunk_target = NULL;
        BYTE *k32;

        /* kernel32's TlsGetValue is an x64 `jmp [rip+x]` through its import of kernelbase's; it only
         * reaches the stub if that slot holds kernelbase's x64 entry. Report which. */
        RtlInitUnicodeString( &us, L"kernel32.dll" );
        LdrGetDllHandle( NULL, 0, &us, &kernel32 );
        if (kernel32 && (k32 = RtlFindExportedRoutineByName( kernel32, "TlsGetValue" )) &&
            k32[0] == 0xff && k32[1] == 0x25)
        {
            LONG rel;
            memcpy( &rel, k32 + 2, sizeof(rel) );
            k32_thunk_target = *(void **)(k32 + 6 + rel);
        }
        ERR( "[tls-x64] v1 %s TlsGetValue=%p->%p (ec %p); kernel32 thunk -> %p (%s)\n",
             ok ? "installed" : "FAILED", tls_ffs, page + 0x180, tls_ec, k32_thunk_target,
             k32_thunk_target == tls_ffs ? "covered" : "NOT covered: kernel32 callers keep the EC round trip" );
        fp_bang( "[cs-x64] ml1329 tls stub ", (ok ? 1 : 0) | (k32_thunk_target == tls_ffs ? 2 : 0) );
    }
    if (srw)
    {
        BOOL ok = x64_fp_redirect( srw_ax_ffs, page + 0x280 ) &&
                  x64_fp_redirect( srw_as_ffs, page + 0x300 ) &&
                  x64_fp_redirect( srw_init_ffs, page + 0x200 );
        if (srw_rx_ffs && srw_rs_ffs && wake_all_ec && wake_single_ec)
            ok = ok && x64_fp_redirect( srw_rx_ffs, page + 0x380 ) &&
                       x64_fp_redirect( srw_rs_ffs, page + 0x420 );
        ERR( "[cs-x64] srw %s init=%p->%p ax=%p->%p as=%p->%p\n", ok ? "installed" : "PARTIAL",
             srw_init_ffs, page + 0x200, srw_ax_ffs, page + 0x280, srw_as_ffs, page + 0x300 );
        fp_bang( "[cs-x64] ml1329 srw stubs ", ok ? 1 : 0 );
    }
    madeira_x64_fastpath_late();
}

/* ml1329: ucrtbase loads with the game's imports, after this file's init-time
 * install. Called from LdrLoadDll until it can install the memcpy/memset stubs.
 * Patching the FFS after x64 code has run is still safe: FEX's SMC checks
 * (FEX_SMCCHECKS=full) invalidate any translated copy of the old bytes. */
static void madeira_x64_fastpath_late(void)
{
    static BOOL done;
    HMODULE ucrtbase = NULL;
    UNICODE_STRING us;
    BYTE *memcpy_ffs = NULL, *memset_ffs = NULL;
    void *memcpy_ec = NULL, *memset_ec = NULL;
    BYTE *page = NULL;
    SIZE_T size = 0x1000;
    ULONG old;

    if (done || !mem_want) return;
    RtlInitUnicodeString( &us, L"ucrtbase.dll" );
    LdrGetDllHandle( NULL, 0, &us, &ucrtbase );
    if (!ucrtbase) return;
    done = TRUE;

    memcpy_ffs = x64_fp_find_ffs( ucrtbase, "memcpy", &memcpy_ec );
    memset_ffs = x64_fp_find_ffs( ucrtbase, "memset", &memset_ec );
    if (!memcpy_ffs || !memset_ffs)
    {
        ERR( "[cs-x64] mem not installed: memcpy=%p memset=%p\n", memcpy_ffs, memset_ffs );
        fp_bang( "[cs-x64] ml1329 bail: mem find incomplete, mask=",
                 (memcpy_ffs ? 1 : 0) | (memset_ffs ? 2 : 0) );
        return;
    }
    if (NtAllocateVirtualMemory( GetCurrentProcess(), (void **)&page, 0, &size,
                                 MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE ))
    {
        fp_bang( "[cs-x64] ml1329 bail: no memory for mem stubs, x=", 0 );
        return;
    }
    memcpy( page + 0x000, mem_memcpy_x64, sizeof(mem_memcpy_x64) );
    x64_fp_fill_slot( page + 0x000, MEMCPY_SLOT, memcpy_ec );
    memcpy( page + 0x080, mem_memset_x64, sizeof(mem_memset_x64) );
    x64_fp_fill_slot( page + 0x080, MEMSET_SLOT, memset_ec );
    NtProtectVirtualMemory( GetCurrentProcess(), (void **)&page, &size, PAGE_EXECUTE_READ, &old );
    NtFlushInstructionCache( GetCurrentProcess(), page, size );
    {
        BOOL ok = x64_fp_redirect( memcpy_ffs, page + 0x000 ) &&
                  x64_fp_redirect( memset_ffs, page + 0x080 );
        ERR( "[cs-x64] mem %s memcpy=%p->%p memset=%p->%p\n", ok ? "installed" : "PARTIAL",
             memcpy_ffs, page, memset_ffs, page + 0x80 );
        fp_bang( "[cs-x64] ml1329 mem stubs ", ok ? 1 : 0 );
    }
}
