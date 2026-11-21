/*
 * NT exception handling routines
 *
 * Copyright 1999 Turchanov Sergey
 * Copyright 1999 Alexandre Julliard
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

#include <assert.h>
#include <errno.h>
#include <signal.h>
#include <stdarg.h>

#include "ntstatus.h"
#include "windef.h"
#include "winternl.h"
#include "ddk/wdm.h"
#include "wine/exception.h"
#include "wine/list.h"
#include "wine/debug.h"
#include "excpt.h"
#include "ntdll_misc.h"

WINE_DEFAULT_DEBUG_CHANNEL(seh);
WINE_DECLARE_DEBUG_CHANNEL(threadname);

typedef struct
{
    LIST_ENTRY                   entry;
    ULONG_PTR                   *count;
    void                        *unknown;
    PVECTORED_EXCEPTION_HANDLER *func;
} VECTORED_HANDLER;

static LIST_ENTRY vectored_exception_handlers = { &vectored_exception_handlers, &vectored_exception_handlers };
static LIST_ENTRY vectored_continue_handlers  = { &vectored_continue_handlers, &vectored_continue_handlers };

static RTL_CRITICAL_SECTION vectored_handlers_section;
static RTL_CRITICAL_SECTION_DEBUG critsect_debug =
{
    0, 0, &vectored_handlers_section,
    { &critsect_debug.ProcessLocksList, &critsect_debug.ProcessLocksList },
      0, 0, { (DWORD_PTR)(__FILE__ ": vectored_handlers_section") }
};
static RTL_CRITICAL_SECTION vectored_handlers_section = { &critsect_debug, -1, 0, 0, 0, 0 };

static PRTL_EXCEPTION_FILTER unhandled_exception_filter;

static const char *debugstr_exception_code( DWORD code )
{
    switch (code)
    {
    case CONTROL_C_EXIT: return "CONTROL_C_EXIT";
    case DBG_CONTROL_C: return "DBG_CONTROL_C";
    case DBG_PRINTEXCEPTION_C: return "DBG_PRINTEXCEPTION_C";
    case DBG_PRINTEXCEPTION_WIDE_C: return "DBG_PRINTEXCEPTION_WIDE_C";
    case EXCEPTION_ACCESS_VIOLATION: return "EXCEPTION_ACCESS_VIOLATION";
    case EXCEPTION_ARRAY_BOUNDS_EXCEEDED: return "EXCEPTION_ARRAY_BOUNDS_EXCEEDED";
    case EXCEPTION_BREAKPOINT: return "EXCEPTION_BREAKPOINT";
    case EXCEPTION_DATATYPE_MISALIGNMENT: return "EXCEPTION_DATATYPE_MISALIGNMENT";
    case EXCEPTION_FLT_DENORMAL_OPERAND: return "EXCEPTION_FLT_DENORMAL_OPERAND";
    case EXCEPTION_FLT_DIVIDE_BY_ZERO: return "EXCEPTION_FLT_DIVIDE_BY_ZERO";
    case EXCEPTION_FLT_INEXACT_RESULT: return "EXCEPTION_FLT_INEXACT_RESULT";
    case EXCEPTION_FLT_INVALID_OPERATION: return "EXCEPTION_FLT_INVALID_OPERATION";
    case EXCEPTION_FLT_OVERFLOW: return "EXCEPTION_FLT_OVERFLOW";
    case EXCEPTION_FLT_STACK_CHECK: return "EXCEPTION_FLT_STACK_CHECK";
    case EXCEPTION_FLT_UNDERFLOW: return "EXCEPTION_FLT_UNDERFLOW";
    case EXCEPTION_GUARD_PAGE: return "EXCEPTION_GUARD_PAGE";
    case EXCEPTION_ILLEGAL_INSTRUCTION: return "EXCEPTION_ILLEGAL_INSTRUCTION";
    case EXCEPTION_IN_PAGE_ERROR: return "EXCEPTION_IN_PAGE_ERROR";
    case EXCEPTION_INT_DIVIDE_BY_ZERO: return "EXCEPTION_INT_DIVIDE_BY_ZERO";
    case EXCEPTION_INT_OVERFLOW: return "EXCEPTION_INT_OVERFLOW";
    case EXCEPTION_INVALID_DISPOSITION: return "EXCEPTION_INVALID_DISPOSITION";
    case EXCEPTION_INVALID_HANDLE: return "EXCEPTION_INVALID_HANDLE";
    case EXCEPTION_NONCONTINUABLE_EXCEPTION: return "EXCEPTION_NONCONTINUABLE_EXCEPTION";
    case EXCEPTION_PRIV_INSTRUCTION: return "EXCEPTION_PRIV_INSTRUCTION";
    case EXCEPTION_SINGLE_STEP: return "EXCEPTION_SINGLE_STEP";
    case EXCEPTION_STACK_OVERFLOW: return "EXCEPTION_STACK_OVERFLOW";
    case EXCEPTION_WINE_ASSERTION: return "EXCEPTION_WINE_ASSERTION";
    case EXCEPTION_WINE_CXX_EXCEPTION: return "EXCEPTION_WINE_CXX_EXCEPTION";
    case EXCEPTION_WINE_NAME_THREAD: return "EXCEPTION_WINE_NAME_THREAD";
    case EXCEPTION_WINE_STUB: return "EXCEPTION_WINE_STUB";
    case RPC_S_SERVER_UNAVAILABLE: return "RPC_S_SERVER_UNAVAILABLE";
    }
    return "unknown";
}


/* ml1290: the vectored-chain probes below report on the HANDLER CHAIN, not on
 * the emulator, so they are enabled for every AArch64 build rather than only
 * __arm64ec__.
 *
 * Why it matters. On device an x64 child does not run against the same ntdll
 * copy as its session: the session loads the aarch64 ntdll, the child gets a
 * private ARM64EC copy, and each loaded ntdll has its own
 * vectored_exception_handlers list in its own .data. A registration made
 * through the session's copy is therefore invisible to a report printed by the
 * child's copy -- and vice versa. With the probes compiled only for
 * __arm64ec__, "the protector never registered" and "it registered into the
 * other ntdll" printed exactly the same thing: nothing. That ambiguity is the
 * one these probes exist to remove. */
#if defined(__arm64ec__) || defined(__aarch64__)
#define MADEIRA_VEH_PROBE 1
#endif

static VECTORED_HANDLER *add_vectored_handler( LIST_ENTRY *handler_list, ULONG first,
                                               PVECTORED_EXCEPTION_HANDLER func )
{
    VECTORED_HANDLER *handler = RtlAllocateHeap( GetProcessHeap(), 0, sizeof(*handler) + sizeof(*handler->count) );
    if (handler)
    {
        handler->func = RtlEncodePointer( func );
        handler->count = (ULONG_PTR *)(handler + 1);
        *handler->count = 1;
        RtlEnterCriticalSection( &vectored_handlers_section );
        if (first) InsertHeadList( handler_list, &handler->entry );
        else InsertTailList( handler_list, &handler->entry );
#ifdef MADEIRA_VEH_PROBE
        /* iOS-Madeira ml1252: WHO registers an exception handler, and from where?
         *
         * [veh-chain] (ml1251) showed the chain holds exactly one handler when
         * the #UD lands -- a Dr0-Dr3/Dr7 single-step harness that declines. So
         * either the protected title's decryptor was never registered, or it was
         * registered and removed, and those need opposite work: a loader/import
         * problem versus a lifetime problem.
         *
         * The only way to tell them apart is to watch registrations rather than
         * the chain, because a handler that was added and taken away again leaves
         * no trace in the chain at dispatch time. Logged here, with the calling
         * module resolved from the return address, so the report names the
         * component that did it instead of an opaque code address.
         *
         * Runs inside the critical section with no allocation; the blamed module
         * is resolved by RtlPcToFileHeader, which only walks the loader list. */
        {
            static LONG add_n;
            LONG n = InterlockedIncrement( &add_n );
            if (n <= 24)
            {
                void *module = NULL;
                UNICODE_STRING *name = NULL;
                LDR_DATA_TABLE_ENTRY *entry = NULL;
                /* ml1254: resolve the CALLER's pointer, not the stored one.
                 *
                 * The probe used to pass handler->func, which is
                 * RtlEncodePointer( func ) -- a value XORed with a per-process
                 * cookie -- so RtlPcToFileHeader could never match it and every
                 * registration in every run printed `module=...0 ?`. The log
                 * from 11:17 and 11:37 therefore named no module at all, which
                 * is the one thing this probe exists to say: WHO registers an
                 * exception handler and from where.
                 *
                 * The stored value stays encoded -- that is the ABI's own
                 * encoding, not ours to change -- and only the report uses the
                 * raw pointer the caller supplied. */
                RtlPcToFileHeader( func, &module );
                if (module && !LdrFindEntryForAddress( module, &entry ) && entry)
                    name = &entry->BaseDllName;
                ERR( "[veh-add] ml1254 #%ld func=%p module=%p %s order=%s via=%s\n", n, func,
                     module,
                     name && name->Buffer ? debugstr_wn( name->Buffer, name->Length / sizeof(WCHAR) ) : "?",
                     first ? "first" : "last",
#ifdef __arm64ec__
                     "EC"   /* the child's private ARM64EC ntdll */
#else
                     "A64"  /* the session's aarch64 ntdll */
#endif
                   );
            }
        }
#endif
        RtlLeaveCriticalSection( &vectored_handlers_section );
    }
    return handler;
}


static ULONG remove_vectored_handler( LIST_ENTRY *handler_list, VECTORED_HANDLER *handler )
{
    PLIST_ENTRY mark, entry;
    ULONG ret = FALSE;
    void *removed_func = NULL;

    RtlEnterCriticalSection( &vectored_handlers_section );
    mark = handler_list;
    for (entry = mark->Flink; entry != mark; entry = entry->Flink)
    {
        VECTORED_HANDLER *curr_handler = CONTAINING_RECORD( entry, VECTORED_HANDLER, entry );
        if (curr_handler == handler)
        {
            /* ml1254: capture the identity before ReleaseEntryList/free can make
             * this handler unreadable, and report the DECODED pointer -- the
             * stored one is RtlEncodePointer( func ), so the old line named a
             * function nobody could attribute to a module. */
            removed_func = RtlDecodePointer( curr_handler->func );
            if (!--*curr_handler->count) RemoveEntryList( entry );
            /* `handler` stays set only when the count reached zero: the caller
             * frees it in that case and must not in the other. */
            else handler = NULL;
            ret = TRUE;
            break;
        }
    }
#ifdef MADEIRA_VEH_PROBE
    /* ml1252: a removal is what makes "registered then gone" look identical to
     * "never registered" in the chain. Name the one that declined the #UD, so a
     * vanishing decryptor is visible rather than inferred. ml1254 adds the
     * function and its module, which is what makes the two cases tell apart:
     * one registration of a Dr0-Dr7 harness is the anti-debug code, a second
     * registration that is then removed is a decryptor's lifetime. */
    if (ret && handler_list == &vectored_exception_handlers && removed_func)
    {
        static LONG rem_n;
        if (InterlockedIncrement( &rem_n ) <= 24)
        {
            void *module = NULL;
            UNICODE_STRING *name = NULL;
            LDR_DATA_TABLE_ENTRY *mentry = NULL;
            RtlPcToFileHeader( removed_func, &module );
            if (module && !LdrFindEntryForAddress( module, &mentry ) && mentry)
                name = &mentry->BaseDllName;
            ERR( "[veh-add] ml1254 REMOVED func=%p module=%p %s (remove #%ld)\n",
                 removed_func, module,
                 name && name->Buffer ? debugstr_wn( name->Buffer, name->Length / sizeof(WCHAR) ) : "?",
                 rem_n );
        }
    }
#endif
    RtlLeaveCriticalSection( &vectored_handlers_section );
    if (ret) RtlFreeHeap( GetProcessHeap(), 0, handler );
    return ret;
}


#ifdef __arm64ec__
/* Defined in signal_arm64ec.c (EC copy only). Dumps the protection's Wine flag
 * and both RIP maps; see its comment for why the chain walker asks. */
extern void arm64ec_probe_denuvo_at_veh( const char *stage, ULONG_PTR rip );
/* Defined in signal_arm64ec.c. VirtualQuery on the page an access violation
 * names, so "who owns it and is it executable" is measured, not inferred. */
extern void arm64ec_probe_av_region( ULONG_PTR rip );
/* Same file. What owns the address a data fault names: the exec AV in FH6
 * follows a faulting read, so the read is the thing to describe. */
extern void arm64ec_probe_data_fault( ULONG_PTR addr );
#endif

/**********************************************************************
 *           call_vectored_handlers
 *
 * Call the vectored handlers chain.
 */
static LONG call_vectored_handlers( EXCEPTION_RECORD *rec, CONTEXT *context )
{
    LONG ret = EXCEPTION_CONTINUE_SEARCH;
    EXCEPTION_POINTERS except_ptrs;
    PVECTORED_EXCEPTION_HANDLER func;
    VECTORED_HANDLER *handler, *to_free = NULL;
    PLIST_ENTRY mark, entry;

    except_ptrs.ExceptionRecord = rec;
    except_ptrs.ContextRecord = context;

    RtlEnterCriticalSection( &vectored_handlers_section );

#ifdef MADEIRA_VEH_PROBE
    /* iOS-Madeira ml1251: IS THE PROTECTION'S DECRYPTOR IN THIS CHAIN AT ALL?
     *
     * A protected title can carry per-function encrypted prologues whose first
     * byte is not a valid instruction; its own handler decrypts the function
     * and returns EXCEPTION_CONTINUE_EXECUTION. Such a decryptor is normally a
     * VECTORED handler, because a vectored handler is the only kind that runs
     * before the frame-based walk and can resume at the faulting address.
     *
     * Whether that handler exists here cannot be inferred from the log: the
     * per-handler lines in this function are TRACE, and Madeira captures no
     * trace channels at all, so an EMPTY chain and a chain of handlers that all
     * decline look identical. It matters because they call for opposite work --
     * a registration problem in Wine versus a verdict from the protection.
     *
     * Reports the chain length and each entry once per process, and each
     * handler's verdict below. The critical section is already held, so this
     * walks the list rather than locking it again, and it formats into the log
     * only -- no allocation, no recursion. */
    if (rec->ExceptionCode == STATUS_ILLEGAL_INSTRUCTION)
    {
        static LONG ih_n;
        if (InterlockedIncrement( &ih_n ) <= 4)
        {
            unsigned int count = 0;
            PLIST_ENTRY scan;
            ERR( "[veh-chain] ml1251 #%ld code=%08x addr=%p tid=%04x via=%s\n", ih_n,
                 (int)rec->ExceptionCode, rec->ExceptionAddress,
                 (unsigned)(ULONG_PTR)NtCurrentTeb()->ClientId.UniqueThread,
#ifdef __arm64ec__
                 "EC"   /* this list belongs to the child's ARM64EC ntdll */
#else
                 "A64"  /* this list belongs to the session's aarch64 ntdll */
#endif
               );
            for (scan = vectored_exception_handlers.Flink; scan != &vectored_exception_handlers; scan = scan->Flink)
            {
                VECTORED_HANDLER *v = CONTAINING_RECORD( scan, VECTORED_HANDLER, entry );
                if (++count > 32) break;
                ERR( "[veh-chain] ml1251   #%u handler=%p\n", count, RtlDecodePointer( v->func ) );
            }
            ERR( "[veh-chain] ml1251 %s (%u handler(s)); the frame-based walk runs next\n",
                 count ? "checking them in order" : "EMPTY -- nothing can decrypt a function here",
                 count );
            if (!count)
            {
#ifdef __arm64ec__
                /* Defined in signal_arm64ec.c, so it exists only in the EC copy. */
                arm64ec_log_denuvo_export_hashes( "empty-veh" );
#endif
            }
        }
    }

    /* iOS-Madeira ml1305: DID THE GAME'S TWO ntdll IMPORTS EVER GET BOUND?
     *
     * forzahorizon6.exe imports EXACTLY TWO functions from ntdll --
     * RtlCaptureContext and RtlGetDeviceFamilyInfoEnum -- and stores both hint
     * entries as raw RVAs rather than VAs, which is not what a normal linker
     * emits. In every failing run neither function is ever called, and the
     * protection installs no handler of any kind before its first encrypted
     * prologue, so "the imports resolved and simply were never needed" and
     * "the slots never got a usable address" are indistinguishable from the
     * log. RtlCaptureContext is the call a #UD handler makes to grab context,
     * so its slot is the honest indicator that the protection's exception
     * machinery is reachable at all.
     *
     * The ntdll IAT for this image is at RVA 0x639e380. Report both slots at
     * the fault: a slot holding an address outside ntdll.dll means the import
     * was never bound (or was rewritten), and a slot holding a real ntdll
     * address means the protection chose not to use it. */
    if ((ULONG_PTR)rec->ExceptionAddress >= 0x140000000ull &&
        (ULONG_PTR)rec->ExceptionAddress <  0x14b3c0000ull)
    {
        static LONG gi_n;
        if (InterlockedIncrement( &gi_n ) <= 4)
        {
            const ULONGLONG *slot = (const ULONGLONG *)(ULONG_PTR)0x14639e380ull;
            ERR( "[game-iat] ml1305 ntdll imports: RtlCaptureContext=%p "
                 "RtlGetDeviceFamilyInfoEnum=%p (slots %p)\n",
                 (void *)(ULONG_PTR)slot[0], (void *)(ULONG_PTR)slot[1], slot );
        }
    }
#endif

    mark = &vectored_exception_handlers;
    entry = mark->Flink;
    while (entry != mark)
    {
        handler = CONTAINING_RECORD( entry, VECTORED_HANDLER, entry );
        entry = entry->Flink;
        ++*handler->count;
        func = RtlDecodePointer( handler->func );
        RtlLeaveCriticalSection( &vectored_handlers_section );
        RtlFreeHeap( GetProcessHeap(), 0, to_free );
        to_free = NULL;

        TRACE( "calling handler at %p code=%lx flags=%lx\n",
               func, rec->ExceptionCode, rec->ExceptionFlags );
#ifdef __arm64ec__
        /* iOS-Madeira ml409 (#66): second bracket point — see [ki-path] in
         * signal_arm64ec.c. Vectored handlers are guest x64 code running under
         * the emulator with a pointer to the live dispatch context; log Rsp
         * around each call to catch the corruptor in the act. AV-only, capped. */
        if (rec->ExceptionCode == STATUS_ACCESS_VIOLATION)
        {
            static LONG veh_n;
            if (veh_n < 60 && InterlockedIncrement( &veh_n ) <= 60)
                ERR( "[veh] calling handler %p ctx=%p Rsp=%p Rip=%p\n", func, context,
                     (void *)(ULONG_PTR)context->Rsp, (void *)(ULONG_PTR)context->Rip );
        }
#endif
#ifdef __arm64ec__
        /* iOS-Madeira ml418 (#66 CAUGHT): the ml418 freeze was traced to this
         * exact call.  SDL3's handler returned 0 with the context intact; the
         * next handler (chrome_elf+0x312c0 = Crashpad's) returned 0 with the
         * context WRECKED — Rsp's high dword replaced by 1 (0x73DBBAFBA0 →
         * 0x1DBBAFBA0) and Rip/Rbp/R12 replaced by FEX-host-band addresses.
         * call_seh_handlers then walked that garbage, declared the context
         * bogus and killed the thread; it died holding locks and the whole
         * emulated world parked behind it for the remaining 4 hours.
         *
         * A handler returning EXCEPTION_CONTINUE_SEARCH has no business
         * rewriting the context the rest of the chain must walk, so snapshot
         * it and put it back when what came out is impossible: Rip in the FEX
         * host band [0x7c00000000,0x8000000000) or Rsp outside the thread's
         * own stack.  Restoring keeps the SEH walk on a sane context, which
         * is the difference between "one guest exception" and "the process
         * freezes".  The dump is the evidence for the mechanism (ARM64-over-
         * AMD64 context overlay is the leading theory: at AMD64 Rip's offset
         * 0xf8 an ARM64_NT_CONTEXT holds Lr, and at Rsp's 0x98 it holds X19). */
        CONTEXT veh_saved = *context;
#endif
        /* ml1308: the map/flag state the handler is about to look at, and what
         * its own insert left behind if it did one. */
        if (rec->ExceptionCode == STATUS_ILLEGAL_INSTRUCTION)
        {
            static LONG dmp_n;
            if (InterlockedIncrement( &dmp_n ) <= 8)
                arm64ec_probe_denuvo_at_veh( "pre", (ULONG_PTR)context->Rip );
        }
        ret = func( &except_ptrs );
#ifdef __arm64ec__
        /* ml1251: what each vectored handler decided about the #UD. A
         * CONTINUE_EXECUTION here means the protection decrypted the function
         * and the frame-based walk never runs; CONTINUE_SEARCH means it saw the
         * fault and passed, which is a verdict rather than a missing handler.
         * Kept __arm64ec__-only (ml1290): the rest of this #ifdef is the ml418
         * context-integrity repair, which reads Rip/Rbp/R12 and so cannot be
         * built for the aarch64 ntdll. The registration and chain reports above
         * carry the via=A64/EC tag that distinguishes the two copies. */
        if (rec->ExceptionCode == STATUS_ILLEGAL_INSTRUCTION)
        {
            static LONG ihv_n;
            if (InterlockedIncrement( &ihv_n ) <= 16)
                /* ml1312: the resume address, measured instead of inferred.
                 *
                 * fh6 resumes at 0x70453D8887 when the handler was asked for
                 * 0x1453D8887, a delta of exactly 0x6f00000000 -- a pure
                 * high-dword change, which no arena base can produce. Printing
                 * Rip here says whether CONTINUE_EXECUTION already published the
                 * banded value (the handler's own return context) or whether the
                 * full image address survives this call and is lost later, on
                 * the EC bounce. One line separates the two candidates. */
                ERR( "[veh-chain] ml1312 handler %p -> %ld (%s) Rip=%p Rsp=%p\n", func, (long)ret,
                     ret == EXCEPTION_CONTINUE_EXECUTION ? "CONTINUE_EXECUTION: decrypted, resuming" :
                     ret == EXCEPTION_CONTINUE_SEARCH ? "CONTINUE_SEARCH: declined" : "other",
                     (void *)context->Rip, (void *)context->Rsp );
            /* ml1313: is the page the handler resumed in actually decrypted?
             *
             * fh6's handler returns CONTINUE_EXECUTION for an arena address 0x20
             * into the page it just decrypted, and that page's first transfer of
             * control lands in the reserved 0x704.. band. Either the decryptor
             * wrote a stub that really does branch there, or the bytes the guest
             * executes are not the bytes the decryptor wrote. The instructions
             * themselves separate the two: a decrypted prologue starts with a
             * recognisable sequence, stale/partial content does not. Dump the
             * first 32 bytes at the resume address, after the handler has run. */
            if (ret == EXCEPTION_CONTINUE_EXECUTION)
            {
                static LONG res_n;
                if (InterlockedIncrement( &res_n ) <= 8)
                {
                    const unsigned int *w = (const unsigned int *)context->Rip;
                    __TRY
                    {
                        ERR( "[veh-resume] ml1313 rip=%p %08x %08x %08x %08x %08x %08x %08x %08x\n",
                             (void *)context->Rip, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7] );
                    }
                    __EXCEPT_PAGE_FAULT
                    {
                        ERR( "[veh-resume] ml1313 rip=%p unreadable\n", (void *)context->Rip );
                    }
                    __ENDTRY
                }
            }
            /* ml1308: did the handler insert anything before it declined? */
            {
                static LONG dma_n;
                if (InterlockedIncrement( &dma_n ) <= 8)
                    arm64ec_probe_denuvo_at_veh( "post", (ULONG_PTR)context->Rip );
            }
        }
        if (rec->ExceptionCode == STATUS_ACCESS_VIOLATION)
        {
            /* ml1310: an execute fault on a page that is not executable is either
             * our mapping being wrongly protected or the guest jumping where it
             * has no business going. Only VirtualQuery distinguishes them. */
            if (rec->NumberParameters >= 2 && rec->ExceptionInformation[0] == 8)
                arm64ec_probe_av_region( (ULONG_PTR)context->Rip );
            /* ExceptionInformation[0] is 0 for a read and 1 for a write; probe
             * the target address for those, it is the cause, not the symptom. */
            if (rec->NumberParameters >= 2 && rec->ExceptionInformation[0] != 8)
                arm64ec_probe_data_fault( (ULONG_PTR)rec->ExceptionInformation[1] );
            static LONG vehr_n;
            if (vehr_n < 60 && InterlockedIncrement( &vehr_n ) <= 60)
                ERR( "[veh] handler %p returned %x Rsp=%p Rip=%p\n", func, (unsigned int)ret,
                     (void *)(ULONG_PTR)context->Rsp, (void *)(ULONG_PTR)context->Rip );
        }
        if (ret != EXCEPTION_CONTINUE_EXECUTION &&
            (context->Rip != veh_saved.Rip || context->Rsp != veh_saved.Rsp))
        {
            const ULONG64 host_lo = 0x7c00000000ull, host_hi = 0x8000000000ull;
            TEB *teb = NtCurrentTeb();
            BOOL bad_rip = (context->Rip >= host_lo && context->Rip < host_hi);
            BOOL bad_rsp = (context->Rsp >= (ULONG64)(ULONG_PTR)teb->DeallocationStack &&
                            context->Rsp <= (ULONG64)(ULONG_PTR)teb->Tib.StackBase) ? FALSE : TRUE;
            static LONG vehc_n;
            LONG n = InterlockedIncrement( &vehc_n );

            if (n <= 8)
            {
                const ULONG64 *raw = (const ULONG64 *)context;
                unsigned int i;
                ERR( "[veh-corrupt] #%d handler %p ret=%x WRECKED the context: "
                     "Rip %p -> %p, Rsp %p -> %p, Rbp %p -> %p, R12 %p -> %p (bad_rip=%d bad_rsp=%d)\n",
                     (int)n, func, (unsigned int)ret,
                     (void *)(ULONG_PTR)veh_saved.Rip, (void *)(ULONG_PTR)context->Rip,
                     (void *)(ULONG_PTR)veh_saved.Rsp, (void *)(ULONG_PTR)context->Rsp,
                     (void *)(ULONG_PTR)veh_saved.Rbp, (void *)(ULONG_PTR)context->Rbp,
                     (void *)(ULONG_PTR)veh_saved.R12, (void *)(ULONG_PTR)context->R12,
                     bad_rip, bad_rsp );
                /* Raw words 0x78..0x140 — the window holding Rsp(0x98),
                 * Rbp(0xa0), R12(0xd8) and Rip(0xf8).  If an ARM64 context was
                 * laid over this one, these words are X17..X30/Sp/Pc and the
                 * overlay proves itself offline. */
                for (i = 0x78 / 8; i <= 0x140 / 8; i += 4)
                    ERR( "[veh-corrupt]   +0x%03x: %016llx %016llx %016llx %016llx\n",
                         i * 8, (unsigned long long)raw[i], (unsigned long long)raw[i + 1],
                         (unsigned long long)raw[i + 2], (unsigned long long)raw[i + 3] );
            }

            if (bad_rip || bad_rsp)
            {
                *context = veh_saved;
                if (n <= 20)
                    ERR( "[veh-restore] #%d context restored after handler %p — SEH walk continues "
                         "on the pre-handler context (was: thread kill + world freeze)\n", (int)n, func );
            }
        }
#endif
        TRACE( "handler at %p returned %lx\n", func, ret );

        RtlEnterCriticalSection( &vectored_handlers_section );
        if (!--*handler->count)  /* removed during execution */
        {
            RemoveEntryList( &handler->entry );
            to_free = handler;
        }
        if (ret == EXCEPTION_CONTINUE_EXECUTION) break;
    }
    RtlLeaveCriticalSection( &vectored_handlers_section );
    RtlFreeHeap( GetProcessHeap(), 0, to_free );
    return ret;
}


#ifdef __aarch64__
/* iOS-Madeira, WoW64 guest window — DEFENCE IN DEPTH ONLY.  Built into the
 * native ARM64 ntdll, which is the WoW64 host on this port; the ARM64EC and
 * 32-bit builds get the constant-FALSE stub below.
 *
 * Several exception codes carry pointers in ExceptionInformation[], and the
 * conversion that turns a 32-bit guest address into a host one belongs at the
 * wow64 boundary (exception_record_32to64).  If one is ever missed, this
 * function dereferences a guest address as a host pointer and takes a SEGV in
 * the middle of exception dispatch — an expensive fault/dump cycle per raise,
 * and the information is lost anyway.
 *
 * In a process that owns a guest window B (the single source of truth is
 * ProcessWineIosWowGuestBase), a sub-4 GB value in a NATIVE record is an exact
 * impossibility, not a heuristic: XNU's mandatory 4 GB __PAGEZERO means no
 * host mapping can ever exist below 4 GB.  Refuse the dereference and say so.
 * B is 0 — and this always returns FALSE — on every build and every process
 * that keeps the classic WoW64 identity (the query is made once, on the first
 * exception that carries a sub-4 GB value in one of these slots). */
static BOOL unconverted_guest_ptr( ULONG_PTR val )
{
    static ULONG_PTR guest_base = ~(ULONG_PTR)0;

    if (!val || val >= (ULONG_PTR)0x100000000ull) return FALSE;
    if (guest_base == ~(ULONG_PTR)0)
    {
        ULONG_PTR base = 0;

        if (NtQueryInformationProcess( NtCurrentProcess(), ProcessWineIosWowGuestBase,
                                       &base, sizeof(base), NULL ))
            base = 0;
        guest_base = base;
    }
    if (!guest_base) return FALSE;
    ERR( "[exc-info] refusing to dereference %p: a 32-bit GUEST address reached native "
         "exception dispatch unconverted (wow64 exception_record_32to64)\n", (void *)val );
    return TRUE;
}
#else
static BOOL unconverted_guest_ptr( ULONG_PTR val ) { return FALSE; }
#endif


/*******************************************************************
 *		dispatch_exception
 */
NTSTATUS WINAPI dispatch_exception( EXCEPTION_RECORD *rec, CONTEXT *context )
{
    NTSTATUS status;
    DWORD i;

    switch (rec->ExceptionCode)
    {
    case EXCEPTION_WINE_STUB:
        if (unconverted_guest_ptr( rec->ExceptionInformation[0] )) break;
        if (rec->ExceptionInformation[1] >> 16)
        {
            if (unconverted_guest_ptr( rec->ExceptionInformation[1] )) break;
            MESSAGE( "wine: Call from %p to unimplemented function %s.%s, aborting\n",
                     rec->ExceptionAddress,
                     (char *)rec->ExceptionInformation[0], (char *)rec->ExceptionInformation[1] );
        }
        else
            MESSAGE( "wine: Call from %p to unimplemented function %s.%u, aborting\n",
                     rec->ExceptionAddress,
                     (char *)rec->ExceptionInformation[0], (USHORT)rec->ExceptionInformation[1] );
        break;

    case EXCEPTION_WINE_NAME_THREAD:
        if (rec->ExceptionInformation[0] == 0x1000)
        {
            const char *name = (char *)rec->ExceptionInformation[1];
            DWORD tid = (DWORD)rec->ExceptionInformation[2];

            if (unconverted_guest_ptr( rec->ExceptionInformation[1] )) break;
            if (tid == -1 || tid == GetCurrentThreadId())
                WARN_(threadname)( "Thread renamed to %s\n", debugstr_a(name) );
            else
                WARN_(threadname)( "Thread ID %04lx renamed to %s\n", tid, debugstr_a(name) );
            set_native_thread_name( tid, name );
        }
        break;

    case DBG_PRINTEXCEPTION_C:
        if (unconverted_guest_ptr( rec->ExceptionInformation[1] )) break;
        WARN( "%s\n", debugstr_an((char *)rec->ExceptionInformation[1], rec->ExceptionInformation[0] - 1) );
        break;

    case DBG_PRINTEXCEPTION_WIDE_C:
        if (unconverted_guest_ptr( rec->ExceptionInformation[1] )) break;
        WARN( "%s\n", debugstr_wn((WCHAR *)rec->ExceptionInformation[1], rec->ExceptionInformation[0] - 1) );
        break;

    case STATUS_ASSERTION_FAILURE:
        ERR( "assertion failure exception\n" );
        break;

    default:
        if (!TRACE_ON(seh)) WARN( "%s exception (code=%lx) raised\n",
                                  debugstr_exception_code(rec->ExceptionCode), rec->ExceptionCode );
        break;
    }

    TRACE( "code=%lx (%s) flags=%lx addr=%p\n",
           rec->ExceptionCode, debugstr_exception_code(rec->ExceptionCode),
           rec->ExceptionFlags, rec->ExceptionAddress );
    for (i = 0; i < min( EXCEPTION_MAXIMUM_PARAMETERS, rec->NumberParameters ); i++)
        TRACE( " info[%ld]=%p\n", i, (void *)rec->ExceptionInformation[i] );
    TRACE_CONTEXT( context );

    /* iOS-Madeira ml604: FAST-FAIL MUST KILL THE PROCESS, NOT UNWIND.
     *
     * STATUS_STACK_BUFFER_OVERRUN is what `int 0x29` (__fastfail) and the /GS
     * cookie check raise.  On real Windows this NEVER runs VEH or frame-based
     * SEH — with no debugger attached the process is terminated on the spot.
     * We were treating it as an ordinary exception and unwinding through guest
     * SEH, which is simply wrong, and here it is catastrophic:
     *
     *   ml603 (db 7268): chrome_elf+0x93ba5 does `mov ecx,7; int 0x29`
     *   (FAST_FAIL_FATAL_APP_EXIT).  Webhelper thread 00d4 alternated 1,277
     *   c0000409 fast-fails with AVs inside FEX, each unwinding through SEH,
     *   until it exhausted its 8MB stack (c00000fd) and died — WHILE OWNING
     *   ntdll's global fls_section.  Then:
     *       029c holds loader_section, waits forever on fls_section (owner dead)
     *       CrBrowserMain 00b0 waits on loader_section
     *   and Steam's UI stopped presenting for good.  Every Windows "process"
     *   here is a pseudo-process in ONE Mach task, so a thread that dies
     *   holding a process-global lock strands it permanently.
     *
     * Terminating the whole pseudo-process is both correct Windows semantics
     * and the only safe option in this architecture: killing just the faulting
     * thread is exactly what stranded the lock.  Steam restarts webhelper.
     *
     * NOT gated to webhelper on purpose — fast-fail is process-fatal for every
     * Windows process, so gating it per-app would be a per-app hack AND would
     * leave the same stranded-lock bug live everywhere else.
     */
    if (rec->ExceptionCode == STATUS_STACK_BUFFER_OVERRUN)
    {
        static LONG ff_reentry;
        ULONG_PTR ff_code = rec->NumberParameters ? rec->ExceptionInformation[0] : ~(ULONG_PTR)0;

        ERR( "[fast-fail] ml604 code=%Iu addr=%p — terminating this pseudo-process "
             "(fast-fail bypasses VEH/SEH on Windows; unwinding it stranded fls_section in ml603)\n",
             ff_code, rec->ExceptionAddress );

        /* If we are ever back here, termination did not take — say so loudly
         * rather than silently falling through into the unwind that broke us. */
        if (InterlockedIncrement( &ff_reentry ) > 1)
            ERR( "[fast-fail] ml604 RE-ENTERED (%ld) — NtTerminateProcess did not take effect\n",
                 ff_reentry );

        NtTerminateProcess( NtCurrentProcess(), STATUS_STACK_BUFFER_OVERRUN );
        /* Must never return to the faulting thread: its stack/locks are suspect. */
        for (;;) NtTerminateThread( GetCurrentThread(), STATUS_STACK_BUFFER_OVERRUN );
    }

    if (call_vectored_handlers( rec, context ) == EXCEPTION_CONTINUE_EXECUTION)
        NtContinue( context, FALSE );

    if ((status = call_seh_handlers( rec, context )) == STATUS_SUCCESS)
        NtContinue( context, FALSE );

    if (status != STATUS_UNHANDLED_EXCEPTION) RtlRaiseStatus( status );
    return NtRaiseException( rec, context, FALSE );
}


#if defined(__WINE_PE_BUILD) && !defined(__i386__)

/*******************************************************************
 *		user_callback_handler
 *
 * Exception handler for KiUserCallbackDispatcher.
 */
EXCEPTION_DISPOSITION WINAPI user_callback_handler( EXCEPTION_RECORD *record, void *frame,
                                                    CONTEXT *context, void *dispatch )
{
    if (!(record->ExceptionFlags & (EXCEPTION_UNWINDING | EXCEPTION_EXIT_UNWIND)))
    {
        ERR( "ignoring exception %lx\n", record->ExceptionCode );
        RtlUnwind( frame, KiUserCallbackDispatcherReturn, record, ULongToPtr(record->ExceptionCode) );
    }
    return ExceptionContinueSearch;
}

#else

/*******************************************************************
 *		dispatch_user_callback
 *
 * Implementation of KiUserCallbackDispatcher.
 */
NTSTATUS WINAPI dispatch_user_callback( void *args, ULONG len, ULONG id )
{
    NTSTATUS status;

    __TRY
    {
        KERNEL_CALLBACK_PROC func = NtCurrentTeb()->Peb->KernelCallbackTable[id];
        status = func( args, len );
    }
    __EXCEPT_ALL
    {
        status = GetExceptionCode();
        ERR( "ignoring exception %lx\n", status );
    }
    __ENDTRY
    return status;
}

#endif


/*******************************************************************
 *		raise_status
 *
 * Implementation of RtlRaiseStatus with a specific exception record.
 */
void DECLSPEC_NORETURN raise_status( NTSTATUS status, EXCEPTION_RECORD *rec )
{
    EXCEPTION_RECORD ExceptionRec;

    ExceptionRec.ExceptionCode    = status;
    ExceptionRec.ExceptionFlags   = EXCEPTION_NONCONTINUABLE;
    ExceptionRec.ExceptionRecord  = rec;
    ExceptionRec.NumberParameters = 0;
    for (;;) RtlRaiseException( &ExceptionRec );  /* never returns */
}


/***********************************************************************
 *            RtlRaiseStatus  (NTDLL.@)
 *
 * Raise an exception with ExceptionCode = status
 */
void DECLSPEC_NORETURN WINAPI RtlRaiseStatus( NTSTATUS status )
{
    raise_status( status, NULL );
}


/*******************************************************************
 *		KiRaiseUserExceptionDispatcher  (NTDLL.@)
 */
NTSTATUS WINAPI KiRaiseUserExceptionDispatcher(void)
{
    DWORD code = NtCurrentTeb()->ExceptionCode;
    EXCEPTION_RECORD rec = { code };
    RtlRaiseException( &rec );
    return code;
}


/*******************************************************************
 *         RtlAddVectoredContinueHandler   (NTDLL.@)
 */
PVOID WINAPI RtlAddVectoredContinueHandler( ULONG first, PVECTORED_EXCEPTION_HANDLER func )
{
    return add_vectored_handler( &vectored_continue_handlers, first, func );
}


/*******************************************************************
 *         RtlRemoveVectoredContinueHandler   (NTDLL.@)
 */
ULONG WINAPI RtlRemoveVectoredContinueHandler( PVOID handler )
{
    return remove_vectored_handler( &vectored_continue_handlers, handler );
}


/*******************************************************************
 *         RtlAddVectoredExceptionHandler   (NTDLL.@)
 */
PVOID WINAPI DECLSPEC_HOTPATCH RtlAddVectoredExceptionHandler( ULONG first, PVECTORED_EXCEPTION_HANDLER func )
{
#ifdef MADEIRA_VEH_PROBE
    {
        static LONG enter_n;
        LONG n = InterlockedIncrement( &enter_n );
        if (n <= 24)
            ERR( "[veh-add] enter #%ld first=%lu func=%p\n", n, (unsigned long)first, func );
    }
#endif
    return add_vectored_handler( &vectored_exception_handlers, first, func );
}


/*******************************************************************
 *         RtlRemoveVectoredExceptionHandler   (NTDLL.@)
 */
ULONG WINAPI RtlRemoveVectoredExceptionHandler( PVOID handler )
{
    return remove_vectored_handler( &vectored_exception_handlers, handler );
}


/*******************************************************************
 *         RtlSetUnhandledExceptionFilter   (NTDLL.@)
 */
void WINAPI RtlSetUnhandledExceptionFilter( PRTL_EXCEPTION_FILTER filter )
{
    unhandled_exception_filter = filter;
}


/*******************************************************************
 *         call_unhandled_exception_filter
 */
LONG WINAPI call_unhandled_exception_filter( PEXCEPTION_POINTERS eptr )
{
    if (!unhandled_exception_filter) return EXCEPTION_CONTINUE_SEARCH;
    return unhandled_exception_filter( eptr );
}

/*******************************************************************
 *         call_unhandled_exception_handler
 */
EXCEPTION_DISPOSITION WINAPI call_unhandled_exception_handler( EXCEPTION_RECORD *rec, void *frame,
                                                               CONTEXT *context, void *dispatch )
{
    EXCEPTION_POINTERS ep = { rec, context };

    switch (call_unhandled_exception_filter( &ep ))
    {
    case EXCEPTION_CONTINUE_SEARCH:
        return ExceptionContinueSearch;
    case EXCEPTION_CONTINUE_EXECUTION:
        return ExceptionContinueExecution;
    case EXCEPTION_EXECUTE_HANDLER:
        break;
    }
    NtTerminateProcess( GetCurrentProcess(), rec->ExceptionCode );
    return ExceptionContinueExecution;
}


/*************************************************************
 *            _assert
 */
void DECLSPEC_NORETURN __cdecl _assert( const char *str, const char *file, unsigned int line )
{
    ERR( "%s:%u: Assertion failed %s\n", file, line, debugstr_a(str) );
    RtlRaiseStatus( EXCEPTION_WINE_ASSERTION );
}


/*************************************************************
 *            __wine_spec_unimplemented_stub
 *
 * ntdll-specific implementation to avoid depending on kernel functions.
 * Can be removed once ntdll.spec no longer contains stubs.
 */
void __cdecl __wine_spec_unimplemented_stub( const char *module, const char *function )
{
    EXCEPTION_RECORD record;

    record.ExceptionCode    = EXCEPTION_WINE_STUB;
    record.ExceptionFlags   = EXCEPTION_NONCONTINUABLE;
    record.ExceptionRecord  = NULL;
    record.ExceptionAddress = __wine_spec_unimplemented_stub;
    record.NumberParameters = 2;
    record.ExceptionInformation[0] = (ULONG_PTR)module;
    record.ExceptionInformation[1] = (ULONG_PTR)function;
    for (;;) RtlRaiseException( &record );
}


/*************************************************************
 *            IsBadStringPtrA
 *
 * IsBadStringPtrA replacement for ntdll, to catch exception in debug traces.
 */
BOOL DECLSPEC_NOINLINE WINAPI IsBadStringPtrA( LPCSTR str, UINT_PTR max )
{
    if (!str) return TRUE;
    __TRY
    {
        volatile const char *p = str;
        while (p != str + max) if (!*p++) break;
    }
    __EXCEPT_PAGE_FAULT
    {
        return TRUE;
    }
    __ENDTRY
    return FALSE;
}

/*************************************************************
 *            IsBadStringPtrW
 *
 * IsBadStringPtrW replacement for ntdll, to catch exception in debug traces.
 */
BOOL DECLSPEC_NOINLINE WINAPI IsBadStringPtrW( LPCWSTR str, UINT_PTR max )
{
    if (!str) return TRUE;
    __TRY
    {
        volatile const WCHAR *p = str;
        while (p != str + max) if (!*p++) break;
    }
    __EXCEPT_PAGE_FAULT
    {
        return TRUE;
    }
    __ENDTRY
    return FALSE;
}

#ifdef __i386__
__ASM_STDCALL_IMPORT(IsBadStringPtrA,8)
__ASM_STDCALL_IMPORT(IsBadStringPtrW,8)
#else
__ASM_GLOBAL_IMPORT(IsBadStringPtrA)
__ASM_GLOBAL_IMPORT(IsBadStringPtrW)
#endif


/*************************************************************************
 *		RtlCaptureStackBackTrace (NTDLL.@)
 */
USHORT WINAPI RtlCaptureStackBackTrace( ULONG skip, ULONG count, void **buffer, ULONG *hash_ret )
{
    ULONG i, ret, hash;

    TRACE( "(%lu, %lu, %p, %p)\n", skip, count, buffer, hash_ret );

    skip++;  /* skip our own frame */
    ret = RtlWalkFrameChain( buffer, count + skip, skip << 8 );
    if (hash_ret)
    {
        for (i = hash = 0; i < ret; i++) hash += (ULONG_PTR)buffer[i];
        *hash_ret = hash;
    }
    return ret;
}


/*************************************************************************
 *		RtlGetCallersAddress (NTDLL.@)
 */
void WINAPI RtlGetCallersAddress( void **caller, void **parent )
{
    void *buffer[2];
    ULONG count = ARRAY_SIZE(buffer), skip = 2;  /* skip our frame and the parent */

    count = RtlWalkFrameChain( buffer, count + skip, skip << 8 );
    *caller = count > 0 ? buffer[0] : NULL;
    *parent = count > 1 ? buffer[1] : NULL;
}


/**********************************************************************
 *              RtlGetEnabledExtendedFeatures   (NTDLL.@)
 */
ULONG64 WINAPI RtlGetEnabledExtendedFeatures(ULONG64 feature_mask)
{
    return user_shared_data->XState.EnabledFeatures & feature_mask;
}

struct context_copy_range
{
    ULONG start;
    ULONG flag;
};

static const struct context_copy_range copy_ranges_amd64[] =
{
    {0x38, 0x1}, {0x3a, 0x4}, { 0x42, 0x1}, { 0x48, 0x10}, { 0x78,  0x2}, { 0x98, 0x1},
    {0xa0, 0x2}, {0xf8, 0x1}, {0x100, 0x8}, {0x2a0,    0}, {0x4b0, 0x10}, {0x4d0,   0}
};

static const struct context_copy_range copy_ranges_x86[] =
{
    {  0x4, 0x10}, {0x1c, 0x8}, {0x8c, 0x4}, {0x9c, 0x2}, {0xb4, 0x1}, {0xcc, 0x20}, {0x1ec, 0},
    {0x2cc,    0},
};

static const struct context_parameters
{
    ULONG arch_flag;
    ULONG supported_flags;
    ULONG context_size;    /* sizeof(CONTEXT) */
    ULONG legacy_size;     /* Legacy context size */
    ULONG context_ex_size; /* sizeof(CONTEXT_EX) */
    ULONG alignment;       /* Used when computing size of context. */
    ULONG true_alignment;  /* Used for actual alignment. */
    ULONG flags_offset;
    const struct context_copy_range *copy_ranges;
}
arch_context_parameters[] =
{
    {
        CONTEXT_AMD64,
        0xd8000000 | CONTEXT_AMD64_ALL | CONTEXT_AMD64_XSTATE,
        sizeof(AMD64_CONTEXT),
        sizeof(AMD64_CONTEXT),
        0x20,
        7,
        TYPE_ALIGNMENT(AMD64_CONTEXT) - 1,
        offsetof(AMD64_CONTEXT,ContextFlags),
        copy_ranges_amd64
    },
    {
        CONTEXT_i386,
        0xd8000000 | CONTEXT_I386_ALL | CONTEXT_I386_XSTATE,
        sizeof(I386_CONTEXT),
        offsetof(I386_CONTEXT,ExtendedRegisters),
        0x18,
        3,
        TYPE_ALIGNMENT(I386_CONTEXT) - 1,
        offsetof(I386_CONTEXT,ContextFlags),
        copy_ranges_x86
    },
};

static const struct context_parameters *context_get_parameters( ULONG context_flags )
{
    unsigned int i;

    for (i = 0; i < ARRAY_SIZE(arch_context_parameters); ++i)
    {
        if (context_flags & arch_context_parameters[i].arch_flag)
            return context_flags & ~arch_context_parameters[i].supported_flags ? NULL : &arch_context_parameters[i];
    }
    return NULL;
}

/* offset is from the start of XSAVE_AREA_HEADER. */
static int next_compacted_xstate_offset( int off, UINT64 compaction_mask, int feature_idx )
{
    const UINT64 feature_mask = (UINT64)1 << feature_idx;

    if (compaction_mask & feature_mask) off += user_shared_data->XState.Features[feature_idx].Size;
    if (user_shared_data->XState.AlignedFeatures & (feature_mask << 1))
        off = (off + 63) & ~63;
    return off;
}

/* size includes XSAVE_AREA_HEADER but not XSAVE_FORMAT (legacy save area). */
static int xstate_get_compacted_size( UINT64 mask )
{
    UINT64 compaction_mask;
    unsigned int i;
    int off;

    compaction_mask = ((UINT64)1 << 63) | mask;
    mask >>= 2;
    off = sizeof(XSAVE_AREA_HEADER);
    i = 2;
    while (mask)
    {
        if (mask == 1) return off + user_shared_data->XState.Features[i].Size;
        off = next_compacted_xstate_offset( off, compaction_mask, i );
        mask >>= 1;
        ++i;
    }
    return off;
}

static int xstate_get_size( UINT64 mask )
{
    unsigned int i;

    mask >>= 2;
    if (!mask) return sizeof(XSAVE_AREA_HEADER);
    i = 2;
    while (mask != 1)
    {
        mask >>= 1;
        ++i;
    }
    return user_shared_data->XState.Features[i].Offset + user_shared_data->XState.Features[i].Size - sizeof(XSAVE_FORMAT);
}

/**********************************************************************
 *              RtlGetExtendedContextLength2    (NTDLL.@)
 */
NTSTATUS WINAPI RtlGetExtendedContextLength2( ULONG context_flags, ULONG *length, ULONG64 compaction_mask )
{
    const struct context_parameters *p;
    ULONG64 supported_mask;
    ULONG64 size;

    TRACE( "context_flags %#lx, length %p, compaction_mask %s.\n", context_flags, length,
            wine_dbgstr_longlong(compaction_mask) );

    if (!(p = context_get_parameters( context_flags )))
        return STATUS_INVALID_PARAMETER;

    if (!(context_flags & 0x40))
    {
        *length = p->context_size + p->context_ex_size + p->alignment;
        return STATUS_SUCCESS;
    }

    if (!(supported_mask = RtlGetEnabledExtendedFeatures( ~(ULONG64)0) ))
        return STATUS_NOT_SUPPORTED;

    size = p->context_size + p->context_ex_size + 63;

    compaction_mask &= supported_mask & ~(ULONG64)3;
    if (user_shared_data->XState.CompactionEnabled) size += xstate_get_compacted_size( compaction_mask );
    else if (compaction_mask)                       size += xstate_get_size( compaction_mask );
    else                                            size += sizeof(XSAVE_AREA_HEADER);

    *length = size;
    return STATUS_SUCCESS;
}


/**********************************************************************
 *              RtlGetExtendedContextLength    (NTDLL.@)
 */
NTSTATUS WINAPI RtlGetExtendedContextLength( ULONG context_flags, ULONG *length )
{
    return RtlGetExtendedContextLength2( context_flags, length, ~(ULONG64)0 );
}


/**********************************************************************
 *              RtlInitializeExtendedContext2    (NTDLL.@)
 */
NTSTATUS WINAPI RtlInitializeExtendedContext2( void *context, ULONG context_flags, CONTEXT_EX **context_ex,
        ULONG64 compaction_mask )
{
    const struct context_parameters *p;
    ULONG64 supported_mask = 0;
    CONTEXT_EX *c_ex;

    TRACE( "context %p, context_flags %#lx, context_ex %p, compaction_mask %s.\n",
            context, context_flags, context_ex, wine_dbgstr_longlong(compaction_mask));

    if (!(p = context_get_parameters( context_flags )))
        return STATUS_INVALID_PARAMETER;

    if ((context_flags & 0x40) && !(supported_mask = RtlGetEnabledExtendedFeatures( ~(ULONG64)0 )))
        return STATUS_NOT_SUPPORTED;

    context = (void *)(((ULONG_PTR)context + p->true_alignment) & ~(ULONG_PTR)p->true_alignment);
    *(ULONG *)((BYTE *)context + p->flags_offset) = context_flags;

    *context_ex = c_ex = (CONTEXT_EX *)((BYTE *)context + p->context_size);
    c_ex->Legacy.Offset = c_ex->All.Offset = -(LONG)p->context_size;
    c_ex->Legacy.Length = context_flags & 0x20 ? p->context_size : p->legacy_size;

    if (context_flags & 0x40)
    {
        XSTATE *xs;

        compaction_mask &= supported_mask;

        xs = (XSTATE *)(((ULONG_PTR)c_ex + p->context_ex_size + 63) & ~(ULONG_PTR)63);

        c_ex->XState.Offset = (ULONG_PTR)xs - (ULONG_PTR)c_ex;
        compaction_mask &= supported_mask;

        if (user_shared_data->XState.CompactionEnabled) c_ex->XState.Length = xstate_get_compacted_size( compaction_mask );
        else if (compaction_mask & ~(ULONG64)3)         c_ex->XState.Length = xstate_get_size( compaction_mask );
        else                                            c_ex->XState.Length = sizeof(XSAVE_AREA_HEADER);

        memset( xs, 0, c_ex->XState.Length );
        if (user_shared_data->XState.CompactionEnabled)
            xs->CompactionMask = ((ULONG64)1 << 63) | compaction_mask;

        c_ex->All.Length = p->context_size + c_ex->XState.Offset + c_ex->XState.Length;
    }
    else
    {
        c_ex->XState.Offset = 25; /* According to the tests, it is just 25 if CONTEXT_XSTATE is not specified. */
        c_ex->XState.Length = 0;
        c_ex->All.Length = p->context_size + 24; /* sizeof(CONTEXT_EX) minus 8 alignment bytes on x64. */
    }

    return STATUS_SUCCESS;
}


/**********************************************************************
 *              RtlInitializeExtendedContext    (NTDLL.@)
 */
NTSTATUS WINAPI RtlInitializeExtendedContext( void *context, ULONG context_flags, CONTEXT_EX **context_ex )
{
    return RtlInitializeExtendedContext2( context, context_flags, context_ex, ~(ULONG64)0 );
}


/**********************************************************************
 *              RtlLocateExtendedFeature2    (NTDLL.@)
 */
void * WINAPI RtlLocateExtendedFeature2( CONTEXT_EX *context_ex, ULONG feature_id,
        XSTATE_CONFIGURATION *xstate_config, ULONG *length )
{
    UINT64 feature_mask = (ULONG64)1 << feature_id;
    XSAVE_AREA_HEADER *xs;
    unsigned int offset, i;

    TRACE( "context_ex %p, feature_id %lu, xstate_config %p, length %p.\n",
            context_ex, feature_id, xstate_config, length );

    if (!xstate_config)
    {
        FIXME( "NULL xstate_config.\n" );
        return NULL;
    }

    if (xstate_config != &user_shared_data->XState)
    {
        FIXME( "Custom xstate configuration is not supported.\n" );
        return NULL;
    }

    if (feature_id < 2 || feature_id >= 64)
        return NULL;

    xs = (XSAVE_AREA_HEADER *)((BYTE *)context_ex + context_ex->XState.Offset);

    if (length)
        *length = xstate_config->Features[feature_id].Size;

    if (xstate_config->CompactionEnabled)
    {
        if (!(xs->CompactionMask & feature_mask)) return NULL;
        offset = sizeof(XSAVE_AREA_HEADER);
        for (i = 2; i < feature_id; ++i)
            offset = next_compacted_xstate_offset( offset, xs->CompactionMask, i );
    }
    else
    {
        if (!(feature_mask & xstate_config->EnabledFeatures)) return NULL;
        offset = xstate_config->Features[feature_id].Offset - sizeof(XSAVE_FORMAT);
    }

    if (context_ex->XState.Length < offset + xstate_config->Features[feature_id].Size)
        return NULL;

    return (BYTE *)xs + offset;
}


/**********************************************************************
 *              RtlLocateExtendedFeature    (NTDLL.@)
 */
void * WINAPI RtlLocateExtendedFeature( CONTEXT_EX *context_ex, ULONG feature_id,
        ULONG *length )
{
    return RtlLocateExtendedFeature2( context_ex, feature_id, &user_shared_data->XState, length );
}

/**********************************************************************
 *              RtlLocateLegacyContext      (NTDLL.@)
 */
void * WINAPI RtlLocateLegacyContext( CONTEXT_EX *context_ex, ULONG *length )
{
    if (length)
        *length = context_ex->Legacy.Length;

    return (BYTE *)context_ex + context_ex->Legacy.Offset;
}

/**********************************************************************
 *              RtlSetExtendedFeaturesMask  (NTDLL.@)
 */
void WINAPI RtlSetExtendedFeaturesMask( CONTEXT_EX *context_ex, ULONG64 feature_mask )
{
    XSTATE *xs = (XSTATE *)((BYTE *)context_ex + context_ex->XState.Offset);

    xs->Mask = RtlGetEnabledExtendedFeatures( feature_mask ) & ~(ULONG64)3;
}


/**********************************************************************
 *              RtlGetExtendedFeaturesMask  (NTDLL.@)
 */
ULONG64 WINAPI RtlGetExtendedFeaturesMask( CONTEXT_EX *context_ex )
{
    XSTATE *xs = (XSTATE *)((BYTE *)context_ex + context_ex->XState.Offset);

    return xs->Mask & ~(ULONG64)3;
}


static void context_copy_ranges( BYTE *d, DWORD context_flags, BYTE *s, const struct context_parameters *p )
{
    const struct context_copy_range *range;
    unsigned int start;

    *((ULONG *)(d + p->flags_offset)) |= context_flags;

    start = 0;
    range = p->copy_ranges;
    do
    {
        if (range->flag & context_flags)
        {
            if (!start)
                start = range->start;
        }
        else if (start)
        {
            memcpy( d + start, s + start, range->start - start );
            start = 0;
        }
    }
    while (range++->start != p->context_size);
}


/***********************************************************************
 *              RtlCopyContext  (NTDLL.@)
 */
NTSTATUS WINAPI RtlCopyContext( CONTEXT *dst, DWORD context_flags, CONTEXT *src )
{
    DWORD context_size, arch_flag, flags_offset, dst_flags, src_flags;
    static const DWORD arch_mask = CONTEXT_i386 | CONTEXT_AMD64;
    const struct context_parameters *p;
    BYTE *d, *s;

    TRACE("dst %p, context_flags %#lx, src %p.\n", dst, context_flags, src);

    if (context_flags & 0x40 && !RtlGetEnabledExtendedFeatures( ~(ULONG64)0 )) return STATUS_NOT_SUPPORTED;

    arch_flag = context_flags & arch_mask;
    switch (arch_flag)
    {
    case CONTEXT_i386:
        context_size = sizeof( I386_CONTEXT );
        flags_offset = offsetof( I386_CONTEXT, ContextFlags );
        break;
    case CONTEXT_AMD64:
        context_size = sizeof( AMD64_CONTEXT );
        flags_offset = offsetof( AMD64_CONTEXT, ContextFlags );
        break;
    default:
        return STATUS_INVALID_PARAMETER;
    }

    d = (BYTE *)dst;
    s = (BYTE *)src;
    dst_flags = *(DWORD *)(d + flags_offset);
    src_flags = *(DWORD *)(s + flags_offset);

    if ((dst_flags & arch_mask) != arch_flag || (src_flags & arch_mask) != arch_flag)
        return STATUS_INVALID_PARAMETER;

    context_flags &= src_flags;
    if (context_flags & ~dst_flags & 0x40) return STATUS_BUFFER_OVERFLOW;

    if (context_flags & 0x40)
        return RtlCopyExtendedContext( (CONTEXT_EX *)(d + context_size), context_flags,
                                       (CONTEXT_EX *)(s + context_size) );

    if (!(p = context_get_parameters( context_flags )))
        return STATUS_INVALID_PARAMETER;

    context_copy_ranges( d, context_flags, s, p );
    return STATUS_SUCCESS;
}


/**********************************************************************
 *              RtlCopyExtendedContext      (NTDLL.@)
 */
NTSTATUS WINAPI RtlCopyExtendedContext( CONTEXT_EX *dst, ULONG context_flags, CONTEXT_EX *src )
{
    const struct context_parameters *p;
    XSAVE_AREA_HEADER *dst_xs, *src_xs;
    ULONG64 feature_mask;
    unsigned int i, off, size;

    TRACE( "dst %p, context_flags %#lx, src %p.\n", dst, context_flags, src );

    if (!(p = context_get_parameters( context_flags )))
        return STATUS_INVALID_PARAMETER;

    if (!(feature_mask = RtlGetEnabledExtendedFeatures( ~(ULONG64)0 )) && context_flags & 0x40)
        return STATUS_NOT_SUPPORTED;

    context_copy_ranges( RtlLocateLegacyContext( dst, NULL ), context_flags, RtlLocateLegacyContext( src, NULL ), p );

    if (!(context_flags & 0x40))
        return STATUS_SUCCESS;

    if (dst->XState.Length < sizeof(XSAVE_AREA_HEADER))
        return STATUS_BUFFER_OVERFLOW;

    dst_xs = (XSAVE_AREA_HEADER *)((BYTE *)dst + dst->XState.Offset);
    src_xs = (XSAVE_AREA_HEADER *)((BYTE *)src + src->XState.Offset);

    memset(dst_xs, 0, sizeof(XSAVE_AREA_HEADER));
    dst_xs->Mask = (src_xs->Mask & ~(ULONG64)3) & feature_mask;
    dst_xs->CompactionMask = user_shared_data->XState.CompactionEnabled
            ? ((ULONG64)1 << 63) | (src_xs->CompactionMask & feature_mask) : 0;


    if (dst_xs->CompactionMask) feature_mask &= dst_xs->CompactionMask;
    feature_mask = dst_xs->Mask >> 2;

    i = 2;
    off = sizeof(XSAVE_AREA_HEADER);
    while (1)
    {
        if (feature_mask & 1)
        {
            if (!dst_xs->CompactionMask) off = user_shared_data->XState.Features[i].Offset - sizeof(XSAVE_FORMAT);
            size = user_shared_data->XState.Features[i].Size;
            if (src->XState.Length < off + size || dst->XState.Length < off + size) break;
            memcpy( (BYTE *)dst_xs + off, (BYTE *)src_xs + off, size );
        }
        if (!(feature_mask >>= 1)) break;
        if (dst_xs->CompactionMask) off = next_compacted_xstate_offset( off, dst_xs->CompactionMask, i);
        ++i;
    }
    return STATUS_SUCCESS;
}
