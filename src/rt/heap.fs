\ The Lean runtime's state: one record, the heap, per context (the runtime review of
\ 2026-12-19, H3; docs/development/RUNTIME.md, "Objects and memory"). Untrusted.
\
\ Every cell the runtime writes after it has loaded is a field of this record: the size
\ classes' free lists and bump pointers, the chunk being carved and the heartbeat count
\ (object.fs), mark-persistent's stack (object.fs), the big-number arena (nat.fs), the
\ apply frame (closure.fs), getLine's byte and the cached standard streams (io.fs) and the
\ two panic switches (array.fs, io.fs). The record is one member of lib/context.fs's
\ context, rt-heap, so it is reached through one pointer, the user variable lf-context:
\ each task that selects a context of its own (part P6's workers, lib/task.fs's jobs) has
\ a heap of its own, and the main task uses the main context's from the start. Each file
\ sets up its own fields with context-setup (the record is zeroed first) and frees the
\ blocks they own with context-teardown, so a new context starts with the state the main
\ one had right after loading. The rest of the runtime is read-only after loading: its
\ tables, the inline table and the generator's buffers are written only while files load.
\
\ Field words. Each field has a word ( -- addr ) of the same name the runtime used before
\ the record (classes, page-next, arena, frame, panic-messages, ...): one fetch of
\ lf-context and one literal added, so the words that use it are unchanged. Never keep
\ such an address across a context switch or while files load (context.fs: a declaration
\ may move the main context).
\
\ Not here yet: a context's pages are not given back when it is freed (the chunks are not
\ listed; part P6 lists them).
\
\ Requires words.fs, context.fs, slab.fs and bignum.fs (the sizes of a slab and an arena).
\ Example: the heartbeat count lives in the current task's record.
\   heartbeats@ 0 0 16 alloc-small drop heartbeats@ swap - .   \ prints: 1

base @ decimal
require ./words.fs
require ../lib/context.fs
require ../lib/slab.fs
require ../lib/bignum.fs

rt-open

\ ---- The sizes of the parts (object.fs and closure.fs use them)
4096 constant small-max                 \ LEAN_MAX_SMALL_OBJECT_SIZE
small-max cell / constant #classes      \ one size class per 8 bytes
begin-structure /class
  field: class-free     \ the newest freed slot, linked through its first cell; 0 for none
  field: class-bump     \ the next slot never used, in the class's newest page
  field: class-end      \ that page's end
  field: class-size     \ the slot size in bytes
end-structure
256 constant #apply-args                \ the most arguments one application moves
begin-structure /frame
  field: frame-count     \ the arguments held
  field: frame-xt        \ the word that runs once they are back on the stack
  0 +field frame-args    \ the arguments, a1 first
end-structure

begin-structure /rt-heap
  #classes /class * +field heap-classes
  field: heap-page-next                 \ the next page of the chunk being carved
  field: heap-page-limit                \ that chunk's end
  field: heap-heartbeat                 \ small objects allocated (Lean's heartbeat)
  /slab +field heap-marking             \ mark-persistent's stack
  /big-arena +field heap-arena          \ the big paths' scratch arena
  field: heap-arena-mem                 \ its memory, or 0 before the setup
  field: heap-arena-bytes               \ and its size
  /frame #apply-args cells + +field heap-frame
  field: heap-line-byte                 \ getLine's one-byte buffer
  3 cells +field heap-streams           \ the standard streams, 0 until the first get
  field: heap-panic-messages            \ lean_set_panic_messages
  field: heap-exit-on-panic             \ lean_set_exit_on_panic
end-structure

lf-rt set-current
\ The current task's record (a member of its context).
/rt-heap context-record: rt-heap
lf-rt-private set-current
\ Define name ( -- addr ) as the field at addr of the current task's record: lf-context
\ @, then the field's offset in the context as one literal (as context.fs's members); on
\ Gforth 1.0 the three are compiled in place of a call (opt:), a third of a hot path's
\ cost (tests/rt/timings.fs).
: heap-compile ( offset -- ) postpone lf-context postpone @ postpone literal postpone + ;
: heap-field ( addr "name" -- )
  context-offset 0 <# #s #> parse-name 2swap gen-names
  s" : ~ ( -- a ) lf-context @ ^ + ;" gen
  [defined] opt: [if] s" opt: drop ^ heap-compile ;" gen [then] ;
rt-heap heap-classes heap-field classes
rt-heap heap-page-next heap-field page-next
rt-heap heap-page-limit heap-field page-limit
rt-heap heap-heartbeat heap-field heartbeat
rt-heap heap-marking heap-field marking
rt-heap heap-arena heap-field arena
rt-heap heap-arena-mem heap-field arena-mem
rt-heap heap-arena-bytes heap-field arena-bytes
rt-heap heap-frame heap-field frame
rt-heap heap-line-byte heap-field line-byte
rt-heap heap-streams heap-field streams
lf-rt set-current
\ Whether panics print their message (on at the start, as Lean's) and whether a panic
\ ends the process (off); variables of the current task's record.
rt-heap heap-panic-messages heap-field panic-messages
rt-heap heap-exit-on-panic heap-field exit-on-panic
lf-rt-private set-current
: panic-setup ( -- ) true panic-messages ! false exit-on-panic ! ;
' panic-setup context-setup

rt-close
base !
