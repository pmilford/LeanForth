\ The Lean runtime's state: one record, the heap, per context (the runtime review of
\ 2026-12-19, H3; docs/development/RUNTIME.md, "Objects and memory"). Untrusted.
\
\ Every cell the runtime writes after it has loaded is a field of this record (the size
\ classes' free lists and bump pointers, the chunk being carved and the heartbeat count
\ (object.fs), mark-persistent's stack (object.fs), the big-number arena (nat.fs), the
\ apply frame (closure.fs), getLine's byte and the cached standard streams (io.fs), the
\ task manager of one thread: its queues, the task it runs, its state, the tasks it ran
\ and the looks of IO.getTaskState since a task last ran (tasks.fs), the first object that
\ Lean code marked persistent (externs.fs)), but
\ four process-wide exceptions, as Lean keeps one of each for the process: the two
\ panic switches below (object.cpp's g_panic_messages and g_exit_on_panic),
\ IO.initializing (externs.fs, io.cpp's g_initializing), and the cells of the compiled
\ program's closed terms, written at their first read (src/il/emit.fs's once, Lean's
\ lean_obj_once; review tr-p3b M3: no lock yet, and the value lives in the heap of the
\ context that read it first, so until part P6 adds Lean's lock and a heap that outlives
\ contexts, one task alone runs compiled code). The record is one member of
\ lib/context.fs's
\ context, rt-heap, so it is reached through one pointer, the user variable lf-context:
\ each task that selects a context of its own (part P6's workers, lib/task.fs's jobs) has
\ a heap of its own, and the main task uses the main context's from the start. Each file
\ sets up its own fields with context-setup (the record is zeroed first) and frees the
\ blocks they own with context-teardown, so a new context starts with the state the main
\ one had right after loading. The rest of the runtime is read-only after loading: its
\ tables, the inline table and the generator's buffers are written only while files load.
\ The program image is one for the process too: lean-code's words, the loader's info
\ records and lf-rt-hooks' DEFERs are written before lean-code-seal. After it a body is
\ still compiled at its first use, which adds words and writes its record, with no lock:
\ one task at a time runs compiled code (src/il/stubs.fs, docs/development/RUNTIME.md).
\
\ Field words. Each field has a word ( -- addr ) of the same name the runtime used before
\ the record (classes, page-next, arena, frame, ...): one fetch of
\ lf-context and one literal added, so the words that use it are unchanged. Never keep
\ such an address across a context switch or while files load (context.fs: a declaration
\ may move the main context).
\
\ Not here yet: a context's pages are not given back when it is freed (the chunks are not
\ listed; part P6 lists them).
\
\ Requires words.fs, context.fs, slab.fs, fifo.fs and bignum.fs (the sizes of a slab, a
\ queue and an arena).
\ Example: the heartbeat count lives in the current task's record.
\   heartbeats@ 0 0 16 alloc-small drop heartbeats@ swap - .   \ prints: 1

base @ decimal
require ./words.fs
require ../lib/context.fs
require ../lib/slab.fs
require ../lib/bignum.fs
require ../lib/fifo.fs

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
10 constant #task-levels                \ a task queue per level: 0 .. 8, dedicated 9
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
  #task-levels /fifo * +field heap-task-queues   \ the tasks queued at each priority
  field: heap-current-task              \ the task this context runs, or 0
  field: heap-task-manager              \ 0 none (tasks run at once), 1 on, 2 stopping
  field: heap-task-runs                 \ the tasks run so far
  field: heap-idle-looks                \ looks at unfinished tasks since a task last ran
  field: heap-looked-runs               \ heap-task-runs when that count began
  field: heap-woken-queued              \ the queued tasks whose own wait is over
  field: heap-passed                    \ choices since the queue's first had its turn
  field: heap-waiting                   \ the newest waiter's record, or 0
  field: heap-waiters                   \ how many wait
  field: heap-idle-loops                \ the scheduler's loops that are stopped, or 0
  field: heap-wait-ior                  \ a THROW on its way to the newest waiter
  field: heap-switches                  \ the area-go's so far
  field: heap-handovers                 \ waits ended since a task last began
  field: heap-first-marked              \ the first object Lean code marked persistent
  field: heap-pinned                    \ true: no other task may run (unswitched)
  field: heap-pin-broken                \ true, for good: one ran or was to run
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
rt-heap heap-task-queues heap-field task-queues
rt-heap heap-current-task heap-field current-task
rt-heap heap-task-manager heap-field task-manager
rt-heap heap-task-runs heap-field task-runs
rt-heap heap-idle-looks heap-field idle-looks
rt-heap heap-looked-runs heap-field looked-runs
rt-heap heap-woken-queued heap-field woken-queued
rt-heap heap-passed heap-field passed
rt-heap heap-waiting heap-field waiting
rt-heap heap-waiters heap-field waiters
rt-heap heap-idle-loops heap-field idle-loops
rt-heap heap-wait-ior heap-field wait-ior
rt-heap heap-switches heap-field switches
rt-heap heap-handovers heap-field handovers
rt-heap heap-first-marked heap-field first-marked
rt-heap heap-pinned heap-field pinned
rt-heap heap-pin-broken heap-field pin-broken
lf-rt set-current
\ Whether panics print their message (on at the start, as Lean's) and whether a panic
\ ends the process (off): one of each for the process, as Lean's (lean_set_panic_messages
\ and lean_set_exit_on_panic set them for every task; the re-check of S1, L2).
create panic-messages true ,
create exit-on-panic false ,
lf-rt-private set-current

rt-close
base !
