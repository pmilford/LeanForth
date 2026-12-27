\ IL: the intermediate language of the translation route, Lean's own IR
\ (Lean/Compiler/IR/Basic.lean of pinned Lean 4.35.0) as Forth records
\ (docs/design/TRANSLATION_ROUTE.md, parts P2 and stage 7). Untrusted:
\ compiled code is never evidence for a proof.
\
\ The 26 forms. A statement (Lean's FnBody) is a node: vdecl jdecl set
\ setTag uset sset inc dec del case ret jmp unreachable, numbered 0-12 in
\ that order (il-vdecl .. il-unreachable). A vdecl's value (Lean's Expr)
\ is an expression record: ctor reset reuse proj uproj sproj fap pap ap box
\ unbox lit isShared, numbered 0-13 with lit split in two, il-num and
\ il-str (LitVal.num, LitVal.str). Types (IRType) are numbers 0-13 in
\ Basic.lean's order: float u8 u16 u32 u64 usize erased obj tobj float32
\ struct union tagged void (a struct's or union's members are not kept:
\ no 4.35.0 body uses them, and the emitter refuses them).
\
\ Records, all in one arena per declaration (il-arena: one heap block,
\ allotted upwards and emptied for the next declaration, so the IL of a
\ declaration costs nothing after it is compiled):
\ - node: kind, next (the continuation b; 0 after case, ret, jmp and
\   unreachable) and the form's fields, named below by Basic.lean's
\   argument names (x, i, offset, y, ty, c, persistent, e, j, xs, v, tid,
\   cs, ys);
\ - expression: kind and the form's fields (i, n, offset, x, ctor info,
\   updtHeader, ys, the callee's name, ty, the literal);
\ - a variable is its index (VarId.idx, a JoinPointId's index likewise);
\   an argument (Arg) is a variable's index or -1 for erased;
\ - arrays (Array Arg, Array Param, Array Alt): a count cell, then the
\   items (an Arg a cell; a Param three: x, borrow, ty; an Alt three:
\   the constructor index or -1 for default, the ctor info or 0, the
\   body);
\ - ctor info (CtorInfo): name, cidx, size, usize, ssize;
\ - text (a name or a string literal): a count cell and the bytes;
\ - a declaration (Decl): kind (il-fdecl, il-extern), name, result type,
\   parameters, body (fdecl) or the C function name of its `c` or `all`
\   extern entry (extern; 0 when it has none).
\
\ il-arena-new ( size -- arena outcome ) makes an arena of size bytes;
\ il-arena-free; il-empty ( arena -- ) empties it; il-allot ( n arena --
\ addr ) gives n zeroed bytes, aligned, or THROWs (seed-fail
\ with outcome full) when the arena is full; il-text ( c-addr u arena -- text ) copies
\ a text into it as such a record. seed-fail ( outcome -- )
\ and seed-caught ( code -- outcome ) carry an outcome through a THROW for
\ the reader and the emitter; any other THROW passes on. seed-thrown ( code -- outcome
\ true | code false ) asks whether a THROW is such a one.
\
\ Example: a node of the form `ret x_3`.
\   4096 il-arena-new drop constant ar
\   /il-node ar il-allot constant n
\   il-ret n node-kind !  3 n node-y !  n node-kind @ . n node-y @ .   \ prints: 10 3
\
\ State: none of its own; an arena belongs to its caller.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/outcome.fs
require ../lib/bounds.fs

[undefined] lf-il [if]
wordlist constant lf-il  wordlist constant lf-il-private
lf-il order+
[then]

lf-il-private module-open
lf-il set-current
\ ---- statement and expression kinds, types, declaration kinds
 0 constant il-vdecl   1 constant il-jdecl   2 constant il-set   3 constant il-settag
 4 constant il-uset    5 constant il-sset    6 constant il-inc   7 constant il-dec
 8 constant il-del     9 constant il-case   10 constant il-ret  11 constant il-jmp
12 constant il-unreachable
 0 constant il-ctor    1 constant il-reset   2 constant il-reuse  3 constant il-proj
 4 constant il-uproj   5 constant il-sproj   6 constant il-fap    7 constant il-pap
 8 constant il-ap      9 constant il-box    10 constant il-unbox 11 constant il-num
12 constant il-str    13 constant il-isshared
 0 constant ty-float   1 constant ty-u8      2 constant ty-u16    3 constant ty-u32
 4 constant ty-u64     5 constant ty-usize   6 constant ty-erased 7 constant ty-obj
 8 constant ty-tobj    9 constant ty-float32 10 constant ty-struct 11 constant ty-union
12 constant ty-tagged 13 constant ty-void
 0 constant il-fdecl   1 constant il-extern

\ ---- the records
begin-structure /il-node
  field: node-kind  field: node-next
  field: node-x     \ vdecl set setTag uset sset inc dec del case: the variable
  field: node-i     \ set uset sset: the field index; setTag: cidx; inc dec: n
  field: node-offset \ sset: the byte offset
  field: node-y     \ set ret: an Arg; uset sset: a variable
  field: node-ty    \ vdecl: x's type; sset: y's type; case: x's type
  field: node-c     \ inc dec: checkRef (c)
  field: node-persistent \ inc dec
  field: node-e     \ vdecl: the expression record
  field: node-j     \ jdecl jmp: the join point
  field: node-xs    \ jdecl: its parameters
  field: node-v     \ jdecl: its body
  field: node-tid   \ case: the type's name (text)
  field: node-cs    \ case: the alternatives
  field: node-ys    \ jmp: the arguments
end-structure
begin-structure /il-expr
  field: expr-kind
  field: expr-i      \ proj uproj: the field; reset: n; sproj: n
  field: expr-offset \ sproj
  field: expr-x      \ reset reuse proj uproj sproj ap box unbox isShared
  field: expr-info   \ ctor reuse: the ctor info
  field: expr-updt   \ reuse: updtHeader
  field: expr-ys     \ ctor reuse fap pap ap: the arguments
  field: expr-name   \ fap pap: the callee (text)
  field: expr-callee \ fap pap: the callee's record (decls.fs), or 0: found by expr-name
  field: expr-ty     \ box: x's type
  field: expr-lit    \ num: the value, or its digits (a text) when big; str: the text
  field: expr-big    \ num: true when the value is kept as its decimal digits
end-structure
begin-structure /ctor-info
  field: ci-name  field: ci-cidx  field: ci-size  field: ci-usize  field: ci-ssize
end-structure
begin-structure /il-decl
  field: decl-kind  field: decl-name  field: decl-ty  field: decl-xs  field: decl-body
  field: decl-cname
end-structure
\ A Param and an Alt: the records of the arrays of triples.
begin-structure /il-triple
  field: param-x  field: param-borrow  field: param-ty
end-structure
begin-structure /il-alt  field: alt-cidx  field: alt-info  field: alt-body  end-structure
\ The k-th item of an array (0-based) and its count.
: item ( array k -- addr ) cells + cell+ ;
: triple ( array k -- addr ) /il-triple * + cell+ ;
: items ( array -- n ) @ ;
\ The bounds of an array's items, for ?DO ... CELL +LOOP over their cells.
: item-bounds ( array -- end start ) dup cell+ swap items cells bounds ;
\ A text record is cell-counted (bounds.fs's cell-count reads it).
\ Counts and indexes (variables, join points, parameters, alternatives) are
\ below il-count-limit: a seed's larger one is malformed, and the emitter's
\ maps of a body are never sized past it.
16777216 constant il-count-limit
\ Whether an IR type is a struct or a union: compound, with types of its own.
: struct-type? ( ty -- flag ) ty-struct ty-union 1+ within ;

\ ---- the arena and the outcome carried by a THROW
\ The IL's THROW codes are -4400 .. -4449, apart from the runtime's (src/rt,
\ -4301 .. -4399), so a failure's reason is known by its code.
-4400 constant seed-throw-base
\ THROW an outcome; give back the outcome of such a THROW, any other passed on.
: seed-fail ( outcome -- ) seed-throw-base swap - throw ;
: seed-thrown ( code -- outcome true | code false )
  seed-throw-base over - dup outcome? if nip true else drop false then ;
: seed-caught ( code -- outcome ) seed-thrown 0= if throw then ;
\ The malformed-input outcome thrown when flag is true (the readers' check).
: ?bad ( flag -- ) if outcome-invalid seed-fail then ;
begin-structure /il-arena
  field: arena-base  field: arena-size  field: arena-used
end-structure
\ A new arena of size bytes (outcome full, and 0, when the heap has no room).
: il-arena-new ( size -- arena outcome )
  /il-arena allocate if 2drop 0 outcome-full exit then
  over allocate if drop free drop drop 0 outcome-full exit then
  over arena-base ! tuck arena-size ! 0 over arena-used ! outcome-ok ;
\ Give an arena's memory back; empty it for the next declaration.
: il-arena-free ( arena -- ) dup arena-base @ free drop free drop ;
: il-empty ( arena -- ) 0 swap arena-used ! ;
lf-il-private set-current
\ Take n bytes (rounded up to cells) at the arena's end: their offset.
\ THROW full unless the arena holds end bytes.
: room? ( end arena -- ) arena-size @ u> if outcome-full seed-fail then ;
: arena-claim ( n arena -- offset )
  dup >r arena-used @ dup rot aligned + dup r@ room? r> arena-used ! ;
lf-il set-current
\ n zeroed, aligned bytes of the arena, or a THROW of outcome full.
: il-allot ( n arena -- addr ) 2dup arena-claim swap arena-base @ + tuck swap erase ;
\ The characters c-addr u as a text record (cell-counted) in the arena.
: il-text ( c-addr u arena -- text )
  over cell+ swap il-allot {: a u t :} u t ! a t cell+ u move t ;
module-close
base !   \ the BASE this file was loaded with
