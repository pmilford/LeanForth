# The runtime words compiled code calls

The interface between the emitter (`src/il/emit.fs`, part P2 of the translation route)
and the runtime (`src/rt/`, part P1): every word of the word list `lf-rt` that compiled
Lean code or the loader calls, with its stack effect. A word takes its arguments in the
order of Lean's C function and leaves the C function's result (`lean_ctor_set(o, i, v)`
is `ctor-set ( o i v -- )`), but for `ctor-put` and `closure-put`, which take the value
first: then the object and the index are compiled next to the store, and the index folds
into the address. Names follow the rule of the design: Lean's C name without
`lean_`, each `_` a `-` (`lean_nat_add` is `nat-add`); where the speed experiment's
`rt.fs` has a name for the same thing it wins (`scalar?` for `lean_is_scalar`, `box`,
`unbox`, `inc`, `dec`, `obj-tag`). Application puts the function last, as `src/rt`
does (`a1 a2 f apply-2`). x is any value (a boxed scalar `2n+1` or an object), o an
object, u8 a flag 0 or 1, u a raw scalar, `b` marks a borrowed argument (not consumed).

On Gforth 1.0 the short runtime words (`rt-macro:`, `src/rt/words.fs`, on `src/lib/macro.fs`) are compiled in
place wherever `COMPILE,` meets them, so `emit.fs` names them as it names any other word.
An immediate word is executed when a body is compiled instead of being compiled;
`decls.fs`'s `rt-callable` and `rt:` give callers outside compiled
code a word that runs either kind. A word lf-rt lacks is compiled as a counted not-yet
word that THROWs -4410 naming it (`bin/leanforth run --stats` counts them).

## The words the emitter compiles

`emit.fs`'s table `rt-used` lists them, with the typed ones and `apply-1` .. `apply-16`
that `rt-need-all` names from the same tables; `emit-new` makes the not-yet words of
those lf-rt lacks (none: `tests/il/il.fs` checks every one is in `src/rt`).

| Word | Stack effect | Lean | Compiled for |
| --- | --- | --- | --- |
| `alloc-ctor` | ( tag nobjs ssz -- o ) | lean_alloc_ctor | ctor, reuse (ssz = 8 usize + ssize) |
| `alloc-known` | ( header offset -- o ) | lean_alloc_ctor | ctor of a small class: the header and the class are worked out when the call is compiled (`known-ctor`) |
| `ctor-put` | ( x o i -- ) | lean_ctor_set | ctor and reuse fields, set |
| `ctor-get` | ( b:o i -- x ) | lean_ctor_get | proj |
| `ctor-release` | ( o i -- ) | lean_ctor_release | reset |
| `is-exclusive` | ( b:o -- u8 ) | lean_is_exclusive | reset |
| `dec-ref` | ( o -- ) | lean_dec_ref | reset, dec without check |
| `scalar?` | ( b:x -- u8 ) | lean_is_scalar | reuse |
| `ctor-set-tag` | ( o tag -- ) | lean_ctor_set_tag | reuse with update, setTag |
| `obj-tag` | ( b:x -- tag ) | lean_obj_tag | case on an object (not when it has two alternatives, one a constructor without fields: the object is compared with that one's box) |
| `ctor-get-usize` `ctor-set-usize` | ( b:o i -- u ) ( o i u -- ) | lean_ctor_get_usize, _set_ | uproj, uset |
| `ctor-get-T` `ctor-set-T`, T = `float uint8 uint16 uint32 uint64 float32` | ( b:o off -- u ) ( o off u -- ) | lean_ctor_get_uint8 .. | sproj, sset (off = 8 n + offset) |
| `alloc-closure` | ( xt arity nfixed -- o ) | lean_alloc_closure | pap (an xt, the function's word, in place of C's function pointer) |
| `closure-put` | ( x o i -- ) | lean_closure_set | pap |
| `apply-1` .. `apply-16` | ( x1 .. xn f -- x ) | lean_apply_1 .. | ap with n arguments (closureMaxArgs 16) |
| `apply-m` | ( x1 .. xn f n -- x ) | lean_apply_m | ap with more than 16 |
| `box` `unbox` | ( u -- x ) ( x -- u ) | lean_box, lean_unbox | box and unbox of other scalars |
| `box-T` `unbox-T`, T = `usize uint32 uint64 float float32` | ( u -- o ) ( b:o -- u ) | lean_box_uint64 .. | box, unbox (a Float is its 64-bit pattern in a cell, a Float32 its 32-bit one, never the float stack) |
| `cstr-to-nat` | ( c-addr u -- x ) | lean_cstr_to_nat | a Nat literal of 2^63 or more (the digits as c-addr u, not a C string with its 0 byte) |
| `mk-string-unchecked` | ( c-addr sz len -- o ) | lean_mk_string_unchecked | a string literal |
| `inc` `inc-n` | ( b:x -- ) ( b:x n -- ) | lean_inc, lean_inc_n | inc with check |
| `inc-ref` `inc-ref-n` | ( b:o -- ) ( b:o n -- ) | lean_inc_ref, _n | inc without check |
| `dec` | ( x -- ) | lean_dec | dec with check |
| `del-object` | ( x -- ) | lean_del_object | del (a scalar left alone; `src/rt/ir.fs`) |
| `internal-panic-unreachable` | ( -- ) | lean_internal_panic_unreachable | unreachable, a case without alternatives (`src/rt/ir.fs`) |

`isShared x` compiles `is-exclusive` and `1 xor` (EmitC's `!lean_is_exclusive(x)`): a
persistent object (count 0) is shared. It never compiles `is-shared`, which by the naming
rule would be `lean_is_shared` (false for a persistent object). `inc` and `dec` of a
persistent variable compile nothing (EmitC's emitBasicBlock).

An extern's call compiles the word of its C name (the seed's `standard` entry) with the
arguments of the parameters that are neither erased nor void (the IO world token), as
EmitC's emitFap passes them; Init, Std and Lean name 973 of them (`bin/leanforth run
--stats` counts how many lf-rt lacks, `--missing` lists them). A C name longer than 255
bytes is refused (never cut short). A C name that a Lean function is exported under
(`@[export]`, the seed's X record) is bound to that function's word when lf-rt lacks it
(`decls.fs`'s `rt-bind`), with the box 0 of its trailing void parameter added.

## The words the loader and run call

| Word | Stack effect | Lean | For |
| --- | --- | --- | --- |
| `mark-persistent` | ( o -- ) | lean_mark_persistent | each initialised constant that is an object |
| `obj-tag` `ctor-get` `inc` `dec` | as above | | IO results (ctor 0 ok, 1 error; field 0 the value) |
| `string-cstr` `string-size` | ( b:o -- c-addr ) ( b:o -- n ) | lean_string_cstr, lean_string_size | printing a String (size counts the 0 byte) |
| `array-get-size` `array-fget` | ( b:o -- x ) ( b:o x -- x ) | lean_array_get_size, lean_array_fget | printing an Array |
| `mk-empty-array-with-capacity` `array-push` | ( x -- o ) ( o x -- o ) | | reading an Array argument |
| `box-uint64` `unbox-uint64` `box-usize` `unbox-usize` | as above | | UInt64 and USize values |

## Besides runtime words

Compiled code also uses Lean's compiled words (lean-code), the frame's primitives
(`frame.fs`: `@localn !localn lp+! >l` on Gforth 1.0, their 0.7.3 names), `LITERAL`
and `SLITERAL`, the control words `IF ELSE THEN AHEAD BEGIN AGAIN EXIT`, `DUP DROP = 0= OVER @`
(case dispatch, a field's object and a constant's cell), `XOR` (isShared), `failed-call` (a call of a declaration that
did not compile) and `lazy@` (a closed term's read: computed once, at its first, as Lean's
`lean_obj_once`; part P3b). `tests/il/emit-words.py` checks that `emit.fs` compiles nothing else.
