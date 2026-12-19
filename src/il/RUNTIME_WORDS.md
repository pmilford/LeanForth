# The runtime words compiled code calls

The interface between the emitter (`src/il/emit.fs`, part P2 of the translation route)
and the runtime (`src/rt/`, part P1): every word of the word list `lf-rt` that compiled
Lean code or the loader calls, with its stack effect. A word takes its arguments in the
order of Lean's C function and leaves the C function's result (`lean_ctor_set(o, i, v)`
is `ctor-set ( o i v -- )`). Names follow the rule of the design: Lean's C name without
`lean_`, each `_` a `-` (`lean_nat_add` is `nat-add`); where the speed experiment's
`rt.fs` has a name for the same thing it wins (`scalar?`, `box`, `unbox`, `inc`, `dec`,
`is-shared`, `obj-tag`). x is any value (a boxed scalar `2n+1` or an object), o an
object, u8 a flag 0 or 1, u a raw scalar, `b` marks a borrowed argument (not consumed).

An immediate word is executed when a body is compiled instead of being compiled (an
inline expansion); `decls.fs`'s `rt-callable` and `rt:` give callers outside compiled
code a word that runs either kind. A word lf-rt lacks is compiled as a counted not-yet
word that THROWs -4310 naming it (`bin/leanforth run --stats` counts them).

## The words the emitter compiles

`emit.fs`'s table `rt-used` lists them; `emit-new` makes the not-yet words of those
lf-rt lacks.

| Word | Stack effect | Lean | Compiled for |
| --- | --- | --- | --- |
| `alloc-ctor` | ( tag nobjs ssz -- o ) | lean_alloc_ctor | ctor, reuse (ssz = 8 usize + ssize) |
| `ctor-set` | ( o i x -- ) | lean_ctor_set | ctor and reuse fields, set |
| `ctor-get` | ( b:o i -- x ) | lean_ctor_get | proj |
| `ctor-release` | ( o i -- ) | lean_ctor_release | reset |
| `is-exclusive` | ( b:o -- u8 ) | lean_is_exclusive | reset |
| `dec-ref` | ( o -- ) | lean_dec_ref | reset, dec without check |
| `scalar?` | ( b:x -- u8 ) | lean_is_scalar | reuse |
| `ctor-set-tag` | ( o tag -- ) | lean_ctor_set_tag | reuse with update, setTag |
| `obj-tag` | ( b:x -- tag ) | lean_obj_tag | case on an object |
| `ctor-get-usize` `ctor-set-usize` | ( b:o i -- u ) ( o i u -- ) | lean_ctor_get_usize, _set_ | uproj, uset |
| `ctor-get-T` `ctor-set-T`, T = `float uint8 uint16 uint32 uint64 float32` | ( b:o off -- u ) ( o off u -- ) | lean_ctor_get_uint8 .. | sproj, sset (off = 8 n + offset) |
| `alloc-closure` | ( xt arity nfixed -- o ) | lean_alloc_closure | pap (xt the function's word) |
| `closure-set` | ( o i x -- ) | lean_closure_set | pap |
| `apply-1` .. `apply-16` | ( f x1 .. xn -- x ) | lean_apply_1 .. | ap with n arguments |
| `apply-m` | ( f x1 .. xn n -- x ) | lean_apply_m | ap with more than 16 |
| `box` `unbox` | ( u -- x ) ( x -- u ) | lean_box, lean_unbox | box and unbox of other scalars |
| `box-T` `unbox-T`, T = `usize uint32 uint64 float float32` | ( u -- o ) ( b:o -- u ) | lean_box_uint64 .. | box, unbox |
| `cstr-to-nat` | ( c-addr u -- x ) | lean_cstr_to_nat | a Nat literal of 2^63 or more |
| `mk-string-unchecked` | ( c-addr sz len -- o ) | lean_mk_string_unchecked | a string literal |
| `is-shared` | ( b:o -- u8 ) | !lean_is_exclusive | isShared |
| `inc` `inc-n` | ( b:x -- ) ( b:x n -- ) | lean_inc, lean_inc_n | inc with check |
| `inc-ref` `inc-ref-n` | ( b:o -- ) ( b:o n -- ) | lean_inc_ref, _n | inc without check |
| `dec` | ( x -- ) | lean_dec | dec with check |
| `free-object` | ( o -- ) | lean_free_object | del |
| `internal-panic-unreachable` | ( -- ) | lean_internal_panic_unreachable | unreachable, a case without alternatives |

An extern's call compiles the word of its C name (the seed's `standard` entry) with the
arguments of the parameters that are not erased, as EmitC passes them; Init, Std and
Lean name 973 of them (`bin/leanforth run --stats` lists how many lf-rt lacks).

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
and `SLITERAL`, the control words `IF ELSE THEN AHEAD BEGIN AGAIN EXIT`, `DUP DROP = @`
(case dispatch and a constant's cell) and `failed-call` (a call of a declaration that
did not compile). `tests/il/emit-words.py` checks that `emit.fs` compiles nothing else.
