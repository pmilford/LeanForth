# VFX Forth (MPE, now sold by Wodni & Pelc GmbH) as a host for LeanForth

Web pages read 2026-12-28; nothing registered for, downloaded as a program, or run. **[S]** = a source says so (number = source
list), **[C]** = my conclusion, **[M]** = measured or counted in our repository. Same form as [FORTH_INC_REVIEW.md](FORTH_INC_REVIEW.md) (SwiftForth).

## Answer

1. **Only VFX Forth 64 for x86-64 could run LeanForth** (Linux, Windows, macOS). It is the fastest of the three Forths on applications:
   published figures give 1.5 to 2.4 times today's gforth-fast on ordinary programs, more on one special case.
2. **My estimate for us: the checker 1.3 to 2 times faster, `run`/`elab` 1.0 to 1.8.** We already took part of VFX's advantage with
   our macros. Either way we stay far from native Lean.
3. **Compiling is the hidden risk.** VFX may need minutes for the code Gforth compiles in 14 s, so `elab` could get slower unless compiled code can be saved.
4. **The licence fits badly.** The free tier excludes anyone paid for the work; giving users an open Forth needs a signed agreement; and products
   that "compete with" MPE's Forth products are forbidden.
5. **Recommendation:** do not port. If you want certainty about speed, register for the free tier yourself and time two small tests (last section).
   Work on making machine code from Lean's own code (the `tr-native` trial) aims at the largest part of `elab` and keeps Gforth.

## Products

| Product | Systems | Cell | For LeanForth |
|---|---|---|---|
| VFX Forth 64 (5.42, 5.43) | Linux, Windows, macOS on x86-64 [1, 2] | 8 bytes | **Yes**, the only candidate |
| VFX Forth 32 | Windows, Linux x86; macOS up to 10.14 [3, 4] | 4 bytes | No: `run` needs 8-byte cells, Mathlib does not fit |
| VFX Forth for ARM Linux | 32-bit ARM (Raspberry Pi, BeagleBone) [5] | 4 bytes | No, same reasons |
| Forth 7 cross compilers | ARM32/Cortex, x86, MSP430, ColdFire, 68xxx, 9S12/68HC12, 8051, H8; older: 8086, 6502 family, 68HC11, H8/500, RTX2000, Z8, 6809, TMS7000 and others [6] | 2 or 4 [C] | No: small controllers |

**Other platforms.** ARM64 (Linux and Apple silicon) was promised in 2022 [7]; a 2025 paper calls it "currently ongoing" [8]; a forum question of July 2026
has no answer [9]. I found no release. On an Apple silicon Mac only the x86-64 version under Rosetta would remain [C]. FreeBSD works through its Linux layer [3].
LeanForth on VFX would thus be tied to x86-64, while Gforth lists arm64 and macOS as tested [10].

## Prices and the free tier

Per month, without VAT [11]: **Basic** free, **Patron** 6 euros (both non-commercial, 1 seat); **Standard** 24 euros (1 seat), **Professional** 99 (3 seats),
**Ultimate** 212 (10 seats), all three commercial. That is 288, 1,188 and 2,544 euros a year [C]. Every tier covers the desktop systems and the cross compilers.

- **When a subscription ends:** commercial use "is only permitted while the subscription is valid, i.e. paid for" [12]. No permanent fallback licence and no
  cancellation terms are published. SwiftForth's licence, by contrast, is perpetual.
- **Free tier:** Community edition, forum, saving of finished programs [11]; no time limit ("No time out!") [4]. Missing: commercial use and a guaranteed answer. The download pages I tried
  return "not found" today; the site offers registration (name, e-mail) for Basic [13].
- **Non-commercial** means that no money changes hands "by the sale of a product or by payment for a job or employment"; being paid to write software with VFX is
  commercial, teaching a class is excepted [12]. So [C] a hobbyist could use it free, but a paid researcher or engineer would probably need Standard.
- **Kernel source:** the price page says "full source code is provided for all compilers" [11]; the 2025 paper's authors say "we have no source code for VFX" [8]. Unresolved.
- **A free, open program:** you may publish your own source, and each user could install VFX [C]. Shipping VFX inside it with an open interpreter needs an agreement signed with
  MPE, even for the free edition [12]. The clause on competing products is vague; LeanForth is a Forth-based tool, so ask before relying on it.

## Speed

**Applications [S]** (2025 paper [8]; Core i5-1135G7; VFX 64 5.43 against the fastest gforth-fast of August 2025, compile time included; ratios read off the chart by me): brainless 2.4,
lexex 1.5, fcp 1.7, cd16sim 3.4. The last calls an empty word most of the time, which VFX removes. No VFX bar for benchgc.
**Small programs [S]** (same chart): sieve 1.7, bubble 2.0, matrix 1.3, fib 1.6, pentomino 1.7, sha512 2.9. The authors' summary: "typically around a factor of 2".
**A second source [S]**, a 2026 preprint [14] (Ryzen 9 5950X / Xeon w5-2455X, gforth-fast 0.7.9, averages divided by me): six applications 3.9 / 2.2; 14 mid-sized programs 2.7 / 2.6; 18 small
kernels 1.0 / 0.8, where it warns that two programs distort the picture.

**What the optimiser does [S].** It keeps data-stack items in registers within a stretch without branches or calls, and inlines small words aggressively, by itself [8]. At each call and
branch the stack goes back to its standard form [15]. A word that uses `EXIT` or takes from the return stack is not inlined [16]. Locals live on the return stack (cross-compiler manual [16]);
version 4 kept them in memory, and I found nothing on version 5 [17].

## The hard questions for our code

| Question | What I found |
|---|---|
| Large code | In 2022 a word called across more than 2 GB crashed, because calls used 32-bit offsets [18]; later release notes say calls beyond 2 GB work (seen only as a search excerpt [19]). Our 585 MB is below that anyway [C] |
| Dictionary size | Set with `SET-SIZE`; 3 GB was accepted in the 2022 test [18]. A Windows 32-bit user reports `SAVE` failing above 32 MB [20]; on 64-bit Linux unknown |
| Compile speed | Vendor: 1.2 million lines in 29 s [6], machine not named, about 41,000 lines a second. Our 381,548 bodies average 1.5 KB of Gforth code; at 10 to 25 lines each that is **1.5 to 4 minutes against 14 s** [C] |
| `ALLOCATE` of several GB | Not documented; it has its own heap [21], to be tested |
| Very many names | Hash chains per word list; "improved for large applications" in 2006 [21]; no figure for 100,000s |
| Case | "All MPE Forth systems are case-insensitive" [22]; our `table` lists need case-sensitive search, so a hash table of our own [C] |
| Recognizers, C calls | Both present: recognizers since version 5; C prototypes through `Extern:` [23]. `fork` could be called that way [C] |
| Threads | Tasks on 64-bit Linux are threads; in 5.42 starting a very short task can hang (reported 2 Dec 2026, no answer yet) [24] |
| Separate stacks per coroutine | Nothing found; would be ours to write in assembler [C] |

**Our Gforth ways there [C]:**
- `lib/macro.fs`: **unneeded.** VFX inlines by itself; the file falls back to ordinary definitions on a host without `set-optimizer`. Harmless.
- `il/frame.fs`: **a hindrance.** It addresses Gforth's locals stack directly and aborts on any other Forth. It must be rewritten, and since every variable of Lean's code is then a memory cell, VFX's
  registers help little. A better emitter would keep short-lived values on the data stack, which would help on Gforth too.
- `lib/area.fs`: **useless as it stands.** It is built on Gforth's thread block and guard pages; needs a new version with a few words of assembler.

The rest of the port is as in `FORTH_INC_REVIEW.md`: 38 host-bound files, checker medium, `run` large.

## WSL

Linux version: a tarball with an install script that needs root rights for a link in `/usr/lib` (forum report, search excerpt). Any 64-bit Linux with 64-bit libraries will do [3]; the 2026 preprint ran it on
Ubuntu. I found no report about WSL. Windows version: a normal program, but our bash launcher, `/proc`, `fork` and pipes make it the harder target with no gain [C].

## Estimate of the gain (mine, not measured)

**Checker: 1.3 to 2 times, most likely about 1.5.** For: it is spread over very small words with many calls, where VFX is strong; and in a trial it ran about 1.9 instructions per cycle [M], so it is not mainly
waiting for memory. Against: the papers' Gforth programs had no macros, while ours already gained 32 % of its time from them [M]; walks, `EXECUTE`, loops and `EXIT` still end VFX's optimised stretches.
**`run` and `elab`: 1.0 to 1.8, most likely about 1.3 once code is compiled.** About half of `elab` is Lean's compiled code [M], with its variables in memory; the kernel's 40 % gains as above; reading files and
walking objects gain little. **But** one small theorem compiles some 77,500 bodies [M]. By the compile rate above that is 19 to 47 s, in a run that takes about 22 s today. Without a saved image, `elab` on one file gets slower.
**Against Lean:** the checker took 20.6 times Lean's time on 26 November [M], perhaps 14 since the macros [C]; VFX might make that 7 to 11. The target of 3 to 5 is not reached this way.

## Side by side

| Point | Gforth 1.0 | SwiftForth 4.1 x64 | VFX Forth 64 5.4 |
|---|---|---|---|
| Speed, applications (published tests) | 1 (`gforth-fast`, development versions: one of August 2025, one numbered 0.7.9; not the 1.0.0 that we use) | 0.85 to 1.5 | 1.5 to 2.4 (3.4 to 3.9 at best) |
| Code | copied machine code, macros by hand | native, rule-based | native, registers and automatic inlining |
| Price | free | $399 once, then $129 a year for updates | free non-commercial; 288 euros a year commercial |
| Free version for paid users | yes | evaluation; terms not published | no |
| Shipping an open Forth | yes (GPL) | not under the standard licence | only with a signed agreement |
| Source of the system | yes | yes, when bought | claimed for all tiers; disputed |
| Linux and Windows | Linux; WSL for Windows | both | both |
| Apple silicon / ARM64 | arm64 and macOS on its tested list | beta | none released |
| Dictionary of 600 MB | works [M] | unknown | likely; `SAVE` of it unknown |
| Compiling 381,548 bodies | 14 s [M] | unknown | perhaps 1.5 to 4 min [C] |
| Case-sensitive lists | yes (`table`) | mode switch, discouraged | no, by the vendor's book |
| Recognizers, C calls, threads | yes | yes | yes |
| Coroutine stacks | `lib/area.fs` | to be written | to be written |
| Port: checker / `run` | done | medium / large | medium / large |
| **Fit** | **keep** | second host for checking only | speed experiment only |

## What would settle it, and what I could not find

Two tests on the free Linux version, both needing your registration and acceptance of the licence: (1) the kernel's hot words (hash probe, term reads, one walk) against gforth-fast with macros; (2) generate 50,000 typical bodies
and time compiling and `SAVE`. If (1) gives less than 2 or (2) more than about 30 s, the question is closed.
Not found: the 64-bit manual, release notes and licence file (their pages are gone); limits of dictionary, stacks and heap; how locals are compiled in version 5; Forth-2012 test results; dates for ARM64; anyone on WSL.

## Sources

[1] https://groups.google.com/g/comp.lang.forth/c/4-E8FgMlsv8 (5.42, Sep 2023) [2] https://vfxforth.com/forum/feed/qa.rss (5.43) [3] https://www.mpeforth.com/software/pc-systems/vfx-forth-for-linux/ [4] same folder,
vfx-forth-for-windows/ and vfx-forth-for-mac-os-x/ [5] same folder, vfx-forth-for-arm-linux/ [6] https://vfxforth.com/ [7] https://vfxforth.com/forum/104/ and https://www.mpeforth.com/news-gossip-and-rumour/
[8] https://www.complang.tuwien.ac.at/papers/ertl&paysan25kps.pdf [9] https://vfxforth.com/forum/352/ [10] https://www.complang.tuwien.ac.at/forth/gforth/ [11] https://vfxforth.com/pricing [12] https://vfxforth.com/legals
(marked "under construction") [13] https://vfxforth.com/myvfx [14] https://arxiv.org/pdf/2609.23759 [15] https://www.mpeforth.com/arena/insidevfx.pdf (2000) [16] https://vfxforth.com/arena/XC7man.pdf (cross compiler, same
code generator family) [17] comp.lang.forth, A. Ertl, about 2021 (search excerpt only) [18] https://groups.google.com/g/comp.lang.forth/c/UtXNfmPP2y4 [19] Release.VFX64.txt (page gone, search excerpt only)
[20] https://vfxforth.com/forum/355/ [21] https://vfxforth.com/arena/Release.VFX.txt (up to 2017) [22] https://vfxforth.com/arena/ProgramForth.pdf
[23] https://www.mpeforth.com/software/pc-systems/vfx-forth-common-features/ [24] https://vfxforth.com/forum/361/.
Ours: `docs/development/KERNEL_SPEED.md`, `docs/development/SEED.md`, `.claude/work/speed/` (REPORT.md, REPORT-2.md, NOTES-8.md). SwiftForth column: `FORTH_INC_REVIEW.md` beside this file.
