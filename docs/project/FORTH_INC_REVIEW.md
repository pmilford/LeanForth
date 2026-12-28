# FORTH, Inc.'s systems as hosts for LeanForth

All web pages read 2026-12-28. No program was downloaded or run. **[S]** = a source says so (number = source list),
**[C]** = my conclusion, **[M]** = measured or counted in our source (main at 5dc025e56).

## Answer

1. **Only SwiftForth x64 could run LeanForth.** It is a released 64-bit system for Windows, Linux and macOS (since 4.0.0,
   22 Oct 2025; now 4.1.11). SwiftForth-ARM64 is a public beta. SwiftX is a microcontroller cross compiler and cannot.
2. **It would probably not make LeanForth faster:** independent tests put it near the fastest Gforth; VFX Forth is about twice as fast.
3. **The checker looks portable with moderate work.** Lean's compiled code (`leanforth run`) is the hard part: it needs
   585 MB of dictionary, and no page I found states SwiftForth's 64-bit limit.
4. **The licence is the main obstacle to shipping on it:** a program given to others may not offer them the compiler. LeanForth does.
5. **Recommendation:** buy nothing now and keep Gforth as the product's host. If you want a second host to check the checker,
   try the free SwiftForth evaluation (steps 0-2 below). If you want speed, look at VFX Forth first.

## Products and prices (US dollars)

| Product | Runs on | Cell | Code | Price | Free version | For LeanForth |
|---|---|---|---|---|---|---|
| SwiftForth 4.1.11, x64 | Windows 10+, Linux, macOS 10.15+ (Rosetta on Apple silicon) | 8 bytes | native, inlining, rule-based optimizer | 399, one licence for all three systems; support 129 a year after the first | yes, no time limit | **Yes**, the only candidate |
| SwiftForth 4.1.11, i386 | Windows, Linux | 4 bytes | same | same licence | same | No for `run` and Mathlib; perhaps a 32-bit test of the checker |
| SwiftForth 4.2.0-RC31, ARM64 (beta, 23 Dec 2026) | Windows 11 ARM, Linux, Apple silicon | 8 bytes | native, optimizer | not stated | not stated | Later, after release |
| SwiftX Pro / Lite | Windows host; code for microcontrollers | 2 or 4 bytes [C] | cross-compiled; optimizer in Pro only | 295 to 1,295 by target and edition; support 199 a year | yes, target code size limited | **No** |
| SwiftX rad-hard | UT69R000, RTX2010RH | 2 bytes on the RTX2010 (16-bit) | cross-compiled | 2,995 | yes, size limited | **No** |

Sources: prices [1-5]; systems [6-9]; editions [10]. Also: upgrade from SwiftForth 2, 199.50; manual, 19.95 [2]. Licences are perpetual
and include a year of e-mail support and updates [1]; SwiftX is priced per developer [3]. The SwiftX price per target is not on the
pages as I could read them. SwiftX fails on size and purpose, not on speed: its targets are small controllers, and even its ARM Linux
target is 32-bit [11].

**Speed [S].** Ertl 2024 [12] (SwiftForth x64 4.0.0-RC87): "typically in the same ballpark as the fastest Gforth"; 2-4 times
faster only than old-style threaded code; VFX about 2 times the fastest Gforth on most programs. A 2026 preprint [13] (SwiftForth
4.1.8/4.1.10, gforth-fast 0.7.9), dividing its averages myself [C]: on five applications plus CoreMark, SwiftForth is 1.5 times
gforth-fast on one machine and 0.85 on the other; VFX 3.9 and 2.2. The vendor page I read gives no benchmark figures [6].

**Language [S].** The vendor calls these word sets complete except for obsolescent words: Core, Block, Double, Exception, Facility,
File, Floating, Locals, Memory, Tools, Search Order, String [6]; Extended Characters (Unicode) is not listed (I found no use of its
main words in `src/` [M]). `{: :}` holds 16 locals (32 in the beta) [14, 9]. Recognizers follow the current proposal [7]; quotations exist [7].
C libraries are called through prototypes (`FUNCTION:`) [6, 7]. Tasks are system threads [6, 15]. Faults (SIGSEGV, SIGFPE,
SIGILL, Ctrl-C) become a THROW [16]. I found no published Forth-2012 test result; the test suite's authors say it has run on SwiftForth [17].

## Free version

- SwiftForth: free, "no time limit", direct download links for Windows, Linux and macOS, no form mentioned [8].
- Saving a program: the manual says "not available in the evaluation version" beside `PROGRAM` [14]. One reading limits that to the
  icon option, but a 2024 forum post says executables cannot be made. LeanForth loads from source, so it does not need this [C].
- Kernel source: today's manual says it is left out [18]; the notes of 3.9.2 (2020) said it was included [19]. Unresolved.
- Commercial use and redistribution of the evaluation: not published on any page I read.
- **Bought licence:** you may ship the run-time kernel in an application "in which the compiler and assembler or other programming aids
  are not available to any user" [18]. LeanForth texts are run by the Forth interpreter and `run` compiles words as it goes, so [C] each
  user would need their own SwiftForth, or FORTH, Inc. would have to agree in writing. Ask them before any plan to ship.

## Platforms, and what each means for LeanForth

- **Linux x86-64:** the natural target. **Windows x64:** possible for the checker, more work (below). **macOS:** the x64 version under Rosetta;
  the beta notes say x64 support on macOS will be dropped [9], so aim at ARM64 there.
- **ARM64 (Windows 11, Linux, macOS):** beta since 15 Aug 2026, 31 candidates so far. A port written in Forth should mostly carry over [C]; our one
  x86-64 code word (`src/lib/process.fs`) would become C library calls. On macOS, programs passed on need Apple certificates [9].
- **SwiftX targets [10, 11]:** ARM (ARM7, Cortex-M0/M0+/M3/M4/M55, Cortex-R; STM32, LPC, Kinetis, SAM4S, EFM32, PIC32CM, NUC140; 32-bit ARM Linux such
  as Raspberry Pi and BeagleBone), ColdFire, 68K, MSP430, AVR, 68HCS08, 68HC11, 68HC12, 8051, UT69R000, RTX2010RH. **LeanForth can run on none:**
  checking `Init` alone takes 543-658 MB with one worker [M, COMMAND_LINE.md]. At most, small Forth programs *verified* by LeanForth could be compiled there.

## WSL

- **Linux version inside WSL:** unpack a tarball, run `install.sh` (steps from the beta notes [9]). Pages ask for kernel 6.0 [18], 6.8 [6] or 6.16 [8];
  this machine has 6.18. I found nobody reporting SwiftForth on WSL, for or against. Installing should be easy [C]; the work is the port.
- **Windows version beside WSL:** easy to install, harder for us [C]. Our launcher is bash; the source uses `/proc`, `/dev/stdout`, `fork`, pipes and a shell. The
  checker has fallbacks for some; `run`, `elab` and kept results lean on them. It gains nothing over the Linux version on the same PC.

## The port, in steps (an estimate, not a plan)

What we have [M]: 549 source files. A rough word count finds 74 that use a Gforth-only word not covered by `portability.fs`; about half need only
one-line definitions (`off`, `rdrop`, `umin`, `?exit`), and **38 are really tied to the host**, mostly in `lib/`, `cli/`, `rt/` and `il/`. Gforth 0.7.3 already keeps
the code honest. No `c-library` is used; the C interface is `unix/libc.fs` for `fork` plus one system-call word. The count is by a script that can miss or
over-count words.

| Step | Work | Size | Risk |
|---|---|---|---|
| 0 | Evaluation version: Forth-2012 test suite, `UNUSED`, largest dictionary, `ALLOCATE` of 8 GB, stack sizes | very small | settles whether step 5 is possible |
| 1 | Host words: arguments, exit status, environment, clocks, stdout/stderr, text capture, one-line words | small, ~15 files | low |
| 2 | The checker (`load/cli-checker.fs`), one worker; launcher and test scripts | medium | locals live on the return stack: at least 6 definitions use `>R` or `DO` before a later locals list; stack sizes |
| 3 | Parallel checking: a third branch in `lib/task.fs`; until then it takes the serial path | medium | races; overflow detection per thread |
| 4 | Front end, converter, `elab`: recognizer hook, pipes, included-file list | medium | many small differences |
| 5 | `run`: `il/frame.fs` (aborts today on any other Forth), `lib/area.fs` (four stacks per coroutine), `lib/process.fs`, `rt/` | large | highest, see below |

**Step 5 may fail on [C]:** (a) 381,548 function bodies take 585 MB in Gforth's threaded code, perhaps a different amount as native code, while the only
size published is 64 MB for the Windows dictionary in 2012 [19] (a word `SET-MEMSIZE` exists); (b) calls and data are addressed by 32-bit
offsets, so about 2 GB is a likely ceiling; (c) word lists have 31 hash chains by default [20], slow for hundreds of thousands of names; (d) names are
case-insensitive by default [14], while we need case-sensitive lists (`table`). `lib/macro.fs` falls back to calls on another host, which costs speed
until rewritten for SwiftForth's optimizer. The checker itself needs only about 3 MB of dictionary; its data is on the heap [M].

**32-bit version:** `rt/` stops with an error unless cells are 8 bytes, and Lean's hash order in `omega` needs them too, so `run` and parts of the front end are
out. The checker is different from what one would expect: its source avoids 64-bit assumptions (`check-portable-forth.py` enforces part of this), and `Init` might
fit in 4 GB. It has never been run on 32 bits. All of Mathlib (about 13 GB expected with 8 workers) cannot fit.

## The alternatives, briefly

- **VFX Forth 64 (MPE):** x64 for Windows, Linux and macOS; the fastest of the three in both papers [12, 13]. Free Basic tier, non-commercial only; commercial from
  24 euros a month (99 and 212 for teams) [21]. An open interpreter for end users needs a signed agreement here too [22]. No released ARM64 version found.
- **Gforth 1.0.x:** free. arm64 and macOS are on its tested list [23]; 1.0.0 has ARM64 Docker images, and WSL is its advice for Windows [24]. I found
  older reports of trouble on Apple silicon and none about 1.0. This is the cheapest way to more platforms [C].

## Our own documents: what is out of date

- `PLAN_DRAFT.md`, row 9.4.1: its candidates and systems are right. Add: 64-bit since Oct 2025; macOS moving from x64 to ARM64; prices; the licence limit;
  and that one SwiftForth licence covers both halves of the row (a second host and a 32-bit host).
- `RESEARCH_NOTES.md`, item 3: Gforth is now at 1.0.2 (12 Nov 2026) [23]. "Performance test" fits VFX, hardly SwiftForth.
- ADR 0009: correct, but incomplete. SwiftForth's tasks are system threads, so it could check in parallel as Gforth 1.0 does.

## Not found out

Largest dictionary and data space of SwiftForth x64; its default stack sizes; the evaluation's licence text; whether the evaluation includes the kernel
source; ARM64 release date, price and who may download it; SwiftX price per target; Forth-2012 test results; anyone's experience on WSL. The online
manual's implementation chapter covers only i386. **The evaluation version would settle the first four and the last two in one sitting; installing it means
accepting a licence, so that is yours to decide.** The vendor's pages were read through a summarising web reader (the site refuses other tools), so check
wording there before relying on it in a contract.

## Sources

forth.com: [1] /product/swiftforth/ [2] /product-category/software/ [3] /product/forth-cross-compiler-microcontrollers-microprocessors/
[4] /product/swiftx-support/ and /product-category/renew/ [5] /product/forth-rad-hard/ [6] /swiftforth/ [7] /swiftforth/revs/ [8] /download/
[9] /swiftforth/beta/ [10] /embedded/ and /embedded/revs/ [11] /embedded/hardware-development-boards/ and /embedded/swiftx-release-archive/
[14] /swiftforth-reference-manual/4-programming-in-swiftforth/ [15] .../7-multitasking-and-windows/ [16] /swiftforth-exception-handling/
[18] .../1-getting-started/ [19] /swiftforth/archive/ [20] .../5-swiftforth-implementation/ (all under https://www.forth.com).
Others: [12] https://www.complang.tuwien.ac.at/papers/ertl24-interpreter-speed.pdf [13] https://arxiv.org/pdf/2609.23759
[17] https://github.com/gerryjackson/forth2012-test-suite (search excerpt only) [21] https://vfxforth.com/pricing [22] https://vfxforth.com/legals
[23] https://www.complang.tuwien.ac.at/forth/gforth/ [24] https://lists.gnu.org/archive/html/gforth/2026-11/msg00002.html.
Also https://www.forth.org/svfig/kk/11-2022-Wagner1.pdf (the vendor's 2022 slides: x64 registers, 8-byte stack cells, call offsets) and, as a search
excerpt only, the r/Forth thread "SwiftForth pricing" (Sep 2024).
