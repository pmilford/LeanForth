"""No crash dump of a test (2026-12-22). On WSL a program that crashes hands its memory, up to 7 GB for Lean or
Gforth, to Windows, which keeps it on the owner's disk. A core limit of exactly 1 byte stops that; 0 does not:
where core_pattern is a pipe, as there, the kernel looks at no other limit (fs/coredump.c).

    from core_limit import no_core_dumps      (scripts/tested-tree.py, mutants.py and mathlib-survey.py; the
                                               Makefile and scripts/pre-tier.sh do the same with prlimit)"""
import resource


def no_core_dumps():
    """The limit set for this process and all it starts; not where the hard limit is 0, which nobody may raise."""
    try:
        resource.setrlimit(resource.RLIMIT_CORE, (1, 1))
    except (ValueError, OSError):
        pass
