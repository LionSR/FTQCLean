#!/usr/bin/env python3
"""Check and optionally run all Lean regression tests under tests/.

By default (no flags), verifies that every `tests/**/*.lean` file:
* imports only existing `FTQCLean` modules (no broken/moved imports);
* contains no `sorry` or `admit`;
and prints a summary including how many tests import the monolithic root `FTQCLean`.

Pass `--run` (or `--run PATTERN`) to compile matching tests via `lake env lean`.
Pass `--direct-only` with `--run` to skip tests that import the root `FTQCLean`.
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TESTS_DIR = ROOT / "tests"
SRC_DIR = ROOT / "FTQCLean"

IMP_RE = re.compile(r"^(?:public\s+)?import\s+(FTQCLean(?:\.[A-Za-z0-9_']+)*)", re.M)


def valid_modules() -> set[str]:
    mods = {"FTQCLean"}
    for p in SRC_DIR.rglob("*.lean"):
        mods.add(".".join(p.relative_to(ROOT).with_suffix("").parts))
    return mods


def check_all(pattern: str | None = None) -> tuple[list[Path], list[Path], list[str]]:
    mods = valid_modules()
    test_files = sorted(TESTS_DIR.rglob("*.lean"))
    if pattern:
        test_files = [p for p in test_files if pattern in str(p.relative_to(TESTS_DIR))]
    root_importers: list[Path] = []
    errors: list[str] = []
    for p in test_files:
        text = p.read_text(encoding="utf-8")
        imps = IMP_RE.findall(text)
        if "FTQCLean" in imps:
            root_importers.append(p)
            errors.append(
                f"{p.relative_to(ROOT)}: imports monolithic root FTQCLean (use targeted imports)"
            )
        for imp in imps:
            if imp not in mods:
                errors.append(f"{p.relative_to(ROOT)}: imports missing module {imp}")
        for idx, line in enumerate(text.splitlines(), 1):
            code = line.split("--", 1)[0]
            if re.search(r"\b(sorry|admit)\b", code):
                errors.append(f"{p.relative_to(ROOT)}:{idx}: contains sorry/admit")
    return test_files, root_importers, errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--run", nargs="?", const="", metavar="PATTERN",
                        help="Run matching tests via `lake env lean` (optional substring filter)")
    parser.add_argument("--direct-only", action="store_true",
                        help="With --run, skip tests that import the root `FTQCLean`")
    args = parser.parse_args()

    pattern = args.run if args.run else None
    tests, root_importers, errors = check_all(pattern)
    if errors:
        for e in errors:
            print(e, file=sys.stderr)
        return 1

    print(f"{len(tests)} test files checked (0 broken imports, 0 sorry; "
          f"{len(root_importers)} import root FTQCLean)")

    if args.run is not None:
        root_set = set(root_importers)
        to_run = [p for p in tests if not (args.direct_only and p in root_set)]
        failed = []
        for p in to_run:
            rel = str(p.relative_to(ROOT))
            res = subprocess.run(["lake", "env", "lean", rel], cwd=ROOT,
                                 capture_output=True, text=True)
            if res.returncode != 0:
                failed.append((rel, res.stdout + res.stderr))
                print(f"FAIL {rel}", file=sys.stderr)
            else:
                print(f"PASS {rel}")
        if failed:
            for rel, out in failed:
                print(f"\n--- {rel} ---\n{out}", file=sys.stderr)
            return 1
        print(f"All {len(to_run)} tests passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
