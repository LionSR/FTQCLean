#!/usr/bin/env python3
"""Check that the build of the library reaches every module.

`lake build` compiles only what `FTQCLean.lean` imports, directly or not. This script reports

* a module under `FTQCLean/` that `FTQCLean.lean` does not reach, so that nothing checks it;
* an `import FTQCLean.…` without a file;
* a `.lean` file that git does not track, so that the build works only in this checkout.

It exits with status 1 if it finds one. `KNOWN` lists the exceptions; an exception that is no longer
needed is also reported.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Module -> reason. `Systolic` imports `FTQCLean.Stabilizer.DHLV.Complex`, which was never committed.
KNOWN = {
    f"FTQCLean.Stabilizer.DHLV.{name}": "waits for the missing module DHLV.Complex"
    for name in ("Decoder", "Expansion", "Systolic")
}


def imports(path):
    text = path.read_text(encoding="utf-8")
    return re.findall(r"^(?:public )?import\s+(FTQCLean(?:\.\w+)*)", text, re.M)


def main():
    files = {".".join(p.relative_to(ROOT).with_suffix("").parts): p
             for p in [ROOT / "FTQCLean.lean", *(ROOT / "FTQCLean").rglob("*.lean")]}
    graph = {m: imports(p) for m, p in files.items()}
    reached, todo = set(), ["FTQCLean"]
    while todo:
        m = todo.pop()
        if m in graph and m not in reached:
            reached.add(m)
            todo += graph[m]
    problems = [f"{m}: not reached from FTQCLean.lean" for m in graph
                if m not in reached and m not in KNOWN]
    problems += [f"{m}: imports {i}, which has no file" for m, ims in graph.items()
                 for i in ims if i not in files and m not in KNOWN]
    problems += [f"{m}: listed in KNOWN, but no longer an exception" for m in KNOWN
                 if m in reached or m not in files]
    untracked = subprocess.run(
        ["git", "ls-files", "--others", "--exclude-standard", "*.lean"],
        cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\n")
    problems += [f"{f}: not tracked by git" for f in untracked if f]
    print("\n".join(sorted(problems) or [f"{len(reached)} modules reached"]))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
