#!/usr/bin/env bash
# Regenerate existing top-level layer umbrellas (`FTQCLean/<Layer>.lean`) and `FTQCLean.lean`
# from git-tracked modules, sorted deterministically.
# Optional arguments are directory prefixes (e.g. FTQCLean/FT/Tower/Concrete) to exclude.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

python3 - "$@" <<'PY'
import subprocess, sys
from pathlib import Path

excludes = tuple(arg.rstrip("/") + "/" for arg in sys.argv[1:])
tracked = sorted(
    f for f in subprocess.run(
        ["git", "ls-files", "FTQCLean/"], capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if f.endswith(".lean") and not f.startswith(excludes)
)

# Refresh every existing top-level umbrella `FTQCLean/<Layer>.lean`
umbrellas = sorted(p.stem for p in Path("FTQCLean").glob("*.lean"))
umbrella_set = set(umbrellas)
covered = set()

for layer in umbrellas:
    mods = sorted(
        ".".join(Path(f).with_suffix("").parts)
        for f in tracked
        if f.startswith(f"FTQCLean/{layer}/")
    )
    covered.update(mods)
    umb_path = Path(f"FTQCLean/{layer}.lean")
    old = umb_path.read_text(encoding="utf-8")
    doc_idx = old.find("\n\n/-!")
    doc_tail = old[doc_idx:] if doc_idx != -1 else "\n"
    header = (
        "/-\n"
        "Copyright (c) 2026 FTQCLean contributors. All rights reserved.\n"
        "Released under Apache 2.0 license as described in the file LICENSE.\n"
        "Authors: FTQCLean contributors\n"
        "-/\n"
    )
    umb_path.write_text(header + "\n".join(f"import {m}" for m in mods) + doc_tail, encoding="utf-8")

# Regenerate FTQCLean.lean: preserve comment header, list layer umbrellas + remaining tracked leaves
root_p = Path("FTQCLean.lean")
lines = root_p.read_text(encoding="utf-8").splitlines()
first_imp = next(i for i, l in enumerate(lines) if l.startswith("import "))
header_lines = lines[:first_imp]

layer_order = [
    "ForMathlib", "Binary", "Symplectic", "Pauli", "Classical", "Cert",
    "Quantum", "Clifford", "Stabilizer", "Codes", "Semantics", "Circuit", "Machine", "FT", "Crypto",
]
ordered_umbrellas = [l for l in layer_order if l in umbrella_set] + [
    l for l in umbrellas if l not in layer_order
]
remaining = sorted(
    ".".join(Path(f).with_suffix("").parts)
    for f in tracked
    if Path(f).parent != Path("FTQCLean")
    and ".".join(Path(f).with_suffix("").parts) not in covered
)

out = header_lines + [f"import FTQCLean.{l}" for l in ordered_umbrellas] + [
    f"import {m}" for m in remaining
]
root_p.write_text("\n".join(out) + "\n", encoding="utf-8")
PY
