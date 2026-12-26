#!/usr/bin/env python3
"""Check that the Lean names quoted in docs/*.md, README.md and mission.yaml exist.

A name in backticks is checked if it looks like a declaration: letters, digits, dots, underscores
and primes, optionally followed by arguments. A name followed by a dagger (`name`†) is planned and
is not checked. The test compares the last component with the declarations, constructors and fields
of the library, and the other components with its namespaces, so it can miss a wrong namespace.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DECL = re.compile(r"\b(?:theorem|lemma|def|structure|abbrev|class|inductive|instance|namespace)\s+"
                  r"([^\s({\[:]+)")
MEMBER = re.compile(r"^\s+(?:\|\s*)?([\w']+)\b[^\n]*?(?::|$)", re.M)
NAME = re.compile(r"`([A-Za-z][\w']*(?:\.[\w']+)*)(?: [ιKn])?`(†?)")
FILES = re.compile(r"\.(?:lean|md|tex|py|sh|tsv|toml|json|yaml|c|log)$")
OTHER = {"sorry", "admit", "propext", "Classical.choice", "Quot.sound", "native_decide",
         "bv_decide", "build", "lean", "none", "some", "Sum.inl", "Sum.inr", "main", "LICENSE",
         "Prod.swap", "quantikz", "quantikz2", "DETECTOR", "OBSERVABLE_INCLUDE", "TICK", "CCZ", "CCX",
         "tsum", "InjOn", "toNat", "valMinAbs", "ZMod.valMinAbs",
         # planned in the old design documents, named in docs/architecture.md as not built
         "fteval", "spec.lock", "FTQCLeanCert", "FTQC",
         # the library in skeleton/, which has no files when nothing is left to prove
         "FTQCSkel", "FTQCSkel.A.B"}
SYMBOL = re.compile(r"[A-Za-z]\w?(?:_\w+)?'?(?:\.[12])?$")  # mathematics such as p_Q, K' or m.1


def main():
    parts, members = set(), set()
    roots = [ROOT / "FTQCLean", ROOT / "skeleton", ROOT / "comparator",
             ROOT / ".lake" / "packages" / "QICLean" / "QICLean"]
    for root in roots:
        for path in root.rglob("*.lean"):
            text = path.read_text(encoding="utf-8")
            for name in DECL.findall(text):
                parts.update(name.split("."))
            members.update(MEMBER.findall(text))
            parts.update(path.relative_to(root.parent).with_suffix("").parts)
    bad = 0
    for path in [ROOT / "README.md", ROOT / "mission.yaml", ROOT / "skeleton" / "README.md",
                 ROOT / "comparator" / "README.md",
                 *sorted((ROOT / "docs").rglob("*.md"))]:
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for name, planned in NAME.findall(line):
                if planned or FILES.search(name) or name in OTHER \
                        or SYMBOL.match(name) or name.startswith("ftqc"):
                    continue
                *spaces, last = name.split(".")
                if (last in parts or last in members) and all(s in parts for s in spaces):
                    continue
                print(f"{path.relative_to(ROOT)}:{number}: {name}")
                bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
