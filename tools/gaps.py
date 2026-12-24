#!/usr/bin/env python3
"""List the open paper gaps.

Every note in docs/paper-gaps/ has a kind and a status. A note states them itself in a line
\\gapnote{kind}{status} after \\maketitle; for notes that do not, docs/paper-gaps/status.tsv does.
The line in the note takes precedence.

  tools/gaps.py           print the open gaps
  tools/gaps.py --all     print every note with its kind and status
  tools/gaps.py --write   write docs/open-gaps.md
  tools/gaps.py --check   exit with status 1 if a note has no status, if the table names a missing
                          note, file or declaration, or if docs/open-gaps.md is out of date
"""
import argparse
import csv
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
NOTES = ROOT / "docs" / "paper-gaps"
TABLE = NOTES / "status.tsv"
REPORT = ROOT / "docs" / "open-gaps.md"
ABO = "FTQCLean/FT/AharonovBenOr/"
KINDS = {"scope-restriction", "local-correction", "false-source", "clarification", "open-gap",
         "unfaithful"}
FIELD = re.compile(r"^\\gapnote\{([a-z-]+)\}\{([a-z]+)\}", re.M)
TITLE = re.compile(r"\\title\{(.*?)\}\s*\n\s*(?:\\author|\\date|\\begin)", re.S)


def load():
    """Return the notes as {name: row} and the list of errors."""
    errors, table, notes = [], {}, {}
    with TABLE.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
            table[row["note"]] = row
    for path in sorted(NOTES.glob("*.tex")):
        text = path.read_text(encoding="utf-8")
        name = path.stem
        row = dict(table.pop(name, {}))
        field = FIELD.search(text)
        if field:
            row["kind"], row["status"] = field.groups()
        if not row:
            errors.append(f"{name}: no \\gapnote and no row in status.tsv")
            continue
        if row["kind"] not in KINDS or row["status"] not in {"open", "resolved"}:
            errors.append(f"{name}: bad kind or status {row['kind']}, {row['status']}")
        title = TITLE.search(text)
        row["title"] = " ".join(title.group(1).replace("\\\\", " ").split()) if title else name
        notes[name] = row
    errors += [f"{name}: in status.tsv, but there is no such note" for name in table]
    return notes, errors


def declarations(row):
    """The pairs (declaration, file) of a row. Files are relative to the root or to ABO."""
    for name, file in re.findall(r"(\S+) \((\S+\.lean)\)", row.get("declarations") or ""):
        yield name, file if file.startswith(("FTQCLean/", "tests/")) else ABO + file


def check_declarations(notes):
    errors = []
    for note, row in notes.items():
        for name, file in declarations(row):
            path = ROOT / file
            last = re.escape(name.split(".")[-1])
            if not path.exists():
                errors.append(f"{note}: no file {file}")
            elif not re.search(
                    r"\b(?:theorem|lemma|def|structure|abbrev|class|inductive|instance)\s+"
                    r"(?:[^\s({\[:]+\.)?" + last + r"(?![\w'])", path.read_text(encoding="utf-8")):
                errors.append(f"{note}: no declaration {name} in {file}")
    return errors


def report(notes):
    opened = {n: r for n, r in notes.items() if r["status"] == "open"}
    lines = [
        "# Open paper gaps", "",
        "Written by `tools/gaps.py --write`; do not edit. "
        f"{len(opened)} of the {len(notes)} notes in [paper-gaps](paper-gaps/) are open.", "",
        "A note is open if a statement of the source is neither proved nor refuted in the library.",
        "Theorems that keep a declared hypothesis are listed in [assumptions.md](assumptions.md).",
        "The verdicts on the notes about the paper of Aharonov and Ben-Or are in",
        "[status.tsv](paper-gaps/status.tsv). They come from an audit in December 2026 that compared",
        "each note with the library, mostly without the text of the journal version.",
        "",
    ]
    for name, row in opened.items():
        lines += [f"## [{name}](paper-gaps/{name}.tex)", "",
                  f"*{row['kind']}.* {row.get('remaining or remark') or row['title']}", ""]
        known = [f"`{n}`" for n, _ in declarations(row)]
        if known:
            lines += ["Proved so far: " + ", ".join(known) + ".", ""]
    other = {n: r for n, r in notes.items()
             if r["status"] == "resolved" and r.get("remaining or remark")}
    lines += ["# Resolved with a remark", "",
              "In these notes the statement that the source needs is proved, or nothing remains to "
              "be claimed. *Superseded* means that the proof uses another construction, and the "
              "printed one is not itself analysed.", "", "| Note | Remark |", "| --- | --- |"]
    lines += [f"| [{n}](paper-gaps/{n}.tex) | {r['remaining or remark']} |"
              for n, r in other.items()]
    return "\n".join(lines).rstrip() + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    notes, errors = load()
    if args.check:
        errors += check_declarations(notes)
        if not REPORT.exists() or REPORT.read_text(encoding="utf-8") != report(notes):
            errors.append("docs/open-gaps.md is out of date: run tools/gaps.py --write")
    if args.write:
        REPORT.write_text(report(notes), encoding="utf-8")
    if not (args.write or args.check):
        for name, row in notes.items():
            if args.all or row["status"] == "open":
                print(f"{row['status']:9} {row['kind']:18} {name}")
    for error in errors:
        print(error, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
