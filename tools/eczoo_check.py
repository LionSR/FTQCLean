#!/usr/bin/env python3
"""Check docs/eczoo_links.yml against an Error Correction Zoo data checkout and the Lean sources.

Usage:
    python3 tools/eczoo_check.py ZOO_DATA_DIR [--write-md]

ZOO_DATA_DIR is a checkout of https://github.com/errorcorrectionzoo/eczoo_data (the directory
that contains `codes/`). The checkout is read as data only: the `code_id:` and `name:` lines of
its YAML files are matched with regular expressions; nothing in it is executed.

Checks:
  (a) every `code_id` of the link map is the `code_id` of a Zoo entry, and so is every id of
      the list of Zoo entries without a Lean counterpart (UNLINKED below);
  (b) every Lean name of the map (the `lean` lists and the `by` lists of `proved`) is declared
      in the sources `FTQCLean/**/*.lean`, and the first `lean` name, the code definition, is
      declared in the file given by `file`;
  (c) every `file` exists;
  and, for consistency of the docstring links:
  (d) `relation` is one of same, instance, family, special-case, generalization, and
      `docstring` is `edited` or `pending`;
  (e) a record marked `docstring: edited` has the line
      `Error Correction Zoo: <https://errorcorrectionzoo.org/c/<code_id>>` in the docstring of its
      code definition, and every such line in the docstring (`/--`) of a definition belongs to
      an `edited` record (links in module docstrings and on theorems are not code links and
      are not checked).

With --write-md the readable table docs/eczoo.md is regenerated from the map (only the Zoo
`code_id`, entry name and URL are used from the Zoo).

Only the Python standard library is needed; PyYAML is used for the link map when installed,
and a parser of the subset of YAML that the map uses is the fallback.
"""

from __future__ import annotations

import argparse
import collections
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LINKS = os.path.join(ROOT, "docs", "eczoo_links.yml")
MD = os.path.join(ROOT, "docs", "eczoo.md")
SRC = os.path.join(ROOT, "FTQCLean")
URL = "https://errorcorrectionzoo.org/c/"
RELATIONS = ["same", "equivalent", "instance", "family", "special-case", "generalization"]
DOCSTRING = ["edited", "pending"]

# Zoo entries closely tied to the sources this library follows (Gottesman's book, Trivedi's
# notes, DKLP, Breuckmann-Eberhardt, AGP, the Lukin-group papers, magic states and lattice
# surgery) that have no Lean counterpart yet. Ids only; checked against the Zoo checkout.
UNLINKED = [
    ("stab_8_3_3", "Gottesman's [[8,3,3]] code (Gottesman, Ch. 3 and 5)"),
    ("quantum_hamming", "Gottesman codes [[2^r, 2^r-r-2, 3]]"),
    ("stab_6_1_3", "six-qubit [[6,1,3]] code"),
    ("qubit_golay", "quantum Golay code [[23,1,7]]"),
    ("golay", "classical Golay code [23,12,7]"),
    ("extended_golay", "extended Golay code [24,12,8]"),
    ("bch", "classical BCH codes (Gottesman, Ch. 4)"),
    ("quantum_bch", "quantum BCH codes"),
    ("concatenated_steane", "concatenated Steane code (AGP, Steane towers)"),
    ("surface-17", "surface-17 layout of the distance-3 rotated code"),
    ("stab_5_1_2", "[[5,1,2]] rotated surface code"),
    ("3d_bacon_shor", "3D Bacon-Shor code"),
    ("subsystem_color", "subsystem color codes"),
    ("488_color", "square-octagon 4.8.8 color code family"),
    ("haah_cubic", "Haah's cubic code (Breuckmann-Eberhardt, fracton examples)"),
    ("good_qldpc", "good quantum LDPC codes (Breuckmann-Eberhardt, Section 4)"),
    ("expander_lifted_product", "asymptotically good expander lifted-product codes"),
    ("homological_product", "homological product codes"),
    ("generalized_bicycle", "generalized bicycle codes"),
    ("two_dimensional_hyperbolic_surface", "2D hyperbolic surface code families"),
    ("stellated_dodecahedron_css", "Bring code [[30,8,3]]"),
    ("twist_defect_surface", "twist-defect surface codes (lattice surgery and code deformation)"),
    ("yoked_surface", "yoked surface codes"),
    ("floquet_color", "Floquet color code"),
    ("gkp", "GKP code (Gottesman, bosonic chapters)"),
    ("cat_concatenated", "concatenated cat codes"),
]


# ---------------------------------------------------------------------------------------------
# A parser of the YAML subset used by docs/eczoo_links.yml (fallback when PyYAML is missing).
# ---------------------------------------------------------------------------------------------


def _strip_comment(line: str) -> str:
    out, quote = [], None
    for i, ch in enumerate(line):
        if quote:
            out.append(ch)
            if ch == quote:
                quote = None
        elif ch in "\"'":
            quote = ch
            out.append(ch)
        elif ch == "#" and (i == 0 or line[i - 1] in " \t"):
            break
        else:
            out.append(ch)
    return "".join(out).rstrip()


def _scalar(text: str):
    text = text.strip()
    if len(text) >= 2 and text[0] == text[-1] and text[0] in "\"'":
        return text[1:-1]
    if text.startswith("[") and text.endswith("]"):
        inner = text[1:-1].strip()
        return [_scalar(x) for x in _split_flow(inner)] if inner else []
    return text


def _split_flow(text: str):
    parts, depth, quote, cur = [], 0, None, []
    for ch in text:
        if quote:
            cur.append(ch)
            if ch == quote:
                quote = None
            continue
        if ch in "\"'":
            quote = ch
        elif ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
            continue
        cur.append(ch)
    if "".join(cur).strip():
        parts.append("".join(cur))
    return parts


def _logical_lines(text: str):
    """Comment-free lines, with flow lists that span several lines joined into one."""
    lines, buf = [], None
    for raw in text.splitlines():
        line = _strip_comment(raw)
        if not line.strip():
            continue
        if buf is not None:
            buf += " " + line.strip()
            if buf.count("[") == buf.count("]"):
                lines.append(buf)
                buf = None
            continue
        if line.count("[") > line.count("]"):
            buf = line
            continue
        lines.append(line)
    if buf is not None:
        raise ValueError("unterminated flow list")
    return lines


def parse_subset(text: str):
    lines = _logical_lines(text)
    pos = 0

    def indent(line):
        return len(line) - len(line.lstrip(" "))

    def parse_block(ind):
        nonlocal pos
        line = lines[pos]
        if line.lstrip().startswith("- ") or line.strip() == "-":
            return parse_list(ind)
        return parse_map(ind)

    def parse_list(ind):
        nonlocal pos
        out = []
        while pos < len(lines) and indent(lines[pos]) == ind and lines[pos].lstrip().startswith("-"):
            rest = lines[pos].lstrip()[1:].strip()
            if ":" in rest and not rest.startswith(("[", "\"", "'")):
                # a mapping that starts on the dash line
                lines[pos] = " " * (ind + 2) + rest
                out.append(parse_map(ind + 2))
            else:
                out.append(_scalar(rest))
                pos += 1
        return out

    def parse_map(ind):
        nonlocal pos
        out = {}
        while pos < len(lines) and indent(lines[pos]) == ind and not lines[pos].lstrip().startswith("- "):
            key, _, rest = lines[pos].strip().partition(":")
            pos += 1
            if rest.strip():
                out[key.strip()] = _scalar(rest)
            elif pos < len(lines) and indent(lines[pos]) > ind:
                out[key.strip()] = parse_block(indent(lines[pos]))
            elif pos < len(lines) and indent(lines[pos]) == ind and lines[pos].lstrip().startswith("- "):
                out[key.strip()] = parse_list(ind)
            else:
                out[key.strip()] = None
        return out

    return parse_block(0)


def load_links(path: str):
    text = open(path, encoding="utf-8").read()
    try:
        import yaml  # type: ignore

        data = yaml.safe_load(text)
    except ImportError:
        data = parse_subset(text)
    return data["links"]


# ---------------------------------------------------------------------------------------------
# The Zoo checkout and the Lean sources.
# ---------------------------------------------------------------------------------------------


def zoo_entries(zoo_dir: str):
    """`code_id -> name` for every entry of the Zoo checkout (regular expressions only)."""
    codes = os.path.join(zoo_dir, "codes")
    if not os.path.isdir(codes):
        sys.exit(f"error: {codes} is not a directory (expected a checkout of eczoo_data)")
    out = {}
    for dirpath, _, names in os.walk(codes):
        for name in names:
            if not name.endswith((".yml", ".yaml")):
                continue
            text = open(os.path.join(dirpath, name), encoding="utf-8", errors="replace").read()
            m = re.search(r"^code_id:\s*['\"]?([^'\"\s#]+)", text, re.M)
            if not m:
                continue
            n = re.search(r"^name:\s*(['\"])(.*?)\1\s*$", text, re.M)
            if not n:
                n2 = re.search(r"^name:\s*(.+?)\s*$", text, re.M)
                title = n2.group(1) if n2 else m.group(1)
            else:
                title = n.group(2).replace("''", "'")
            out[m.group(1)] = title
    return out


DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial|scoped)\s+)*"
    r"(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque|irreducible_def)\s+"
    r"([^\s:({\[]+)"
)


def lean_declarations(src: str):
    """`name -> set of files` for the declarations of the sources, with namespaces resolved."""
    decls = collections.defaultdict(set)
    for dirpath, _, names in os.walk(src):
        for name in names:
            if not name.endswith(".lean"):
                continue
            path = os.path.join(dirpath, name)
            rel = os.path.relpath(path, ROOT)
            stack = []
            for line in open(path, encoding="utf-8"):
                s = line.rstrip()
                m = re.match(r"^namespace\s+(\S+)", s)
                if m:
                    stack.append(("n", m.group(1)))
                    continue
                if re.match(r"^(?:noncomputable\s+)?section\b", s):
                    stack.append(("s", None))
                    continue
                if re.match(r"^end(?:\s+\S+)?\s*$", s):
                    if stack:
                        stack.pop()
                    continue
                m = DECL.match(s)
                if not m:
                    continue
                dname = m.group(1)
                if dname.startswith("_root_."):
                    full = dname[len("_root_."):]
                else:
                    ns = ".".join(x[1] for x in stack if x[0] == "n")
                    full = f"{ns}.{dname}" if ns else dname
                decls[full].add(rel)
    return decls


def docstring_links(src: str):
    """`(file, code_id, declaration)` for every Zoo link line in the docstring of a definition.

    Links in module docstrings (`/-!`) and in docstrings of theorems are skipped."""
    pat = re.compile(r"Error Correction Zoo: <" + re.escape(URL) + r"([^>]+)>")
    kind = re.compile(r"(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque|"
                      r"irreducible_def)\s")
    out = []
    for dirpath, _, names in os.walk(src):
        for name in names:
            if not name.endswith(".lean"):
                continue
            path = os.path.join(dirpath, name)
            rel = os.path.relpath(path, ROOT)
            lines = open(path, encoding="utf-8").read().splitlines()
            for i, line in enumerate(lines):
                m = pat.search(line)
                if not m:
                    continue
                opener = next((lines[j] for j in range(i, -1, -1)
                               if "/--" in lines[j] or "/-!" in lines[j]), "")
                if "/--" not in opener:
                    continue
                decl = None
                for j in range(i, min(i + 40, len(lines))):
                    d = DECL.match(lines[j])
                    if d:
                        k = kind.search(lines[j])
                        if k and k.group(0).strip() in ("theorem", "lemma"):
                            decl = "theorem"
                        else:
                            decl = d.group(1)
                        break
                if decl == "theorem":
                    continue
                out.append((rel, m.group(1), decl))
    return out


def names_of(rec):
    names = list(rec.get("lean") or [])
    for item in rec.get("proved") or []:
        names.extend(item.get("by") or [])
    return names


# ---------------------------------------------------------------------------------------------
# Checks.
# ---------------------------------------------------------------------------------------------


def check(links, zoo, decls):
    errors = []
    for i, rec in enumerate(links):
        tag = f"record {i + 1} ({rec.get('code_id')}, {(rec.get('lean') or ['?'])[0]})"
        cid = rec.get("code_id")
        if cid not in zoo:
            errors.append(f"{tag}: code_id {cid!r} is not a Zoo entry")
        if rec.get("relation") not in RELATIONS:
            errors.append(f"{tag}: relation {rec.get('relation')!r} not in {RELATIONS}")
        if rec.get("docstring") not in DOCSTRING:
            errors.append(f"{tag}: docstring {rec.get('docstring')!r} not in {DOCSTRING}")
        f = rec.get("file")
        if not f or not os.path.isfile(os.path.join(ROOT, f)):
            errors.append(f"{tag}: file {f!r} does not exist")
        lean = rec.get("lean") or []
        if not lean:
            errors.append(f"{tag}: no Lean names")
        for n in names_of(rec):
            if n not in decls:
                errors.append(f"{tag}: Lean name {n!r} is not declared in the sources")
        if lean and lean[0] in decls and f and f not in decls[lean[0]]:
            errors.append(f"{tag}: {lean[0]} is not declared in {f} (found in "
                          f"{', '.join(sorted(decls[lean[0]]))})")
    for cid, _ in UNLINKED:
        if cid not in zoo:
            errors.append(f"unlinked list: code_id {cid!r} is not a Zoo entry")
        if any(r.get("code_id") == cid for r in links):
            errors.append(f"unlinked list: {cid!r} is linked in the map")
    # (e) docstring links
    found = docstring_links(SRC)
    edited = {}
    for rec in links:
        if rec.get("docstring") == "edited":
            short = rec["lean"][0].rsplit(".", 1)[-1]
            edited.setdefault((rec["file"], rec["code_id"]), set()).add(short)
    seen = set()
    for rel, cid, decl in found:
        key = (rel, cid)
        if key not in edited:
            errors.append(f"{rel}: docstring links {cid!r}, but no record marks it edited")
            continue
        short = (decl or "").rsplit(".", 1)[-1]
        if short not in edited[key]:
            errors.append(f"{rel}: the {cid!r} link precedes {decl!r}, not {sorted(edited[key])}")
        seen.add((rel, cid, short))
    for (rel, cid), shorts in edited.items():
        for short in shorts:
            if (rel, cid, short) not in seen:
                errors.append(f"{rel}: record marked edited, but the docstring of {short} has no "
                              f"line for {cid!r}")
    return errors


# ---------------------------------------------------------------------------------------------
# docs/eczoo.md
# ---------------------------------------------------------------------------------------------


def plain(name: str) -> str:
    """The Zoo entry name with its inline-math delimiters removed."""
    s = name.replace("\\(", "").replace("\\)", "")
    s = re.sub(r"\\mathbb\{(\w)\}", r"\1", s)
    s = s.replace("\\&", "&").replace("\\leq", "<=").replace("\\", "")
    return s.replace("|", "\\|").replace("_", "\\_")


PARAM = re.compile(r"(\[\[|\(\(|\[)\s*([0-9]+)\s*,\s*([0-9]+)\s*(?:,\s*([0-9]+)\s*)?"
                   r"(?:,\s*([0-9]+)\s*)?(?:;\s*([0-9]+)\s*)?(\]\]|\)\)|\])")


def numeric_params(name: str):
    m = PARAM.search(plain(name))
    if not m:
        return None
    nums = tuple(int(x) for x in m.groups()[1:6] if x is not None)
    return m.group(1), nums


def write_md(links, zoo):
    out = []
    w = out.append
    w("# FTQCLean and the Error Correction Zoo")
    w("")
    w("This file is generated from `docs/eczoo_links.yml` by")
    w("`python3 tools/eczoo_check.py <eczoo_data checkout> --write-md`; edit the YAML, not this")
    w("file. It links the code definitions of the library to entries of Victor V. Albert's")
    w("[Error Correction Zoo](https://errorcorrectionzoo.org). Only the Zoo identifier, the entry")
    w("name and its URL are used here; the Zoo text itself is licensed CC BY-SA and is not copied.")
    w("")
    w("Relation of the Lean definition to the Zoo entry: **same** (the same code), **equivalent**")
    w("(a different presentation, proved equivalent to the Zoo code by an explicit Clifford map),")
    w("**instance** (one member of the Zoo family), **family** (the Lean family is the Zoo family),")
    w("**special-case** (a proper subfamily), **generalization** (the Lean family contains the Zoo")
    w("code or family).")
    w("*Docstring* says whether the docstring of the Lean definition carries the Zoo link already")
    w("(`edited`) or not yet (`pending`: the file is shared with ongoing work or imported by many")
    w("modules).")
    w("")
    counts = collections.Counter(r["relation"] for r in links)
    w(f"{len(links)} links to {len({r['code_id'] for r in links})} Zoo entries: "
      + ", ".join(f"{counts[k]} {k}" for k in RELATIONS) + ".")
    w("")
    w("## Linked entries")
    groups = collections.OrderedDict()
    for rec in links:
        groups.setdefault(rec["group"], []).append(rec)
    for g, recs in groups.items():
        w("")
        w(f"### {g}")
        w("")
        w("| Zoo entry | Relation | Lean definition | Proved (theorems) | Docstring |")
        w("|---|---|---|---|---|")
        for rec in recs:
            cid = rec["code_id"]
            entry = f"[{plain(zoo.get(cid, cid))}]({URL}{cid}) (`{cid}`)"
            lean = f"`{rec['lean'][0]}`<br>{rec['file'].replace('FTQCLean/', '', 1)}"
            proved = "<br>".join(
                f"{p['what']}: " + ", ".join(f"`{n}`" for n in p.get("by") or [])
                for p in rec.get("proved") or []) or "definition only"
            w(f"| {entry} | {rec['relation']} | {lean} | {proved.replace('|', '\\|')} | "
              f"{rec['docstring']} |")
    w("")
    w("## Zoo entries without a Lean counterpart yet")
    w("")
    w("Entries closely tied to the sources this library follows that no Lean definition")
    w("formalizes yet (a short selection, not the whole Zoo):")
    w("")
    for cid, why in UNLINKED:
        w(f"* [`{cid}`]({URL}{cid}): {why}.")
    w("")
    w("## Parameter cross-check")
    w("")
    w("Parameters stated in the Zoo entry name, compared with the parameters the Lean theorems")
    w("state (`params` in the YAML; `[[n,k,d]]`, `[[n,k,g,d]]` for subsystem codes, `[n,k,d]`")
    w("classical, `((n,K,d))` non-additive, `[[n,k,d;c]]` entanglement-assisted).")
    w("")
    w("| Zoo entry | Zoo name parameters | Lean parameters | Verdict |")
    w("|---|---|---|---|")
    done = set()
    for rec in links:
        cid = rec["code_id"]
        np = numeric_params(zoo.get(cid, ""))
        if np is None or (cid, rec["lean"][0]) in done:
            continue
        done.add((cid, rec["lean"][0]))
        zoo_s = PARAM.search(plain(zoo[cid])).group(0).replace("\\_", "_")
        lean_p = rec.get("params")
        if lean_p:
            ln = tuple(int(x) for x in re.findall(r"[0-9]+", lean_p))
            verdict = "agree" if ln == np[1] else "**disagree**"
        else:
            lean_p = "see note"
            verdict = rec.get("crosscheck_verdict", "partial")
        note = rec.get("crosscheck")
        if note:
            verdict += f": {note}"
        w(f"| `{cid}` ({rec['lean'][0]}) | {zoo_s} | {lean_p} | {verdict} |")
    w("")
    notes = [r for r in links if r.get("crosscheck") and numeric_params(zoo.get(r["code_id"], ""))
             is None]
    if notes:
        w("Entries whose Zoo name gives symbolic parameters, or none:")
        w("")
        for rec in notes:
            w(f"* `{rec['code_id']}` ({rec['lean'][0]}): {rec['crosscheck']}")
        w("")
    thr = [r for r in links if r.get("threshold_zoo")]
    w("### Thresholds")
    w("")
    w("| Zoo entry | Zoo value | Lean statement | Verdict |")
    w("|---|---|---|---|")
    for rec in thr:
        w(f"| `{rec['code_id']}` | {rec['threshold_zoo']} | {rec['threshold']} | "
          f"{rec.get('threshold_verdict', '')} |")
    w("")
    open(MD, "w", encoding="utf-8").write("\n".join(out))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("zoo", help="path of an eczoo_data checkout (the directory holding codes/)")
    ap.add_argument("--write-md", action="store_true", help="regenerate docs/eczoo.md")
    args = ap.parse_args()
    links = load_links(LINKS)
    for extra in ("eczoo_small.yml", "eczoo_families.yml"):
        path = os.path.join(ROOT, "docs", extra)
        if os.path.exists(path):
            links += load_links(path)
    zoo = zoo_entries(args.zoo)
    decls = lean_declarations(SRC)
    errors = check(links, zoo, decls)
    for e in errors:
        print("error:", e)
    counts = collections.Counter(r["relation"] for r in links)
    print(f"{len(links)} links, {len({r['code_id'] for r in links})} Zoo entries, "
          f"{len(zoo)} entries in the checkout; "
          + ", ".join(f"{k}: {counts[k]}" for k in RELATIONS) + "; docstrings "
          + ", ".join(f"{k}: {sum(r.get('docstring') == k for r in links)}" for k in DOCSTRING))
    if args.write_md:
        write_md(links, zoo)
        print(f"wrote {os.path.relpath(MD, ROOT)}")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
