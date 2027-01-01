#!/usr/bin/env python3
"""List the Error Correction Zoo relations between codes that both have a Lean counterpart.

Usage:
    python3 -I tools/eczoo_relations.py ZOO_DATA_DIR [--check]

ZOO_DATA_DIR is a checkout of https://github.com/errorcorrectionzoo/eczoo_data (the directory
that contains `codes/`). The checkout is read as data only: of each entry, only the `code_id:`
line and the `code_id:` lines of the `relations:` block (under `parents:` and `cousins:`) are
read with regular expressions; no prose (`detail:`) is read or printed, and nothing in the
checkout is executed.

An edge is printed when both endpoints are `code_id`s of docs/eczoo/eczoo_links.yml:
    child -> parent   (kind parent: the child entry lists the parent under `parents:`)
    a -- b            (kind cousin: one entry lists the other under `cousins:`; a cousin pair
                       listed by both entries is printed once, with a <= b)

With --check the edges are compared with docs/eczoo/eczoo_relations.yml: every edge must have a
record there (matched on child, parent and kind) and every record must be an edge.

Only the Python standard library is needed (the link map is read with the parser of
tools/eczoo_check.py when PyYAML is missing).
"""

from __future__ import annotations

import argparse
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))

from eczoo_check import load_links  # noqa: E402

LINKS = os.path.join(ROOT, "docs", "eczoo", "eczoo_links.yml")
RELATIONS = os.path.join(ROOT, "docs", "eczoo", "eczoo_relations.yml")

ID = re.compile(r"^\s*-\s*code_id:\s*['\"]?([^'\"\s#]+)")


def zoo_relations(zoo_dir: str):
    """`code_id -> (parents, cousins)` for every Zoo entry; commented-out lines are skipped."""
    codes = os.path.join(zoo_dir, "codes")
    if not os.path.isdir(codes):
        sys.exit(f"error: {codes} is not a directory (expected a checkout of eczoo_data)")
    out = {}
    for dirpath, _, names in os.walk(codes):
        for name in sorted(names):
            if not name.endswith((".yml", ".yaml")):
                continue
            path = os.path.join(dirpath, name)
            lines = open(path, encoding="utf-8", errors="replace").read().splitlines()
            cid = None
            for line in lines:
                m = re.match(r"^code_id:\s*['\"]?([^'\"\s#]+)", line)
                if m:
                    cid = m.group(1)
                    break
            if cid is None:
                continue
            parents, cousins = [], []
            section, in_rel = None, False
            for line in lines:
                if line.lstrip().startswith("#"):
                    continue
                if re.match(r"^relations:\s*$", line):
                    in_rel = True
                    continue
                if in_rel and re.match(r"^\S", line):
                    in_rel = False
                if not in_rel:
                    continue
                m = re.match(r"^  (\w+):\s*$", line)
                if m:
                    section = m.group(1)
                    continue
                m = ID.match(line)
                if m and section == "parents":
                    parents.append(m.group(1))
                elif m and section == "cousins":
                    cousins.append(m.group(1))
            out[cid] = (parents, cousins)
    return out


def edges(zoo_dir: str):
    linked = {rec["code_id"] for rec in load_links(LINKS)}
    rel = zoo_relations(zoo_dir)
    result = []
    seen_cousins = set()
    for cid in sorted(rel):
        if cid not in linked:
            continue
        parents, cousins = rel[cid]
        for p in parents:
            if p in linked and p != cid:
                result.append((cid, p, "parent"))
        for c in cousins:
            if c in linked and c != cid:
                key = tuple(sorted((cid, c)))
                if key not in seen_cousins:
                    seen_cousins.add(key)
                    result.append((key[0], key[1], "cousin"))
    return sorted(set(result), key=lambda e: (e[2] != "parent", e[0], e[1]))


def recorded():
    import json  # noqa: F401  (standard library; keeps the reader below dependency-free)

    text = open(RELATIONS, encoding="utf-8").read()
    out, cur = [], {}
    for line in text.splitlines():
        m = re.match(r"^- child:\s*(\S+)", line)
        if m:
            if cur:
                out.append(cur)
            cur = {"child": m.group(1)}
            continue
        m = re.match(r"^  (parent|kind|status):\s*(\S+)", line)
        if m and cur:
            cur[m.group(1)] = m.group(2)
    if cur:
        out.append(cur)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("zoo_dir")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    es = edges(args.zoo_dir)
    for child, parent, kind in es:
        arrow = "->" if kind == "parent" else "--"
        print(f"{child} {arrow} {parent}")
    print(f"# {sum(e[2] == 'parent' for e in es)} parent edges, "
          f"{sum(e[2] == 'cousin' for e in es)} cousin edges")
    if args.check:
        recs = recorded()
        have = {(r["child"], r.get("parent"), r.get("kind")) for r in recs}
        want = set(es)
        bad = False
        for e in sorted(want - have):
            print(f"missing record: {e}")
            bad = True
        for e in sorted(have - want):
            print(f"record is not a Zoo edge: {e}")
            bad = True
        counts = {}
        for r in recs:
            counts[r.get("status")] = counts.get(r.get("status"), 0) + 1
        print("# status counts:", ", ".join(f"{k}: {v}" for k, v in sorted(counts.items())))
        sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
