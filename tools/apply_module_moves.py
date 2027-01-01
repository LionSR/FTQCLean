#!/usr/bin/env python3
"""Carry a branch written against the old layout to the layout of 2027-01-01.

`tools/module_moves.tsv` lists the moved files, old path and new path. This script reads a patch
against the old layout on standard input and writes it for the new layout: file paths, imports and
references to modules in the text. Declaration names did not change.

    BASE=$(git merge-base my-branch OLD_MAIN)
    git diff --binary $BASE my-branch -- . ':!FTQCLean.lean' > old.patch
    git switch -c my-branch-moved NEW_MAIN
    python3 tools/apply_module_moves.py < old.patch | git apply --reject --index
    tools/gen_root.sh

`git apply` writes the hunks that do not fit to `*.rej`. A new file keeps its directory; put it in
the directory of its subject. `OLD_MAIN` is the last commit of main before the change.
"""
import re
import sys
from pathlib import Path

MODULE, PATH = {}, {}
for line in (Path(__file__).parent / 'module_moves.tsv').read_text().splitlines():
    if line.startswith('#'):
        continue
    old, new = line.split('\t')
    if old.startswith('FTQCLean/'):
        MODULE[old[9:-5]] = new[9:-5]
    else:
        PATH[old] = new
DOTTED = {a.replace('/', '.'): b.replace('/', '.') for a, b in MODULE.items()}


def dotted(m):
    """`FTQCLean.A.B`, possibly followed by declaration components or a full stop."""
    word, tail = m.group(1), ''
    while word:
        if word in DOTTED:
            return 'FTQCLean.' + DOTTED[word] + tail
        word, dot, last = word.rpartition('.')
        if not dot or last not in ('', 'lean'):
            return m.group(0)
        tail = '.' + last + tail
    return m.group(0)


def rewrite(text):
    text = re.sub(r"\bFTQCLean\.([A-Z][A-Za-z0-9_'.]*)", dotted, text)
    text = re.sub(
        r'(?<![A-Za-z0-9_])((?:\.\./)*(?:FTQCLean/)?)([A-Z]\w*(?:/[A-Z]\w*)+)(?![\w/*{])',
        lambda m: m.group(1) + MODULE.get(m.group(2), m.group(2)), text, flags=re.A)
    return re.sub(r'\b(?:docs|tests)/[\w./-]*[\w]', document, text, flags=re.A)


def document(m):
    path, rest = m.group(0), ''
    while path:
        if path in PATH:
            return PATH[path] + rest
        path, slash, last = path.rpartition('/')
        rest = slash + last + rest
    return m.group(0)


if __name__ == '__main__':
    if sys.stdin.isatty():
        sys.exit(__doc__)
    data = sys.stdin.buffer.read().decode('utf-8', 'surrogateescape')
    sys.stdout.buffer.write(rewrite(data).encode('utf-8', 'surrogateescape'))
