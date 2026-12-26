#!/usr/bin/env bash
# Regenerate FTQCLean.lean: one import per module of the library, sorted.
# Optional arguments are directory prefixes (e.g. FTQCLean/FT/Tower/Concrete) whose modules are
# left out of the root, for work in progress; the comment block above the first import is kept.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
head -n "$(grep -n -m1 '^import' FTQCLean.lean | cut -d: -f1)" FTQCLean.lean | sed '$d' > FTQCLean.lean.tmp
find FTQCLean -name '*.lean' | LC_ALL=C sort | while read -r f; do
  skip=0
  for d in "$@"; do case "$f" in "$d"/*) skip=1 ;; esac; done
  [ "$skip" -eq 0 ] && printf 'import %s\n' "$(echo "${f%.lean}" | tr / .)"
done >> FTQCLean.lean.tmp
mv FTQCLean.lean.tmp FTQCLean.lean
