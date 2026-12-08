#!/usr/bin/env bash
# Regenerate FTQCLean.lean: one import per module of the library, sorted.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
head -n "$(grep -n -m1 '^import' FTQCLean.lean | cut -d: -f1)" FTQCLean.lean | sed '$d' > FTQCLean.lean.tmp
find FTQCLean -name '*.lean' | LC_ALL=C sort | sed 's|\.lean$||; s|/|.|g; s|^|import |' >> FTQCLean.lean.tmp
mv FTQCLean.lean.tmp FTQCLean.lean
