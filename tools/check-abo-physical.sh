#!/usr/bin/env bash
# Build the whole Aharonov–Ben-Or subtree and check the integration at one revision.
set -euo pipefail
cd "$(dirname "$0")/.."

mode=${1:---direct}
case "$mode" in
  --direct|--all|--audit) ;;
  *) printf >&2 'usage: %s [--direct|--all|--audit]\n' "$0"; exit 2 ;;
esac

revision=$(git rev-parse HEAD)
printf 'Aharonov–Ben-Or verification at %s (%s)\n' "$revision" "$mode"
if [[ -n $(git status --short --untracked-files=normal) ]]; then
  echo 'Working tree has local changes.'
fi

modules=()
while IFS= read -r path; do
  module=${path%.lean}
  modules+=("${module//\//.}")
done < <(find FTQCLean/FT/AharonovBenOr -name '*.lean' | LC_ALL=C sort)
tools/lake.sh build "${modules[@]}"
printf 'Built %d modules.\n' "${#modules[@]}"

strict=(-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false
  -Dlinter.mathlibStandardSet=true -DmaxSynthPendingDepth=3)
audit=tests/AharonovBenOr/PhysicalAudit.lean
tools/lake.sh env lean "${strict[@]}" "$audit"
printf 'Checked standard axioms for %s declarations.\n' "$(grep -c '^    ``' "$audit")"
if [[ "$mode" == --audit ]]; then
  exit 0
fi

passed=1
skipped=0
failed=()
for path in tests/AharonovBenOr/*.lean; do
  [[ "$path" != "$audit" ]] || continue
  # The normal test runner supplies settings for each standalone test.
  # The root must already be built when --all is selected.
  runner=(tools/lake.sh lean)
  if grep -q '^import FTQCLean$' "$path"; then
    if [[ "$mode" == --direct ]]; then
      skipped=$((skipped + 1))
      continue
    fi
    runner=(tools/lake.sh env lean)
  fi
  if "${runner[@]}" "$path"; then
    passed=$((passed + 1))
    printf 'PASS %s\n' "$path"
  else
    failed+=("$path")
  fi
done

if [[ "$mode" == --all ]]; then
  # Includes the actual root import and all tests that depend on it.
  # A clean checkout needs the ordinary full build first.
  tools/lake.sh env lean FTQCLean.lean || failed+=(FTQCLean.lean)
fi
printf 'Passed %d tests, skipped %d root-dependent tests.\n' "$passed" "$skipped"
if (( ${#failed[@]} )); then
  printf >&2 'Failed: %s\n' "${failed[@]}"
  exit 1
fi
if [[ "$(git rev-parse HEAD)" != "$revision" ]]; then
  echo >&2 'HEAD changed during verification.'
  exit 1
fi
