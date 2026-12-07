#!/usr/bin/env bash
# The only way Lean is run in this project: `lake`, guarded and slot-limited.
#
#   tools/lake.sh build [FTQCLean[.A.B] | FTQCSkel[.A.B]]...   build modules (writes outputs)
#   tools/lake.sh lean PATH/File.lean [-- LEAN_ARGS]          check one file with the package
#                                                              options (builds its imports)
#   tools/lake.sh env lean PATH/File.lean                     run a scratch file (no package
#                                                              options, no linters)
#
# The script changes directory to the root of the tree it lives in, so it can be called by
# absolute path from anywhere; relative file arguments are relative to that root. The gate
# scripts of one tree examine another by setting FTQC_TREE to the root of that other tree.
#
# What it guarantees:
#   1. Only `build`, `lean` and `env lean` are passed on. `update`, `clean`, `exe`, `cache`
#      and every other subcommand are refused, and so are the options that change
#      configuration (`--update`, `-R`, `-K`, `--packages`, `--dir`, `--file`, `--old`,
#      `--rehash`, `--no-cache`, `--try-cache`). Build targets must be modules of this
#      project.
#   2. In a snapshot tree (one made by tools/new_tree.sh) the three files that decide
#      whether dependencies are rebuilt (lean-toolchain, lake-manifest.json, lakefile.toml)
#      must be byte-identical to the ones recorded at creation.
#   3. The command runs in a private mount namespace in which the shared packages directory
#      is read-only. A rebuild of Mathlib, whatever its cause, fails at its first write and
#      cannot damage the shared build outputs. If the machine does not allow this
#      (`unshare -m` fails) the command still runs, with guarantees 1 and 2 only, and says so
#      once per tree. Set FTQC_NS=require to refuse instead, FTQC_NS=off to skip the
#      namespace.
#   4. The command holds one machine-wide slot (tools/slot.sh).
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
ROOT="${FTQC_TREE:-$HERE}"
[ -f "$ROOT/lakefile.toml" ] || { echo "lake.sh: $ROOT is not a tree of this project" >&2; exit 2; }
cd "$ROOT"
ROOT="$(pwd -P)"

die() { echo "lake.sh: $*" >&2; exit 2; }

[ "$#" -ge 1 ] || die "usage: lake.sh (build|lean|env lean) ..."

# ---- 1. the command line -----------------------------------------------------------------
cmd=""
past_dashdash=0
env_lean_seen=0
for a in "$@"; do
  if [ "$past_dashdash" -eq 1 ]; then continue; fi
  if [ "$cmd" = "env" ] && [ "$env_lean_seen" -eq 0 ]; then
    [ "$a" = "lean" ] || die "refused: only \`env lean FILE\` is allowed after \`env\`"
    env_lean_seen=1
    continue
  fi
  if [ "$cmd" = "env" ]; then continue; fi       # arguments of `lean`
  case "$a" in
    --) [ "$cmd" = "lean" ] || die "refused: \`--\` is only meaningful after \`lean FILE\`"
        past_dashdash=1 ;;
    -q|--quiet|-v|--verbose|--wfail|--iofail|--no-build|--ansi|--no-ansi|--fail-fast) ;;
    --log-level=*|--fail-level=*) ;;
    -*) die "refused: option $a (configuration and cache options are not available here)" ;;
    *)
      if [ -z "$cmd" ]; then
        case "$a" in
          build|lean|env) cmd="$a" ;;
          *) die "refused: \`lake $a\` (allowed: build, lean, env lean)" ;;
        esac
      elif [ "$cmd" = "build" ]; then
        if ! printf '%s\n' "$a" | grep -Eq '^(FTQCLean|FTQCSkel)(\.[A-Za-z0-9_]+)*$'; then
          die "refused: build target $a (targets are modules FTQCLean.* or FTQCSkel.*)"
        fi
      fi ;;
  esac
done
[ -n "$cmd" ] || die "no subcommand (allowed: build, lean, env lean)"
if [ "$cmd" = "env" ] && [ "$env_lean_seen" -eq 0 ]; then
  die "refused: \`env\` without \`lean\`"
fi

# ---- 2. configuration unchanged since the tree was made ----------------------------------
if [ -f .ftqc/config.sha256 ]; then
  if ! sha256sum --check --quiet .ftqc/config.sha256 >/dev/null 2>&1; then
    die "lean-toolchain, lake-manifest.json or lakefile.toml differs from the state" \
        "recorded when this tree was made; restore them (dependencies must never be rebuilt)"
  fi
fi
PKG="$(readlink -f .lake/packages 2>/dev/null || true)"
[ -n "$PKG" ] && [ -d "$PKG" ] || die "no .lake/packages in $ROOT"
[ -f "$PKG/mathlib/.lake/build/lib/lean/Mathlib.olean" ] || \
  die "the prebuilt Mathlib is missing under $PKG; do not build: tell the integrator"

# ---- 3 and 4. slot, then private namespace with read-only packages ------------------------
NS="${FTQC_NS:-auto}"
if [ "$NS" != "off" ]; then
  if unshare -m true 2>/dev/null; then
    exec "$HERE/tools/slot.sh" unshare -m bash -c '
      set -e
      mount --bind "$1" "$1"
      mount -o remount,ro,bind "$1"
      shift
      exec lake "$@"' lake-ns "$PKG" "$@"
  fi
  [ "$NS" != "require" ] || die "unshare -m is not permitted here and FTQC_NS=require"
  if [ ! -e .ftqc/ns-warned ] && [ -d .ftqc ]; then
    echo "lake.sh: note: no private mount namespace on this machine;" \
         "the shared packages are protected by the command guard only" >&2
    : > .ftqc/ns-warned
  fi
fi
exec "$HERE/tools/slot.sh" lake "$@"
