#!/usr/bin/env bash
# Create a private working tree: a snapshot of the sources of SOURCE (no .git inside), the
# shared dependency packages by symbolic link, and a copy of SOURCE's build outputs, so that
# nothing has to be rebuilt.
#
#   tools/new_tree.sh [--commit REV [--overlay PATH]...] [--unit KEY] [--verify] SOURCE TARGET
#
#   SOURCE          a built tree: the main tree, the base tree of a round, or another snapshot
#   TARGET          the directory to create; it must not exist
#   (default)       the sources are SOURCE's files as they are now, committed or not
#   --commit REV    the sources are commit REV of SOURCE's git repository
#   --overlay PATH  with --commit: afterwards replace PATH by SOURCE's present files
#                   (for example `--overlay skeleton` for a frontier that is not committed)
#   --unit KEY      record the unit this tree is for
#   --verify        after creation, check with `lake build --no-build` that the library
#                   needs no rebuild (2 s); use it for the base tree of a round
#
# The tree cannot cause a rebuild of the dependencies:
#   * lean-toolchain, lake-manifest.json and lakefile.toml are always SOURCE's present files;
#     with --commit, a commit whose versions differ is refused;
#   * the prebuilt Mathlib must exist in the shared packages, or nothing is created;
#   * their checksums are recorded, and tools/lake.sh refuses to run if they change;
#   * tools/lake.sh passes on only `build`, `lean`, `env lean` for modules of this project
#     and mounts the shared packages read-only for the command.
#
# Recorded in TARGET/.ftqc/: `tree` (source, packages, time, commit, unit), `config.sha256`,
# and `manifest.sha256`, the checksum of every source file at creation, from which the
# collection script tells exactly what a worker changed.
set -euo pipefail

die() { echo "new_tree: $*" >&2; exit 1; }

COMMIT=""; UNIT=""; VERIFY=0; OVERLAYS=()
while [ "$#" -gt 0 ]; do
  case "$1" in
    --commit)  [ "$#" -ge 2 ] || die "--commit needs a revision"; COMMIT="$2"; shift 2 ;;
    --overlay) [ "$#" -ge 2 ] || die "--overlay needs a path"; OVERLAYS+=("$2"); shift 2 ;;
    --unit)    [ "$#" -ge 2 ] || die "--unit needs a key"; UNIT="$2"; shift 2 ;;
    --verify)  VERIFY=1; shift ;;
    --)        shift; break ;;
    -*)        die "unknown option $1" ;;
    *)         break ;;
  esac
done
[ "$#" -eq 2 ] || die "usage: new_tree.sh [--commit REV [--overlay PATH]...] [--unit KEY] [--verify] SOURCE TARGET"
[ -d "$1" ] || die "no such source tree: $1"
SRC="$(cd "$1" && pwd -P)"
TARGET="$2"
[ ! -e "$TARGET" ] || die "$TARGET exists"
if [ "${#OVERLAYS[@]}" -gt 0 ] && [ -z "$COMMIT" ]; then
  die "--overlay is only meaningful with --commit"
fi

for f in lean-toolchain lake-manifest.json lakefile.toml; do
  [ -f "$SRC/$f" ] || die "$SRC is not a tree of this project ($f is missing)"
done
PKG="$(readlink -f "$SRC/.lake/packages" 2>/dev/null || true)"
[ -n "$PKG" ] && [ -d "$PKG" ] || die "$SRC has no .lake/packages"
[ -f "$PKG/mathlib/.lake/build/lib/lean/Mathlib.olean" ] || \
  die "the prebuilt Mathlib is missing under $PKG; nothing created"

# Everything below writes only inside TARGET; on any failure the partial tree is removed.
mkdir -p "$(dirname "$TARGET")"
mkdir "$TARGET"
TARGET="$(cd "$TARGET" && pwd -P)"
cleanup() { rc=$?; if [ "$rc" -ne 0 ]; then rm -rf -- "$TARGET"; fi; exit "$rc"; }
trap cleanup EXIT

EXCLUDES=(--exclude=./.git --exclude=./.lake --exclude=./.ftqc --exclude=./scratch
          --exclude=./build --exclude=.DS_Store)
if [ -n "$COMMIT" ]; then
  git -C "$SRC" rev-parse --verify --quiet "$COMMIT^{commit}" >/dev/null || \
    die "no commit $COMMIT in $SRC"
  git -C "$SRC" archive "$COMMIT" | tar -x -C "$TARGET"
  for f in lean-toolchain lake-manifest.json lakefile.toml; do
    cmp -s "$SRC/$f" "$TARGET/$f" || \
      die "$f of commit $COMMIT differs from the one in $SRC, whose build outputs would" \
          "be copied; bring $SRC to that configuration first"
  done
  for p in "${OVERLAYS[@]}"; do
    case "$p" in /*|*..*) die "--overlay takes a path relative to the tree: $p" ;; esac
    [ -e "$SRC/$p" ] || die "--overlay $p: no such path in $SRC"
    rm -rf -- "${TARGET:?}/$p"
    mkdir -p "$(dirname "$TARGET/$p")"
    cp -a "$SRC/$p" "$TARGET/$p"
  done
else
  tar -C "$SRC" "${EXCLUDES[@]}" -cf - . | tar -C "$TARGET" -xf -
fi
# The configuration is always the source's present one.
for f in lean-toolchain lake-manifest.json lakefile.toml; do
  cp -p "$SRC/$f" "$TARGET/$f"
done

mkdir -p "$TARGET/.lake" "$TARGET/.ftqc" "$TARGET/scratch" "$TARGET/build"
ln -s "$PKG" "$TARGET/.lake/packages"
for d in build config; do
  if [ -d "$SRC/.lake/$d" ]; then cp -a "$SRC/.lake/$d" "$TARGET/.lake/$d"; fi
done
# A build running in SOURCE during the copy can leave a module half copied.
if [ -d "$SRC/.lake/build" ]; then
  listing() { (cd "$1" && find . -type f -printf '%P %s\n' | LC_ALL=C sort); }
  if ! cmp -s <(listing "$SRC/.lake/build") <(listing "$TARGET/.lake/build"); then
    echo "new_tree: warning: the build outputs of $SRC changed during the copy;" \
         "the first build in the new tree may recompile some modules" >&2
  fi
fi

(
  cd "$TARGET"
  sha256sum lean-toolchain lake-manifest.json lakefile.toml > .ftqc/config.sha256
  find . \( -path ./.git -o -path ./.lake -o -path ./.ftqc -o -path ./scratch \
            -o -path ./build \) -prune -o -type f ! -name .DS_Store -printf '%P\0' \
    | LC_ALL=C sort -z | xargs -0 -r sha256sum > .ftqc/manifest.sha256
  {
    echo "source=$SRC"
    echo "packages=$PKG"
    echo "created=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "commit=${COMMIT:-worktree}"
    echo "overlays=${OVERLAYS[*]:-}"
    echo "unit=$UNIT"
  } > .ftqc/tree
)

if [ "$VERIFY" -eq 1 ]; then
  if ! "$TARGET/tools/lake.sh" build --no-build FTQCLean >/dev/null 2>&1; then
    die "verification failed: the library is not up to date in the new tree" \
        "(build $SRC first)"
  fi
fi
n="$(wc -l < "$TARGET/.ftqc/manifest.sha256")"
echo "new_tree: $TARGET ready ($n source files from $SRC, ${COMMIT:-working state}${UNIT:+, unit $UNIT})"
