#!/usr/bin/env bash
# Assemble the GitHub Pages site tree from downloaded component artifacts.
# Usage: assemble-pages-site.sh COMPONENTS_DIR OUT_DIR
#
# Adapted from QICLean's scripts/assemble-pages-site.sh. FTQCLean has no
# blueprint and no doc-gen4 documentation yet, so its required component is
# the homepage with the paper-gap notes; the others are optional hooks that
# start being published as soon as a workflow uploads them.
#
# COMPONENTS_DIR may contain:
#   site-home/       Jekyll-built homepage (homepage/) and the paper-gap
#                    index, PDFs and paper-gaps.bib (paper-gaps/)  (required)
#   site-blueprint/  blueprint web pages (blueprint/) and PDF
#                    (blueprint.pdf)                              (optional)
#   site-docs/       doc-gen4 API docs (docs/)                    (optional)
#   site-badges/     badge endpoint JSON                          (optional)
set -euo pipefail

COMPONENTS="$1"
OUT="$2"

if [ ! -d "$COMPONENTS/site-home" ]; then
  echo "::error::site-home component missing — cannot assemble site"
  exit 1
fi

mkdir -p "$OUT"

echo "==> Homepage..."
cp -r "$COMPONENTS/site-home/homepage/." "$OUT/"
# Live badge values come from the site-badges component below.
rm -rf "$OUT/badges"

if [ -d "$COMPONENTS/site-home/paper-gaps" ]; then
  echo "==> Paper-gap notes..."
  cp -r "$COMPONENTS/site-home/paper-gaps" "$OUT/paper-gaps"
else
  echo "::warning::site-home has no paper-gaps/ — deploying without the paper-gap notes"
fi

# Optional hook: a blueprint, once FTQCLean has one.
if [ -d "$COMPONENTS/site-blueprint/blueprint" ]; then
  echo "==> Blueprint..."
  mkdir -p "$OUT/blueprint"
  cp -r "$COMPONENTS/site-blueprint/blueprint/." "$OUT/blueprint/"
  if [ -f "$COMPONENTS/site-blueprint/blueprint.pdf" ]; then
    cp "$COMPONENTS/site-blueprint/blueprint.pdf" "$OUT/blueprint.pdf"
  fi
fi

# Optional hook: doc-gen4 API documentation.
if [ -d "$COMPONENTS/site-docs/docs" ]; then
  echo "==> API docs..."
  cp -r "$COMPONENTS/site-docs/docs" "$OUT/docs"
fi

if [ -d "$COMPONENTS/site-badges" ]; then
  echo "==> Badges..."
  mkdir -p "$OUT/badges"
  cp "$COMPONENTS/site-badges"/*.json "$OUT/badges/"
else
  echo "::warning::site-badges component missing — deploying without badge endpoints"
fi

echo "==> Site assembled at $OUT"
du -sh "$OUT"
