#!/usr/bin/env bash
# Run a command while holding one of a fixed number of machine-wide slots, so that at most
# FTQC_SLOTS commands run at once on this machine, whatever the number of trees and sessions.
#
#   tools/slot.sh COMMAND [ARGS...]
#
# Environment:
#   FTQC_SLOTS         number of slots (default: number of cores)
#   FTQC_SLOT_DIR      directory of the lock files; must be the same for everyone on the
#                      machine (default: /tmp/ftqc-slots)
#   FTQC_SLOT_TIMEOUT  seconds after which the command is killed, 0 for no limit (default 1500)
#   FTQC_SLOT_WAIT     seconds to wait for a free slot before giving up (default 3600)
#   FTQC_SLOT_HELD     set by this script; a command started inside a slot does not take a
#                      second one, so wrappers can be nested without deadlock
#
# The slot is a file lock on descriptor 9. The descriptor is inherited by the command and by
# everything it starts, so the slot is free again exactly when all of them have exited.
# One slot is one command, not one core: `lake build` of several modules starts several
# compilers. Normal work compiles one file at a time; whole-library builds belong to the
# integrator, between rounds.
set -euo pipefail

if [ "$#" -eq 0 ]; then
  echo "usage: slot.sh COMMAND [ARGS...]" >&2
  exit 2
fi
if [ -n "${FTQC_SLOT_HELD:-}" ]; then
  exec "$@"
fi

N="${FTQC_SLOTS:-$(nproc 2>/dev/null || echo 4)}"
T="${FTQC_SLOT_TIMEOUT:-1500}"
WAIT_MAX="${FTQC_SLOT_WAIT:-3600}"
for v in "$N" "$T" "$WAIT_MAX"; do
  case "$v" in
    ''|*[!0-9]*) echo "slot.sh: FTQC_SLOTS, FTQC_SLOT_TIMEOUT, FTQC_SLOT_WAIT must be integers" >&2
                 exit 2 ;;
  esac
done
if [ "$N" -lt 1 ]; then
  echo "slot.sh: FTQC_SLOTS must be at least 1" >&2
  exit 2
fi
D="${FTQC_SLOT_DIR:-/tmp/ftqc-slots}"
mkdir -p "$D"

start=$SECONDS
while :; do
  for i in $(seq 1 "$N"); do
    exec 9>>"$D/slot$i.lock"
    if flock -n 9; then
      export FTQC_SLOT_HELD="$i"
      if [ "$T" -gt 0 ]; then
        exec timeout --kill-after=10 "$T" "$@"
      fi
      exec "$@"
    fi
  done
  exec 9>&-
  if [ $((SECONDS - start)) -ge "$WAIT_MAX" ]; then
    echo "slot.sh: no free slot after ${WAIT_MAX} s (slots: $N, directory: $D)" >&2
    exit 75
  fi
  sleep "0.$((RANDOM % 8 + 2))"
done
