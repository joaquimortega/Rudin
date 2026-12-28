#!/usr/bin/env bash
# Run `lake comparator` on the generated standalone files and write `standalone/comparator.log`.
# Linux with bubblewrap and a user systemd session; see standalone/README.md.
#
# The run takes a lock shared by the projects of one machine, waits until enough memory is
# available and caps its own memory. COMPARATOR_MEM is the cap (default 12G),
# COMPARATOR_FREE the number of GB that must be available (default 14), COMPARATOR_LOCK the
# lock file. The exported files (about 1 GB) go to `.lake/comparator-tmp`, on disk, and are
# deleted at the end.
set -euo pipefail

project_dir="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$project_dir"

tmp="$project_dir/.lake/comparator-tmp/$$"
mkdir -p "$tmp"
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT TERM HUP

exec 8>"${COMPARATOR_LOCK:-/tmp/papers-lean-comparator.lock}"
while :; do  # the lock is released while there is not enough memory
  flock 8
  [ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge "${COMPARATOR_FREE:-14}" ] && break
  flock -u 8
  sleep 30
done

{
  python3 scripts/export/build_standalone.py --check
  sha256sum standalone/RudinDiagChallenge.lean standalone/RudinDiagSolution.lean \
    scripts/export/comparator.json
  systemd-run --user --scope -q -p MemoryMax="${COMPARATOR_MEM:-12G}" -p MemorySwapMax=0 nice -n 19 \
    env TMPDIR="$tmp" LEAN_NUM_THREADS=2 COMPARATOR_BWRAP="$project_dir/scripts/export/bwrap-pkgs" \
    lake comparator --config scripts/export/comparator.json
} 2>&1 | tee standalone/comparator.log
