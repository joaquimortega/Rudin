#!/usr/bin/env bash
# Run the official Comparator on the generated standalone files.
#
# Tools (built once, see standalone/README.md):
#   .local/comparator  — leanprover/comparator at c0c5a52 (Lean v4.33.0), with lean4export
#   .local/landrun     — Landrun sandbox binary
set -euo pipefail

project_dir="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$project_dir"

COMPARATOR_BIN="${COMPARATOR_BIN:-$project_dir/.local/comparator/.lake/build/bin/comparator}"
LEAN4EXPORT_BIN="${LEAN4EXPORT_BIN:-$project_dir/.local/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export}"
LANDRUN_BIN="${LANDRUN_BIN:-$project_dir/.local/landrun/landrun}"
test -x "$COMPARATOR_BIN"
test -x "$LEAN4EXPORT_BIN"
test -x "$LANDRUN_BIN"

export PATH="$(dirname "$LANDRUN_BIN"):$(dirname "$LEAN4EXPORT_BIN"):$PATH"

{
  python3 scripts/export/build_standalone.py --check
  sha256sum standalone/RudinDiagChallenge.lean standalone/RudinDiagSolution.lean \
    scripts/export/comparator.json
  # Outer restriction recommended by Comparator for Linux kernels before 7.1.
  systemd-run --user --pipe --wait \
    --property=RestrictAddressFamilies=~AF_UNIX \
    --working-directory="$project_dir" -E PATH="$PATH" \
    lake env "$COMPARATOR_BIN" scripts/export/comparator.json
} 2>&1 | tee standalone/comparator.log
