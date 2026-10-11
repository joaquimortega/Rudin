#!/usr/bin/env bash
# Elaborate one Lean file of the project with the lakefile's options (Mathlib standard linters,
# header license line, no auto-implicits) and print everything except `sorry` warnings.
# Usage: scripts/check_file.sh RudinDiag/Foo.lean
cd "$(dirname "$0")/.." || exit 1
out=$(lake env lean \
  -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  "-Dweak.linter.style.header.license=No project-wide license has been specified." \
  "$1" 2>&1)
status=$?
echo "$out" | grep -v "declaration uses \`sorry\`" | grep -v '^$'
n=$(echo "$out" | grep -c "declaration uses \`sorry\`")
echo "[check_file] $1: exit $status, $n sorry warnings"
exit $status
