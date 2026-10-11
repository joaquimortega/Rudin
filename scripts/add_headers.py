#!/usr/bin/env python3
"""Prepend the project copyright header (required by `linter.style.header`) to every
Lean file of the project that does not have one yet."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HEADER = """/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
"""

for path in sorted((ROOT / "RudinDiag").rglob("*.lean")) + [ROOT / "RudinDiag.lean"]:
    text = path.read_text()
    if text.startswith("/-\nCopyright"):
        continue
    path.write_text(HEADER + text)
    print("header added:", path.relative_to(ROOT))
