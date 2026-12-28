#!/usr/bin/env python3
"""Generate the self-contained Comparator files from the modular development.

* `standalone/RudinDiagSolution.lean` — every project module in the import closure of
  `RudinDiag.MainResults`, concatenated in dependency order, with only Mathlib imports.
  It contains all definitions and all proofs.
* `standalone/RudinDiagChallenge.lean` — the same definitions, but only the selected main
  results, each with its proof replaced by `sorry`.  This is the short, human-auditable
  file of definitions and main statements.
* `scripts/export/comparator.json` — the Comparator configuration.
* `scripts/export/source-hashes.json` — SHA-256 of every inlined source and of the outputs.

Comparator (https://github.com/leanprover/comparator) then checks that every selected
theorem of the solution has exactly the statement (and transitive definitions) of the
challenge, uses only the permitted axioms, and is accepted by the Lean kernel.

Usage: `python3 scripts/export/build_standalone.py [--check]`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

PROJECT = Path(__file__).resolve().parents[2]
PREFIX = "RudinDiag."
ROOT = "RudinDiag.MainResults"
IMPORT = re.compile(r"^(?:public\s+)?import ([^\s]+)\s*$", re.M)
# An anonymous section command, such as `@[expose] public noncomputable section`.
SECTION = r"(?:@\[expose\] )?(?:public )?(?:noncomputable )?section"

# Main results compared by Comparator (paper numbering in RudinDiag/MainResults.lean).
THEOREMS = [
    # Theorem 1.1
    "RudinDiag.thm_1_1_le",
    "RudinDiag.diag_bergman_le_hardy",
    "RudinDiag.diag_bergman_eq_hardy_iff",
    "RudinDiag.exists_log_divDiff₂",
    # Lemma 1.2, Lemma 3.4
    "RudinDiag.green_bidisc",
    "RudinDiag.green_bidisc_weighted",
    # Lemma 2.1, Lemma 3.3
    "RudinDiag.green_representation",
    "RudinDiag.green_boundary",
    "RudinDiag.green_boundary_weighted",
    # Theorem 2.2
    "RudinDiag.rudin_bidisc_le",
    "RudinDiag.rudin_bidisc_eq_iff",
    # Lemmas 2.3, 3.5
    "RudinDiag.positivity_bidisc",
    "RudinDiag.positivity_weighted",
    # Lemmas 2.4, 2.5
    "RudinDiag.onevar",
    "RudinDiag.rigidity_of_branches",
    # Theorem 3.1
    "RudinDiag.rudin_polydisc_le",
    "RudinDiag.rudin_polydisc_eq_iff",
    # Theorem 3.2
    "RudinDiag.polydisc_bergman_le_hardy",
    "RudinDiag.polydisc_bergman_eq_hardy_iff",
    # eq:binom
    "RudinDiag.integral_norm_rpow_weightedDiskMeasure",
    # Corollaries 4.1-4.3
    "RudinDiag.nikolskii",
    "RudinDiag.nikolskii_trig",
    "RudinDiag.khinchin_lower_bound",
    "RudinDiag.khinchin_upper_bound",
    "RudinDiag.khinchin_bounds",
    "RudinDiag.khinchin_inequality",
    "RudinDiag.khinchinConstPow_eq",
    "RudinDiag.strictMono_khinchinConstPow",
    "RudinDiag.tendsto_khinchinConstPow",
    "RudinDiag.douglas_le",
    "RudinDiag.douglas_eq_iff",
    "RudinDiag.douglas_boundary",
    "RudinDiag.douglas_boundary_eq_iff",
    "RudinDiag.douglas_formula",
    "RudinDiag.douglas_formula_boundary",
    "RudinDiag.ae_tendsto_radialLimit",
    "RudinDiag.hardyNormPow₂_divDiff₂_eq_radialLimit",
    "RudinDiag.douglas_radialLimit_le",
    "RudinDiag.douglas_radialLimit_eq_iff",
    "RudinDiag.douglas_formula_radialLimit",
    "RudinDiag.bergmanNormPow_le_hardyNormPow₂_diagAdjoint",
    "RudinDiag.diagAdjoint_diag_not_contractive",
]
PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]

# The challenge file keeps exactly the definitions of the reviewed scaffold (the commit that
# fixed all statements) and the definitions added later for new statements; helper definitions
# added during the implementation are not needed by the statements.
SCAFFOLD_REV = "c5adc9d"
STATEMENT_DEFS = {"radialLimit"}


def scaffold_definitions() -> set[str]:
    import subprocess
    files = subprocess.run(["git", "ls-tree", "-r", "--name-only", SCAFFOLD_REV, "RudinDiag"],
                           cwd=PROJECT, capture_output=True, text=True, check=True).stdout.split()
    names = set()
    for f in files:
        txt = subprocess.run(["git", "show", f"{SCAFFOLD_REV}:{f}"], cwd=PROJECT,
                             capture_output=True, text=True, check=True).stdout
        names |= set(re.findall(r"^(?:noncomputable\s+)?(?:def|abbrev|structure)\s+([^\s:({\[]+)",
                                txt, re.M))
    return names | STATEMENT_DEFS

DECL_START = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|irreducible_def|opaque)\b"
)
DOC_START = re.compile(r"^/--")
HEADER_KEYWORDS = ("open ", "namespace ", "end", "section", "noncomputable section",
                   "public section", "public noncomputable section",
                   "variable", "universe", "set_option", "attribute ", "local ", "scoped ")


def module_path(module: str) -> Path:
    return PROJECT / (module.replace(".", "/") + ".lean")


def closure(root: str) -> tuple[list[tuple[str, str]], set[str]]:
    ordered, done, active, external = [], set(), set(), set()

    def visit(module: str) -> None:
        if module in done:
            return
        if module in active:
            raise ValueError(f"import cycle at {module}")
        active.add(module)
        text = module_path(module).read_text()
        for dep in IMPORT.findall(text):
            (visit if dep.startswith(PREFIX) else external.add)(dep)
        active.discard(module)
        done.add(module)
        ordered.append((module, text))

    visit(root)
    return ordered, external


def strip_header(text: str) -> str:
    """Remove the copyright comment, the `module` keyword and the import lines."""
    text = re.sub(r"\A/-\n(?:(?!-/)[\s\S])*?-/\n", "", text)  # copyright block
    text = re.sub(r"\A\s*^module[ \t]*$", "", text, count=1, flags=re.M)
    return IMPORT.sub("", text).strip() + "\n"


def blocks(body: str) -> list[tuple[str, str | None, str]]:
    """Split a module body into top-level chunks: (kind, declaration name or None, text).

    A chunk starts at a column-0 declaration, doc comment, attribute line, module doc or
    command (`open`, `namespace`, `end`, ...).  A declaration joins the preceding chunk when
    that chunk consists only of its doc comment and attribute lines.
    """
    def is_prefix_only(chunk: list[str]) -> bool:
        text = "".join(chunk)
        text = re.sub(r"/--[\s\S]*?-/", "", text)
        return all(not l.strip() or l.startswith("@[") for l in text.splitlines())

    chunks: list[list[str]] = []
    cur: list[str] = []
    depth = 0  # nesting depth of block comments at the start of the line
    for line in body.splitlines(keepends=True):
        is_decl = depth == 0 and bool(DECL_START.match(line))
        boundary = depth == 0 and bool(
            is_decl or DOC_START.match(line) or line.startswith("@[")
            or line.startswith(HEADER_KEYWORDS) or line.startswith("/-!"))
        joins = cur and is_prefix_only(cur) and (is_decl or line.startswith("@["))
        if boundary and not joins:
            if cur:
                chunks.append(cur)
            cur = []
        cur.append(line)
        depth += line.count("/-") - line.count("-/")
    if cur:
        chunks.append(cur)
    out = []
    for chunk in chunks:
        text = "".join(chunk)
        code = re.sub(r"\A(?:\s*/--[\s\S]*?-/|\s*@\[[^\]]*\])*\s*", "", text)
        m = DECL_START.match(code)
        if m:
            name = re.match(r"^(?:(?:private|protected|noncomputable|public)\s+)*\w+\s+([^\s:({\[]+)",
                            code)
            out.append((m.group(1), name.group(1) if name else None, text))
        else:
            out.append(("other", None, text))
    return out


def statement_head(text: str) -> str:
    """The declaration up to (excluding) the `:=` that starts its proof (bracket depth 0)."""
    depth, i = 0, 0
    while i < len(text) - 1:
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == ":" and text[i + 1] == "=" and depth == 0:
            return text[:i].rstrip()
        i += 1
    raise ValueError("no proof found in declaration:\n" + text[:200])


SCAFFOLD_DEFS: set[str] = set()


def challenge_text(body: str, selected: set[str]) -> str:
    out = []
    stack: list[tuple[str, str]] = []  # ("ns", name) or ("sec", name)

    def current_ns() -> str:
        return ".".join(n for k, n in stack if k == "ns")

    for kind, name, text in blocks(body):
        full = f"{current_ns()}.{name}" if name and current_ns() else name
        if kind in ("def", "abbrev", "structure", "class", "inductive", "irreducible_def", "opaque"):
            if name in SCAFFOLD_DEFS:
                out.append(text)
        elif kind in ("theorem", "lemma") and full in selected:
            out.append(statement_head(text) + " := by\n  sorry\n\n")
        elif kind == "other":
            # track namespaces and sections (commands at column 0, outside comments)
            depth = 0
            for line in text.splitlines():
                if depth == 0:
                    m = re.match(r"^namespace (\S+)", line)
                    if m:
                        stack.extend(("ns", part) for part in m.group(1).split("."))
                    elif sec := re.match(rf"^{SECTION}\b[ \t]*(\S*)", line):
                        stack.append(("sec", sec.group(1)))
                    elif re.match(r"^end\b", line):
                        target = line.split()[1] if len(line.split()) > 1 else ""
                        if stack and stack[-1][0] == "ns" and target:
                            for _ in target.split("."):
                                if stack and stack[-1][0] == "ns":
                                    stack.pop()
                        elif stack:
                            stack.pop()
                depth += line.count("/-") - line.count("-/")
            # drop `open` of work-package helper namespaces, absent from the challenge
            text = "".join(l for l in text.splitlines(keepends=True)
                           if not (l.startswith("open") and re.search(r"\bWP\d", l)))
            out.append(text)
    return "".join(out)


PRIVATE_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*private\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+"
    r"([^\s:({\[]+)", re.M)
NAME_CHAR = r"[\w'₀-₉ᵢ-ᵪ!?]"


DECL_NAME = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure)\s+([^\s:({\[]+)", re.M)
COLLIDING: set[str] = set()


def colliding_privates(ordered) -> set[str]:
    """Private names that would clash once all modules share one file: names declared privately
    in some module and declared (privately or publicly) in another module too."""
    owners: dict[str, set[str]] = {}
    privates: set[str] = set()
    for module, text in ordered:
        for name in DECL_NAME.findall(text):
            owners.setdefault(name.split(".")[-1], set()).add(module)
        privates |= set(PRIVATE_DECL.findall(text))
    return {n for n in privates if "." not in n and len(owners.get(n, ())) > 1}


def rename_privates(body: str, tag: str) -> str:
    """Rename the colliding private declarations of one module (short module-specific suffix).

    Private names are module-local in separate `.olean` files but would collide once all
    modules share one file.  Only undotted names are renamed (every occurrence that is not
    part of a longer identifier and not preceded by `.` other than `RudinDiag.`).
    """
    for name in sorted(set(PRIVATE_DECL.findall(body)) & COLLIDING, key=len, reverse=True):
        new = f"{name}_{tag}"
        pattern = rf"(?<!{NAME_CHAR})(?<![.])(RudinDiag\.)?{re.escape(name)}(?!{NAME_CHAR})"
        body = re.sub(pattern, lambda m: (m.group(1) or "") + new, body)
    # renaming can push a line over the 100-character limit: wrap such lines at a space
    lines = []
    for line in body.splitlines(keepends=True):
        while len(line.rstrip("\n")) > 100 and f"_{tag}" in line:
            cut = line.rstrip("\n")[:100].rfind(" ")
            indent = len(line) - len(line.lstrip(" "))
            if cut <= indent:
                break
            lines.append(line[:cut] + "\n")
            line = " " * (indent + 4) + line[cut + 1:]
        lines.append(line)
    return "".join(lines)


def namespace_of(body: str) -> str:
    m = re.search(r"^namespace (\S+)", body, re.M)
    return m.group(1) if m else ""


def assemble(ordered, external, challenge: bool) -> str:
    title = "challenge (definitions and main statements)" if challenge else "solution (all proofs)"
    parts = ["module\n\n" + "\n".join(f"public import {e}" for e in sorted(external)) + "\n",
             f"\n/-!\n# RudinDiag — standalone {title}\n\n"
             "Generated by `scripts/export/build_standalone.py` from the modular development\n"
             "(`RudinDiag/*.lean`); do not edit by hand.  Only Mathlib is imported.\n-/\n"]
    selected = set(THEOREMS)
    for index, (module, text) in enumerate(ordered):
        if challenge and ".WP" in module:
            continue  # helper modules contain no statement-level definitions
        body = rename_privates(strip_header(text), f"m{index}")
        if challenge:
            body = challenge_text(body, selected)
        digest = hashlib.sha256(text.encode()).hexdigest()
        closes = len(re.findall(rf"^{SECTION}[ \t]*$", body, re.M))
        parts.append(f"\n/-! ## Module `{module}` (SHA-256 `{digest[:16]}…`) -/\n\nsection\n\n{body}"
                     + ("\nend -- anonymous section\n" * closes) + "\nend -- module section\n")
    return "".join(parts)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="fail if the outputs are stale")
    args = ap.parse_args()
    global SCAFFOLD_DEFS
    SCAFFOLD_DEFS = scaffold_definitions()
    ordered, external = closure(ROOT)
    COLLIDING.update(colliding_privates(ordered))
    outputs = {
        PROJECT / "standalone/RudinDiagSolution.lean": assemble(ordered, external, False),
        PROJECT / "standalone/RudinDiagChallenge.lean": assemble(ordered, external, True),
    }
    config = {
        "challenge_module": "RudinDiagChallenge",
        "solution_module": "RudinDiagSolution",
        "theorem_names": THEOREMS,
        "permitted_axioms": PERMITTED_AXIOMS,
    }
    outputs[PROJECT / "scripts/export/comparator.json"] = json.dumps(config, indent=2) + "\n"
    hashes = {"sources": {m: hashlib.sha256(t.encode()).hexdigest() for m, t in ordered}}
    hashes["outputs"] = {str(p.relative_to(PROJECT)): hashlib.sha256(s.encode()).hexdigest()
                         for p, s in outputs.items()}
    outputs[PROJECT / "scripts/export/source-hashes.json"] = json.dumps(hashes, indent=2) + "\n"
    stale = [str(p.relative_to(PROJECT)) for p, s in outputs.items()
             if not p.exists() or p.read_text() != s]
    if args.check:
        if stale:
            sys.exit("stale standalone outputs: " + ", ".join(stale))
        print("standalone outputs up to date")
        return
    for p, s in outputs.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(s)
    print(f"wrote {len(outputs)} files ({len(ordered)} modules inlined)")


if __name__ == "__main__":
    main()
