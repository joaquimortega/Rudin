#!/usr/bin/env python3
"""Compare the public declarations of the library with those of a git revision.

For every non-private declaration of `RudinDiag/` it records the full name, the statement
(for theorems and instances: the text up to `:=`; for definitions: the whole text, body
included) and the `variable` lines in force. It reports the names that appear only on one
side and the declarations whose text differs, up to white space.

Usage: scripts/compare_statements.py [REVISION]     (default: main)
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

DECL = re.compile(
    r"^(?P<mods>(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|nonrec)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\b\s*"
    r"(?P<name>[^\s({\[:]*)")
# A line of this form ends the preceding declaration.
STOP = re.compile(
    r"^(?:@\[|namespace\b|end\b|section\b|variable\b|open\b|example\b|public\b|"
    r"noncomputable section\b|set_option\b|attribute\b|#)")


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif not depth and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def statement(block):
    """The text of a theorem up to the `:=` at bracket depth zero."""
    depth, i = 0, 0
    pending = 0  # `let` and `set` binders inside the statement
    while i < len(block):
        c = block[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and re.match(r"(?<![\w'])(let|set)\s", block[i:]) \
                and (i == 0 or not (block[i - 1].isalnum() or block[i - 1] in "_'.")):
            pending += 1
        elif depth == 0 and block.startswith(":=", i):
            if not pending:
                return block[:i]
            pending -= 1
        elif depth == 0 and re.match(r"\n\s*\|", block[i:]):
            return block[:i]
        i += 1
    return block


def declarations(source):
    lines = strip_comments(source).split("\n")
    scopes, decls, i = [], {}, 0  # scopes: (kind, name, variables)
    top = []
    while i < len(lines):
        line = lines[i]
        opening = re.match(
            r"^(?:(?:@\[expose\]|public|noncomputable)\s+)*(namespace|section)\b\s*(\S*)", line)
        closing = re.match(r"^end\b\s*(\S*)", line)
        if opening:
            scopes.append((opening[1], opening[2], []))
        elif closing:
            # `end A.B` closes as many scopes as the name has components.
            for _ in range(max(1, len(closing[1].split("."))) if closing[1] else 1):
                if not scopes:
                    break
                if scopes.pop()[1] == closing[1]:
                    break
        elif line.startswith("variable"):
            (scopes[-1][2] if scopes else top).append(" ".join(line.split()))
        match = DECL.match(line)
        if not match and line.startswith("@[") and i + 1 < len(lines):
            joined = line + " " + lines[i + 1]
            match = DECL.match(joined)
            if match:
                lines[i + 1] = joined
                i += 1
                line = joined
        if not match:
            i += 1
            continue
        block = [line]
        i += 1
        while i < len(lines) and not (STOP.match(lines[i]) or DECL.match(lines[i])):
            block.append(lines[i])
            i += 1
        if "private" in match["mods"]:
            continue
        text = "\n".join(block)
        if match["kind"] in ("theorem", "lemma", "instance"):
            text = statement(text)
        namespace = ".".join(n for k, n, _ in scopes if k == "namespace")
        name = match["name"] or "instance " + " ".join(text.split())
        full = f"{namespace}.{name}" if namespace else name
        variables = top + [v for _, _, vs in scopes for v in vs]
        assert full not in decls, f"duplicate declaration {full}"
        decls[full] = " ".join(" ".join(variables + [text]).split())
    return decls


def collect(files, read):
    result = {}
    for path in files:
        for name, text in declarations(read(path)).items():
            assert name not in result, f"duplicate declaration {name}"
            result[name] = text
    return result


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True, text=True,
                          capture_output=True).stdout


def main():
    revision = sys.argv[1] if len(sys.argv) > 1 else "main"
    old_files = [f for f in git("ls-tree", "-r", "--name-only", revision, "RudinDiag").split()
                 if f.endswith(".lean")]
    new_files = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "RudinDiag").rglob("*.lean"))
    old = collect(old_files, lambda f: git("show", f"{revision}:{f}"))
    new = collect(new_files, lambda f: (ROOT / f).read_text())
    removed = sorted(old.keys() - new.keys())
    added = sorted(new.keys() - old.keys())
    changed = sorted(n for n in old.keys() & new.keys() if old[n] != new[n])
    print(f"{revision}: {len(old)} public declarations; working tree: {len(new)}")
    for name in removed:
        print(f"only in {revision}: {name}")
    for name in added:
        print(f"only in the working tree: {name}")
    for name in changed:
        print(f"differs: {name}\n  - {old[name]}\n  + {new[name]}")
    print(f"{len(removed)} removed, {len(added)} added, {len(changed)} changed")
    sys.exit(1 if removed or added or changed else 0)


if __name__ == "__main__":
    main()
