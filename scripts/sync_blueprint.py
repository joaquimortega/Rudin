#!/usr/bin/env python3
"""Synchronize the blueprint with the Lean sources.

* Every block `<!-- lean-source: PATH -->...<!-- /lean-source -->` in `blueprint/modules/*.md`
  is replaced by the current contents of the Lean file PATH (a ```lean fenced block).
* The module dependency graph (from `import RudinDiag.*` lines) is written into
  `blueprint/README.md` between `<!-- dep-graph -->` and `<!-- /dep-graph -->`.
* `--check` reports stale blocks, Lean modules not covered by any blueprint note, and
  imports that are not reflected in the graph, without writing anything.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
BLOCK = re.compile(r'<!-- lean-source: (?P<path>[^ ]+) -->\n(?:```lean\n[\s\S]*?```\n)?<!-- /lean-source -->')


def lean_modules():
    return sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / 'RudinDiag').rglob('*.lean'))


def module_name(path):
    return path[:-5].replace('/', '.')


def imports(path):
    text = (ROOT / path).read_text()
    return [m.group(1) for m in re.finditer(r'^(?:public )?import (RudinDiag\.[\w.]+)', text, re.M)]


def dep_graph():
    lines = ['```mermaid', 'graph TD']
    for path in lean_modules():
        name = module_name(path)
        short = name.replace('RudinDiag.', '')
        node = short.replace('.', '_')
        lines.append(f'  {node}["{short}"]')
        for imp in imports(path):
            src = imp.replace('RudinDiag.', '').replace('.', '_')
            lines.append(f'  {src} --> {node}')
    lines.append('```')
    return '\n'.join(lines)


def sync(check):
    stale, covered = [], set()
    for md in sorted((ROOT / 'blueprint/modules').glob('*.md')):
        old = md.read_text()

        def repl(m):
            path = m.group('path')
            covered.add(path)
            src = (ROOT / path).read_text()
            return f'<!-- lean-source: {path} -->\n```lean\n{src}```\n<!-- /lean-source -->'

        new = BLOCK.sub(repl, old)
        if new != old:
            stale.append(md.relative_to(ROOT).as_posix())
            if not check:
                md.write_text(new)
    readme = ROOT / 'blueprint/README.md'
    text = readme.read_text()
    graph = '<!-- dep-graph -->\n' + dep_graph() + '\n<!-- /dep-graph -->'
    new = re.sub(r'<!-- dep-graph -->[\s\S]*?<!-- /dep-graph -->', lambda _: graph, text)
    if new != text:
        stale.append('blueprint/README.md')
        if not check:
            readme.write_text(new)
    missing = [p for p in lean_modules() if p not in covered]
    return stale, missing


if __name__ == '__main__':
    check = '--check' in sys.argv
    stale, missing = sync(check)
    if missing:
        print('Lean modules without a blueprint section:', ', '.join(missing))
    if check:
        if stale or missing:
            sys.exit('Blueprint out of date: ' + ', '.join(stale))
        print('Blueprint synchronized.')
    else:
        print(f'Updated {len(stale)} file(s).')
