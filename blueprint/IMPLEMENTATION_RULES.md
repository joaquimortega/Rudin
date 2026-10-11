# Rules for implementation agents

These rules apply to every work package (WP) of the implementation phase. They exist so that
several agents can work in the same checkout at the same time.

## Ownership

* You own exactly the files listed for your WP. Edit only those files (plus new helper files
  you create in your WP directory, see below) and your report in `reviews/`.
* **Never change the statement of a scaffold declaration** (name, hypotheses, conclusion,
  universe/implicit structure). If a statement is false, unprovable, or needs an extra
  hypothesis, stop working on it and record the problem with a counterexample or argument and a
  proposed replacement in your report. If the change is clearly local and harmless — a
  strictly stronger true statement, or a hypothesis that is provably always satisfied where the
  lemma is used — you may make it. In that case list it under "Interface changes" in your
  report.
* You may add any number of helper declarations, preferably `private` or in a clearly named
  section, in your own files.

## Building

* Check your files with `lake env lean RudinDiag/Foo.lean` (or `scripts/check_file.sh`).
  This uses the existing `.olean` files of the other modules, whose *statements* are fixed.
* Run `lake build <Module>` **only** for modules whose transitive `RudinDiag.*` imports are
  all owned by your WP or are `RudinDiag.Basic.Defs`. Never run a bare `lake build`. Other
  agents are editing other modules concurrently, and rebuilding them could pick up
  half-edited files.
* New helper files are allowed under the directory named for your WP (e.g.
  `RudinDiag/Green/…`). They may import only Mathlib, `RudinDiag.Basic.Defs` and files of your
  own WP. Build them with `lake build RudinDiag.Green.Foo`, and import them from your module.
  Prefer to keep everything in your own module unless it exceeds ~1500 lines.
* Machine: 16 cores, 31 GB RAM shared by several agents. Avoid more than one concurrent Lean
  process per agent, and avoid huge `maxHeartbeats`.

## Quality bar (the final build uses `warningAsError`)

* No `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` in the final files.
* **Fix every linter warning by changing the code, never by disabling the linter** (no
  `set_option linter.* false`, no `@[nolint]`, no raising `maxHeartbeats` without the
  justification comment the linter requires). The project enables Mathlib's standard linter
  set (`weak.linter.mathlibStandardSet`): long lines (>100 chars), `show`/`change`, flexible
  `simp` followed by other tactics (use `simp only [...]` or close the goal), `cases`/`induction`
  style, `cdot`, multiple goals without focusing, empty lines inside proofs, docstring style,
  missing copyright header, files longer than 1500 lines, unused variables and simp arguments,
  and deprecated lemmas.
* Each file starts with the copyright header (already present) followed by the imports and
  the module docstring.
* Keep proofs readable: structure long proofs with named intermediate lemmas.

## Report

When done (or blocked), write `reviews/implementation-<WP>.md` with the following sections:
* status (all `sorry`s closed? which remain?);
* helper lemmas added;
* interface changes (if any) with justification;
* problems in the blueprint;
* **new observations about the paper**, i.e. mistakes, gaps, clarifications or
  simplifications, for the notebook.

Reply with a short summary.
