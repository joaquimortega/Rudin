# Contractivity of Rudin's diagonal restriction operator, formalized in Lean

A Lean 4 / Mathlib formalization of

> O. F. Brevig, J. Gómez-Serrano, J. Ortega-Cerdà, K. Seip,
> *Contractivity of Rudin's diagonal restriction operator for `H^p` of the polydisc*
> ([arXiv:2610.16227](https://arxiv.org/abs/2610.16227); the source used here is the authors' manuscript
> `rudinfinal.tex` of 11 October 2026, SHA-256 `0c1139e0…5f4`, which is not in the repository).

**Status: complete.** Every numbered result of the paper is formalized and proved, with no
`sorry`. This covers Theorems 1.1, 2.2, 3.1 and 3.2, Lemmas 1.2, 2.1, 2.3, 2.4, 2.5, 3.3, 3.4
and 3.5, Corollaries 4.1, 4.2 and 4.3, and the final remark of §4. Every
declaration depends only on `propext`, `Classical.choice` and `Quot.sound`
([`reviews/axioms.txt`](reviews/axioms.txt)). The build passes with `warningAsError` and Mathlib's
standard linter set. Official [Comparator](https://github.com/leanprover/comparator) accepts the
self-contained solution file against the statement file
([`standalone/`](standalone/README.md)).

* Toolchain: Lean `v4.37.0-rc2`, Mathlib commit `a7bad5ae`. The library uses the Lean module system.
  It was written on Lean `v4.33.0` and then ported
  ([`reviews/port-lean-4.37.md`](reviews/port-lean-4.37.md)).
* Size: 32 Lean files, about 14,300 lines, 687 public and 269 private theorems.

## Where to look

| What | Where |
| --- | --- |
| Definitions and main statements in one Mathlib-only file (for auditing) | [`standalone/RudinDiagChallenge.lean`](standalone/RudinDiagChallenge.lean) |
| The whole development in one Mathlib-only file | [`standalone/RudinDiagSolution.lean`](standalone/RudinDiagSolution.lean) |
| Comparator configuration and transcript | [`scripts/export/comparator.json`](scripts/export/comparator.json), [`standalone/comparator.log`](standalone/comparator.log) |
| Index of the paper's results, with Lean names | [`RudinDiag/MainResults.lean`](RudinDiag/MainResults.lean), [`blueprint/README.md`](blueprint/README.md) |
| Blueprint: 14 module notes with detailed proofs, dependencies and the exact Lean source | [`blueprint/`](blueprint/README.md) |
| Notebook of mistakes, gaps, clarifications and simplifications found in the source | [`notebook/formalization-notebook.md`](notebook/formalization-notebook.md) |
| Independent reviews (blueprint) and implementation reports (one per work package) | [`reviews/`](reviews/README.md) |
| Formalization metadata (techniques, fidelity, alignment) | [`formalization.yaml`](formalization.yaml) |

## Formalization conventions

* Two complex variables are `ℂ × ℂ`, `d` variables are `Fin d → ℂ` (sup norm), so `ball 0 1` is the
  open polydisc.
* `H^p` and `A^p_d` norms enter through their `p`-th powers in `ℝ≥0∞`:
  * `hardyNormPow₂ p f = sup_{0<r<1} ∫_{𝕋²} |f(rz)|^p dm₂`;
  * `bergmanNormPow k p g = ∫_𝔻 |g|^p dμ_k`.

  Inequalities therefore hold for every holomorphic `f`. Equality statements carry the paper's
  finiteness hypothesis.
* "`f = (a[z])^{2/p}`" is formalized as: there is a holomorphic `ℓ` with `exp ℓ = a[z]` and
  `f = exp((2/p)ℓ)`.
* The inequalities are proved for `2 ≤ p`, which includes Rudin's case `p = 2`. Lemmas 2.3/3.5
  are proved for arbitrary complex constants `c₁, c₂`.

## Main deviations from the paper

All are documented in the notebook and in `formalization.yaml`.

* **Corollary 4.3.** The boundary integral is formalized as in the paper, for every `a` holomorphic
  in `𝔻` with `a' ∈ A^p`. The boundary values `a(ζ)`, which the paper does not define, are the
  radial limits (`radialLimit`). Their existence almost everywhere is proved
  (`ae_tendsto_radialLimit`). The proof does not use the boundary-value theory of `H^p(𝔻²)`: it
  shows that `‖a[z₁,z₂]‖_{H^p}` equals the boundary integral by an argument on one-variable
  slices, for every `p ≥ 1`. For `p = 2` this gives Douglas' formula for every `a` with `a' ∈ A²`.
* **Corollary 4.2.** The paper quotes the upper bound, the identity `eq:Bpd` and the monotonicity
  in `d` from the literature. Here they are proved, from the strict convexity of
  `x ↦ ∫_𝕋 |b + √x ζ|^p dm(ζ)` on `[0,∞)`.
* **Several proofs follow different routes from the paper** (blueprint and notebook):
  * Green's formulas use exhaustion by centred discs and a mollified kernel, instead of excision.
  * Lemma 2.4 is proved by orders of vanishing.
  * Branches of `f^{p/2}` are avoided through the holomorphic function `h_q`.
  * The equality case of Theorem 3.2 uses an interior argument instead of boundary values.
  * Theorem 3.1 is proved by rotation averaging and one-variable Parseval.

## Build and verify

```sh
lake exe cache get                     # Mathlib build cache
lake build                             # warningAsError, Mathlib standard linters
lake env lean scripts/AxiomAudit.lean  # every RudinDiag declaration: only the 3 standard axioms
python3 scripts/sync_blueprint.py --check
python3 scripts/export/build_standalone.py --check
python3 scripts/compare_statements.py  # public statements against the branch main
bash scripts/export/run_comparator.sh  # lake comparator; see standalone/README.md
```

`scripts/check_file.sh RudinDiag/Foo.lean` elaborates one module with the project's linter options.
`scripts/checks/` contains the symbolic (`sympy`), exact and numerical checks of the paper's
identities that were run before formalizing them.
