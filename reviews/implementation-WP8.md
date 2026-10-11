# Implementation report — WP8 (Theorem 3.2: `RudinDiag/Polydisc.lean`)

Files:
* `RudinDiag/Polydisc.lean` (1154 lines), the scaffold module.
* `RudinDiag/WP8/Slices.lean` (216 lines, new; imports only `RudinDiag.Basic.Defs`).
* `RudinDiag/WP8/Box.lean` (116 lines, new; imports only `RudinDiag.WP8.Slices`).

## Status

All nine `sorry`s are closed. No scaffold statement was changed.

| Declaration | Status |
| --- | --- |
| `chainIntegral_merge_le` (merge step of `eq:chain`) | proved |
| `chainIntegral_full_le` (full chain, induction over `Fin.cons`) | proved |
| `polydisc_bergman_le_hardy` (eq:maindbound, all `2 ≤ p`) | proved |
| `hardyNormPow_comp_perm` (permutation invariance) | proved |
| `analyticOnNhd_hPair` (joint analyticity of `h`) | proved |
| `ae_hq_eq_zero_of_eq_zero` (null-set lemma, repair M1) | proved |
| `hPair_eq_zero_of_eq` (Steps A–B) | proved |
| `ne_zero_of_polydisc_eq` (Steps C–D) | proved |
| `polydisc_bergman_eq_hardy_iff` (equality cases) | proved |

Checks:
* `scripts/check_file.sh` on all three files: exit 0, no warnings, 0 `sorry`. The script now
  passes the lakefile's options (standard linter set, header licence line, no auto-implicits).
  Before that change I ran the same flags by hand.
* The same command with `-DwarningAsError=true`: exit 0.
* The helper modules were built with `lake build RudinDiag.WP8.Box`, which also builds
  `RudinDiag.WP8.Slices`. This is allowed: their only `RudinDiag` import is `Basic.Defs`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `set_option` or `nolint`. No line
  is longer than 100 characters. All files are under 1500 lines.
* `#print axioms` (for example for `polydisc_bergman_eq_hardy_iff` and `chainIntegral_full_le`)
  gives `propext, Classical.choice, Quot.sound` plus `sorryAx`. The `sorryAx` comes only from
  upstream statements that other WPs are still proving.
* I compared the scaffold declarations (`chainIntegral`, `hPair` and the nine theorems)
  against `git HEAD` by script. All statements and docstrings are unchanged.

**Declaration order and imports.**
* `polydisc_bergman_le_hardy` now comes before `hPair`. Step A reuses its helper
  `WP8.aemeasurable_dilate`, which sits just above it.
* `hPair_eq_zero_of_eq` is now preceded by the Step A/B lemmas.
* Imports: `import RudinDiag.WP8.Box` was added (it brings `WP8.Slices` with it).
* The "Exact Lean declarations" block of `blueprint/modules/12-polydisc.md` will change when
  `scripts/sync_blueprint.py` is next run.

**Upstream statements used** (fixed statements; some proofs are still in progress):
* `Defect`: `step_le`, `defect_lower_bound`, `defectDensity`.
* `Rigidity`: `rigidity`.
* `Operators`: `hq`, `hq_eq_fderiv`, `hq_dilation`, `analyticOnNhd_hq`. In `Wirtinger`, the
  definitions `d₂` and `wirt` are unfolded.
* `RudinPolydisc`: `rudin_polydisc_eq_iff`, `hardyNormPow_divDiff`.
* `Basic.HolLog`: `exists_analytic_log`.
* `Basic.HardyBergman`: `lintegral_le_hardyNormPow`, `analyticOnNhd_diag`,
  `bergmanNormPow_le_liminf`, `tendsto_bergman_dilation`, `norm_rpow_le_poisson`,
  `torus_mean_mono`, `eqOn_zero_of_hardyNormPow_eq_zero`.
* `Basic.Measures`:
  * `lintegral_torusMeasure_succ`, `measurePreserving_torusMeasure_perm`;
  * `ae_circleMeasure_norm_eq_one`, `ae_weightedDiskMeasure_mem`, `ae_diskMeasure_mem`,
    `ae_torusMeasure_norm_eq_one`;
  * `aemeasurable_torusMeasure_of_continuousOn`, `aemeasurable_torusMeasure₂_of_continuousOn`;
  * `diskMeasure_prod_pos_of_isOpen`, `torusMeasure_pos_of_isOpen`;
  * `weightedDiskMeasure_two`, `chainMeasure_one`, `chainMeasure_of_two_le`;
  * the probability and finiteness instances.

These were not needed: `divDiff_diag`, `analyticOnNhd_divDiff`, `hq_swap`,
`hardyNormPow_congr`, `greenFn_neg` and `lintegral_torusMeasure₂`.

## Helper lemmas added

**Namespace convention.**
* All helpers are in the namespace `RudinDiag.WP8`. The main file always refers to them with
  the `WP8.` prefix.
* Reason: while I was working, `Basic.HardyBergman` gained a declaration
  `RudinDiag.aemeasurable_of_continuousOn_of_ae` with the same name as one of my helpers. That
  broke the import.
* Lean resolves a bare identifier in namespace `RudinDiag` to `RudinDiag.foo` before an opened
  `RudinDiag.WP8.foo`. So `open WP8` would not protect against future clashes; the explicit
  prefix does.

`WP8/Slices.lean` (generic):
* `ins x ξ = (x₁, x₂, ξ)` with `ins_zero`, `ins_one`, `tail_tail_ins`, `ins_eta`, `ins_const`,
  `smul_ins`, `norm_ins`, `ins_mem_ball`, `mem_ball_of_ins_mem_ball` and `continuous_ins`.
* `norm_finCons`: `‖Fin.cons a ζ‖ = max ‖a‖ ‖ζ‖`.
* The linear part `insL` (with `insL_apply`, `ins_eq_insL_add`) and `hasFDerivAt_ins`.
* Analyticity: `analyticAt_finCons`, `analyticAt_ins`, `analyticOnNhd_comp_of_mapsTo`, and
  `analyticOnNhd_comp_smul` for dilations `f(r • φ e)`.
* `insEquiv`, `measurePreserving_insEquiv` and `lintegral_pi_ins`: Tonelli along `ins`,
  `μ^{n+2} = μⁿ ⊗ (μ ⊗ μ)`, with only an `AEMeasurable` hypothesis.
* `aemeasurable_of_continuousOn_of_ae` and `measurable_indicator_of_continuousOn` (the
  extension by zero of a function continuous on an open set is measurable).

`WP8/Box.lean`:
* `boxK = D̄(1/4,1/8) × D̄(-1/4,1/8)` and the open box `boxU ⊆ boxK`. On `boxK`:
  * `|z_j| ≤ 3/8`;
  * `|z₁ - z₂| ≥ 1/4`;
  * `log(10/9) ≤ -G(z₁,z₂)` (`log_le_neg_greenFn`);
  * `poisson_le_three`.

`Polydisc.lean`:
* Chain and inequality: `ae_chainMeasure_norm_le`, `ae_torusMeasure_norm_le`,
  `ae_prod_of_ae`, `continuousOn_enorm_rpow`, `analyticOnNhd_merge_slice`, `finCons_const`,
  `aemeasurable_dilate`.
* `hPair`:
  * `hPair_ins`, which holds by `rfl`;
  * `hPair_eq_fderiv`, an explicit formula through `fderiv ℂ f` in the directions
    `ins (1,0) 0`, `ins (0,1) 0` and one second derivative. It follows from `hq_eq_fderiv` and
    the chain rule for the affine map `x ↦ ins x ξ`.
* Step A:
  * `dilSlice f r ξ x = f(r • ins x ξ)`;
  * `defectInt n p f r = ε(r)`;
  * `stepA_le`: `C(r) + ε(r) ≤ ‖f‖^p`;
  * `tendsto_defectInt`: `ε(r) → 0`.
* Step B:
  * `hPow p f = h f^N` with `N = ⌊p-2⌋₊`;
  * `hq_dilSlice`: `h_q(G_{r,ξ})(z) = r · h(r z, r ξ)`;
  * `measNu n = m_n ⊗ (μ⊗μ)|_K`;
  * the two Cauchy–Schwarz factors `aFun`, `bFun`, with `enorm_hPow_le`, `aFun_sq_le`,
    `lintegral_aFun_le`, `lintegral_bFun_le`;
  * Poisson majorization: `enorm_rpow_le_three_lintegral`, `enorm_rpow_le_nine_lintegral`;
  * Cauchy–Schwarz: `lintegral_hPow_le`, then `tendsto_lintegral_hPow` (`L(r) → 0`);
  * monotone means: `lintegral_hPow_mono`;
  * Fatou: `lintegral_hPow_eq_zero`;
  * the box argument: `hPow_ins_smul_eq_zero`;
  * the `H¹` norm of the slice vanishes: `hPow_ins_eq_zero`;
  * the identity theorem: `hPow_eqOn_zero`.
* Steps C–D: `ins_tail_tail_eq_update`, `zero_propagate` (rigidity in the `(0,1)` slices),
  `comp_perm_mem_polydisc`, `analyticOnNhd_comp_perm`, `zero_propagate_pair` (the pair
  `(0,j)` through `Equiv.swap 1 j`), `diag_eq_zero_of_eq_zero` (propagation to the diagonal).
* Equality cases:
  * `enorm_exp_ofReal_mul_rpow`: `|e^{cu}|^s = |e^u|^{cs}`;
  * `smul_mem_polydisc`, `const_mem_polydisc`;
  * `hardyNormPow_eq_of_enorm_rpow_eq` and `bergmanNormPow_eq_of_enorm_rpow_eq`: the norms
    depend only on `|f|^p` inside the (poly)disc.

## Interface changes

None. Changes visible from outside this file:
* the new import of `RudinDiag.WP8.Box`;
* the new declarations in `RudinDiag.WP8`;
* the reordering described above.

## Problems in the blueprint

Nothing blocking. The blueprint's argument (with the M1 repair) goes through as written. The
following points were left open or needed a different route in Lean:

1. **Merge step, measurability (§2).** `lintegral_torusMeasure_succ` needs `ζ ↦ ∫ |g(w,ζ)|^p
   dν_k(w)` to be a.e.-measurable for `m_{n+1}`. I got this from
   `AEMeasurable.lintegral_prod_right'`, applied to `(ζ, w) ↦ |g(w,ζ)|^p`. That function is
   continuous on an open set that carries `m_{n+1} ⊗ ν_k`.
2. **Step B, measurability.** All integrands of Step B use the extensions by zero
   `polydisc.indicator f`, `polydisc.indicator h` and `polydisc.indicator H`.
   * These extensions are Borel measurable.
   * They agree with `f`, `h` and `H` on the support of the measures.
   * So every Tonelli, Cauchy–Schwarz and Fatou step has a measurable integrand. Without them,
     `f` is arbitrary off the polydisc.
3. **Step B, the a.e. pointwise bound.** The bound `|H| ≤ Φ^{1/2}|f|^{s/2}` holds only outside
   the null set `{f = 0, h ≠ 0}`. I use it in iterated form: for every `ξ` on the torus, then
   for a.e. `z`. Tonelli (measurable integrands) then returns to the product measure. This
   avoids proving that the bad set is measurable in `(ξ, z)`.
4. **Step B, the factor `r`.** `Φ_{G_{r,ξ}} = r²|f|^{2q-4}|h|²`. I restricted to
   `r ∈ (1/2, 1)` and absorbed `r² ≥ 1/4` into the constant: `∫ aFun² ≤ (2/(q² log(10/9)))·ε(r)`.
5. **Step B, choice of `K`.**
   * The blueprint takes `K = {|z_j| ≤ 1/2, |z₁-z₂| ≥ 1/4}` with `c_K = log(5/4)`.
   * I used the product of discs `K = D̄(1/4,1/8) × D̄(-1/4,1/8)` with `c_K = log(10/9)`
     and `P ≤ 3`.
   * Its interior contains the explicit open box `U = D(1/4,1/8) × D(-1/4,1/8)`. That makes
     the full-support step a statement about boxes.
6. **Step B, from `∬_{K×𝕋ⁿ}|H(z,σξ)| = 0` to `H = 0`.** I did not use continuity of
   `z ↦ ∫_{𝕋ⁿ}|H(z,σξ)| dm`. Instead:
   * the integrand `(ξ,z) ↦ |H(z,σξ)|` is jointly continuous;
   * `m_n ⊗ (μ⊗μ)|_K` gives positive mass to every open box `V₁ × V₂` with `V₁` meeting
     `𝕋ⁿ` and `V₂ ⊆ U` (`torusMeasure_pos_of_isOpen` times `diskMeasure_prod_pos_of_isOpen`);
   * so `H(z, σξ) = 0` for all `z ∈ U`, `ξ ∈ 𝕋ⁿ` and `σ ∈ (0,1)`;
   * then `‖H(z,·)‖_{H¹(𝔻ⁿ)} = 0` and `eqOn_zero_of_hardyNormPow_eq_zero` apply, as in the
     blueprint.

   This avoids continuity of parametric integrals.
7. **`f ≡ 0` in `hPair_eq_zero_of_eq`.** The scaffold statement has no hypothesis `f ≢ 0`.
   The blueprint's last step ("on the nonempty open set `{f ≠ 0}` this forces `h = 0`") assumes
   one. If `f ≡ 0` on the polydisc, then `hPair ≡ 0` directly from the `fderiv` formula, since
   `f` and `fderiv f` vanish there.
8. **Analyticity of `hPair`.** The blueprint says "partial derivatives of `f`". In Lean this
   takes an explicit formula (`WP8.hPair_eq_fderiv`): `hq_eq_fderiv` for the slice
   `x ↦ f(ins x ξ)`, plus the chain rule for its affine inclusion, including one second
   derivative of `f`.

## New observations about the paper (for the notebook)

* **Simplification (Step B).** The paper uses subharmonicity "first in `ζ` and then in `w`".
  In the interior route only monotone integral means in `ξ` (`p = 1`, of the holomorphic
  function `h f^N`) are needed. In the slice variables `w = (z₁,z₂)`, Fatou's lemma (`r → 1`
  with `σ` fixed) and full support of `μ ⊗ μ` on boxes are enough. No subharmonicity in `w`
  is used.
* **Simplification (Step B).** Any compact `K` away from the diagonal with `-G` bounded below
  works. Taking `K` to be a product of two disjoint closed discs makes the "a.e. ⇒ everywhere"
  step a product-measure statement.
* **Clarification (Theorem 3.2 proof, the function `h`).** `h` built from two variables of a
  `d`-variable `f` is jointly holomorphic in all `d` variables. The proof uses this for the
  identity theorem and for the monotone means in the remaining variables. It holds because
  `h_q` is a polynomial in `f` and its first and mixed second partial derivatives. The paper
  uses it implicitly.
* **Clarification (equality case `⇐`).** Neither `f ∈ H^p` nor `a^{(d-1)} ∈ A²_d` is needed to
  show that `f = (a[z])^{2/p}` is extremal. `‖a[z]‖_{H²} = ‖D_d(a[z])‖_{A²_d}` holds for every
  `a` holomorphic in `𝔻` (both sides may be `∞`), and `|f|^p = |a[z]|²` pointwise. The value
  `a[w,…,w] = a^{(d-1)}(w)/(d-1)!` is not needed either. This confirms and slightly extends
  minor issue 10 of `reviews/blueprint-review-10-12-main.md`.
* **Confirmation (Step D).** Propagation along the pairs `(1, j)`, `j = 2,…,d` (Lean indices
  `(0, j)`), with the same `w` each time, reaches `(w,…,w)`. It needs only transpositions
  `(2 j)` of the `(1,2)` result. The full equality argument (Steps A–B) is re-run for
  `f∘(2 j)` via permutation invariance of both norms.
* **Formalization note.** Theorem 3.2 is proved uniformly for `d = n + 2`, `n ≥ 0`.
  `torusMeasure 0` is a Dirac mass, so `d = 2` needs no separate treatment. This includes the
  base of the chain induction, `J^{(0)}_k(g) = ∫ |g(w, ())|^p dν_k`.
* **Formalization note (process).** Other agents' `lake build` runs temporarily delete
  `.olean` files of shared upstream modules ("object file … does not exist"). They also add
  new helper names to shared namespaces, which can clash with helpers in downstream files. A
  per-WP helper namespace used with an explicit prefix avoids such clashes.
