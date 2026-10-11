# Implementation report — WP7 (Theorem 1.1: `RudinDiag/MainBidisc.lean`)

File: `RudinDiag/MainBidisc.lean` (457 lines). No helper files were created under
`RudinDiag/WP7/`.

## Status

All four `sorry`s are closed. No scaffold statement was changed.

| Declaration | Status |
| --- | --- |
| `diag_bergman_le_hardy` (eq:mainbound, all `2 ≤ p`) | proved |
| `ne_zero_of_diag_bergman_eq_hardy` (extremals are zero-free, `p > 2`) | proved |
| `diag_bergman_eq_hardy_iff` (equality cases, `p > 2`) | proved |
| `exists_log_divDiff₂` (the branch clause is automatic) | proved |

Checks:
* `scripts/check_file.sh RudinDiag/MainBidisc.lean`: exit 0, no warnings, 0 `sorry`.
* The same command with `-DwarningAsError=true` added: exit 0.
* I checked that the linter options take effect: a scratch file with a line over 100
  characters produces the `longLine` warning under the same flags.
* The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `set_option` or
  `nolint`, and no line is longer than 100 characters.
* `#print axioms` for the four theorems gives `propext, Classical.choice, Quot.sound` plus
  `sorryAx`. The `sorryAx` comes only from upstream statements that other WPs are still
  proving (list below). The file will be axiom-clean once those are proved.

**Declaration order.** `ne_zero_of_diag_bergman_eq_hardy` now comes before
`diag_bergman_eq_hardy_iff`, because the latter uses it. `exists_log_divDiff₂` is last. The
statements are unchanged character for character. Comparator matches theorems by name, so the
order does not matter there. The "Exact Lean declarations" block in
`blueprint/modules/11-main-bidisc.md` still shows the old order and will change when
`scripts/sync_blueprint.py` is next run.

**Upstream statements used** (fixed statements; some proofs are still in progress):
* `Defect`: `step_le`, `defect_lower_bound`, `defectDensity`.
* `Basic.HardyBergman`: `bergmanNormPow_le_liminf`, `tendsto_bergman_dilation`,
  `lintegral_le_hardyNormPow₂`, `analyticOnNhd_diag₂`, `bergmanNormPow_congr`,
  `hardyNormPow₂_congr`, `eqOn_zero_of_hardyNormPow₂_eq_zero`.
* `Operators`: `analyticOnNhd_hq`, `hq_dilation`.
* `Rigidity`: `rigidity`.
* `Basic.HolLog`: `exists_analytic_log`.
* `RudinPolydisc`: `rudin_bidisc_eq_iff`, `hardyNormPow₂_divDiff₂`.
* `DividedDifference`: `analyticOnNhd_divDiff₂`.
* `Basic.Area`: `volume_image_eq`, `injOn_of_divDiff₂_ne_zero`, `divDiff₂_ne_zero_of_injOn`.
* `GreenDisc`: `greenFn_neg`.
* `Basic.Measures`: `diskMeasure_prod_pos_of_isOpen`, `lintegral_torusMeasure₂` (the
  `AEMeasurable` version), `aemeasurable_torusMeasure₂_of_continuousOn`,
  `ae_torusMeasure₂_norm_eq_one`, `ae_weightedDiskMeasure_mem`, `ae_diskMeasure_mem`,
  `weightedDiskMeasure_two`, `chainMeasure_one`.

`measurable_indicator_unitDisc`, `hardyNormPow₂_eq_lintegral` and `greenFn_nonpos` were not
needed.

## Helper lemmas added (all `private`)

Bidisc and dilations:
* `mk_mem_bidisc`, `fst_mem_unitDisc`, `snd_mem_unitDisc`, `norm_real_smul`.
* `smul_mem_bidisc`: `‖z‖ < r⁻¹ → r • z ∈ 𝔻²`. `smul_mem_bidisc_of_le`: the same with `‖z‖ ≤ 1`.
* `analyticOnNhd_dilation`: `f(r ·)` is analytic on `ball 0 r⁻¹`. `exists_dilation` gives the
  hypothesis `∃ R > 1, …` that `step_le` and `defect_lower_bound` take.
* `dilation_diag`: `f(r • (w,w)) = diag₂ f (r w)`.
* `aemeasurable_dilation_torus`: `z ↦ ‖f(r • z)‖ₑ^p` is a.e.-measurable for `m₂`.

Measure theory on `μ ⊗ μ`:
* `ae_diskMeasure_prod_mem`: `μ ⊗ μ` is concentrated on `𝔻²`.
* `aemeasurable_of_continuousOn_bidisc`: a function continuous on `𝔻²` is a.e.-measurable
  for `μ ⊗ μ`.
* `measurable_greenFn` (by `fun_prop`).

Norm transfer:
* `bergmanNormPow_zero`, `hardyNormPow₂_zero` (for `p > 0`).
* `hardyNormPow₂_eq_of_enorm_rpow_eq`, `bergmanNormPow_diag₂_eq_of_enorm_rpow_eq`: if
  `|F|^a = |f|^b` on `𝔻²`, then both norms agree.
* `enorm_exp_rpow`: `‖e^w‖ₑ^s = ofReal (exp (s · Re w))`.

Extremals:
* `defectIntegrand p g` (private `def`): the integrand of `defect_lower_bound`.
* `aemeasurable_defectIntegrand`: it is a measurable function of `(z, g z, h_q g z)`, and the
  map `z ↦ (z, g z, h_q g z)` is continuous on `𝔻²`.
* `tendsto_defect_zero`: `Θ_r → 0` as `r → 1⁻`, via `Θ_r ≤ ‖f‖^p − ∫|Df_r|^p`
  (ENNReal subtraction, using `‖f‖^p < ⊤`) and `tendsto_bergman_dilation`.
* `tendsto_defectIntegrand`: pointwise convergence where `f ≠ 0`, via `hq_dilation` and the
  continuity at `r = 1` of `r ↦ |f(rz)|^{2q−4} |r · h_q f(rz)|²`.
* `lintegral_defectIntegrand_eq_zero`: Fatou along `𝓝[<] 1` gives `∬ (−G) Φ_f = 0`.
* `one_sub_mul_conj_ne_zero`; `continuousAt_greenFn` (continuity off the diagonal in `𝔻²`).
* `hq_eq_zero_of_defect`: a local positivity argument (see below).
* `exists_ne_zero_offDiag`: if `f ≢ 0`, then `f(z₀) ≠ 0` at some `z₀ ∈ 𝔻²` with `z₀.1 ≠ z₀.2`
  (perturb in `z₁`).
* `hq_eq_zero_of_extremal`: `h_q f ≡ 0` on `𝔻²`, by the identity theorem
  (`eqOn_zero_of_preconnected_of_eventuallyEq_zero`) from a neighbourhood of `z₀`.

## Interface changes

None.

## Problems in the blueprint

No mathematical problems; the blueprint's proof route works. Implementation-level remarks:

1. **Fatou in `r` for the defect term (§3 step 3).** `lintegral_liminf_le'` needs every
   member of the family to be a.e.-measurable. That fails for `r ∉ (0,1)`, where `f(r ·)` is
   uncontrolled on `𝔻²`. The indicator trick of review M3 (`measurable_indicator_unitDisc`)
   does not apply directly here, because the integrand contains derivatives of the dilation.
   The simplest fix is to truncate in the parameter: use `F r := if r ∈ (0,1) then Θ-integrand
   else 0`. For `r ∈ (0,1)`, a.e.-measurability follows because the integrand is a measurable
   function of `(z, f_r z, h_q f_r z)`, which is continuous on `𝔻²`. The ite
   `1_{f_r ≠ 0}` is harmless in this form. The family agrees with the original eventually in
   `𝓝[<] 1`.
2. **§3 step 4 (a.e. ⇒ everywhere).** No a.e. statement or measurability of `Φ_f` is needed.
   Suppose `h_q f(z₀) ≠ 0` at a point `z₀ ∈ 𝔻²` with `f(z₀) ≠ 0` and `z₀.1 ≠ z₀.2`. Then the
   real integrand `2q²(−G)|f|^{2q−4}|h_q f|²` is continuous and positive at `z₀`, so it is
   bigger than half its value on an open `U ∋ z₀`. Hence
   `∬ ≥ ofReal(c/2) · (μ⊗μ)(U) > 0` (`diskMeasure_prod_pos_of_isOpen`). Applied at every point
   of a neighbourhood of a single `z₀`, this gives `h_q f = 0` near `z₀`, and the identity
   theorem gives `h_q f ≡ 0`. So the blueprint's "open set `V \ Δ`" is needed only near one
   point.
3. **Lean's convention `G(z,z) = log 0 = 0`** makes the integrand vanish on the diagonal, so
   the point `z₀` must be off the diagonal. `exists_ne_zero_offDiag` handles this; it is a
   one-line perturbation in the paper, but it has to be stated.

## New observations about the paper (for the notebook)

* **Redundancy in the equality statement of Theorem 1.1.** For `f ∈ H^p(𝔻²)` of the form
  `f = (a[z₁,z₂])^{2/p}`, finite area of `a(𝔻)` is automatic. The reason is
  `|f|^p = |a[z]|²` on `𝔻²`, so
  `π⁻¹ area(a(𝔻)) = ‖a'‖²_{A²} = ‖a[·]‖²_{H²} = ‖f‖^p_{H^p} < ∞`.
  In the "if" direction the formalization uses only `f ∈ H^p` (through
  `hardyNormPow₂_divDiff₂`) and never uses the area hypothesis. The area clause is needed
  only to describe, without assuming `f ∈ H^p`, which branches `(a[z])^{2/p}` belong to
  `H^p`. This is consistent with the paper but worth stating explicitly.
* **The forward half of "equality iff the Green term vanishes" (l. 233–234)** needs only two
  facts: `∫_{𝕋²}|f_r|^p ≤ ‖f‖^p` (the definition of the norm as a supremum) and
  `∫|Df_r|^p dμ → ‖Df‖^p` (`tendsto_bergman_dilation`). No monotonicity of the torus means is
  used. This confirms N10 and the review.
* **The passage "a.e., and hence everywhere, in the open set `{f ≠ 0}`" (l. 237–238)** can be
  shortened. It is enough to get `𝓛(f^{p/2}) = 0` near one point of `{f ≠ 0}` off the
  diagonal, by local positivity of a continuous integrand and the full support of `μ ⊗ μ`.
  The identity theorem for the analytic function `h_q f` then gives `h_q f ≡ 0` on all of
  `𝔻²`. In particular the statement "`G < 0` a.e." and the nullity of the diagonal are not
  needed.
* **Fatou in `r` for the Green term.** In the formalization the integrands for `r ∉ (0,1)`
  have to be discarded (truncation in the parameter) before Fatou applies. This is invisible
  on paper, but it is the only measurability subtlety of the whole proof of Theorem 1.1.
* **The inequality holds for `p = 2` by the same argument** (it is `step_le` with `k = 2`,
  then Fatou). No separate appeal to Rudin's coefficient argument is needed for the
  inequality; Theorem 2.2 is used only for the equality cases.
