/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Polydisc
public import RudinDiag.Applications.Nikolskii
public import RudinDiag.Applications.Khinchin
public import RudinDiag.Applications.Douglas
public import RudinDiag.Applications.KhinchinUpper
public import RudinDiag.Applications.DouglasBoundary

/-!
# Main results, indexed by the numbering of `paper/rudinfinal.tex`

* Theorem 1.1, `(eq:mainbound)`: `diag_bergman_le_hardy` (for `2 ≤ p`);
  audit form with the norms unfolded: `thm_1_1_le`.
* Theorem 1.1, equality: `diag_bergman_eq_hardy_iff`, `ne_zero_of_diag_bergman_eq_hardy`,
  `exists_log_divDiff₂`.
* Lemma 1.2: `green_bidisc` (uniform version `green_bidisc_chain`).
* `𝒬 = 𝓛𝓛̄ = 𝓛̄𝓛`, `𝒬|f|² = |𝓛f|²`, `16𝒬u = Δ₁Δ₂(|z₁-z₂|²u)`: `Qop_eq_Lbar_L`, `Qop_normSq`,
  `sixteen_Qop_eq_lap_lap`.
* Lemma 2.1 (a), (b): `green_representation`, `green_boundary`.
* Theorem 2.2: `rudin_bidisc_le`, `rudin_bidisc_eq_iff`, `hardyNormPow₂_divDiff₂`.
* Area of `a(𝔻)` after Theorem 2.2: `volume_image_eq`, `divDiff₂_ne_zero_of_injOn`,
  `injOn_of_divDiff₂_ne_zero`.
* Lemma 2.3, `(eq:chainrule)`, `(eq:quadratic)`: `positivity_bidisc`, `Lop_regPow`, `Qop_regPow`.
* Lemma 2.4: `onevar`.
* Lemma 2.5: `rigidity_of_branches` (analytic form `rigidity`).
* `(eq:dd)` and its properties: `divDiff`, `hasSum_divDiff`, `analyticOnNhd_divDiff`,
  `divDiff_diag`, `divDiff_perm`.
* Theorem 3.1, `(eq:binom)`: `rudin_polydisc_le`, `rudin_polydisc_eq_iff`,
  `integral_norm_rpow_weightedDiskMeasure`.
* Theorem 3.2, `(eq:maindbound)`, `(eq:chain)`: `polydisc_bergman_le_hardy`,
  `polydisc_bergman_eq_hardy_iff`, `chainIntegral_full_le`.
* Lemma 3.3: `green_boundary_weighted`.
* `(eq:Lkdef)` and the `16𝒬_k` identity: `Lop_weighted_eq_paper`,
  `sixteen_Qop_weighted_eq_paper`, `sixteen_Qop_eq_lap₂_Wk`.
* Lemma 3.4: `green_bidisc_weighted`.
* Lemma 3.5: `positivity_weighted`.
* Corollary 4.1, `(eq:nikolskii)` and the trigonometric version: `nikolskii`, `nikolskii_trig`.
* Corollary 4.2: `khinchin_bounds` (both bounds, as printed); lower bound
  `khinchin_lower_bound`, `hardyNormPow_sum_gt`, `hardyNormPow_linear`; upper bound
  `khinchin_upper_bound`.
* The facts quoted in §4.2: Khinchin's inequality for Steinhaus variables
  `khinchin_inequality`, `(eq:Bpd)` `khinchinConstPow_eq`, strict monotonicity in `d`
  `strictMono_khinchinConstPow`, optimality of the constant `tendsto_khinchinConstPow`.
* `(eq:adjoint)`: `diagAdjoint`, `diagAdjoint_deriv`, `diagAdjoint_diag`.
* Corollary 4.3, `(eq:boundary)`: `douglas_radialLimit_le`, `douglas_radialLimit_eq_iff`, for
  every `a` with `a' ∈ A^p`; the boundary values are the radial limits `radialLimit`, which exist
  a.e. (`ae_tendsto_radialLimit`).
  Hardy-norm form (every holomorphic `a`): `douglas_le`, `douglas_eq_iff`,
  `bergmanNormPow_le_hardyNormPow₂_diagAdjoint`; the two forms agree by
  `hardyNormPow₂_divDiff₂_eq_radialLimit`.  For `a` holomorphic near the closed disc, with the
  values of `a` itself: `douglas_boundary`, `douglas_boundary_eq_iff`.
* Douglas' formula (`p = 2`): `douglas_formula_radialLimit` (every `a` with `a' ∈ A²`),
  `douglas_formula`, `douglas_formula_boundary`.
* Final remark of §4 (`D*D` is not contractive on `H^p`): `diagAdjoint_diag_not_contractive`.

The `example`s below check at compile time that every declaration of the table exists.

Blueprint: `blueprint/README.md`.
-/

public section

open MeasureTheory

namespace RudinDiag

/-- Theorem 1.1, inequality, with the norms written out in Mathlib terms, for auditing:
`∫_𝔻 |f(w,w)|^p dμ ≤ sup_{0<r<1} ∫_{𝕋²} |f(rz)|^p dm₂(z)`. -/
theorem thm_1_1_le {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ × ℂ) 1)) :
    ∫⁻ w, ‖f (w, w)‖ₑ ^ p ∂diskMeasure ≤
      ⨆ r ∈ Set.Ioo (0 : ℝ) 1, ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂(circleMeasure.prod circleMeasure) := by
  have h := diag_bergman_le_hardy hp hf
  rwa [bergmanNormPow, weightedDiskMeasure_two] at h

example := @diag_bergman_le_hardy
example := @diag_bergman_eq_hardy_iff
example := @ne_zero_of_diag_bergman_eq_hardy
example := @exists_log_divDiff₂
example := @green_bidisc
example := @green_bidisc_chain
example := @Qop_eq_Lbar_L
example := @Qop_normSq
example := @sixteen_Qop_eq_lap_lap
example := @green_representation
example := @green_boundary
example := @rudin_bidisc_le
example := @rudin_bidisc_eq_iff
example := @hardyNormPow₂_divDiff₂
example := @volume_image_eq
example := @divDiff₂_ne_zero_of_injOn
example := @injOn_of_divDiff₂_ne_zero
example := @positivity_bidisc
example := @Lop_regPow
example := @Qop_regPow
example := @onevar
example := @rigidity_of_branches
example := @rigidity
example := @hasSum_divDiff
example := @analyticOnNhd_divDiff
example := @divDiff_diag
example := @divDiff_perm
example := @rudin_polydisc_le
example := @rudin_polydisc_eq_iff
example := @integral_norm_rpow_weightedDiskMeasure
example := @polydisc_bergman_le_hardy
example := @polydisc_bergman_eq_hardy_iff
example := @chainIntegral_full_le
example := @green_boundary_weighted
example := @Lop_weighted_eq_paper
example := @sixteen_Qop_weighted_eq_paper
example := @sixteen_Qop_eq_lap₂_Wk
example := @green_bidisc_weighted
example := @positivity_weighted
example := @nikolskii
example := @nikolskii_trig
example := @khinchin_lower_bound
example := @hardyNormPow_sum_gt
example := @hardyNormPow_linear
example := @khinchin_upper_bound
example := @khinchin_bounds
example := @khinchin_inequality
example := @khinchinConstPow_eq
example := @strictMono_khinchinConstPow
example := @tendsto_khinchinConstPow
example := @diagAdjoint_deriv
example := @diagAdjoint_diag
example := @douglas_le
example := @douglas_eq_iff
example := @bergmanNormPow_le_hardyNormPow₂_diagAdjoint
example := @douglas_boundary
example := @douglas_boundary_eq_iff
example := @douglas_formula
example := @douglas_formula_boundary
example := @ae_tendsto_radialLimit
example := @hardyNormPow₂_divDiff₂_eq_radialLimit
example := @douglas_radialLimit_le
example := @douglas_radialLimit_eq_iff
example := @douglas_formula_radialLimit
example := @diagAdjoint_diag_not_contractive

end RudinDiag
