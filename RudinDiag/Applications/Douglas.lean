/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.MainBidisc

/-!
# Corollary 4.3: an `L^p` Douglas inequality

For `2 < p` and `a' ∈ A^p(𝔻)`: `‖a'‖^p_{A^p} ≤ ‖a[z₁,z₂]‖^p_{H^p(𝔻²)}`, with equality iff `a`
is affine.  The paper states the right-hand side as the boundary integral
`∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`; we prove that form for `a` holomorphic near the
closed disc, where the identification of the Hardy norm with the boundary integral is
elementary.  For `p = 2`, `D*` is an isometry `A²(𝔻) → H²(𝔻²)` (Douglas' formula).

Blueprint: `blueprint/modules/13-applications.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-- `𝓛` annihilates divided differences (paper, l. 80). -/
theorem Lop_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : Lop (-1) 1 (divDiff₂ a) z = 0 := by
  sorry

/-- **Corollary 4.3**, inequality, in Hardy-norm form (valid for `2 ≤ p`). -/
theorem douglas_le {p : ℝ} (hp : 2 ≤ p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    bergmanNormPow 2 p (deriv a) ≤ hardyNormPow₂ p (divDiff₂ a) := by
  have h := diag_bergman_le_hardy hp (analyticOnNhd_divDiff₂ ha)
  have : diag₂ (divDiff₂ a) = deriv a := funext fun w => divDiff₂_diag a w
  rwa [this] at h

/-- The inequality in the paper's form `‖g‖_{A^p} ≤ ‖D* g‖_{H^p}` (l. 437). -/
theorem bergmanNormPow_le_hardyNormPow₂_diagAdjoint {p : ℝ} (hp : 2 ≤ p) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g unitDisc) :
    bergmanNormPow 2 p g ≤ hardyNormPow₂ p (diagAdjoint g) := by
  sorry

/-- **Corollary 4.3**, equality cases. -/
theorem douglas_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : bergmanNormPow 2 p (deriv a) < ⊤) :
    bergmanNormPow 2 p (deriv a) = hardyNormPow₂ p (divDiff₂ a) ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  sorry

/-- **Corollary 4.3** in the paper's boundary form `(eq:boundary)`, for `a` holomorphic on a
neighbourhood of the closed disc. -/
theorem douglas_boundary {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure ≤
      ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

/-- Equality in the boundary form holds iff `a` is affine. -/
theorem douglas_boundary_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure =
        ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  sorry

/-- Douglas' formula: `D*` is an isometry from `A²(𝔻)` to `H²(𝔻²)`. -/
theorem douglas_formula {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitDisc) :
    hardyNormPow₂ 2 (diagAdjoint g) = bergmanNormPow 2 2 g := by
  sorry

/-- Douglas' formula in boundary form (paper, l. 453). -/
theorem douglas_formula_boundary {a : ℂ → ℂ} (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ (2 : ℝ) ∂torusMeasure₂ =
      ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure := by
  sorry

/-- `D* D` is not contractive on `H^p` for `2 < p` (final Remark of §4). -/
theorem diagAdjoint_diag_not_contractive {p : ℝ} (hp : 2 < p) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f bidisc ∧ hardyNormPow₂ p f < ⊤ ∧
      hardyNormPow₂ p f < hardyNormPow₂ p (diagAdjoint (diag₂ f)) := by
  sorry

end RudinDiag
