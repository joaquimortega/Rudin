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

/-- **Corollary 4.3**, inequality, in Hardy-norm form. -/
theorem douglas_le {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    bergmanNormPow 2 p (deriv a) ≤ hardyNormPow₂ p (divDiff₂ a) := by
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

end RudinDiag
