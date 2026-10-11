/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Defect
import RudinDiag.Rigidity
import RudinDiag.RudinPolydisc
import RudinDiag.Basic.HardyBergman
import RudinDiag.Basic.HolLog
import RudinDiag.Basic.Area

/-!
# Theorem 1.1: contractivity of `D : H^p(𝔻²) → A^p(𝔻)` for `p ≥ 2`, and its extremals

Blueprint: `blueprint/modules/11-main-bidisc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- **Theorem 1.1**, inequality `(eq:mainbound)`; valid for all `2 ≤ p` (the case `p = 2` is
Rudin's Theorem 2.2). -/
theorem diag_bergman_le_hardy {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) :
    bergmanNormPow 2 p (diag₂ f) ≤ hardyNormPow₂ p f := by
  sorry

/-- **Theorem 1.1**, equality cases (`2 < p`): for `f ∈ H^p(𝔻²)`, equality holds iff `f ≡ 0`
or `f` is an analytic branch of `(a[z₁,z₂])^{2/p}` with `a` univalent on `𝔻` and `a(𝔻)` of
finite area. -/
theorem diag_bergman_eq_hardy_iff {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤) :
    bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f ↔
      EqOn f 0 bidisc ∨
        ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ InjOn a unitDisc ∧
          volume (a '' unitDisc) < ⊤ ∧
          ∃ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ bidisc ∧
            (∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a z) ∧
            ∀ z ∈ bidisc, f z = exp (((2 / p : ℝ) : ℂ) * ℓ z) := by
  sorry

/-- The branch condition in Theorem 1.1 is automatic: for univalent `a`, `a[z₁,z₂]` has an
analytic logarithm on the bidisc. -/
theorem exists_log_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) :
    ∃ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ bidisc ∧ ∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a z := by
  sorry

/-- Extremals for `p > 2` have no zeros in the bidisc. -/
theorem ne_zero_of_diag_bergman_eq_hardy {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤)
    (heq : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f) (hne : ¬ EqOn f 0 bidisc) :
    ∀ z ∈ bidisc, f z ≠ 0 := by
  sorry

end RudinDiag
