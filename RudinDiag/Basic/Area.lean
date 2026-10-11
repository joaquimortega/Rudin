/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Area of the image of a univalent function

For `a` holomorphic and injective on `𝔻`, `area(a(𝔻)) = ∫_𝔻 |a'|² dA = π ‖a'‖²_{A²(𝔻)}`.
In particular `a(𝔻)` has finite area if and only if `a' ∈ A²(𝔻)`.  We also show that the
divided difference of a univalent function has no zeros (so that `(a[z₁,z₂])^{2/p}` has an
analytic branch).

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal Real

namespace RudinDiag

/-- The area formula for univalent holomorphic maps of the disc. -/
theorem volume_image_eq {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) :
    volume (a '' unitDisc) = ENNReal.ofReal π * bergmanNormPow 2 2 (deriv a) := by
  sorry

/-- The derivative of a univalent holomorphic function does not vanish. -/
theorem deriv_ne_zero_of_injOn {a : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (ha : AnalyticOnNhd ℂ a U) (hinj : InjOn a U) {w : ℂ} (hw : w ∈ U) : deriv a w ≠ 0 := by
  sorry

/-- The divided difference of a univalent function has no zeros in the bidisc. -/
theorem divDiff₂_ne_zero_of_injOn {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) {z : ℂ × ℂ} (hz : z ∈ bidisc) : divDiff₂ a z ≠ 0 := by
  sorry

/-- Conversely, if the divided difference has no zeros, then `a` is univalent. -/
theorem injOn_of_divDiff₂_ne_zero {a : ℂ → ℂ} (h : ∀ z ∈ bidisc, divDiff₂ a z ≠ 0) :
    InjOn a unitDisc := by
  sorry

end RudinDiag
