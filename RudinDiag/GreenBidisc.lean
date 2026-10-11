/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Operators
import RudinDiag.GreenDisc

/-!
# The defect formulas on the bidisc (Lemmas 1.2 and 3.4)

For `u` of class `C⁴` on a neighbourhood of the closed bidisc,
`∫_𝕋 ∫ u(w,ζ) dν_{k-1}(w) dm(ζ) = ∫_𝔻 Du dμ_k - 2/(k-1)² ∫_𝔻 ∫_𝔻 G 𝒬_k u dμ(z₂) dμ_k(z₁)`,
for every `k ≥ 2`; `k = 2` is Lemma 1.2 and `k ≥ 3` is Lemma 3.4.

Blueprint: `blueprint/modules/06-green-bidisc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ComplexConjugate ENNReal Real

namespace RudinDiag

/-- Uniform statement of Lemmas 1.2 and 3.4 (`k ≥ 2`, `ν₁ = m`, `ν_k = μ_k`). -/
theorem green_bidisc_chain {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ}
    (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ ζ, ∫ w, u (w, ζ) ∂chainMeasure (k - 1) ∂circleMeasure =
      ∫ w, u (w, w) ∂weightedDiskMeasure k -
        (2 / ((k : ℂ) - 1) ^ 2) * ∫ z₁, ∫ z₂, (greenFn z₁ z₂ : ℂ) *
          Qop (-1) (weightConst k) u (z₁, z₂) ∂diskMeasure ∂weightedDiskMeasure k := by
  sorry

/-- **Lemma 1.2.** -/
theorem green_bidisc {u : ℂ × ℂ → ℂ} (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ z, u z ∂torusMeasure₂ =
      ∫ w, u (w, w) ∂diskMeasure -
        2 * ∫ z, (greenFn z.1 z.2 : ℂ) * Qop (-1) 1 u z ∂(diskMeasure.prod diskMeasure) := by
  sorry

/-- **Lemma 3.4** (`k ≥ 3`). -/
theorem green_bidisc_weighted {k : ℕ} (hk : 3 ≤ k) {u : ℂ × ℂ → ℂ}
    (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ ζ, ∫ w, u (w, ζ) ∂weightedDiskMeasure (k - 1) ∂circleMeasure =
      ∫ w, u (w, w) ∂weightedDiskMeasure k -
        (2 / ((k : ℂ) - 1) ^ 2) * ∫ z₁, ∫ z₂, (greenFn z₁ z₂ : ℂ) *
          Qop (-1) (weightConst k) u (z₁, z₂) ∂diskMeasure ∂weightedDiskMeasure k := by
  sorry

end RudinDiag
