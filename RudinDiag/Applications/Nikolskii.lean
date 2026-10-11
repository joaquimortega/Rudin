/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.MainBidisc

/-!
# Corollary 4.1: a sharp Nikolskii-type estimate for polynomials

For `2 < p` and a polynomial `P` of degree at most `n`,
`‖P‖_{L^∞(𝕋)} ≤ (np/2 + 1)^{1/p} ‖P‖_{L^p(𝕋)}`; we state it as
`|P(ζ)|^p ≤ (np/2+1) ∫_𝕋 |P|^p dm` for every `ζ ∈ 𝕋`.  The trigonometric version
`‖T‖_∞ ≤ (np+1)^{1/p} ‖T‖_p` for `T = ∑_{|k| ≤ n} c_k e^{ikθ}` follows.

Blueprint: `blueprint/modules/13-applications.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-- **Corollary 4.1.** -/
theorem nikolskii {p : ℝ} (hp : 2 < p) {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖P.eval ζ‖ ^ p ≤ (n * p / 2 + 1) * ∫ ξ, ‖P.eval ξ‖ ^ p ∂circleMeasure := by
  sorry

/-- The trigonometric-polynomial version. -/
theorem nikolskii_trig {p : ℝ} (hp : 2 < p) (n : ℕ) (c : ℤ → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ζ ^ k‖ ^ p ≤
      (n * p + 1) * ∫ ξ, ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ξ ^ k‖ ^ p ∂circleMeasure := by
  sorry

end RudinDiag
