/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Polydisc

/-!
# Corollary 4.2: a lower bound in Khinchin's inequality for Steinhaus variables

`B_{p,d} = sup_{‖a‖₂ = 1} ‖∑ aⱼ zⱼ‖_{H^p(𝔻^d)}`; we work with `B_{p,d}^p` and prove the lower
bound `d^{p/2} Γ(d) Γ(1+p/2)/Γ(d+p/2) < B_{p,d}^p` of Corollary 4.2.  The upper bound
`B_{p,d}^p < Γ(1+p/2)` is quoted in the paper from [BOCS2023, Lemma 5.1] and is not
formalized.

Blueprint: `blueprint/modules/13-applications.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-- `B_{p,d}^p`, the `p`-th power of the best constant in Khinchin's inequality. -/
def khinchinConstPow (p : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1), hardyNormPow d p (fun z => ∑ j, a j * z j)

/-- For linear polynomials the Hardy norm is the torus integral, i.e. `𝔼|∑ aⱼ Zⱼ|^p` for
independent Steinhaus variables `Zⱼ`. -/
theorem hardyNormPow_linear {d : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) = ∫⁻ ζ, ‖∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d := by
  sorry

/-- The strict inequality for `z₁ + ⋯ + z_d`. -/
theorem hardyNormPow_sum_gt {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < hardyNormPow d p (fun z => ∑ j, z j) := by
  sorry

/-- **Corollary 4.2** (lower bound). -/
theorem khinchin_lower_bound {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < khinchinConstPow p d := by
  sorry

end RudinDiag
