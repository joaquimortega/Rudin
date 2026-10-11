/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.HardyBergman
import RudinDiag.DividedDifference

/-!
# The case `p = 2` (Theorems 2.2 and 3.1)

Rudin's coefficient argument: the homogeneous expansion `f = ∑ P_n`, orthogonality of the
`P_n` on the torus and of `wⁿ` in `L²(μ_d)`, the moment formula `(eq:binom)`, and the
Cauchy–Schwarz inequality over `{|α| = n}`, whose cardinality is `binom(n+d-1, n)`.

Theorem 2.2 is deduced from the case `d = 2` of Theorem 3.1.

Blueprint: `blueprint/modules/09-rudin-p2.md`.
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped ENNReal

namespace RudinDiag

/-- The radial expansion `f(c z) = ∑ cⁿ pₙ(z,…,z)` along complex lines through `0`, for any power
series `p` of `f` at `0`, whenever `|c| ‖z‖_∞ < 1` (no assumption `z ∈ 𝔻^d`). -/
theorem hasSum_radial {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d))
    {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r)
    {z : Fin d → ℂ} {c : ℂ} (hz : ‖c‖ * ‖z‖ < 1) :
    HasSum (fun n => c ^ n * p n (fun _ => z)) (f (c • z)) := by
  sorry

/-- **Theorem 3.1**, inequality. -/
theorem rudin_polydisc_le {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    bergmanNormPow d 2 (diag f) ≤ hardyNormPow d 2 f := by
  sorry

/-- **Theorem 3.1**, equality cases. -/
theorem rudin_polydisc_eq_iff {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) (hH2 : hardyNormPow d 2 f < ⊤) :
    bergmanNormPow d 2 (diag f) = hardyNormPow d 2 f ↔
      ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧
        bergmanNormPow d 2 (iteratedDeriv (d - 1) a) < ⊤ ∧ EqOn f (divDiff a) (polydisc d) := by
  sorry

/-- **Theorem 2.2** (Rudin), inequality. -/
theorem rudin_bidisc_le {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    bergmanNormPow 2 2 (diag₂ f) ≤ hardyNormPow₂ 2 f := by
  sorry

/-- **Theorem 2.2** (Rudin), equality cases. -/
theorem rudin_bidisc_eq_iff {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hH2 : hardyNormPow₂ 2 f < ⊤) :
    bergmanNormPow 2 2 (diag₂ f) = hardyNormPow₂ 2 f ↔
      ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ bergmanNormPow 2 2 (deriv a) < ⊤ ∧
        EqOn f (divDiff₂ a) bidisc := by
  sorry

/-- The norm identity for divided differences: `‖a[z₁,z₂]‖²_{H²} = ‖a'‖²_{A²}`. -/
theorem hardyNormPow₂_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    hardyNormPow₂ 2 (divDiff₂ a) = bergmanNormPow 2 2 (deriv a) := by
  sorry

/-- The norm identity for divided differences of order `d-1`:
`‖a[z₁,…,z_d]‖²_{H²(𝔻^d)} = ‖D_d(a[·])‖²_{A²_d} = ‖a^{(d-1)}/(d-1)!‖²_{A²_d}`. -/
theorem hardyNormPow_divDiff {d : ℕ} (hd : 2 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    hardyNormPow d 2 (divDiff (d := d) a) = bergmanNormPow d 2 (diag (divDiff (d := d) a)) := by
  sorry

end RudinDiag
