/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.GreenBidisc
import RudinDiag.Positivity
import RudinDiag.Basic.Measures

/-!
# The restriction step and its defect

For `g` holomorphic near the closed bidisc and `p ≥ 2` (`q = p/2`):

* `step_le` — `∫_𝔻 |g(w,w)|^p dμ_k ≤ ∫_𝕋 ∫ |g(w,ζ)|^p dν_{k-1}(w) dm(ζ)` for `k ≥ 2`;
* `defect_lower_bound` — for `k = 2`, the defect
  `∫_{𝕋²}|g|^p - ∫_𝔻 |Dg|^p dμ` dominates `2q² ∫∫ (-G) |g|^{2q-4} |h_q g|² 1_{g≠0}`.

Both follow from Lemma 1.2 / 3.4 applied to `u_ε = (|g|²+ε)^q`, the positivity of
`𝒬_k u_ε` (Lemma 2.3 / 3.5), `G ≤ 0`, and `ε → 0⁺` (dominated convergence for the two
boundary terms, Fatou for the Green term).

Blueprint: `blueprint/modules/10-defect.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The defect density `|g|^{2q-4} |h_q g|²` on `{g ≠ 0}`, extended by `0`. -/
def defectDensity (q : ℝ) (g : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ :=
  if g z = 0 then 0 else ‖g z‖ ^ (2 * q - 4) * ‖hq q g z‖ ^ 2

/-- The restriction step (`I_k ≤ I_{k-1}` in the proof of Theorem 3.2; `k = 2` gives the
inequality of Theorem 1.1 for functions holomorphic near the closed bidisc). -/
theorem step_le {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 2 ≤ p) {g : ℂ × ℂ → ℂ}
    (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, w)‖ₑ ^ p ∂weightedDiskMeasure k ≤
      ∫⁻ ζ, ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure (k - 1) ∂circleMeasure := by
  sorry

/-- The defect bound for the first restriction step. -/
theorem defect_lower_bound {p : ℝ} (hp : 2 ≤ p) {g : ℂ × ℂ → ℂ}
    (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, w)‖ₑ ^ p ∂diskMeasure +
        ∫⁻ z, ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) * defectDensity (p / 2) g z)
          ∂(diskMeasure.prod diskMeasure) ≤
      ∫⁻ z, ‖g z‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

end RudinDiag
