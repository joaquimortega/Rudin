/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Measures

/-!
# Hardy and Bergman norms: dilations, Fatou, Poisson majorization

* `lintegral_dilation_le` — `∫|g(rw)|^p dμ_k ≤ r⁻² ∫|g|^p dμ_k` (no subharmonicity needed);
* `tendsto_bergman_dilation` — `∫|g(rw)|^p dμ_k → ‖g‖^p_{A^p_k}` as `r → 1⁻` (Fatou + the
  previous bound);
* `torus_mean_mono` — integral means `∫_{𝕋^d} |f(s∘ζ)|^p dm_d` are nondecreasing in each
  radius, for `p ≥ 1` (Poisson majorization via Mathlib's Poisson formula and Jensen);
* `hardyNormPow₂_eq_lintegral` — for `f` holomorphic near the closed bidisc the Hardy norm is
  the boundary integral;
* `eqOn_zero_of_hardyNormPow₂_eq_zero` — `‖f‖_{H^p} = 0 ⇒ f ≡ 0`.

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real

namespace RudinDiag

theorem lintegral_le_hardyNormPow₂ {p : ℝ} (f : ℂ × ℂ → ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure₂ ≤ hardyNormPow₂ p f :=
  le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) => ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure₂) r hr

theorem lintegral_le_hardyNormPow {d : ℕ} {p : ℝ} (f : (Fin d → ℂ) → ℂ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure d ≤ hardyNormPow d p f :=
  le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) => ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure d) r hr

/-- The norms only see values in the (poly)disc. -/
theorem hardyNormPow₂_congr {p : ℝ} {f g : ℂ × ℂ → ℂ} (h : Set.EqOn f g bidisc) :
    hardyNormPow₂ p f = hardyNormPow₂ p g := by
  sorry

theorem hardyNormPow_congr {d : ℕ} {p : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (h : Set.EqOn f g (polydisc d)) : hardyNormPow d p f = hardyNormPow d p g := by
  sorry

theorem bergmanNormPow_congr {k : ℕ} {p : ℝ} {g₁ g₂ : ℂ → ℂ} (h : Set.EqOn g₁ g₂ unitDisc) :
    bergmanNormPow k p g₁ = bergmanNormPow k p g₂ := by
  sorry

/-- Homogeneity of the Hardy norm. -/
theorem hardyNormPow_smul {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (c : ℂ) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => c * f z) = ‖c‖ₑ ^ p * hardyNormPow d p f := by
  sorry

/-- The diagonal restriction of a holomorphic function is holomorphic. -/
theorem analyticOnNhd_diag₂ {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (diag₂ f) unitDisc := by
  sorry

theorem analyticOnNhd_diag {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    AnalyticOnNhd ℂ (diag f) unitDisc := by
  sorry

/-- A measurable extension used for Fatou's lemma in `r`. -/
theorem measurable_indicator_unitDisc {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) :
    Measurable (unitDisc.indicator g) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const measurableSet_ball

/-- Dilation bound for the weighted Bergman integrals. -/
theorem lintegral_dilation_le {k : ℕ} (hk : 2 ≤ k) (g : ℂ → ℂ) {p r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k ≤
      (ENNReal.ofReal (r ^ 2))⁻¹ * bergmanNormPow k p g := by
  sorry

/-- Fatou's lemma for dilations of a function continuous on the disc. -/
theorem bergmanNormPow_le_liminf {k : ℕ} {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) {p : ℝ}
    (hp : 0 < p) :
    bergmanNormPow k p g ≤
      liminf (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1) := by
  sorry

theorem tendsto_bergman_dilation {k : ℕ} (hk : 2 ≤ k) {g : ℂ → ℂ}
    (hg : ContinuousOn g unitDisc) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1)
      (𝓝 (bergmanNormPow k p g)) := by
  sorry

/-- Poisson majorization on a disc: for `g` holomorphic near the closed disc of radius `t`
and `p ≥ 1`, `|g(w)|^p ≤ ∫_𝕋 P(w/t, ζ) |g(tζ)|^p dm(ζ)` for `|w| < t`. -/
theorem norm_rpow_le_poisson {g : ℂ → ℂ} {t R : ℝ} (ht : 0 < t) (htR : t < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {w : ℂ} (hw : ‖w‖ < t) :
    ‖g w‖ₑ ^ p ≤
      ∫⁻ ζ, ENNReal.ofReal (poisson (w / t) ζ) * ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  sorry

/-- Integral means over the circle are nondecreasing in the radius (`p ≥ 1`). -/
theorem circle_mean_mono {g : ℂ → ℂ} {R : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < R) :
    ∫⁻ ζ, ‖g (s * ζ)‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ ζ, ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  sorry

/-- Torus means are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus_mean_mono {d : ℕ} {f : (Fin d → ℂ) → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {s t : Fin d → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hst : ∀ j, s j ≤ t j) (ht : ∀ j, t j < R) :
    ∫⁻ ζ, ‖f (fun j => (s j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d ≤
      ∫⁻ ζ, ‖f (fun j => (t j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d := by
  sorry

/-- Torus means on `𝕋²` are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus₂_mean_mono {f : ℂ × ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (ht₁ : t₁ < R) (ht₂ : t₂ < R) :
    ∫⁻ z, ‖f ((s₁ : ℂ) * z.1, (s₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ ≤
      ∫⁻ z, ‖f ((t₁ : ℂ) * z.1, (t₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

/-- For `f` holomorphic near the closed bidisc, `‖f‖^p_{H^p} = ∫_{𝕋²} |f|^p dm₂` (`p ≥ 1`). -/
theorem hardyNormPow₂_eq_lintegral {f : ℂ × ℂ → ℂ} (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R))
    {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow₂ p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

theorem hardyNormPow_eq_lintegral {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow d p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure d := by
  sorry

/-- `‖f‖_{H^p(𝔻²)} = 0` forces `f ≡ 0` on the bidisc. -/
theorem eqOn_zero_of_hardyNormPow₂_eq_zero {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    {p : ℝ} (hp : 0 < p) (h : hardyNormPow₂ p f = 0) : Set.EqOn f 0 bidisc := by
  sorry

theorem eqOn_zero_of_hardyNormPow_eq_zero {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : ℝ} (hp : 0 < p) (h : hardyNormPow d p f = 0) :
    Set.EqOn f 0 (polydisc d) := by
  sorry

/-- Transport between `ℂ × ℂ` and `Fin 2 → ℂ`. -/
theorem hardyNormPow_fin_two (p : ℝ) (f : ℂ × ℂ → ℂ) :
    hardyNormPow 2 p (fun z => f (z 0, z 1)) = hardyNormPow₂ p f := by
  sorry

end RudinDiag
