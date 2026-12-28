/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Measures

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

public noncomputable section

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
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [ae_torusMeasure₂_norm_eq_one] with z hz
  have hmem : r • z ∈ bidisc := by
    rw [mem_ball_zero_iff, norm_smul, Prod.norm_def, hz.1, hz.2, max_self, mul_one,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [h hmem]

theorem hardyNormPow_congr {d : ℕ} {p : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (h : Set.EqOn f g (polydisc d)) : hardyNormPow d p f = hardyNormPow d p g := by
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [ae_torusMeasure_norm_eq_one d] with z hz
  have hz1 : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hz j).le
  have hmem : r • z ∈ polydisc d := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
    calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz1 hr.1.le
      _ < 1 := by rw [mul_one]; exact hr.2
  rw [h hmem]

theorem bergmanNormPow_congr {k : ℕ} {p : ℝ} {g₁ g₂ : ℂ → ℂ} (h : Set.EqOn g₁ g₂ unitDisc) :
    bergmanNormPow k p g₁ = bergmanNormPow k p g₂ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_weightedDiskMeasure_mem] with w hw
  rw [h hw]

/-- Homogeneity of the Hardy norm. -/
theorem hardyNormPow_smul {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (c : ℂ) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => c * f z) = ‖c‖ₑ ^ p * hardyNormPow d p f := by
  have hne : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top
  simp_rw [hardyNormPow, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp,
    lintegral_const_mul' _ _ hne, ENNReal.mul_iSup]

/-- The diagonal restriction of a holomorphic function is holomorphic. -/
theorem analyticOnNhd_diag₂ {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (diag₂ f) unitDisc := by
  intro w hw
  have hmem : (w, w) ∈ bidisc := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [Prod.norm_def, max_self]; exact hw
  exact (hf _ hmem).comp (f := fun x : ℂ => (x, x)) (analyticAt_id.prod analyticAt_id)

theorem analyticOnNhd_diag {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    AnalyticOnNhd ℂ (diag f) unitDisc := by
  intro w hw
  have hmem : (fun _ : Fin d => w) ∈ polydisc d := by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (pi_norm_const_le w).trans_lt hw
  exact (hf _ hmem).comp (f := fun x : ℂ => fun _ : Fin d => x)
    (AnalyticAt.pi fun _ => analyticAt_id)

/-- A measurable extension used for Fatou's lemma in `r`. -/
theorem measurable_indicator_unitDisc {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) :
    Measurable (unitDisc.indicator g) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const measurableSet_ball

/-- The weight `W_k(v/r) ≤ W_k(v)` for `|v| < r ≤ 1`. -/
private theorem diskWeight_inv_mul_le {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {v : ℂ} (hv : ‖v‖ < r) : diskWeight k ((r : ℂ)⁻¹ * v) ≤ diskWeight k v := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn : ‖(r : ℂ)⁻¹ * v‖ = ‖v‖ / r := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, inv_mul_eq_div]
  have h1 : ‖v‖ / r < 1 := (div_lt_one hr0).2 hv
  have h2 : ‖v‖ ≤ ‖v‖ / r := le_div_self (norm_nonneg v) hr0 hr1
  have h0 : 0 ≤ ‖v‖ / r := div_nonneg (norm_nonneg v) hr0.le
  unfold diskWeight
  rw [hn]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hk1
  · nlinarith
  · nlinarith [norm_nonneg v]

/-- Dilation bound for the weighted Bergman integrals. -/
theorem lintegral_dilation_le {k : ℕ} (hk : 2 ≤ k) (g : ℂ → ℂ) {p r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k ≤
      (ENNReal.ofReal (r ^ 2))⁻¹ * bergmanNormPow k p g := by
  set F : ℂ → ℝ≥0∞ := fun v => ‖g v‖ₑ ^ p
  set W : ℂ → ℝ≥0∞ := fun v => ENNReal.ofReal (diskWeight k v)
  set H : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r).indicator fun v => W ((r : ℂ)⁻¹ * v) * F v
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hH : ∀ w, H ((r : ℂ) * w) = unitDisc.indicator (fun w => W w * F ((r : ℂ) * w)) w := by
    intro w
    have hiff : (r : ℂ) * w ∈ ball (0 : ℂ) r ↔ w ∈ unitDisc := by
      simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      constructor
      · intro h; nlinarith [norm_nonneg w]
      · intro h; nlinarith [norm_nonneg w]
    simp only [H]
    by_cases hw : w ∈ unitDisc
    · rw [Set.indicator_of_mem (hiff.2 hw), Set.indicator_of_mem hw, ← mul_assoc,
        inv_mul_cancel₀ hr', one_mul]
    · rw [Set.indicator_of_notMem (mt hiff.1 hw), Set.indicator_of_notMem hw]
  have hle : ∀ v, H v ≤ unitDisc.indicator (fun v => W v * F v) v := by
    intro v
    simp only [H]
    by_cases hv : v ∈ ball (0 : ℂ) r
    · have hv1 : v ∈ unitDisc := ball_subset_ball hr1 hv
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv1]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact diskWeight_inv_mul_le hk hr0 hr1 (mem_ball_zero_iff.1 hv)
    · rw [Set.indicator_of_notMem hv]; exact bot_le
  calc ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k
      = (ENNReal.ofReal π)⁻¹ * ∫⁻ w, H ((r : ℂ) * w) := by
        rw [lintegral_weightedDiskMeasure, diskMeasure, lintegral_smul_measure, smul_eq_mul,
          ← lintegral_indicator measurableSet_ball]
        simp_rw [hH]
        rfl
    _ = (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ v, H v) := by
        rw [lintegral_comp_ofReal_mul hr0]
    _ ≤ (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (r ^ 2)⁻¹ *
          ∫⁻ v, unitDisc.indicator (fun v => W v * F v) v) := by
        gcongr with v
        exact hle v
    _ = (ENNReal.ofReal (r ^ 2))⁻¹ * bergmanNormPow k p g := by
        rw [bergmanNormPow, lintegral_weightedDiskMeasure, diskMeasure, lintegral_smul_measure,
          smul_eq_mul, lintegral_indicator measurableSet_ball,
          ENNReal.ofReal_inv_of_pos (by positivity)]
        ring

private theorem ofReal_mul_mem_unitDisc {r : ℝ} (hr : |r| ≤ 1) {w : ℂ} (hw : w ∈ unitDisc) :
    (r : ℂ) * w ∈ unitDisc := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |r| * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg w)
    _ < 1 := by rw [one_mul]; exact hw

private theorem eventually_mem_Ioo_nhdsLT_one : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT zero_lt_one

private theorem abs_le_one_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : |r| ≤ 1 := by
  rw [abs_of_pos hr.1]; exact hr.2.le

/-- Fatou's lemma for dilations of a function continuous on the disc. -/
theorem bergmanNormPow_le_liminf {k : ℕ} {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) {p : ℝ}
    (_hp : 0 < p) :
    bergmanNormPow k p g ≤
      liminf (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1) := by
  set G := unitDisc.indicator g
  have hG : Measurable G := measurable_indicator_unitDisc hg
  have hmeas : ∀ r : ℝ, AEMeasurable (fun w => ‖G (r * w)‖ₑ ^ p) (weightedDiskMeasure k) :=
    fun r => ((hG.comp (measurable_const_mul _)).eNorm.pow_const p).aemeasurable
  have hev := eventually_mem_Ioo_nhdsLT_one
  have hlim : ∀ᵐ w ∂weightedDiskMeasure k,
      liminf (fun r : ℝ => ‖G (r * w)‖ₑ ^ p) (𝓝[<] 1) = ‖g w‖ₑ ^ p := by
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    refine Tendsto.liminf_eq ?_
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) * w) (𝓝[<] 1) (𝓝 w) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_ofReal.mul continuous_const).tendsto' 1 w (by simp))
    have h2 : Tendsto (fun r : ℝ => g (r * w)) (𝓝[<] 1) (𝓝 (g w)) :=
      (hg.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp h1
    have h3 : (fun r : ℝ => ‖G (r * w)‖ₑ ^ p) =ᶠ[𝓝[<] 1] fun r => ‖g (r * w)‖ₑ ^ p := by
      filter_upwards [hev] with r hr
      simp only [G]
      rw [Set.indicator_of_mem (ofReal_mul_mem_unitDisc (abs_le_one_of_mem_Ioo hr) hw)]
    exact Tendsto.congr' h3.symm
      ((ENNReal.continuous_rpow_const.tendsto _).comp (continuous_eNorm.tendsto _ |>.comp h2))
  have hint : (fun r : ℝ => ∫⁻ w, ‖G (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) =ᶠ[𝓝[<] 1]
      fun r => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k := by
    filter_upwards [hev] with r hr
    refine lintegral_congr_ae ?_
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    simp only [G]
    rw [Set.indicator_of_mem (ofReal_mul_mem_unitDisc (abs_le_one_of_mem_Ioo hr) hw)]
  calc bergmanNormPow k p g
      = ∫⁻ w, liminf (fun r : ℝ => ‖G (r * w)‖ₑ ^ p) (𝓝[<] 1) ∂weightedDiskMeasure k :=
        (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun r : ℝ => ∫⁻ w, ‖G (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1) :=
        lintegral_liminf_le' hmeas
    _ = _ := Filter.liminf_congr hint

theorem tendsto_bergman_dilation {k : ℕ} (hk : 2 ≤ k) {g : ℂ → ℂ}
    (hg : ContinuousOn g unitDisc) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1)
      (𝓝 (bergmanNormPow k p g)) := by
  set N := bergmanNormPow k p g
  have hup : Tendsto (fun r : ℝ => (ENNReal.ofReal (r ^ 2))⁻¹ * N) (𝓝[<] 1) (𝓝 N) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2)) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto' 1 1 (by simp))
    have h2 := tendsto_inv_iff.2 h1
    rw [inv_one] at h2
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inl one_ne_zero)
  refine tendsto_of_le_liminf_of_limsup_le (bergmanNormPow_le_liminf hg hp) ?_
  calc limsup (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1)
      ≤ limsup (fun r : ℝ => (ENNReal.ofReal (r ^ 2))⁻¹ * N) (𝓝[<] 1) := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_mem_Ioo_nhdsLT_one] with r hr
        exact lintegral_dilation_le hk g hr.1 hr.2.le
    _ = N := hup.limsup_eq

/-! ### The Poisson kernel -/

/-- A function continuous on an open neighbourhood of `𝕋` is `m`-a.e. strongly measurable. -/
private theorem aestronglyMeasurable_circleMeasure_of_continuousOn {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {F : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U) (hF : ContinuousOn F U) :
    AEStronglyMeasurable F circleMeasure := by
  have h := hF.aestronglyMeasurable (μ := circleMeasure) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_circleMeasure_norm_eq_one.mono fun z hz => hT z hz)] at h

/-- Mathlib's Poisson kernel centred at `0` agrees with `poisson` on the unit circle. -/
private theorem poissonKernel_zero_eq_poisson {w ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    poissonKernel 0 w ζ = poisson w ζ := by
  simp [poissonKernel_def, poisson, hζ]

private theorem poisson_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (ζ : ℂ) : 0 ≤ poisson w ζ := by
  unfold poisson
  have : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  positivity

private theorem measurable_poisson : Measurable fun p : ℂ × ℂ => poisson p.1 p.2 := by
  unfold poisson
  fun_prop

private theorem measurable_poisson_right (w : ℂ) : Measurable (poisson w) := by
  unfold poisson
  fun_prop

private theorem continuousOn_poissonKernel_zero (w : ℂ) :
    ContinuousOn (poissonKernel 0 w) {ζ | ‖w‖ < ‖ζ‖} := by
  intro ζ hζ
  have hne : ζ - 0 - (w - 0) ≠ 0 := by
    intro h
    simp only [sub_zero, sub_eq_zero] at h
    rw [h] at hζ
    exact lt_irrefl ‖w‖ hζ
  have hnum : ContinuousAt (fun z : ℂ => ‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) ζ := by fun_prop
  have hden : ContinuousAt (fun z : ℂ => ‖z - 0 - (w - 0)‖ ^ 2) ζ := by fun_prop
  have h : poissonKernel 0 w =
      fun z => (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖z - 0 - (w - 0)‖ ^ 2 :=
    funext (poissonKernel_def 0 w)
  rw [h]
  exact (hnum.div hden (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).continuousWithinAt

/-- The Poisson kernel has total mass one. -/
private theorem integral_poisson_circleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ ζ, poisson w ζ ∂circleMeasure = 1 := by
  have h := (differentiableOn_const (c := (1 : ℂ)) (s := closure (ball (0 : ℂ) 1))).diffContOnCl
    |>.circleAverage_poissonKernel_smul (c := 0) (mem_ball_zero_iff.2 hw)
  have hmeas : AEStronglyMeasurable (poissonKernel 0 w • fun _ : ℂ => (1 : ℂ)) circleMeasure := by
    refine aestronglyMeasurable_circleMeasure_of_continuousOn (U := {ζ | ‖w‖ < ‖ζ‖})
      (isOpen_lt continuous_const continuous_norm) (fun z hz => by simpa [hz] using hw) ?_
    exact (continuousOn_poissonKernel_zero w).smul continuousOn_const
  rw [← integral_circleMeasure hmeas] at h
  simp only [Pi.smul_apply', real_smul, mul_one] at h
  rw [integral_complex_ofReal] at h
  have h' : ∫ ζ, poissonKernel 0 w ζ ∂circleMeasure = 1 := by exact_mod_cast h
  rw [← h']
  refine integral_congr_ae ?_
  filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
  exact (poissonKernel_zero_eq_poisson hζ).symm

private theorem lintegral_poisson_circleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    ∫⁻ ζ, ENNReal.ofReal (poisson w ζ) ∂circleMeasure = 1 := by
  have hint : Integrable (fun ζ => poisson w ζ) circleMeasure :=
    Integrable.of_integral_ne_zero (by rw [integral_poisson_circleMeasure hw]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ζ => poisson_nonneg hw.le ζ), integral_poisson_circleMeasure hw,
    ENNReal.ofReal_one]

/-- Poisson majorization on a disc: for `g` holomorphic near the closed disc of radius `t`
and `p ≥ 1`, `|g(w)|^p ≤ ∫_𝕋 P(w/t, ζ) |g(tζ)|^p dm(ζ)` for `|w| < t`. -/
theorem norm_rpow_le_poisson {g : ℂ → ℂ} {t R : ℝ} (ht : 0 < t) (htR : t < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {w : ℂ} (hw : ‖w‖ < t) :
    ‖g w‖ₑ ^ p ≤
      ∫⁻ ζ, ENNReal.ofReal (poisson (w / t) ζ) * ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  set w' := w / t with hw'def
  set G : ℂ → ℂ := fun v => g (t * v) with hGdef
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hw' : ‖w'‖ < 1 := by
    rw [hw'def, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (div_lt_one ht).2 hw
  have hRt : 1 < R / t := (one_lt_div ht).2 htR
  have hmaps : MapsTo (fun v : ℂ => (t : ℂ) * v) (ball 0 (R / t)) (ball 0 R) := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    calc t * ‖v‖ < t * (R / t) := mul_lt_mul_of_pos_left hv ht
      _ = R := by field_simp
  have hGd : DifferentiableOn ℂ G (ball 0 (R / t)) :=
    hg.differentiableOn.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmaps
  have hdiff : DiffContOnCl ℂ G (ball 0 1) := by
    refine (hGd.mono ?_).diffContOnCl
    rw [closure_ball 0 one_ne_zero]
    exact closedBall_subset_ball hRt
  have hP := hdiff.circleAverage_poissonKernel_smul (mem_ball_zero_iff.2 hw')
  have hGw : G w' = g w := by
    simp only [hGdef, hw'def]
    rw [mul_div_cancel₀ _ ht']
  set U : Set ℂ := {ζ | ‖w'‖ < ‖ζ‖} ∩ ball 0 (R / t)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U := fun z hz =>
    ⟨by simpa [hz] using hw', by rw [mem_ball_zero_iff, hz]; exact hRt⟩
  have hGcont : ContinuousOn G U := hGd.continuousOn.mono inter_subset_right
  have hmeasP : AEStronglyMeasurable (poissonKernel 0 w' • G) circleMeasure :=
    aestronglyMeasurable_circleMeasure_of_continuousOn hU hT
      (((continuousOn_poissonKernel_zero w').mono inter_subset_left).smul hGcont)
  rw [← integral_circleMeasure hmeasP, hGw] at hP
  set ρ : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal (poisson w' ζ)
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_poisson_right w')
  have hρfin : ∀ᵐ ζ ∂circleMeasure, ρ ζ < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  set ν := circleMeasure.withDensity ρ
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_poisson_circleMeasure hw'⟩
  have hGν : AEStronglyMeasurable G ν :=
    (aestronglyMeasurable_circleMeasure_of_continuousOn hU hT hGcont).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have h1 : ‖g w‖ₑ ≤ ∫⁻ ζ, ‖G ζ‖ₑ ∂ν := by
    rw [← hP, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ hρfin]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    rw [Pi.smul_apply', eNorm_smul, poissonKernel_zero_eq_poisson hζ,
      Real.eNorm_of_nonneg (poisson_nonneg hw'.le ζ)]
    rfl
  have hp0 : p ≠ 0 := by positivity
  have h2 : ∫⁻ ζ, ‖G ζ‖ₑ ∂ν ≤ (∫⁻ ζ, ‖G ζ‖ₑ ^ p ∂ν) ^ p⁻¹ := by
    have := eLpNorm_le_eLpNorm_of_exponent_le (f := G) (μ := ν) (p := 1) (q := ENNReal.ofReal p)
      (by simpa using hp)
    rwa [eLpNorm_one_eq_lintegral_eNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simp; linarith) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith),
      one_div] at this
  calc ‖g w‖ₑ ^ p ≤ ((∫⁻ ζ, ‖G ζ‖ₑ ^ p ∂ν) ^ p⁻¹) ^ p :=
        ENNReal.rpow_le_rpow (h1.trans h2) (by linarith)
    _ = ∫⁻ ζ, ‖G ζ‖ₑ ^ p ∂ν := ENNReal.rpow_inv_rpow hp0 _
    _ = _ := lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ hρfin _

/-! ### Monotonicity of circle means -/

/-- Symmetry of the Poisson kernel on `𝕋 × 𝕋`. -/
private theorem poisson_ofReal_mul_comm {ξ ζ : ℂ} (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) (ρ : ℝ) :
    poisson (ρ * ξ) ζ = poisson (ρ * ζ) ξ := by
  unfold poisson
  have h1 : ‖(ρ : ℂ) * ξ‖ = ‖(ρ : ℂ) * ζ‖ := by simp [hξ, hζ]
  have hξ' : ξ.re * ξ.re + ξ.im * ξ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hξ, one_pow]
  have hζ' : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  have h2 : ‖ζ - ρ * ξ‖ ^ 2 = ‖ξ - ρ * ζ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_zero]
    linear_combination (1 - ρ ^ 2) * (hζ' - hξ')
  rw [h1, h2]

/-- `∫_𝕋 P(ρξ, ζ) dm(ξ) = 1` for `ζ ∈ 𝕋`, `0 ≤ ρ < 1`. -/
private theorem lintegral_poisson_dilation_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : ∫⁻ ξ, ENNReal.ofReal (poisson (ρ * ξ) ζ) ∂circleMeasure = 1 := by
  have : ∀ᵐ ξ ∂circleMeasure,
      ENNReal.ofReal (poisson (ρ * ξ) ζ) = ENNReal.ofReal (poisson (ρ * ζ) ξ) := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    rw [poisson_ofReal_mul_comm hξ hζ]
  rw [lintegral_congr_ae this]
  exact lintegral_poisson_circleMeasure (by simp [hζ, abs_of_nonneg hρ0, hρ1])

private theorem continuousOn_comp_ofReal_mul {E : Type*} [TopologicalSpace E] {g : ℂ → E} {R t : ℝ}
    (ht : 0 ≤ t) (hg : ContinuousOn g (ball 0 R)) :
    ContinuousOn (fun ζ : ℂ => g (t * ζ)) {ζ : ℂ | t * ‖ζ‖ < R} := by
  refine hg.comp (continuousOn_const.mul continuousOn_id) fun ζ hζ => ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact hζ

private theorem isOpen_setOf_mul_norm_lt (t R : ℝ) : IsOpen {ζ : ℂ | t * ‖ζ‖ < R} :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

private theorem aemeasurable_circle_dilation {g : ℂ → ℂ} {R t : ℝ} (ht : 0 ≤ t) (htR : t < R)
    (hg : ContinuousOn g (ball 0 R)) (p : ℝ) :
    AEMeasurable (fun ζ : ℂ => ‖g (t * ζ)‖ₑ ^ p) circleMeasure :=
  aemeasurable_circleMeasure_of_continuousOn (isOpen_setOf_mul_norm_lt t R)
    (fun z hz => by simpa [hz] using htR)
    (ENNReal.continuous_rpow_const.comp_continuousOn
      (continuousOn_comp_ofReal_mul ht hg).eNorm)

/-- Integral means over the circle are nondecreasing in the radius (`p ≥ 1`). -/
theorem circle_mean_mono {g : ℂ → ℂ} {R : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < R) :
    ∫⁻ ζ, ‖g (s * ζ)‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ ζ, ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  rcases eq_or_lt_of_le hst with rfl | hst'
  · exact le_rfl
  have ht0 : 0 < t := hs.trans_lt hst'
  have hGm := aemeasurable_circle_dilation ht0.le ht hg.continuousOn p
  set K : ℂ → ℂ → ℝ≥0∞ := fun ξ ζ =>
    ENNReal.ofReal (poisson (s * ξ / t) ζ) * ‖g (t * ζ)‖ₑ ^ p
  have hK : AEMeasurable (Function.uncurry K) (circleMeasure.prod circleMeasure) := by
    have h1 : Measurable fun x : ℂ × ℂ => ENNReal.ofReal (poisson (s * x.1 / t) x.2) := by
      unfold poisson; fun_prop
    exact h1.aemeasurable.mul (hGm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  calc ∫⁻ ξ, ‖g (s * ξ)‖ₑ ^ p ∂circleMeasure
      ≤ ∫⁻ ξ, ∫⁻ ζ, K ξ ζ ∂circleMeasure ∂circleMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
        refine norm_rpow_le_poisson ht0 ht hg hp ?_
        rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
        exact hst'
    _ = ∫⁻ ζ, ∫⁻ ξ, K ξ ζ ∂circleMeasure ∂circleMeasure := lintegral_lintegral_swap hK
    _ = ∫⁻ ζ, ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
        have hmeas : Measurable fun ξ : ℂ => ENNReal.ofReal (poisson (s * ξ / t) ζ) := by
          unfold poisson; fun_prop
        have e : ∀ ξ : ℂ, (s : ℂ) * ξ / t = ((s / t : ℝ) : ℂ) * ξ := by
          intro ξ; push_cast; ring
        have h1 : ∫⁻ ξ, ENNReal.ofReal (poisson (s * ξ / t) ζ) ∂circleMeasure = 1 := by
          simp_rw [e]
          exact lintegral_poisson_dilation_eq_one hζ (div_nonneg hs ht0.le)
            ((div_lt_one ht0).2 hst')
        simp only [K]
        rw [lintegral_mul_const _ hmeas, h1, one_mul]

/-! ### Monotonicity of torus means -/

/-- A function continuous on an open set of full measure is a.e.-measurable. -/
private theorem aemeasurable_of_continuousOn_of_ae {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {F : X → ℝ≥0∞} {U : Set X}
    (hU : IsOpen U) (hae : ∀ᵐ x ∂μ, x ∈ U) (hF : ContinuousOn F U) : AEMeasurable F μ := by
  have h := hF.aemeasurable (μ := μ) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h

private theorem norm_finCons_lt {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} {b : Fin n → ℂ} (ha : ‖a‖ < R)
    (hb : ‖b‖ < R) : ‖(Fin.cons a b : Fin (n + 1) → ℂ)‖ < R := by
  refine (pi_norm_lt_iff hR).2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using ha
  · simpa using (norm_le_pi_norm b i).trans_lt hb

private theorem analyticAt_finCons_left {n : ℕ} (b : Fin n → ℂ) (v : ℂ) :
    AnalyticAt ℂ (fun v : ℂ => (Fin.cons v b : Fin (n + 1) → ℂ)) v := by
  refine AnalyticAt.pi (f := fun j (v : ℂ) => (Fin.cons v b : Fin (n + 1) → ℂ) j) fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact analyticAt_id
  · simp only [Fin.cons_succ]; exact analyticAt_const

private theorem analyticAt_finCons_right {n : ℕ} (a : ℂ) (b : Fin n → ℂ) :
    AnalyticAt ℂ (fun b : Fin n → ℂ => (Fin.cons a b : Fin (n + 1) → ℂ)) b := by
  refine AnalyticAt.pi (f := fun j (b : Fin n → ℂ) => (Fin.cons a b : Fin (n + 1) → ℂ) j)
    fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact analyticAt_const
  · simp only [Fin.cons_succ]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt b

private theorem norm_ofReal_mul_lt_of_torus {d : ℕ} {R : ℝ} (hR : 0 < R) {s : Fin d → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hsR : ∀ j, s j < R) {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ‖fun j => (s j : ℂ) * z j‖ < R := by
  refine (pi_norm_lt_iff hR).2 fun j => ?_
  rw [norm_mul, hz j, mul_one, Complex.norm_real, Real.norm_of_nonneg (hs j)]
  exact hsR j

private theorem aemeasurable_torus_dilation {d : ℕ} {f : (Fin d → ℂ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (ball 0 R)) {s : Fin d → ℝ} (hs : ∀ j, 0 ≤ s j) (hsR : ∀ j, s j < R)
    (p : ℝ) : AEMeasurable (fun z => ‖f (fun j => (s j : ℂ) * z j)‖ₑ ^ p) (torusMeasure d) := by
  have hc : Continuous fun z : Fin d → ℂ => fun j => (s j : ℂ) * z j := by fun_prop
  have hF : ContinuousOn (fun z : Fin d → ℂ => ‖f (fun j => (s j : ℂ) * z j)‖ₑ ^ p)
      ((fun z : Fin d → ℂ => fun j => (s j : ℂ) * z j) ⁻¹' ball 0 R) :=
    ENNReal.continuous_rpow_const.comp_continuousOn
      (hf.comp hc.continuousOn fun z hz => hz).eNorm
  exact aemeasurable_torusMeasure_of_continuousOn
    ((isOpen_ball (x := (0 : Fin d → ℂ)) (ε := R)).preimage hc)
    (fun z hz => mem_ball_zero_iff.2 (norm_ofReal_mul_lt_of_torus hR hs hsR hz)) hF

private theorem ofReal_mul_finCons {n : ℕ} (s : Fin (n + 1) → ℝ) (w : ℂ) (ζ : Fin n → ℂ) :
    (fun j => (s j : ℂ) * (Fin.cons w ζ : Fin (n + 1) → ℂ) j) =
      Fin.cons ((s 0 : ℂ) * w) (fun j => (s j.succ : ℂ) * ζ j) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- Torus means are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus_mean_mono {d : ℕ} {f : (Fin d → ℂ) → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {s t : Fin d → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hst : ∀ j, s j ≤ t j) (ht : ∀ j, t j < R) :
    ∫⁻ ζ, ‖f (fun j => (s j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d ≤
      ∫⁻ ζ, ‖f (fun j => (t j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d := by
  induction d with
  | zero =>
    have : ∀ ζ : Fin 0 → ℂ, (fun j => (s j : ℂ) * ζ j) = fun j => (t j : ℂ) * ζ j :=
      fun ζ => funext fun j => j.elim0
    simp only [this, le_refl]
  | succ n ih =>
    have hR : 0 < R := (hs 0).trans_lt ((hst 0).trans_lt (ht 0))
    have htn : ∀ j, 0 ≤ t j := fun j => (hs j).trans (hst j)
    set s' : Fin n → ℝ := fun j => s j.succ
    set t' : Fin n → ℝ := fun j => t j.succ
    -- the integrand after splitting off the first variable
    set F : ℝ → (Fin n → ℝ) → (Fin n → ℂ) → ℂ → ℝ≥0∞ := fun a b ζ w =>
      ‖f (Fin.cons ((a : ℂ) * w) (fun j => (b j : ℂ) * ζ j))‖ₑ ^ p
    have hsplit : ∀ u : Fin (n + 1) → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j < R) →
        ∫⁻ ζ, ‖f (fun j => (u j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure (n + 1) =
          ∫⁻ ζ, ∫⁻ w, F (u 0) (fun j => u j.succ) ζ w ∂circleMeasure ∂torusMeasure n := by
      intro u hu huR
      rw [lintegral_torusMeasure_succ
        (aemeasurable_torus_dilation hR hf.continuousOn hu huR p)]
      simp only [F, ofReal_mul_finCons]
    -- joint measurability on `𝕋^n × 𝕋`
    have hjoint : ∀ (a : ℝ) (b : Fin n → ℝ), 0 ≤ a → a < R → (∀ j, 0 ≤ b j) → (∀ j, b j < R) →
        AEMeasurable (Function.uncurry (F a b)) ((torusMeasure n).prod circleMeasure) := by
      intro a b ha haR hb hbR
      have hc : Continuous fun x : (Fin n → ℂ) × ℂ =>
          (Fin.cons ((a : ℂ) * x.2) (fun j => (b j : ℂ) * x.1 j) : Fin (n + 1) → ℂ) := by
        refine continuous_pi fun j => ?_
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero]; fun_prop
        · simp only [Fin.cons_succ]; fun_prop
      refine aemeasurable_of_continuousOn_of_ae ((isOpen_ball (x := 0) (ε := R)).preimage hc)
        ?_ (ENNReal.continuous_rpow_const.comp_continuousOn
          (hf.continuousOn.comp hc.continuousOn fun x hx => hx).eNorm)
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := torusMeasure n)
        (ν := circleMeasure)).ae (ae_torusMeasure_norm_eq_one n)
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := torusMeasure n)
        (ν := circleMeasure)).ae ae_circleMeasure_norm_eq_one
      filter_upwards [h1, h2] with x hx1 hx2
      refine mem_ball_zero_iff.2 (norm_finCons_lt hR ?_ (norm_ofReal_mul_lt_of_torus hR hb hbR hx1))
      rw [norm_mul, hx2, mul_one, Complex.norm_real, Real.norm_of_nonneg ha]
      exact haR
    rw [hsplit s hs fun j => (hst j).trans_lt (ht j), hsplit t htn ht]
    calc ∫⁻ ζ, ∫⁻ w, F (s 0) s' ζ w ∂circleMeasure ∂torusMeasure n
        ≤ ∫⁻ ζ, ∫⁻ w, F (t 0) s' ζ w ∂circleMeasure ∂torusMeasure n := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_torusMeasure_norm_eq_one n] with ζ hζ
          have hb : ‖fun j => (s' j : ℂ) * ζ j‖ < R :=
            norm_ofReal_mul_lt_of_torus hR (fun j => hs _) (fun j => (hst _).trans_lt (ht _)) hζ
          have hg : AnalyticOnNhd ℂ (fun v => f (Fin.cons v (fun j => (s' j : ℂ) * ζ j)))
              (ball 0 R) := fun v hv =>
            (hf _ (mem_ball_zero_iff.2 (norm_finCons_lt hR (mem_ball_zero_iff.1 hv) hb))).comp
              (f := fun v : ℂ => (Fin.cons v (fun j => (s' j : ℂ) * ζ j) : Fin (n + 1) → ℂ))
              (analyticAt_finCons_left _ v)
          exact circle_mean_mono hg hp (hs 0) (hst 0) (ht 0)
      _ = ∫⁻ w, ∫⁻ ζ, F (t 0) s' ζ w ∂torusMeasure n ∂circleMeasure :=
          lintegral_lintegral_swap (hjoint _ _ (htn 0) (ht 0) (fun j => hs _)
            (fun j => (hst _).trans_lt (ht _)))
      _ ≤ ∫⁻ w, ∫⁻ ζ, F (t 0) t' ζ w ∂torusMeasure n ∂circleMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_circleMeasure_norm_eq_one] with w hw
          have ha : ‖(t 0 : ℂ) * w‖ < R := by
            rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (htn 0)]
            exact ht 0
          have hg : AnalyticOnNhd ℂ (fun z : Fin n → ℂ => f (Fin.cons ((t 0 : ℂ) * w) z))
              (ball 0 R) := fun z hz =>
            (hf _ (mem_ball_zero_iff.2 (norm_finCons_lt hR ha (mem_ball_zero_iff.1 hz)))).comp
              (analyticAt_finCons_right _ z)
          exact ih hg (fun j => hs _) (fun j => hst _) (fun j => ht _)
      _ = ∫⁻ ζ, ∫⁻ w, F (t 0) t' ζ w ∂circleMeasure ∂torusMeasure n :=
          (lintegral_lintegral_swap (hjoint _ _ (htn 0) (ht 0) (fun j => htn _)
            (fun j => ht _))).symm

/-- Transport between `ℂ × ℂ` and `Fin 2 → ℂ`. -/
theorem hardyNormPow_fin_two (p : ℝ) (f : ℂ × ℂ → ℂ) :
    hardyNormPow 2 p (fun z => f (z 0, z 1)) = hardyNormPow₂ p f := by
  unfold hardyNormPow hardyNormPow₂ torusMeasure torusMeasure₂
  congr! 3 with r hr
  have := (measurePreserving_finTwoArrow circleMeasure).lintegral_comp_emb
    (MeasurableEquiv.finTwoArrow).measurableEmbedding (fun z => ‖f (r • z)‖ₑ ^ p)
  rw [← this]
  rfl

/-- Transport of integrals between `𝕋²` in `ℂ × ℂ` and in `Fin 2 → ℂ`. -/
private theorem lintegral_torusMeasure₂_eq (H : ℂ × ℂ → ℝ≥0∞) :
    ∫⁻ z, H z ∂torusMeasure₂ = ∫⁻ z, H (z 0, z 1) ∂torusMeasure 2 := by
  unfold torusMeasure torusMeasure₂
  rw [← (measurePreserving_finTwoArrow circleMeasure).lintegral_comp_emb
    (MeasurableEquiv.finTwoArrow).measurableEmbedding H]
  rfl

private theorem analyticOnNhd_comp_finTwo {f : ℂ × ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) :
    AnalyticOnNhd ℂ (fun z : Fin 2 → ℂ => f (z 0, z 1)) (ball 0 R) := by
  intro z hz
  have hmem : (z 0, z 1) ∈ ball (0 : ℂ × ℂ) R := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [Prod.norm_def]
    exact max_lt ((norm_le_pi_norm z 0).trans_lt hz) ((norm_le_pi_norm z 1).trans_lt hz)
  exact (hf _ hmem).comp (f := fun z : Fin 2 → ℂ => (z 0, z 1))
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt z).prod
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt z))

/-- Torus means on `𝕋²` are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus₂_mean_mono {f : ℂ × ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (ht₁ : t₁ < R) (ht₂ : t₂ < R) :
    ∫⁻ z, ‖f ((s₁ : ℂ) * z.1, (s₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ ≤
      ∫⁻ z, ‖f ((t₁ : ℂ) * z.1, (t₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ := by
  have key := torus_mean_mono (analyticOnNhd_comp_finTwo hf) hp (s := ![s₁, s₂])
    (t := ![t₁, t₂]) (by simp [Fin.forall_fin_two, hs₁, hs₂]) (by simp [Fin.forall_fin_two, h₁, h₂])
    (by simp [Fin.forall_fin_two, ht₁, ht₂])
  rw [lintegral_torusMeasure₂_eq, lintegral_torusMeasure₂_eq]
  simpa using key

/-! ### Hardy norms of functions holomorphic near the closed polydisc -/

private theorem smul_eq_ofReal_mul_pi {d : ℕ} (r : ℝ) (z : Fin d → ℂ) :
    r • z = fun j => ((fun _ : Fin d => r) j : ℂ) * z j := by
  funext j
  simp [Complex.real_smul]

theorem hardyNormPow_eq_lintegral {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow d p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure d := by
  obtain ⟨R, hR1, hf⟩ := hf
  have hR : 0 < R := zero_lt_one.trans hR1
  have hone : ∀ z : Fin d → ℂ, z = fun j => ((fun _ : Fin d => (1 : ℝ)) j : ℂ) * z j := by
    intro z; funext j; simp
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    have := torus_mean_mono hf hp (s := fun _ => r) (t := fun _ => 1) (fun _ => hr.1.le)
      (fun _ => hr.2.le) (fun _ => hR1)
    simp_rw [smul_eq_ofReal_mul_pi r]
    calc _ ≤ _ := this
      _ = _ := by simp_rw [← hone]
  · set r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1 := by
      intro n
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨?_, ?_⟩
      · simp only [r, sub_pos]
        rw [div_lt_one h2]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · simp only [r, sub_lt_self_iff]
        positivity
    have hrlim : Tendsto r atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
          (fun n => by simp; ring)
      simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have hmeas : ∀ n, AEMeasurable (fun z => ‖f (r n • z)‖ₑ ^ p) (torusMeasure d) := by
      intro n
      simp_rw [smul_eq_ofReal_mul_pi (r n)]
      exact aemeasurable_torus_dilation hR hf.continuousOn (fun _ => (hr n).1.le)
        (fun _ => (hr n).2.trans hR1) p
    have hlim : ∀ᵐ z ∂torusMeasure d,
        liminf (fun n => ‖f (r n • z)‖ₑ ^ p) atTop = ‖f z‖ₑ ^ p := by
      filter_upwards [ae_torusMeasure_norm_eq_one d] with z hz
      refine Tendsto.liminf_eq ?_
      have hz1 : z ∈ ball (0 : Fin d → ℂ) R := mem_ball_zero_iff.2
        (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hz j).le).trans_lt hR1)
      have h1 : Tendsto (fun n => r n • z) atTop (𝓝 z) := by
        simpa using hrlim.smul_const z
      exact (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto _).comp
        ((hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hz1)).tendsto.comp h1))
    calc ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure d
        = ∫⁻ z, liminf (fun n => ‖f (r n • z)‖ₑ ^ p) atTop ∂torusMeasure d :=
          (lintegral_congr_ae hlim).symm
      _ ≤ liminf (fun n => ∫⁻ z, ‖f (r n • z)‖ₑ ^ p ∂torusMeasure d) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ hardyNormPow d p f :=
          liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
            lintegral_le_hardyNormPow f (hr n))

/-- For `f` holomorphic near the closed bidisc, `‖f‖^p_{H^p} = ∫_{𝕋²} |f|^p dm₂` (`p ≥ 1`). -/
theorem hardyNormPow₂_eq_lintegral {f : ℂ × ℂ → ℂ} (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R))
    {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow₂ p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure₂ := by
  obtain ⟨R, hR1, hf⟩ := hf
  rw [← hardyNormPow_fin_two, hardyNormPow_eq_lintegral ⟨R, hR1, analyticOnNhd_comp_finTwo hf⟩ hp,
    lintegral_torusMeasure₂_eq]

/-! ### Vanishing Hardy norm -/

theorem eqOn_zero_of_hardyNormPow_eq_zero {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : ℝ} (hp : 0 < p) (h : hardyNormPow d p f = 0) :
    Set.EqOn f 0 (polydisc d) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨r, hzr, hr1⟩ := exists_between hz1
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have h0 : ∫⁻ ζ, ‖f (r • ζ)‖ₑ ^ p ∂torusMeasure d = 0 :=
    le_antisymm (h ▸ lintegral_le_hardyNormPow f hr) bot_le
  simp_rw [smul_eq_ofReal_mul_pi r] at h0
  rw [lintegral_eq_zero_iff' (aemeasurable_torus_dilation one_pos hf.continuousOn
    (fun _ => hr0.le) (fun _ => hr1) p)] at h0
  have h1 : ∫⁻ ζ, ‖f (fun j => ((fun _ : Fin d => r) j : ℂ) * ζ j)‖ₑ ^ (1 : ℝ)
      ∂torusMeasure d = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with ζ hζ
    have : f (fun j => ((fun _ : Fin d => r) j : ℂ) * ζ j) = 0 := by
      simpa [ENNReal.rpow_eq_zero_iff, hp, not_lt.2 hp.le] using hζ
    simp [this]
  set s : Fin d → ℝ := fun j => ‖z j‖
  have hs : ∀ j, s j ≤ r := fun j => (norm_le_pi_norm z j).trans hzr.le
  have hs0 : ∫⁻ ζ, ‖f (fun j => (s j : ℂ) * ζ j)‖ₑ ^ (1 : ℝ) ∂torusMeasure d = 0 :=
    le_antisymm ((torus_mean_mono hf le_rfl (s := s) (t := fun _ => r)
      (fun j => norm_nonneg _) hs (fun _ => hr1)).trans h1.le) bot_le
  rw [lintegral_eq_zero_iff' (aemeasurable_torus_dilation one_pos hf.continuousOn
    (fun j => norm_nonneg _) (fun j => (hs j).trans_lt hr1) 1)] at hs0
  set ζ₀ : Fin d → ℂ := fun j => if z j = 0 then 1 else z j / ‖z j‖
  have hζ₀ : ∀ j, ‖ζ₀ j‖ = 1 := by
    intro j
    by_cases hj : z j = 0
    · simp [ζ₀, hj]
    · simp [ζ₀, hj]
  have hzζ : (fun j => (s j : ℂ) * ζ₀ j) = z := by
    funext j
    by_cases hj : z j = 0
    · simp [s, ζ₀, hj]
    · have : (‖z j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hj
      simp only [s, ζ₀, hj, ite_false]
      field_simp
  by_contra hne
  have hc : Continuous fun ζ : Fin d → ℂ => fun j => (s j : ℂ) * ζ j := by fun_prop
  set V : Set (Fin d → ℂ) := (fun ζ : Fin d → ℂ => fun j => (s j : ℂ) * ζ j) ⁻¹'
    (polydisc d ∩ f ⁻¹' {0}ᶜ)
  have hVopen : IsOpen V :=
    (hf.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton).preimage hc
  have hpos : 0 < torusMeasure d V :=
    torusMeasure_pos_of_isOpen hVopen ⟨ζ₀, by simp only [V, mem_preimage, hzζ]; exact ⟨hz, hne⟩,
      hζ₀⟩
  have hnull : torusMeasure d V = 0 := by
    refine measure_mono_null (fun ζ hζ => ?_) (ae_iff.1 hs0)
    simp only [V, mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff] at hζ
    intro hF
    apply hζ.2
    simpa using hF
  exact absurd hnull hpos.ne'

/-- `‖f‖_{H^p(𝔻²)} = 0` forces `f ≡ 0` on the bidisc. -/
theorem eqOn_zero_of_hardyNormPow₂_eq_zero {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    {p : ℝ} (hp : 0 < p) (h : hardyNormPow₂ p f = 0) : Set.EqOn f 0 bidisc := by
  have := eqOn_zero_of_hardyNormPow_eq_zero (analyticOnNhd_comp_finTwo hf) hp
    (by rw [hardyNormPow_fin_two]; exact h)
  intro z hz
  have hz' : ![z.1, z.2] ∈ polydisc 2 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [Prod.norm_def, max_lt_iff] at hz
    refine (pi_norm_lt_iff one_pos).2 fun j => ?_
    fin_cases j
    · simpa using hz.1
    · simpa using hz.2
  simpa using this hz'

end RudinDiag
