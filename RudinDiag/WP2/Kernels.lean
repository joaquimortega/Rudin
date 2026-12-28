/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# Circle means of the Poisson kernel and of the Green function

* `P(·,ζ) = Re((ζ+v)/(ζ-v))` is harmonic off `ζ`, so its circle means on `|v| = ρ < 1` are
  `P(0,ζ) = 1` (mean-value property);
* the Poisson formula with `f ≡ 1` gives `∫_𝕋 P(w,·) = 1`;
* on `|v| = r`, `G(w,v) = log|v-w| - log|1-w̄v|` off the point `v = w`, so its circle mean is
  `log max(r,|w|)` (Jensen-type formula and mean-value property);
* `∫₀¹ 2r log max(r,a) dr = (a²-1)/2`.

Blueprint: `blueprint/modules/05-green-disc.md`, §3 and §6.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Real

namespace RudinDiag.WP2

/-! ## The Poisson kernel -/

theorem poisson_eq_poissonKernel {ζ : ℂ} (hζ : ‖ζ‖ = 1) (v : ℂ) :
    poisson v ζ = poissonKernel 0 v ζ := by
  simp [poisson, poissonKernel_def, hζ]

theorem poisson_eq_re {ζ : ℂ} (hζ : ‖ζ‖ = 1) (v : ℂ) :
    poisson v ζ = ((ζ + v) / (ζ - v)).re := by
  rw [poisson_eq_poissonKernel hζ, poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

theorem harmonicAt_poisson_left {ζ v : ℂ} (hζ : ‖ζ‖ = 1) (hv : v ≠ ζ) :
    HarmonicAt (fun u => poisson u ζ) v := by
  have h : (fun u => poisson u ζ) = fun u => ((ζ + u) / (ζ - u)).re :=
    funext (poisson_eq_re hζ)
  rw [h]
  have hne : ζ - v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  exact ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
    hne).harmonicAt_re

/-- `P(·,ζ)` has circle means `1` on circles `|v| = ρ < 1` (mean-value property). -/
theorem circleAverage_poisson_left' {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.circleAverage (fun v => poisson v ζ) 0 ρ = 1 := by
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq]
  · simp [poisson, hζ]
  · intro v hv
    refine harmonicAt_poisson_left hζ ?_
    rintro rfl
    rw [mem_closedBall, dist_zero_right, hζ] at hv
    linarith

/-- The Poisson formula for `f ≡ 1`: `∫_𝕋 P(w,·) = 1` as a circle average. -/
theorem circleAverage_poisson_right {w : ℂ} (hw : ‖w‖ < 1) :
    Real.circleAverage (fun ζ => poisson w ζ) 0 1 = 1 := by
  have h := HarmonicContOnCl.circleAverage_poissonKernel_smul
    (harmonicContOnCl_const (c := (1 : ℝ)) (s := ball (0 : ℂ) 1)) (w := w)
    (by simpa using hw)
  refine Eq.trans (Real.circleAverage_congr_sphere (fun ζ hζ => ?_)) h
  have hζ' : ‖ζ‖ = 1 := by simpa using hζ
  simp [poisson_eq_poissonKernel hζ']

theorem continuous_poisson_left_on (ζ : ℂ) :
    ContinuousOn (fun v => poisson v ζ) {v | v ≠ ζ} := by
  intro v hv
  have hne : ‖ζ - v‖ ^ 2 ≠ 0 := by
    have : ζ - v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
    positivity
  unfold poisson
  exact ((continuous_const.sub (continuous_norm.pow 2)).continuousAt.div
    ((continuous_const.sub continuous_id).norm.pow 2).continuousAt hne).continuousWithinAt

/-! ## The Green function -/

theorem norm_one_sub_mul_conj (w v : ℂ) : ‖1 - w * conj v‖ = ‖1 - conj w * v‖ := by
  rw [← Complex.norm_conj (1 - w * conj v)]
  simp [map_sub, mul_comm]

theorem greenFn_eq_log_sub {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) :
    greenFn w v = Real.log ‖v - w‖ - Real.log ‖1 - conj w * v‖ := by
  have h1' : ‖1 - conj w * v‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have h2 : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hv))
  unfold greenFn
  rw [norm_div, norm_one_sub_mul_conj, Real.log_div h2 h1', norm_sub_rev]

theorem one_sub_conj_mul_ne_zero {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ ≤ 1) :
    1 - conj w * v ≠ 0 := by
  intro h
  have : ‖conj w * v‖ = 1 := by
    rw [sub_eq_zero] at h
    rw [← h, norm_one]
  rw [norm_mul, Complex.norm_conj] at this
  nlinarith [norm_nonneg w, norm_nonneg v]

/-- Circle means of `log|1 - w̄ v|` vanish (mean-value property). -/
theorem circleAverage_log_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : |r| ≤ 1) :
    Real.circleAverage (fun v => Real.log ‖1 - conj w * v‖) 0 r = 0 := by
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq]
  · simp
  · intro v hv
    have hv' : ‖v‖ ≤ 1 := by
      rw [mem_closedBall, dist_zero_right] at hv
      linarith
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm
      (one_sub_conj_mul_ne_zero hw hv')

theorem circleIntegrable_log_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : |r| ≤ 1) :
    CircleIntegrable (fun v => Real.log ‖1 - conj w * v‖) 0 r := by
  refine ContinuousOn.circleIntegrable' ?_
  intro v hv
  have hv' : ‖v‖ ≤ 1 := by
    rw [mem_sphere, dist_zero_right] at hv
    linarith
  have hne : ‖1 - conj w * v‖ ≠ 0 := norm_ne_zero_iff.2 (one_sub_conj_mul_ne_zero hw hv')
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousAt.log
    hne).continuousWithinAt

theorem log_add_posLog_eq_log_max {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Real.log r + Real.posLog (r⁻¹ * a) = Real.log (max r a) := by
  rcases le_or_gt a r with h | h
  · rw [max_eq_left h, (Real.posLog_eq_zero_iff _).2, add_zero]
    rw [abs_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ h hr.le
  · rw [max_eq_right h.le, Real.posLog_eq_log, Real.log_mul (inv_ne_zero hr.ne')
      (by linarith), Real.log_inv]
    · ring
    · rw [abs_of_nonneg (by positivity)]
      exact (one_le_inv_mul₀ hr).2 h.le

/-- Circle means of the Green function: `⨍_{|v|=r} G(w,v) = log max(r,|w|)`. -/
theorem circleAverage_greenFn {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.circleAverage (fun v => greenFn w v) 0 r = Real.log (max r ‖w‖) := by
  have habs : |r| ≤ 1 := by rw [abs_of_pos hr0]; exact hr1
  have heq : (fun v => greenFn w v) =ᶠ[codiscreteWithin (sphere 0 |r|)]
      ((fun v => Real.log ‖v - w‖) - fun v => Real.log ‖1 - conj w * v‖) := by
    filter_upwards [compl_singleton_mem_codiscreteWithin w,
      self_mem_codiscreteWithin (sphere (0 : ℂ) |r|)] with v hv hvs
    have hv' : ‖v‖ ≤ 1 := by
      rw [mem_sphere, dist_zero_right] at hvs
      linarith
    exact greenFn_eq_log_sub hv (one_sub_conj_mul_ne_zero hw hv')
  rw [Real.circleAverage_congr_codiscreteWithin heq hr0.ne',
    Real.circleAverage_sub (show CircleIntegrable (fun z => Real.log ‖z - w‖) 0 r by fun_prop)
      (circleIntegrable_log_norm_one_sub hw habs),
    circleAverage_log_norm_one_sub hw habs,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr0.ne', sub_zero, zero_sub,
    norm_neg]
  exact log_add_posLog_eq_log_max hr0 (norm_nonneg w)

/-! ## A radial integral -/

theorem eqOn_two_mul_log_max_left {a : ℝ} (ha0 : 0 ≤ a) :
    EqOn (fun r : ℝ => 2 * r * Real.log (max r a)) (fun r => 2 * r * Real.log a) (uIcc 0 a) := by
  intro r hr
  rw [uIcc_of_le ha0] at hr
  simp only [max_eq_right hr.2]

theorem eqOn_two_mul_log_max_right {a : ℝ} (ha1 : a ≤ 1) :
    EqOn (fun r : ℝ => 2 * r * Real.log (max r a)) (fun r => 2 * (r * Real.log r))
      (uIcc a 1) := by
  intro r hr
  rw [uIcc_of_le ha1] at hr
  simp only [max_eq_left hr.1]
  ring

theorem intervalIntegrable_two_mul_log_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun r : ℝ => 2 * r * Real.log (max r a)) volume 0 1 := by
  have hc : Continuous fun r : ℝ => 2 * (r * Real.log r) :=
    continuous_const.mul Real.continuous_mul_log
  refine IntervalIntegrable.trans (b := a) ?_ ?_
  · exact ContinuousOn.intervalIntegrable ((continuous_const.mul continuous_id).mul
      continuous_const |>.continuousOn.congr (eqOn_two_mul_log_max_left ha0))
  · exact ContinuousOn.intervalIntegrable (hc.continuousOn.congr (eqOn_two_mul_log_max_right ha1))

/-- `∫₀¹ 2r log max(r,a) dr = (a²-1)/2` for `0 ≤ a ≤ 1`. -/
theorem integral_two_mul_log_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ r in (0 : ℝ)..1, 2 * r * Real.log (max r a) = (a ^ 2 - 1) / 2 := by
  have hc : Continuous fun r : ℝ => 2 * (r * Real.log r) :=
    continuous_const.mul Real.continuous_mul_log
  have h1 : IntervalIntegrable (fun r : ℝ => 2 * r * Real.log (max r a)) volume 0 a :=
    ContinuousOn.intervalIntegrable ((continuous_const.mul continuous_id).mul
      continuous_const |>.continuousOn.congr (eqOn_two_mul_log_max_left ha0))
  have h2 : IntervalIntegrable (fun r : ℝ => 2 * r * Real.log (max r a)) volume a 1 :=
    ContinuousOn.intervalIntegrable (hc.continuousOn.congr (eqOn_two_mul_log_max_right ha1))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr (eqOn_two_mul_log_max_left ha0),
    intervalIntegral.integral_congr (eqOn_two_mul_log_max_right ha1)]
  have hF : ∀ x ∈ Ioo a 1, HasDerivAt (fun r : ℝ => r ^ 2 * Real.log r - r ^ 2 / 2)
      (2 * (x * Real.log x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_le_of_lt ha0 hx.1).ne'
    have := (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx0)).sub
      ((hasDerivAt_pow 2 x).div_const 2))
    refine this.congr_deriv ?_
    field_simp
    ring
  have hFc : ContinuousOn (fun r : ℝ => r ^ 2 * Real.log r - r ^ 2 / 2) (Icc a 1) := by
    have : Continuous (fun r : ℝ => r * (r * Real.log r) - r ^ 2 / 2) :=
      (continuous_id.mul Real.continuous_mul_log).sub ((continuous_pow 2).div_const 2)
    refine this.continuousOn.congr (fun r _ => ?_)
    simp only
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha1 hFc hF
    (hc.intervalIntegrable a 1)]
  have hid : ∫ x in (0 : ℝ)..a, 2 * x * Real.log a = a ^ 2 * Real.log a := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hid, Real.log_one]
  ring

end RudinDiag.WP2
