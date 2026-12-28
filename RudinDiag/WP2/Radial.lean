/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.WP2.LemmaG
public import RudinDiag.WP2.Kernels

/-!
# Radial derivatives and boundary estimates

Explicit radial derivatives `∂ᵣ` on circles `|v| = ρ` of
* `|v - b|²` (along any ray),
* the Poisson kernel `P(·,ζ)`,
* the mollified Green kernel `K_η(v) = ½ log(|v-w|²+η) - log|1-w̄v|`,

together with the elementary estimates on `|v| = ρ < 1` used in the limits `ρ → 1⁻`
(blueprint 05, (F2)) and `η → 0⁺` (blueprint 05, §3.3–3.4).

Blueprint: `blueprint/modules/05-green-disc.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Real

namespace RudinDiag.WP2

/-! ## Rays -/

theorem fderiv_radial_eq {F : ℂ → ℂ} {r θ : ℝ} {F' : ℂ}
    (hF : DifferentiableAt ℝ F (circleMap 0 r θ))
    (h : HasDerivAt (fun s : ℝ => F (circleMap 0 s θ)) F' r) :
    fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ) = F' :=
  (hasDerivAt_radial hF).unique h

theorem norm_circleMap_one (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp

theorem circleMap_mul_conj (θ : ℝ) : circleMap 0 1 θ * conj (circleMap 0 1 θ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleMap_one]
  norm_num

theorem normSq_ray_eq (a b : ℂ) (s : ℝ) :
    ‖(s : ℂ) * a - b‖ ^ 2 = (s * a.re - b.re) ^ 2 + (s * a.im - b.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
  ring

/-- `∂ₛ |s a - b|² = 2 (s |a|² - Re(b ā))`. -/
theorem hasDerivAt_normSq_ray (a b : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ‖(s : ℂ) * a - b‖ ^ 2)
      (2 * (r * ‖a‖ ^ 2 - (b * conj a).re)) r := by
  have e : (fun s : ℝ => ‖(s : ℂ) * a - b‖ ^ 2) =
      fun s => (s * a.re - b.re) ^ 2 + (s * a.im - b.im) ^ 2 :=
    funext (normSq_ray_eq a b)
  rw [e]
  have h1 := (((hasDerivAt_id r).mul_const a.re).sub_const b.re).pow 2
  have h2 := (((hasDerivAt_id r).mul_const a.im).sub_const b.im).pow 2
  refine (h1.add h2).congr_deriv ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [mul_re, conj_re, conj_im, id, Nat.cast_ofNat]
  ring

/-! ## The Poisson kernel on circles -/

theorem norm_ofReal_mul_circleMap_sq (s θ : ℝ) : ‖(s : ℂ) * circleMap 0 1 θ‖ ^ 2 = s ^ 2 := by
  rw [norm_mul, norm_circleMap_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem poisson_circleMap (ζ : ℂ) (s θ : ℝ) :
    poisson (circleMap 0 s θ) ζ = (1 - s ^ 2) / ‖(s : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2 := by
  rw [poisson, circleMap_zero_eq_mul, norm_sub_rev ζ, norm_ofReal_mul_circleMap_sq]

/-- The radial derivative of `P(·,ζ)`. -/
def poissonRay (ζ : ℂ) (r θ : ℝ) : ℝ :=
  (-(2 * r) * ‖circleMap 0 r θ - ζ‖ ^ 2 -
      (1 - r ^ 2) * (2 * (r - (ζ * conj (circleMap 0 1 θ)).re))) /
    (‖circleMap 0 r θ - ζ‖ ^ 2) ^ 2

theorem hasDerivAt_poisson_ray {ζ : ℂ} {r θ : ℝ} (hne : circleMap 0 r θ ≠ ζ) :
    HasDerivAt (fun s : ℝ => poisson (circleMap 0 s θ) ζ) (poissonRay ζ r θ) r := by
  have e : (fun s : ℝ => poisson (circleMap 0 s θ) ζ) =
      fun s : ℝ => (1 - s ^ 2) / ‖(s : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2 := by
    funext s
    exact poisson_circleMap ζ s θ
  rw [e]
  have hD := hasDerivAt_normSq_ray (circleMap 0 1 θ) ζ r
  have hN : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub 1
  have hd0 : ‖(r : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2 ≠ 0 := by
    rw [← circleMap_zero_eq_mul]
    have : circleMap 0 r θ - ζ ≠ 0 := sub_ne_zero.2 hne
    positivity
  refine (hN.div hD hd0).congr_deriv ?_
  rw [poissonRay, norm_circleMap_one, ← circleMap_zero_eq_mul]
  ring

theorem one_sub_le_norm_circleMap_sub {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (θ : ℝ) :
    1 - ρ ≤ ‖circleMap 0 ρ θ - ζ‖ := by
  have h := norm_sub_norm_le ζ (circleMap 0 ρ θ)
  rw [hζ, norm_circleMap_zero, abs_of_nonneg hρ0, norm_sub_rev] at h
  exact h

theorem norm_circleMap_sub_pos {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) : 0 < ‖circleMap 0 ρ θ - ζ‖ :=
  lt_of_lt_of_le (by linarith) (one_sub_le_norm_circleMap_sub hζ hρ0 θ)

theorem circleMap_ne {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    circleMap 0 ρ θ ≠ ζ := fun h => by
  have := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  rw [h, sub_self, norm_zero] at this
  exact lt_irrefl 0 this

theorem norm_circleMap_sub_le_two {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (θ : ℝ) : ‖circleMap 0 ρ θ - ζ‖ ≤ 2 := by
  have h := norm_sub_le (circleMap 0 ρ θ) ζ
  rw [hζ, norm_circleMap_zero, abs_of_nonneg hρ0] at h
  linarith

theorem abs_sub_re_le (ζ : ℂ) (ρ θ : ℝ) :
    |ρ - (ζ * conj (circleMap 0 1 θ)).re| ≤ ‖circleMap 0 ρ θ - ζ‖ := by
  have e : ρ - (ζ * conj (circleMap 0 1 θ)).re =
      ((circleMap 0 ρ θ - ζ) * conj (circleMap 0 1 θ)).re := by
    rw [circleMap_zero_eq_mul ρ θ, sub_mul, mul_assoc, circleMap_mul_conj]
    simp
  rw [e]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_circleMap_one, mul_one]

theorem poisson_mul_normSq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) : poisson (circleMap 0 ρ θ) ζ * ‖circleMap 0 ρ θ - ζ‖ ^ 2 = 1 - ρ ^ 2 := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  rw [poisson_circleMap, ← circleMap_zero_eq_mul]
  field_simp

theorem poisson_nonneg_circle (ζ : ℂ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    0 ≤ poisson (circleMap 0 ρ θ) ζ := by
  rw [poisson_circleMap]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith

theorem poisson_mul_norm_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) : poisson (circleMap 0 ρ θ) ζ * ‖circleMap 0 ρ θ - ζ‖ ≤ 2 := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hd1 := one_sub_le_norm_circleMap_sub hζ hρ0 θ
  have hP := poisson_mul_normSq hζ hρ0 hρ1 θ
  have hPn := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  set d := ‖circleMap 0 ρ θ - ζ‖
  set P := poisson (circleMap 0 ρ θ) ζ
  -- `P d = (1-ρ²)/d ≤ (1-ρ²)/(1-ρ) = 1 + ρ ≤ 2`
  have : P * d * d ≤ 2 * d := by
    rw [mul_assoc, ← sq, hP]
    nlinarith
  exact le_of_mul_le_mul_right this hd

theorem poissonRay_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    poissonRay ζ ρ θ = -(2 / ‖circleMap 0 ρ θ - ζ‖ ^ 2) *
      (ρ + poisson (circleMap 0 ρ θ) ζ * (ρ - (ζ * conj (circleMap 0 1 θ)).re)) := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hP := poisson_mul_normSq hζ hρ0 hρ1 θ
  rw [poissonRay, ← hP]
  field_simp
  ring

theorem abs_poissonRay_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    |poissonRay ζ ρ θ| ≤ 6 / ‖circleMap 0 ρ θ - ζ‖ ^ 2 := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hPd := poisson_mul_norm_le hζ hρ0 hρ1 θ
  have hre := abs_sub_re_le ζ ρ θ
  have hPn := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  rw [poissonRay_eq hζ hρ0 hρ1 θ]
  set d := ‖circleMap 0 ρ θ - ζ‖
  set P := poisson (circleMap 0 ρ θ) ζ
  set t := ρ - (ζ * conj (circleMap 0 1 θ)).re
  rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h1 : |ρ + P * t| ≤ 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hρ0, abs_mul, abs_of_nonneg hPn]
    have : P * |t| ≤ P * d := mul_le_mul_of_nonneg_left hre hPn
    linarith
  calc 2 / d ^ 2 * |ρ + P * t| ≤ 2 / d ^ 2 * 3 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 6 / d ^ 2 := by ring


/-! ## The mollified Green kernel -/

/-- The mollified Green kernel `K_η(v) = ½ log(|v-w|²+η) - log|1-w̄v|`. -/
def molKernel (w : ℂ) (η : ℝ) (v : ℂ) : ℝ :=
  2⁻¹ * Real.log (‖v - w‖ ^ 2 + η) - Real.log ‖1 - conj w * v‖

theorem contDiffAt_molKernel {w v : ℂ} {η : ℝ} (hη : 0 < η) (hv : 1 - conj w * v ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (molKernel w η) v := by
  have h1 : ContDiffAt ℝ n (fun x : ℂ => 2⁻¹ * Real.log (‖x - w‖ ^ 2 + η)) v := by
    refine contDiffAt_const.mul (ContDiffAt.log ?_ (by positivity))
    exact ((contDiff_norm_sq ℝ).contDiffAt.comp v (contDiffAt_id.sub contDiffAt_const)).add
      contDiffAt_const
  have h2 : ContDiffAt ℝ n (fun x : ℂ => Real.log ‖1 - conj w * x‖) v := by
    refine ContDiffAt.log ?_ (norm_ne_zero_iff.2 hv)
    exact (contDiffAt_norm ℝ hv).comp v (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
  exact h1.sub h2

theorem harmonicAt_log_norm_one_sub {w v : ℂ} (hv : 1 - conj w * v ≠ 0) :
    HarmonicAt (fun x : ℂ => Real.log ‖1 - conj w * x‖) v :=
  (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm hv

theorem norm_conj_mul_circleMap_sub_one (w : ℂ) (θ : ℝ) :
    ‖conj w * circleMap 0 1 θ - 1‖ = ‖circleMap 0 1 θ - w‖ := by
  have e : conj w * circleMap 0 1 θ - 1 = circleMap 0 1 θ * conj (w - circleMap 0 1 θ) := by
    rw [map_sub, mul_sub, circleMap_mul_conj θ]
    ring
  rw [e, norm_mul, norm_circleMap_one, one_mul, Complex.norm_conj, norm_sub_rev]

/-- The radial derivative of `K_η` at `e^{iθ}`. -/
def molRay (w : ℂ) (η θ : ℝ) : ℝ :=
  (1 - (w * conj (circleMap 0 1 θ)).re) / (‖circleMap 0 1 θ - w‖ ^ 2 + η) -
    (‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re) / ‖circleMap 0 1 θ - w‖ ^ 2

theorem molKernel_ray_eq (w : ℂ) (η θ s : ℝ) :
    molKernel w η (circleMap 0 s θ) =
      2⁻¹ * Real.log (‖(s : ℂ) * circleMap 0 1 θ - w‖ ^ 2 + η) -
        2⁻¹ * Real.log (‖(s : ℂ) * (conj w * circleMap 0 1 θ) - 1‖ ^ 2) := by
  rw [molKernel, circleMap_zero_eq_mul, Real.log_pow, norm_sub_rev (1 : ℂ)]
  congr 1
  rw [mul_left_comm]
  push_cast
  ring

theorem hasDerivAt_molKernel_ray {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => molKernel w η (circleMap 0 s θ)) (molRay w η θ) 1 := by
  have e := funext (molKernel_ray_eq w η θ)
  rw [e]
  have hw0 : 0 < ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    linarith
  have hD1 := hasDerivAt_normSq_ray (circleMap 0 1 θ) w 1
  have hD2 := hasDerivAt_normSq_ray (conj w * circleMap 0 1 θ) 1 1
  have h1 : ‖((1 : ℝ) : ℂ) * circleMap 0 1 θ - w‖ ^ 2 + η ≠ 0 := by
    rw [ofReal_one, one_mul]
    positivity
  have h2 : ‖((1 : ℝ) : ℂ) * (conj w * circleMap 0 1 θ) - 1‖ ^ 2 ≠ 0 := by
    rw [ofReal_one, one_mul, norm_conj_mul_circleMap_sub_one]
    positivity
  refine ((((hD1.add_const η).log h1).const_mul 2⁻¹).sub
    ((hD2.log h2).const_mul 2⁻¹)).congr_deriv ?_
  simp only [molRay, ofReal_one, one_mul, norm_circleMap_one, one_pow,
    norm_conj_mul_circleMap_sub_one, norm_mul, Complex.norm_conj, mul_one, map_mul,
    Complex.conj_conj]
  field_simp

/-- `∂ᵣK_η(e^{iθ}) → P(w, e^{iθ})` as `η → 0`. -/
theorem molRay_zero (w : ℂ) (θ : ℝ) : molRay w 0 θ = poisson w (circleMap 0 1 θ) := by
  rw [molRay, poisson, add_zero, norm_sub_rev (circleMap 0 1 θ) w]
  ring

theorem tendsto_molRay {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    Tendsto (fun c : ℝ => molRay w (c ^ 2)⁻¹ θ) atTop (𝓝 (poisson w (circleMap 0 1 θ))) := by
  have hw0 : 0 < ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    linarith
  have hc : ContinuousAt (fun η : ℝ => molRay w η θ) 0 := by
    unfold molRay
    have hden : ContinuousAt (fun η : ℝ => ‖circleMap 0 1 θ - w‖ ^ 2 + η) 0 := by fun_prop
    refine (continuousAt_const.div hden ?_).sub continuousAt_const
    rw [add_zero]
    positivity
  have h0 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have := hc.tendsto.comp h0
  rwa [molRay_zero] at this

/-! ### Bounds and limits for the mollified kernel -/

theorem abs_log_le_of_mem {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |Real.log x| ≤ |Real.log a| + |Real.log b| := by
  have h1 : Real.log a ≤ Real.log x := Real.log_le_log ha hax
  have h2 : Real.log x ≤ Real.log b := Real.log_le_log (ha.trans_le hax) hxb
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

theorem one_sub_norm_le_norm_one_sub {w v : ℂ} (hv : ‖v‖ ≤ 1) :
    1 - ‖w‖ ≤ ‖1 - conj w * v‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj w * v)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  nlinarith [norm_nonneg w, norm_nonneg v]

theorem molKernel_zero_eq {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) :
    molKernel w 0 v = greenFn w v := by
  rw [molKernel, add_zero, Real.log_pow, greenFn_eq_log_sub hv h1]
  push_cast
  ring

theorem greenFn_circle {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) : greenFn w (circleMap 0 1 θ) = 0 := by
  have hne : circleMap 0 1 θ ≠ w := by
    intro h
    have := norm_circleMap_one θ
    rw [h] at this
    linarith
  have h1 : 1 - conj w * circleMap 0 1 θ ≠ 0 := by
    have := one_sub_norm_le_norm_one_sub (w := w) (norm_circleMap_one θ).le
    intro h
    rw [h, norm_zero] at this
    linarith
  rw [greenFn_eq_log_sub hne h1, norm_sub_rev (1 : ℂ), norm_conj_mul_circleMap_sub_one, sub_self]

theorem tendsto_molKernel {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) :
    Tendsto (fun c : ℝ => molKernel w (c ^ 2)⁻¹ v) atTop (𝓝 (greenFn w v)) := by
  have hd : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have hc : ContinuousAt (fun η : ℝ => molKernel w η v) 0 := by
    unfold molKernel
    have harg : ContinuousAt (fun η : ℝ => ‖v - w‖ ^ 2 + η) 0 := by fun_prop
    refine (continuousAt_const.mul (harg.log ?_)).sub continuousAt_const
    rw [add_zero]
    positivity
  have h0 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have := hc.tendsto.comp h0
  rwa [molKernel_zero_eq hv h1] at this

theorem greenFn_le_molKernel {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) {η : ℝ}
    (hη : 0 ≤ η) : greenFn w v ≤ molKernel w η v := by
  rw [← molKernel_zero_eq hv h1, molKernel, molKernel]
  have hd : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have := Real.log_le_log (by positivity : 0 < ‖v - w‖ ^ 2 + 0) (by linarith :
    ‖v - w‖ ^ 2 + 0 ≤ ‖v - w‖ ^ 2 + η)
  linarith

theorem molKernel_le {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) : molKernel w η v ≤ 2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖) := by
  have hvw : ‖v - w‖ ≤ 2 := by
    have := norm_sub_le v w
    linarith
  have h1 : Real.log (‖v - w‖ ^ 2 + η) ≤ Real.log 5 :=
    Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (v - w)])
  have h2 : Real.log (1 - ‖w‖) ≤ Real.log ‖1 - conj w * v‖ :=
    Real.log_le_log (by linarith) (one_sub_norm_le_norm_one_sub hv.le)
  unfold molKernel
  linarith

theorem abs_molKernel_le {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) (hvw : v ≠ w) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    |molKernel w η v| ≤ |greenFn w v| + |2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖)| := by
  have h1 : 1 - conj w * v ≠ 0 := one_sub_conj_mul_ne_zero hw hv.le
  have hl := greenFn_le_molKernel hvw h1 hη.le
  have hu := molKernel_le hw hv hη hη1
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (greenFn w v), abs_nonneg (2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖))]
  · linarith [le_abs_self (2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖)), abs_nonneg (greenFn w v)]

/-- A bound for `K_η` on the unit circle, uniform in `0 ≤ η ≤ 1`. -/
theorem abs_molKernel_circle_le {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (θ : ℝ) : |molKernel w η (circleMap 0 1 θ)| ≤
      2⁻¹ * (|Real.log ((1 - ‖w‖) ^ 2)| + |Real.log 5|) +
        (|Real.log (1 - ‖w‖)| + |Real.log 2|) := by
  have hd1 : 1 - ‖w‖ ≤ ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    exact h
  have hd2 : ‖circleMap 0 1 θ - w‖ ≤ 2 := by
    have := norm_sub_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at this
    linarith
  have hw0 : 0 < 1 - ‖w‖ := by linarith
  unfold molKernel
  rw [norm_sub_rev (1 : ℂ), norm_conj_mul_circleMap_sub_one]
  have hA := abs_log_le_of_mem (pow_pos hw0 2)
    (by nlinarith : (1 - ‖w‖) ^ 2 ≤ ‖circleMap 0 1 θ - w‖ ^ 2 + η)
    (by nlinarith : ‖circleMap 0 1 θ - w‖ ^ 2 + η ≤ 5)
  have hB := abs_log_le_of_mem hw0 hd1 hd2
  calc |2⁻¹ * Real.log (‖circleMap 0 1 θ - w‖ ^ 2 + η) - Real.log ‖circleMap 0 1 θ - w‖|
      ≤ |2⁻¹ * Real.log (‖circleMap 0 1 θ - w‖ ^ 2 + η)| + |Real.log ‖circleMap 0 1 θ - w‖| :=
        abs_sub _ _
    _ ≤ _ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        gcongr

theorem tendsto_molKernel_circle {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    Tendsto (fun c : ℝ => molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ)) atTop (𝓝 0) := by
  have hne : circleMap 0 1 θ ≠ w := by
    intro h
    have := norm_circleMap_one θ
    rw [h] at this
    linarith
  have h1 : 1 - conj w * circleMap 0 1 θ ≠ 0 :=
    one_sub_conj_mul_ne_zero hw (norm_circleMap_one θ).le
  have := tendsto_molKernel hne h1
  rwa [greenFn_circle hw θ] at this

theorem abs_molRay_le {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) (θ : ℝ) :
    |molRay w η θ| ≤ 4 / (1 - ‖w‖) ^ 2 := by
  have hd1 : 1 - ‖w‖ ≤ ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    exact h
  have hw0 : 0 < 1 - ‖w‖ := by linarith
  have hre : |(w * conj (circleMap 0 1 θ)).re| ≤ ‖w‖ := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_circleMap_one, mul_one]
  have hsq : (1 - ‖w‖) ^ 2 ≤ ‖circleMap 0 1 θ - w‖ ^ 2 := by
    exact pow_le_pow_left₀ hw0.le hd1 2
  have hn1 : |1 - (w * conj (circleMap 0 1 θ)).re| ≤ 2 := by
    rw [abs_le] at hre ⊢
    constructor <;> linarith
  have hn2 : |‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re| ≤ 2 := by
    rw [abs_le] at hre ⊢
    constructor <;> nlinarith [norm_nonneg w]
  unfold molRay
  have hpos : 0 < (1 - ‖w‖) ^ 2 := by positivity
  have t1 : |(1 - (w * conj (circleMap 0 1 θ)).re) / (‖circleMap 0 1 θ - w‖ ^ 2 + η)| ≤
      2 / (1 - ‖w‖) ^ 2 := by
    have hden : 0 < ‖circleMap 0 1 θ - w‖ ^ 2 + η := by linarith
    rw [abs_div, abs_of_pos hden]
    exact div_le_div₀ (by norm_num) hn1 hpos (by linarith)
  have t2 : |(‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re) / ‖circleMap 0 1 θ - w‖ ^ 2| ≤
      2 / (1 - ‖w‖) ^ 2 := by
    have hden : 0 < ‖circleMap 0 1 θ - w‖ ^ 2 := by linarith
    rw [abs_div, abs_of_pos hden]
    exact div_le_div₀ (by norm_num) hn2 hpos hsq
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 2 / (1 - ‖w‖) ^ 2 + 2 / (1 - ‖w‖) ^ 2 := add_le_add t1 t2
    _ = 4 / (1 - ‖w‖) ^ 2 := by ring

end RudinDiag.WP2
