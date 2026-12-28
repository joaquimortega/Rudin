/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import Mathlib

/-!
# The approximate identity `2η / (|v - w|² + η)²`

For `ψ` continuous on the closed unit disc and `|w| < 1`,
`∫_𝔻 ψ(v) 2η/(|v-w|²+η)² dv → 2π ψ(w)` as `η = c⁻² → 0`.  This is Mathlib's peak-function
theorem `tendsto_integral_comp_smul_smul_of_integrable'` for the profile
`φ₀(t) = π⁻¹ (1 + |t|²)⁻²`, whose integral over `ℂ` is `1`.

Blueprint: `blueprint/modules/05-green-disc.md`, §3.6, and the review
`reviews/blueprint-review-05-06-green.md`, Minor 3.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped Real

namespace RudinDiag.WP2

/-- The profile `φ₀(t) = π⁻¹ (1 + |t|²)⁻²`. -/
def mollifierProfile (x : ℂ) : ℝ := π⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹

theorem mollifierProfile_nonneg (x : ℂ) : 0 ≤ mollifierProfile x := by
  unfold mollifierProfile
  positivity

/-- `∫₀^∞ y (1+y²)⁻² dy = 1/2`. -/
theorem integral_Ioi_mul_inv_one_add_sq_sq :
    ∫ y in Ioi (0 : ℝ), y * ((1 + y ^ 2) ^ 2)⁻¹ = 1 / 2 := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 * (1 + y ^ 2))⁻¹)
      (x * ((1 + x ^ 2) ^ 2)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 2 * (1 + y ^ 2)) (2 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1).const_mul 2
    have hne : 2 * (1 + x ^ 2) ≠ 0 := by positivity
    refine (h1.inv hne).neg.congr_deriv ?_
    field_simp
  have hlim : Tendsto (fun y : ℝ => -(2 * (1 + y ^ 2))⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun y : ℝ => 2 * (1 + y ^ 2)) atTop atTop :=
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).const_mul_atTop
        two_pos
    simpa using (tendsto_inv_atTop_zero.comp this).neg
  have hpoly : Continuous fun y : ℝ => 2 * (1 + y ^ 2) := by fun_prop
  have hcont : ContinuousWithinAt (fun y : ℝ => -(2 * (1 + y ^ 2))⁻¹) (Ici 0) 0 :=
    (hpoly.inv₀ fun y => by positivity).neg.continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun x hx => by have : (0 : ℝ) < x := hx; positivity) hlim]
  norm_num

theorem integral_mollifierProfile : ∫ x : ℂ, mollifierProfile x = 1 := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => π⁻¹ * ((1 + y ^ 2) ^ 2)⁻¹)
  simp only [Complex.finrank_real_complex] at h
  unfold mollifierProfile
  rw [h]
  have hvol : (volume : Measure ℂ).real (ball 0 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [hvol]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have : ∫ y in Ioi (0 : ℝ), y * (π⁻¹ * ((1 + y ^ 2) ^ 2)⁻¹) =
      π⁻¹ * ∫ y in Ioi (0 : ℝ), y * ((1 + y ^ 2) ^ 2)⁻¹ := by
    rw [← integral_const_mul]
    congr 1
    ext y
    ring
  rw [this, integral_Ioi_mul_inv_one_add_sq_sq]
  field_simp

theorem tendsto_norm_sq_mul_mollifierProfile :
    Tendsto (fun x : ℂ => ‖x‖ ^ Module.finrank ℝ ℂ * mollifierProfile x)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  simp only [Complex.finrank_real_complex, mollifierProfile]
  have hg : Tendsto (fun t : ℝ => t ^ 2 * (π⁻¹ * ((1 + t ^ 2) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => π⁻¹ * (1 + t ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
      have h2 : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      simpa using h2.const_mul π⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun t => by positivity) (fun t => ?_)
    have h1 : 0 < 1 + t ^ 2 := by positivity
    change t ^ 2 * (π⁻¹ * ((1 + t ^ 2) ^ 2)⁻¹) ≤ π⁻¹ * (1 + t ^ 2)⁻¹
    rw [show t ^ 2 * (π⁻¹ * ((1 + t ^ 2) ^ 2)⁻¹) =
      π⁻¹ * (1 + t ^ 2)⁻¹ * (t ^ 2 / (1 + t ^ 2)) by field_simp]
    have : t ^ 2 / (1 + t ^ 2) ≤ 1 := by
      rw [div_le_one h1]
      linarith
    have h2 : 0 ≤ π⁻¹ * (1 + t ^ 2)⁻¹ := by positivity
    nlinarith
  exact hg.comp tendsto_norm_cobounded_atTop

/-- The approximate identity `2η/(|v-w|²+η)²`, with `η = c⁻²`, `c → ∞`. -/
theorem tendsto_integral_mollifier' {ψ : ℂ → ℂ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hψ : ContinuousOn ψ (closedBall 0 1)) :
    Tendsto (fun c : ℝ => ∫ v in ball (0 : ℂ) 1,
        ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * ψ v)
      atTop (𝓝 (2 * π * ψ w)) := by
  set g : ℂ → ℂ := (ball (0 : ℂ) 1).indicator (fun v => (2 * π : ℂ) * ψ v) with hg
  have hgi : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_ball]
    refine (((continuous_const.continuousOn).mul hψ).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hgc : ContinuousAt g w := by
    have hn : ball (0 : ℂ) 1 ∈ 𝓝 w := isOpen_ball.mem_nhds hw
    have hψw : ContinuousAt ψ w :=
      hψ.continuousAt (mem_of_superset hn ball_subset_closedBall)
    have h2 : ContinuousAt (fun v => (2 * π : ℂ) * ψ v) w := continuousAt_const.mul hψw
    refine h2.congr ?_
    filter_upwards [hn] with v hv
    rw [hg, indicator_of_mem hv]
  have key := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    mollifierProfile_nonneg integral_mollifierProfile tendsto_norm_sq_mul_mollifierProfile hgi hgc
  rw [hg, indicator_of_mem hw] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  rw [← integral_indicator measurableSet_ball]
  congr 1
  ext v
  simp only [Complex.finrank_real_complex, mollifierProfile]
  by_cases hv : v ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hv, indicator_of_mem hv, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      norm_sub_rev w v, Complex.real_smul]
    have hr : c ^ 2 * (π⁻¹ * ((1 + (c * ‖v - w‖) ^ 2) ^ 2)⁻¹) * (2 * π) =
        2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 := by
      field_simp
      ring
    rw [← hr]
    push_cast
    ring
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]

end RudinDiag.WP2
