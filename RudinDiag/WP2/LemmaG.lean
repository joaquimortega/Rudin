/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import Mathlib

/-!
# Green's second identity on centred discs (Lemma G)

For `A, B` of class `C²` on a disc `|v| < ρ'` and `0 < ρ < ρ'`,
`∫_{|v|<ρ} (A ΔB - B ΔA) = ρ ∫₀^{2π} (A ∂ᵣB - B ∂ᵣA)(ρ e^{iθ}) dθ`.

The proof works in polar coordinates `(r, θ) ∈ (0, ρ) × (-π, π)`.  With `z = r e^{iθ}`,
`e = e^{iθ}`, the integrand `r (A ΔB - B ΔA)(z)` is `∂ᵣ h + ∂_θ g` with
`h = r (A DB(z) e - B DA(z) e)` and `g = A DB(z)(ie) - B DA(z)(ie)`, both of which are
`C¹` up to `r = 0`.  The fundamental theorem of calculus in `r` (for `h`) and in `θ` (for `g`,
using `2π`-periodicity) then gives the formula.

Blueprint: `blueprint/modules/05-green-disc.md`, §2.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped Laplacian Real

namespace RudinDiag.WP2

/-! ## Polar coordinates on a centred disc -/

/-- Polar coordinates on a centred disc. -/
theorem integral_ball_eq_polar' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {ρ : ℝ} :
    ∫ v in ball (0 : ℂ) ρ, f v =
      ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2) := by
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm, ht,
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
  congr 1
  ext ⟨r, θ⟩
  have hc : (Complex.polarCoord.symm (r, θ)) = circleMap 0 r θ := by
    simp [circleMap, Complex.exp_mul_I]
  have hn : ‖circleMap 0 r θ‖ = |r| := by simp
  simp only [indicator, mem_prod, mem_Ioi, mem_Ioo, mem_ball, dist_zero_right, hc, hn]
  by_cases h1 : 0 < r
  · rw [abs_of_pos h1]
    by_cases h2 : r < ρ <;> by_cases h3 : -π < θ ∧ θ < π <;> simp [h1, h2, h3]
  · simp [h1]

/-! ## Derivatives along rays and circles -/

theorem circleMap_zero_eq_mul (r θ : ℝ) : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp [circleMap_zero]

theorem hasDerivAt_circleMap_radius (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => circleMap 0 s θ) (circleMap 0 1 θ) r := by
  have e : (fun s : ℝ => circleMap 0 s θ) = fun s : ℝ => (s : ℂ) * circleMap 0 1 θ :=
    funext fun s => circleMap_zero_eq_mul s θ
  rw [e]
  simpa using ((hasDerivAt_id r).ofReal_comp).mul_const (circleMap 0 1 θ)

theorem hasDerivAt_circleMap_angle (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => circleMap 0 r t) ((r : ℂ) * (I * circleMap 0 1 θ)) θ := by
  refine (hasDerivAt_circleMap 0 r θ).congr_deriv ?_
  rw [circleMap_zero_eq_mul r θ]
  ring

theorem clm_ofReal_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (r : ℝ) (x : ℂ) : L ((r : ℂ) * x) = r • L x := by
  rw [← Complex.real_smul, map_smul]

variable {F : ℂ → ℂ} {r θ : ℝ}

/-- Radial derivative of `F(r e^{iθ})`. -/
theorem hasDerivAt_radial (hF : DifferentiableAt ℝ F (circleMap 0 r θ)) :
    HasDerivAt (fun s : ℝ => F (circleMap 0 s θ))
      (fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
  hF.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_circleMap_radius r θ)

/-- Angular derivative of `F(r e^{iθ})`. -/
theorem hasDerivAt_angular (hF : DifferentiableAt ℝ F (circleMap 0 r θ)) :
    HasDerivAt (fun t : ℝ => F (circleMap 0 r t))
      ((r : ℂ) * fderiv ℝ F (circleMap 0 r θ) (I * circleMap 0 1 θ)) θ := by
  refine (hF.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap_angle r θ)).congr_deriv ?_
  rw [clm_ofReal_mul, Complex.real_smul]

/-- Radial derivative of `DF(r e^{iθ})(e^{iθ})`. -/
theorem hasDerivAt_radial_fderiv (hF : DifferentiableAt ℝ (fderiv ℝ F) (circleMap 0 r θ)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ F (circleMap 0 s θ) (circleMap 0 1 θ))
      (fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (circleMap 0 1 θ) (circleMap 0 1 θ)) r := by
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ F (circleMap 0 s θ))
      (fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
    hF.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_circleMap_radius r θ)
  have h2 : HasDerivAt (fun _ : ℝ => circleMap 0 1 θ) 0 r := hasDerivAt_const r _
  simpa using h1.clm_apply h2

/-- Angular derivative of `DF(r e^{iθ})(i e^{iθ})`. -/
theorem hasDerivAt_angular_fderiv (hF : DifferentiableAt ℝ (fderiv ℝ F) (circleMap 0 r θ)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (circleMap 0 r t) (I * circleMap 0 1 t))
      ((r : ℂ) * fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (I * circleMap 0 1 θ)
          (I * circleMap 0 1 θ) - fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ)) θ := by
  have hu : HasDerivAt (fun t : ℝ => I * circleMap 0 1 t) (-circleMap 0 1 θ) θ := by
    refine ((hasDerivAt_circleMap 0 1 θ).const_mul I).congr_deriv ?_
    rw [mul_comm (circleMap 0 1 θ) I, ← mul_assoc, I_mul_I, neg_one_mul]
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ F (circleMap 0 r t))
      (fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) ((r : ℂ) * (I * circleMap 0 1 θ))) θ :=
    hF.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap_angle r θ)
  refine (h1.clm_apply hu).congr_deriv ?_
  simp only [map_neg, clm_ofReal_mul, smul_apply, Complex.real_smul]
  ring

/-- The Laplacian in a rotated orthonormal frame `{e^{iθ}, i e^{iθ}}`. -/
theorem laplacian_eq_rotated (F : ℂ → ℂ) (z : ℂ) (θ : ℝ) :
    Δ F z = fderiv ℝ (fderiv ℝ F) z (circleMap 0 1 θ) (circleMap 0 1 θ) +
      fderiv ℝ (fderiv ℝ F) z (I * circleMap 0 1 θ) (I * circleMap 0 1 θ) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set D := fderiv ℝ (fderiv ℝ F) z
  have he : circleMap 0 1 θ = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    simp [circleMap, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Complex.real_smul]
  have hie : I * circleMap 0 1 θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • I := by
    rw [he]
    simp only [Complex.real_smul, ofReal_neg, mul_one]
    ring_nf
    rw [I_sq]
    ring
  rw [hie, he]
  simp only [map_add, map_smul, add_apply, smul_apply]
  simp only [Complex.real_smul, ofReal_neg]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, Real.cos_sq_add_sin_sq, ofReal_one]
  linear_combination (-(D 1 1) - D I I) * hcs

/-! ## Regularity of `C²` functions on a disc -/

theorem differentiableAt_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ'))
    {z : ℂ} (hz : ‖z‖ < ρ') : DifferentiableAt ℝ F z :=
  (hF.differentiableOn (by norm_num)).differentiableAt
    (isOpen_ball.mem_nhds (by simpa using hz))

theorem contDiffOn_fderiv_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ')) :
    ContDiffOn ℝ 1 (fderiv ℝ F) (ball 0 ρ') :=
  hF.fderiv_of_isOpen isOpen_ball (by norm_num)

theorem differentiableAt_fderiv_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ'))
    {z : ℂ} (hz : ‖z‖ < ρ') : DifferentiableAt ℝ (fderiv ℝ F) z :=
  ((contDiffOn_fderiv_of_contDiffOn_ball hF).differentiableOn one_ne_zero).differentiableAt
    (isOpen_ball.mem_nhds (by simpa using hz))

theorem continuous_circleMap_uncurry : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
  simp only [circleMap_zero]
  fun_prop

theorem continuousOn_comp_circleMap {E : Type*} [TopologicalSpace E] {G : ℂ → E} {ρ' : ℝ}
    (hG : ContinuousOn G (ball 0 ρ')) :
    ContinuousOn (fun p : ℝ × ℝ => G (circleMap 0 p.1 p.2)) {p | |p.1| < ρ'} :=
  hG.comp continuous_circleMap_uncurry.continuousOn (fun p hp => by simpa using hp)

/-- The Laplacian of a `C²` function on a disc is continuous there. -/
theorem continuousOn_laplacian_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ')) :
    ContinuousOn (Δ F) (ball 0 ρ') := by
  have hD : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (ball 0 ρ') :=
    (contDiffOn_fderiv_of_contDiffOn_ball hF).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have e : Δ F = fun z => fderiv ℝ (fderiv ℝ F) z (circleMap 0 1 0) (circleMap 0 1 0) +
      fderiv ℝ (fderiv ℝ F) z (I * circleMap 0 1 0) (I * circleMap 0 1 0) :=
    funext fun z => laplacian_eq_rotated F z 0
  rw [e]
  exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-! ## Lemma G -/

/-- `DF(r e^{iθ})(e^{iθ})`. -/
def dR (F : ℂ → ℂ) (r θ : ℝ) : ℂ := fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ)

/-- `DF(r e^{iθ})(i e^{iθ})`. -/
def dT (F : ℂ → ℂ) (r θ : ℝ) : ℂ := fderiv ℝ F (circleMap 0 r θ) (I * circleMap 0 1 θ)

/-- `D²F(r e^{iθ})(e^{iθ}, e^{iθ})`. -/
def dRR (F : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (circleMap 0 1 θ) (circleMap 0 1 θ)

/-- `D²F(r e^{iθ})(i e^{iθ}, i e^{iθ})`. -/
def dTT (F : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (I * circleMap 0 1 θ) (I * circleMap 0 1 θ)

theorem continuous_e : Continuous (fun p : ℝ × ℝ => circleMap 0 1 p.2) :=
  (continuous_circleMap 0 1).comp continuous_snd

theorem continuous_ie : Continuous (fun p : ℝ × ℝ => I * circleMap 0 1 p.2) :=
  continuous_const.mul ((continuous_circleMap 0 1).comp continuous_snd)

section continuity

variable {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ'))
include hF

theorem continuousOn_F : ContinuousOn (fun p : ℝ × ℝ => F (circleMap 0 p.1 p.2))
    {p | |p.1| < ρ'} :=
  continuousOn_comp_circleMap hF.continuousOn

theorem continuousOn_fderiv_comp :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ F (circleMap 0 p.1 p.2)) {p | |p.1| < ρ'} :=
  continuousOn_comp_circleMap (hF.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))

theorem continuousOn_fderiv_fderiv_comp :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ F) (circleMap 0 p.1 p.2))
      {p | |p.1| < ρ'} :=
  continuousOn_comp_circleMap
    ((contDiffOn_fderiv_of_contDiffOn_ball hF).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)

theorem continuousOn_dR : ContinuousOn (fun p : ℝ × ℝ => dR F p.1 p.2) {p | |p.1| < ρ'} :=
  (continuousOn_fderiv_comp hF).clm_apply continuous_e.continuousOn

theorem continuousOn_dT : ContinuousOn (fun p : ℝ × ℝ => dT F p.1 p.2) {p | |p.1| < ρ'} :=
  (continuousOn_fderiv_comp hF).clm_apply continuous_ie.continuousOn

theorem continuousOn_dRR : ContinuousOn (fun p : ℝ × ℝ => dRR F p.1 p.2) {p | |p.1| < ρ'} :=
  ((continuousOn_fderiv_fderiv_comp hF).clm_apply continuous_e.continuousOn).clm_apply
    continuous_e.continuousOn

theorem continuousOn_dTT : ContinuousOn (fun p : ℝ × ℝ => dTT F p.1 p.2) {p | |p.1| < ρ'} :=
  ((continuousOn_fderiv_fderiv_comp hF).clm_apply continuous_ie.continuousOn).clm_apply
    continuous_ie.continuousOn

end continuity

variable {A B : ℂ → ℂ}

/-- The radial part `∂ᵣ h` of the polar integrand. -/
def greenT1 (A B : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (A (circleMap 0 p.1 p.2) * dR B p.1 p.2 - B (circleMap 0 p.1 p.2) * dR A p.1 p.2) +
    (p.1 : ℂ) * (A (circleMap 0 p.1 p.2) * dRR B p.1 p.2 - B (circleMap 0 p.1 p.2) * dRR A p.1 p.2)

/-- The angular part `∂_θ g` of the polar integrand. -/
def greenT2 (A B : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * (A (circleMap 0 p.1 p.2) * dTT B p.1 p.2 - B (circleMap 0 p.1 p.2) * dTT A p.1 p.2) -
    (A (circleMap 0 p.1 p.2) * dR B p.1 p.2 - B (circleMap 0 p.1 p.2) * dR A p.1 p.2)

theorem continuousOn_greenT1 {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) : ContinuousOn (greenT1 A B) {p | |p.1| < ρ'} := by
  have hr : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) {p | |p.1| < ρ'} :=
    (continuous_ofReal.comp continuous_fst).continuousOn
  exact (((continuousOn_F hA).mul (continuousOn_dR hB)).sub
    ((continuousOn_F hB).mul (continuousOn_dR hA))).add
    (hr.mul (((continuousOn_F hA).mul (continuousOn_dRR hB)).sub
      ((continuousOn_F hB).mul (continuousOn_dRR hA))))

theorem continuousOn_greenT2 {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) : ContinuousOn (greenT2 A B) {p | |p.1| < ρ'} := by
  have hr : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) {p | |p.1| < ρ'} :=
    (continuous_ofReal.comp continuous_fst).continuousOn
  exact (hr.mul (((continuousOn_F hA).mul (continuousOn_dTT hB)).sub
      ((continuousOn_F hB).mul (continuousOn_dTT hA)))).sub
    (((continuousOn_F hA).mul (continuousOn_dR hB)).sub
      ((continuousOn_F hB).mul (continuousOn_dR hA)))

theorem hasDerivAt_greenH {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) {r θ : ℝ} (hr : |r| < ρ') :
    HasDerivAt (fun s : ℝ => (s : ℂ) *
        (A (circleMap 0 s θ) * dR B s θ - B (circleMap 0 s θ) * dR A s θ))
      (greenT1 A B (r, θ)) r := by
  have hz : ‖circleMap 0 r θ‖ < ρ' := by simpa using hr
  have hA1 := hasDerivAt_radial (differentiableAt_of_contDiffOn_ball hA hz)
  have hB1 := hasDerivAt_radial (differentiableAt_of_contDiffOn_ball hB hz)
  have hA2 := hasDerivAt_radial_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hA hz)
  have hB2 := hasDerivAt_radial_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hB hz)
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  refine (hs.mul ((hA1.mul hB2).sub (hB1.mul hA2))).congr_deriv ?_
  simp only [greenT1, dR, dRR, Pi.mul_apply, Pi.sub_apply]
  ring

theorem hasDerivAt_greenG {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) {r θ : ℝ} (hr : |r| < ρ') :
    HasDerivAt (fun t : ℝ =>
        A (circleMap 0 r t) * dT B r t - B (circleMap 0 r t) * dT A r t)
      (greenT2 A B (r, θ)) θ := by
  have hz : ‖circleMap 0 r θ‖ < ρ' := by simpa using hr
  have hA1 := hasDerivAt_angular (differentiableAt_of_contDiffOn_ball hA hz)
  have hB1 := hasDerivAt_angular (differentiableAt_of_contDiffOn_ball hB hz)
  have hA2 := hasDerivAt_angular_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hA hz)
  have hB2 := hasDerivAt_angular_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hB hz)
  refine ((hA1.mul hB2).sub (hB1.mul hA2)).congr_deriv ?_
  simp only [greenT2, dR, dTT]
  ring

theorem greenT1_add_greenT2 (A B : ℂ → ℂ) (p : ℝ × ℝ) :
    p.1 • (A (circleMap 0 p.1 p.2) * Δ B (circleMap 0 p.1 p.2) -
      B (circleMap 0 p.1 p.2) * Δ A (circleMap 0 p.1 p.2)) = greenT1 A B p + greenT2 A B p := by
  rw [laplacian_eq_rotated A _ p.2, laplacian_eq_rotated B _ p.2, Complex.real_smul]
  simp only [greenT1, greenT2, dRR, dTT]
  ring

theorem volume_restrict_prod (s t : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t) =
      (volume.restrict s).prod (volume.restrict t) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem setIntegral_Ioo_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- **Lemma G**: Green's second identity on the centred disc `|v| < ρ`. -/
theorem integral_ball_green_second' {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hA : ContDiffOn ℝ 2 A (ball 0 ρ')) (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) :
    ∫ v in ball (0 : ℂ) ρ, (A v * Δ B v - B v * Δ A v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) := by
  set S := Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π with hS
  have hSK : Icc (0 : ℝ) ρ ×ˢ Icc (-π) π ⊆ {p : ℝ × ℝ | |p.1| < ρ'} := by
    rintro ⟨r, θ⟩ ⟨⟨h0, h1⟩, -⟩
    simp only [mem_ofPred_eq]
    rw [abs_of_nonneg h0]
    linarith
  have hK : IsCompact (Icc (0 : ℝ) ρ ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hSsub : S ⊆ Icc (0 : ℝ) ρ ×ˢ Icc (-π) π :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hT1 : IntegrableOn (greenT1 A B) S :=
    (((continuousOn_greenT1 hA hB).mono hSK).integrableOn_compact hK).mono_set hSsub
  have hT2 : IntegrableOn (greenT2 A B) S :=
    (((continuousOn_greenT2 hA hB).mono hSK).integrableOn_compact hK).mono_set hSsub
  rw [integral_ball_eq_polar', setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p _ => greenT1_add_greenT2 A B p), integral_add hT1 hT2]
  -- the angular part vanishes by periodicity
  have h2 : ∫ p in S, greenT2 A B p = 0 := by
    have hT2' := hT2
    rw [IntegrableOn, hS, volume_restrict_prod] at hT2'
    rw [hS, volume_restrict_prod, integral_prod _ hT2']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' : |r| < ρ' := by rw [abs_of_pos hr.1]; linarith [hr.2]
    rw [setIntegral_Ioo_eq_intervalIntegral (by linarith [Real.pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_greenG hA hB hr')]
    · have hp : circleMap 0 r π = circleMap 0 r (-π) := by
        rw [← periodic_circleMap 0 r (-π)]; ring_nf
      have hp1 : circleMap 0 1 π = circleMap 0 1 (-π) := by
        rw [← periodic_circleMap 0 1 (-π)]; ring_nf
      simp only [dT, hp, hp1, sub_self, Pi.zero_apply]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_greenT2 hA hB).comp (Continuous.continuousOn (by fun_prop)) ?_
      intro θ _
      simpa using hr'
  -- the radial part
  have h1 : ∫ p in S, greenT1 A B p = (ρ : ℂ) * ∫ θ in (-π)..π,
      (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) := by
    have hT1' := hT1
    rw [IntegrableOn, hS, volume_restrict_prod] at hT1'
    rw [hS, volume_restrict_prod, integral_prod_symm _ hT1', ← intervalIntegral.integral_const_mul,
      ← setIntegral_Ioo_eq_intervalIntegral (by linarith [Real.pi_pos])]
    refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    have hρ' : ∀ r ∈ uIcc 0 ρ, |r| < ρ' := by
      intro r hr
      rw [uIcc_of_le hρ.le] at hr
      rw [abs_of_nonneg hr.1]
      linarith [hr.2]
    rw [setIntegral_Ioo_eq_intervalIntegral hρ.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hasDerivAt_greenH hA hB (hρ' r hr))]
    · simp [dR]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_greenT1 hA hB).comp (Continuous.continuousOn (by fun_prop)) ?_
      intro r hr
      exact hρ' r hr
  rw [h1, h2, add_zero]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ =>
      A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
        B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) (2 * π) := by
    intro θ
    simp only [periodic_circleMap 0 ρ θ, periodic_circleMap 0 1 θ]
  have := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

end RudinDiag.WP2
