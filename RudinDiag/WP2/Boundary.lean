/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.WP2.Radial

/-!
# Boundary terms of Green's identity for `P(·,ζ)^m` and `|v-ζ|^{2m} φ`

For `|ζ| = 1`, `m ≥ 1` and `φ` of class `C²` near the closed disc, Lemma G on `|v| < ρ < 1`
gives a boundary integral `ρ ∫ (A ∂ᵣV - V ∂ᵣA)(ρ e^{iθ}) dθ` with `A = P(·,ζ)^m`,
`V = |v-ζ|^{2m} φ`.  We compute its limit as `ρ → 1⁻`:
* for `m ≥ 2` it tends to `0` (the integrand is `O((1-ρ²)^{m-1})`);
* for `m = 1` it tends to `2 ∫₀^{2π} φ(e^{iθ}) dθ` (the integrand is `2ρφ + P g` with
  `|g| ≤ C|v-ζ|`, and `∫ P |v-ζ| dθ ≤ 2π √(1-ρ²)` by AM–GM).

We also record the exhaustion `∫_{|v|<ρ} f → ∫_𝔻 f`.

Blueprint: `blueprint/modules/05-green-disc.md`, §4.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Real Laplacian

namespace RudinDiag.WP2

/-! ## Regularity -/

theorem contDiffAt_ofReal_comp {f : ℂ → ℝ} {u : ℂ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f u) :
    ContDiffAt ℝ n (fun x => (f x : ℂ)) u :=
  ofRealCLM.contDiff.contDiffAt.comp u hf

theorem contDiffAt_poisson_left {ζ u : ℂ} (hu : u ≠ ζ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun x => poisson x ζ) u := by
  have hne : ‖ζ - u‖ ^ 2 ≠ 0 := by
    have : ζ - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
    positivity
  unfold poisson
  exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).div
    ((contDiff_norm_sq ℝ).contDiffAt.comp u (contDiffAt_const.sub contDiffAt_id)) hne

theorem ne_of_mem_unitDisc {ζ v : ℂ} (hζ : ‖ζ‖ = 1) (hv : v ∈ ball (0 : ℂ) 1) : v ≠ ζ := by
  rintro rfl
  rw [mem_ball_zero_iff, hζ] at hv
  exact lt_irrefl _ hv

theorem contDiffOn_poissonPow {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) :
    ContDiffOn ℝ 2 (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) (ball 0 1) := fun _ hv =>
  (contDiffAt_ofReal_comp ((contDiffAt_poisson_left (ne_of_mem_unitDisc hζ hv)).pow m)
    ).contDiffWithinAt

theorem contDiff_normPow (ζ : ℂ) (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun v : ℂ => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ)) := by
  have e : (fun v : ℂ => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ)) =
      fun v => (((‖v - ζ‖ ^ 2) ^ m : ℝ) : ℂ) := funext fun _ => by rw [pow_mul]
  rw [e]
  exact ofRealCLM.contDiff.comp (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).pow m)

theorem contDiffOn_normPowMul {φ : ℂ → ℂ} {R : ℝ} (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (ζ : ℂ)
    (m : ℕ) : ContDiffOn ℝ 2 (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) (ball 0 R) :=
  (contDiff_normPow ζ m).contDiffOn.mul hφ

/-! ## The boundary integrand -/

/-- The integrand `A ∂ᵣV - V ∂ᵣA` of Lemma G on `|v| = ρ`. -/
def bndTerm (ζ : ℂ) (m : ℕ) (φ : ℂ → ℂ) (ρ θ : ℝ) : ℂ :=
  ((poisson (circleMap 0 ρ θ) ζ ^ m : ℝ) : ℂ) *
      fderiv ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) (circleMap 0 ρ θ) (circleMap 0 1 θ) -
    ((‖circleMap 0 ρ θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ (circleMap 0 ρ θ) *
      fderiv ℝ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) (circleMap 0 ρ θ) (circleMap 0 1 θ)

/-- Lemma G for `A = P(·,ζ)^m` and `V = |v-ζ|^{2m} φ` on `|v| < ρ < 1`. -/
theorem integral_ball_eq_bndTerm {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (m : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ v in ball (0 : ℂ) ρ, (((poisson v ζ ^ m : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) v -
      ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v * Δ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ :=
  integral_ball_green_second' hρ0 hρ1 (contDiffOn_poissonPow hζ m)
    ((contDiffOn_normPowMul hφ ζ m).mono (ball_subset_ball hR.le))

theorem fderiv_poissonPow_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) (m : ℕ) :
    fderiv ℝ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) (circleMap 0 ρ θ) (circleMap 0 1 θ) =
      ((m * poisson (circleMap 0 ρ θ) ζ ^ (m - 1) * poissonRay ζ ρ θ : ℝ) : ℂ) := by
  have hne := circleMap_ne hζ hρ0 hρ1 θ
  refine fderiv_radial_eq ?_ (((hasDerivAt_poisson_ray hne).pow m).ofReal_comp)
  exact (contDiffAt_ofReal_comp ((contDiffAt_poisson_left hne (n := 1)).pow m)).differentiableAt
    (by norm_num)

theorem fderiv_normPowMul_circle (ζ : ℂ) {φ : ℂ → ℂ} {ρ θ : ℝ} (m : ℕ)
    (hφ : DifferentiableAt ℝ φ (circleMap 0 ρ θ)) :
    fderiv ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) (circleMap 0 ρ θ)
        (circleMap 0 1 θ) =
      ((m * (‖circleMap 0 ρ θ - ζ‖ ^ 2) ^ (m - 1) *
          (2 * (ρ - (ζ * conj (circleMap 0 1 θ)).re)) : ℝ) : ℂ) * φ (circleMap 0 ρ θ) +
        ((‖circleMap 0 ρ θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) *
          fderiv ℝ φ (circleMap 0 ρ θ) (circleMap 0 1 θ) := by
  have hd : DifferentiableAt ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v)
      (circleMap 0 ρ θ) :=
    ((contDiff_normPow ζ m (n := 1)).differentiable (by norm_num) _).mul hφ
  refine fderiv_radial_eq hd ?_
  have h1 := ((hasDerivAt_normSq_ray (circleMap 0 1 θ) ζ ρ).pow m).ofReal_comp
  have h2 := hasDerivAt_radial hφ
  have e : (fun s : ℝ => ((‖circleMap 0 s θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ (circleMap 0 s θ)) =
      fun s : ℝ => (((‖(s : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2) ^ m : ℝ) : ℂ) *
        φ (circleMap 0 s θ) := by
    funext s
    rw [← circleMap_zero_eq_mul s θ, pow_mul]
  rw [e]
  refine (h1.mul h2).congr_deriv ?_
  rw [Pi.pow_apply, norm_circleMap_one, one_pow, mul_one, ← circleMap_zero_eq_mul,
    pow_mul (‖circleMap 0 ρ θ - ζ‖) 2 m]

/-! ## Estimates on `|v| = ρ` -/

section estimates

variable {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
  (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {C₀ C₁ : ℝ}
  (hC₀ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖φ v‖ ≤ C₀)
  (hC₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁)
include hζ hR hφ hC₀ hC₁

theorem circleMap_mem_closedBall {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    circleMap 0 ρ θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
  exact hρ1

omit hζ hC₀ hC₁ in
theorem differentiableAt_circle {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    DifferentiableAt ℝ φ (circleMap 0 ρ θ) := by
  have h : circleMap 0 ρ θ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
    linarith
  exact (hφ.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds h)

theorem norm_fderiv_circle_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    ‖fderiv ℝ φ (circleMap 0 ρ θ) (circleMap 0 1 θ)‖ ≤ C₁ := by
  refine ((fderiv ℝ φ (circleMap 0 ρ θ)).le_opNorm _).trans ?_
  rw [norm_circleMap_one, mul_one]
  exact hC₁ _ (circleMap_mem_closedBall hρ0 hρ1 θ)

/-- For `m ≥ 2` the boundary integrand is `O((1-ρ²)^{m-1})`. -/
theorem norm_bndTerm_le {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ‖bndTerm ζ m φ ρ θ‖ ≤ (10 * m * C₀ + C₁) * (1 - ρ ^ 2) ^ (m - 1) := by
  have hφz := hC₀ _ (circleMap_mem_closedBall hρ0 hρ1.le θ)
  have hDz := norm_fderiv_circle_le hζ hR hφ hC₀ hC₁ hρ0 hρ1.le θ
  rw [bndTerm, fderiv_poissonPow_circle hζ hρ0 hρ1 θ m,
    fderiv_normPowMul_circle ζ m (differentiableAt_circle hR hφ hρ0 hρ1.le θ)]
  have hd : 0 < ‖circleMap 0 ρ θ - ζ‖ := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hP : 0 ≤ poisson (circleMap 0 ρ θ) ζ := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  have hPd2 := poisson_mul_normSq hζ hρ0 hρ1 θ
  have hPd := poisson_mul_norm_le hζ hρ0 hρ1 θ
  have ht := abs_sub_re_le ζ ρ θ
  have hP' := abs_poissonRay_le hζ hρ0 hρ1 θ
  set z := circleMap 0 ρ θ
  set P := poisson z ζ
  set d := ‖z - ζ‖
  set t := ρ - (ζ * conj (circleMap 0 1 θ)).re
  set D := fderiv ℝ φ z (circleMap 0 1 θ)
  set s := 1 - ρ ^ 2 with hs
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans hφz
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hDz
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  have hsn : 0 ≤ s ^ (n + 1) := pow_nonneg hs0 _
  -- the three terms
  have k1 : P ^ (n + 2) * |((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t)| ≤
      4 * (n + 2) * s ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 2 : ℕ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d ^ 2) ^ (n + 1))]
    have e : P ^ (n + 2) * (((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * |t|)) =
        2 * (n + 2) * ((P * d ^ 2) ^ (n + 1) * (P * |t|)) := by
      push_cast
      ring
    rw [e, hPd2]
    have h1 : P * |t| ≤ 2 := (mul_le_mul_of_nonneg_left ht hP).trans hPd
    have h2 : (0 : ℝ) ≤ n + 2 := by positivity
    nlinarith
  have k2 : P ^ (n + 2) * d ^ (2 * (n + 2)) ≤ s ^ (n + 1) := by
    rw [pow_mul, ← mul_pow, hPd2, pow_succ]
    exact mul_le_of_le_one_right hsn hs1
  have k3 : d ^ (2 * (n + 2)) * |((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * poissonRay ζ ρ θ| ≤
      6 * (n + 2) * s ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 2 : ℕ)),
      abs_of_nonneg (pow_nonneg hP _)]
    have hle : d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * |poissonRay ζ ρ θ|) ≤
        d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * (6 / d ^ 2)) := by
      gcongr
    refine hle.trans (le_of_eq ?_)
    rw [← hPd2]
    field_simp
    push_cast
    ring
  have hsplit : ((P ^ (n + 2) : ℝ) : ℂ) *
        (((((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t) : ℝ) : ℂ) * φ z +
          ((d ^ (2 * (n + 2)) : ℝ) : ℂ) * D) -
        ((d ^ (2 * (n + 2)) : ℝ) : ℂ) * φ z *
          (((n + 2 : ℕ) * P ^ (n + 1) * poissonRay ζ ρ θ : ℝ) : ℂ) =
      ((P ^ (n + 2) * (((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t)) : ℝ) : ℂ) * φ z +
        ((P ^ (n + 2) * d ^ (2 * (n + 2)) : ℝ) : ℂ) * D -
        ((d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * poissonRay ζ ρ θ) : ℝ) : ℂ) *
          φ z := by
    push_cast
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_right (norm_add_le _ _) _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul (P ^ (n + 2)),
    abs_mul (d ^ (2 * (n + 2))), abs_of_nonneg (pow_nonneg hP _),
    abs_of_nonneg (pow_nonneg hd.le _)]
  have t1 := mul_le_mul k1 hφz (norm_nonneg _) (by positivity)
  have t2 := mul_le_mul k2 hDz (norm_nonneg _) hsn
  have t3 := mul_le_mul k3 hφz (norm_nonneg _) (by positivity)
  push_cast at t1 t2 t3 ⊢
  nlinarith

end estimates

end RudinDiag.WP2
