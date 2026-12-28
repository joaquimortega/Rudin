/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.WP2.Radial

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

@[expose] public noncomputable section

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

theorem circleMap_mem_closedBall {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    circleMap 0 ρ θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
  exact hρ1

theorem differentiableAt_circle {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    DifferentiableAt ℝ φ (circleMap 0 ρ θ) := by
  have h : circleMap 0 ρ θ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
    linarith
  exact (hφ.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds h)

theorem norm_fderiv_circle_le {φ : ℂ → ℂ} {C₁ : ℝ}
    (hC₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (θ : ℝ) :
    ‖fderiv ℝ φ (circleMap 0 ρ θ) (circleMap 0 1 θ)‖ ≤ C₁ := by
  refine ((fderiv ℝ φ (circleMap 0 ρ θ)).le_opNorm _).trans ?_
  rw [norm_circleMap_one, mul_one]
  exact hC₁ _ (circleMap_mem_closedBall hρ0 hρ1 θ)

/-- For `m ≥ 2` the boundary integrand is `O((1-ρ²)^{m-1})`. -/
theorem norm_bndTerm_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {C₀ C₁ : ℝ}
    (hC₀ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖φ v‖ ≤ C₀)
    (hC₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁)
    {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ‖bndTerm ζ m φ ρ θ‖ ≤ (10 * m * C₀ + C₁) * (1 - ρ ^ 2) ^ (m - 1) := by
  have hφz := hC₀ _ (circleMap_mem_closedBall hρ0 hρ1.le θ)
  have hDz := norm_fderiv_circle_le hC₁ hρ0 hρ1.le θ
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
    calc 2 * ((n : ℝ) + 2) * (s ^ (n + 1) * (P * |t|)) ≤ 2 * ((n : ℝ) + 2) * (s ^ (n + 1) * 2) := by
          gcongr
      _ = 4 * (n + 2) * s ^ (n + 1) := by ring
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
  have n1 : ‖((P ^ (n + 2) * (((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t)) : ℝ) : ℂ) *
      φ z‖ ≤ 4 * (n + 2) * s ^ (n + 1) * C₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hP _)]
    exact mul_le_mul k1 hφz (norm_nonneg _) (by positivity)
  have n2 : ‖((P ^ (n + 2) * d ^ (2 * (n + 2)) : ℝ) : ℂ) * D‖ ≤ s ^ (n + 1) * C₁ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul k2 hDz (norm_nonneg _) hsn
  have n3 : ‖((d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * poissonRay ζ ρ θ) : ℝ) : ℂ) *
      φ z‖ ≤ 6 * (n + 2) * s ^ (n + 1) * C₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd.le _)]
    exact mul_le_mul k3 hφz (norm_nonneg _) (by positivity)
  have e : (10 * ((n + 2 : ℕ) : ℝ) * C₀ + C₁) * s ^ (n + 1) =
      4 * (n + 2) * s ^ (n + 1) * C₀ + s ^ (n + 1) * C₁ + 6 * (n + 2) * s ^ (n + 1) * C₀ := by
    push_cast
    ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)

/-- For `m = 1` the boundary integrand is `2ρφ + P g` with `|P g| ≤ K (σ/2 + P σ/2)`,
`σ = √(1-ρ²)` (AM–GM). -/
theorem norm_bndTerm_one_sub_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {C₀ C₁ : ℝ}
    (hC₀ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖φ v‖ ≤ C₀)
    (hC₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ‖bndTerm ζ 1 φ ρ θ - 2 * ρ * φ (circleMap 0 ρ θ)‖ ≤
      (4 * C₀ + 2 * C₁) *
        (√(1 - ρ ^ 2) / 2 + poisson (circleMap 0 ρ θ) ζ * √(1 - ρ ^ 2) / 2) := by
  have hφz := hC₀ _ (circleMap_mem_closedBall hρ0 hρ1.le θ)
  have hDz := norm_fderiv_circle_le hC₁ hρ0 hρ1.le θ
  have hd : 0 < ‖circleMap 0 ρ θ - ζ‖ := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hP : 0 ≤ poisson (circleMap 0 ρ θ) ζ := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  have hPd2 := poisson_mul_normSq hζ hρ0 hρ1 θ
  have ht := abs_sub_re_le ζ ρ θ
  have hd2 := norm_circleMap_sub_le_two hζ hρ0 hρ1.le θ
  rw [bndTerm, fderiv_poissonPow_circle hζ hρ0 hρ1 θ 1,
    fderiv_normPowMul_circle ζ 1 (differentiableAt_circle hR hφ hρ0 hρ1.le θ),
    poissonRay_eq hζ hρ0 hρ1 θ]
  set z := circleMap 0 ρ θ
  set P := poisson z ζ
  set d := ‖z - ζ‖
  set t := ρ - (ζ * conj (circleMap 0 1 θ)).re
  set D := fderiv ℝ φ z (circleMap 0 1 θ)
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans hφz
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hDz
  have hd' : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  have e : ((P ^ 1 : ℝ) : ℂ) * (((((1 : ℕ) : ℝ) * (d ^ 2) ^ (1 - 1) * (2 * t) : ℝ) : ℂ) * φ z +
        ((d ^ (2 * 1) : ℝ) : ℂ) * D) -
      ((d ^ (2 * 1) : ℝ) : ℂ) * φ z *
        ((((1 : ℕ) : ℝ) * P ^ (1 - 1) * (-(2 / d ^ 2) * (ρ + P * t)) : ℝ) : ℂ) -
      2 * ρ * φ z = (P : ℂ) * (((4 * t : ℝ) : ℂ) * φ z + ((d ^ 2 : ℝ) : ℂ) * D) := by
    simp only [Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_self, pow_one]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP]
  have h1 : ‖((4 * t : ℝ) : ℂ) * φ z + ((d ^ 2 : ℝ) : ℂ) * D‖ ≤ d * (4 * C₀ + 2 * C₁) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (sq_nonneg d)]
    have h2 : 4 * |t| * ‖φ z‖ ≤ 4 * (d * C₀) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ht hφz (norm_nonneg _) hd.le) (by norm_num)
    have h3 : d ^ 2 * ‖D‖ ≤ (2 * d) * C₁ := by
      refine mul_le_mul ?_ hDz (norm_nonneg _) (by positivity)
      nlinarith
    linarith
  set σ := √(1 - ρ ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by nlinarith)
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hamgm : P * d ≤ σ / 2 + P * σ / 2 := by
    have h2 : 2 * σ * d ≤ d ^ 2 + σ ^ 2 := by nlinarith [sq_nonneg (d - σ)]
    have h3 : P * (2 * σ * d) ≤ P * (d ^ 2 + σ ^ 2) := mul_le_mul_of_nonneg_left h2 hP
    rw [mul_add, hPd2, hσ2] at h3
    have h4 : 2 * σ * (P * d) ≤ 2 * σ * (σ / 2 + P * σ / 2) := by
      have : 2 * σ * (σ / 2 + P * σ / 2) = σ ^ 2 + P * σ ^ 2 := by ring
      rw [this, hσ2]
      linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  calc P * ‖((4 * t : ℝ) : ℂ) * φ z + ((d ^ 2 : ℝ) : ℂ) * D‖ ≤ P * (d * (4 * C₀ + 2 * C₁)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = (4 * C₀ + 2 * C₁) * (P * d) := by ring
    _ ≤ (4 * C₀ + 2 * C₁) * (σ / 2 + P * σ / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)

theorem continuous_bndTerm {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous fun θ => bndTerm ζ m φ ρ θ := by
  have hmem1 : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ => by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
    exact hρ1
  have hmemR : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) R := fun θ =>
    ball_subset_ball hR.le (hmem1 θ)
  have hA := contDiffOn_poissonPow hζ m
  have hV := contDiffOn_normPowMul hφ ζ m
  have c1 : Continuous fun θ => ((poisson (circleMap 0 ρ θ) ζ ^ m : ℝ) : ℂ) :=
    hA.continuousOn.comp_continuous (continuous_circleMap 0 ρ) hmem1
  have c2 : Continuous fun θ => fderiv ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v)
      (circleMap 0 ρ θ) (circleMap 0 1 θ) :=
    ((hV.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous
      (continuous_circleMap 0 ρ) hmemR).clm_apply (continuous_circleMap 0 1)
  have c3 : Continuous fun θ =>
      ((‖circleMap 0 ρ θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ (circleMap 0 ρ θ) :=
    hV.continuousOn.comp_continuous (continuous_circleMap 0 ρ) hmemR
  have c4 : Continuous fun θ => fderiv ℝ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ))
      (circleMap 0 ρ θ) (circleMap 0 1 θ) :=
    ((hA.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous
      (continuous_circleMap 0 ρ) hmem1).clm_apply (continuous_circleMap 0 1)
  exact (c1.mul c2).sub (c3.mul c4)

theorem exists_bounds {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    ∃ C₀ C₁ : ℝ, (∀ v ∈ closedBall (0 : ℂ) 1, ‖φ v‖ ≤ C₀) ∧
      ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁ := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hφ.continuousOn.mono (closedBall_subset_ball hR))
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hφ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      (closedBall_subset_ball hR))
  exact ⟨C₀, C₁, hC₀, hC₁⟩

/-- For `m ≥ 2` the boundary term of Lemma G tends to `0` as `ρ → 1⁻`. -/
theorem tendsto_bndTerm_integral_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ) (𝓝[<] 1)
      (𝓝 0) := by
  obtain ⟨C₀, C₁, hC₀, hC₁⟩ := exists_bounds hR hφ
  set K := 10 * m * C₀ + C₁
  have hlim : Tendsto (fun ρ : ℝ => K * (1 - ρ ^ 2) ^ (m - 1) * (2 * π)) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun ρ : ℝ => K * (1 - ρ ^ 2) ^ (m - 1) * (2 * π)) (𝓝 1)
        (𝓝 (K * (1 - 1 ^ 2) ^ (m - 1) * (2 * π))) :=
      ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow _)).mul
        continuous_const).tendsto 1
    rw [one_pow, sub_self, zero_pow (by omega), mul_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (fun θ _ => norm_bndTerm_le hζ hR hφ hC₀ hC₁ hm hρ.1.le hρ.2 θ)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
  calc ρ * ‖∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ‖ ≤
        1 * (K * (1 - ρ ^ 2) ^ (m - 1) * (2 * π)) :=
      mul_le_mul hρ.2.le hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem tendsto_integral_circle_radius {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 ρ θ)) (𝓝[<] 1)
      (𝓝 (∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 1 θ))) := by
  obtain ⟨C₀, -, hC₀, -⟩ := exists_bounds hR hφ
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C₀) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
    refine (hφ.continuousOn.comp_continuous (continuous_circleMap 0 ρ) (fun θ => ?_)
      ).aestronglyMeasurable
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ.1]
    linarith [hρ.2]
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
    exact Eventually.of_forall fun θ _ => hC₀ _ (circleMap_mem_closedBall hρ.1.le hρ.2.le θ)
  · refine Eventually.of_forall fun θ _ => ?_
    have hc : ContinuousAt φ (circleMap 0 1 θ) :=
      hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simpa using hR))
    have hr : Continuous fun ρ : ℝ => circleMap 0 ρ θ := by
      simp only [circleMap_zero]
      fun_prop
    exact (hc.tendsto.comp (hr.tendsto 1)).mono_left nhdsWithin_le_nhds

theorem integral_poisson_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..2 * π, poisson (circleMap 0 ρ θ) ζ = 2 * π := by
  have h := circleAverage_poisson_left' hζ (by rw [abs_of_nonneg hρ0]; exact hρ1)
  rw [Real.circleAverage_def, smul_eq_mul] at h
  field_simp at h
  linarith

theorem continuous_poisson_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous fun θ => poisson (circleMap 0 ρ θ) ζ :=
  (continuous_poisson_left_on ζ).comp_continuous (continuous_circleMap 0 ρ)
    (fun θ => circleMap_ne hζ hρ0 hρ1 θ)

/-- For `m = 1` the boundary term of Lemma G tends to `2 ∫₀^{2π} φ(e^{iθ}) dθ`. -/
theorem tendsto_bndTerm_integral_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ 1 φ ρ θ) (𝓝[<] 1)
      (𝓝 (2 * ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 1 θ))) := by
  obtain ⟨C₀, C₁, hC₀, hC₁⟩ := exists_bounds hR hφ
  set K := 4 * C₀ + 2 * C₁
  have hmain : Tendsto (fun ρ : ℝ => (ρ : ℂ) *
      ∫ θ in (0 : ℝ)..2 * π, 2 * (ρ : ℂ) * φ (circleMap 0 ρ θ)) (𝓝[<] 1)
      (𝓝 (2 * ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 1 θ))) := by
    have h1 : Tendsto (fun ρ : ℝ => (ρ : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have h := h1.mul ((h1.const_mul 2).mul (tendsto_integral_circle_radius hR hφ))
    simp only [one_mul, mul_one] at h
    refine h.congr' (Eventually.of_forall fun ρ => ?_)
    simp only [intervalIntegral.integral_const_mul]
  refine hmain.congr_dist ?_
  have hσ : Tendsto (fun ρ : ℝ => K * (2 * π * √(1 - ρ ^ 2))) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun ρ : ℝ => K * (2 * π * √(1 - ρ ^ 2))) (𝓝 1)
        (𝓝 (K * (2 * π * √(1 - 1 ^ 2)))) :=
      (continuous_const.mul (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))).tendsto 1
    rw [one_pow, sub_self, Real.sqrt_zero, mul_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hσ
  filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
  have hρ0 := hρ.1.le
  have hint1 : IntervalIntegrable (fun θ => bndTerm ζ 1 φ ρ θ) volume 0 (2 * π) :=
    (continuous_bndTerm hζ hR hφ 1 hρ0 hρ.2).intervalIntegrable _ _
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) R := fun θ => by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
    linarith [hρ.2]
  have hint2 : IntervalIntegrable (fun θ => 2 * (ρ : ℂ) * φ (circleMap 0 ρ θ)) volume 0
      (2 * π) :=
    (continuous_const.mul (hφ.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
      hmem)).intervalIntegrable _ _
  have hPc := continuous_poisson_circle hζ hρ0 hρ.2
  set σ := √(1 - ρ ^ 2)
  have hg : IntervalIntegrable (fun θ => K * (σ / 2 + poisson (circleMap 0 ρ θ) ζ * σ / 2))
      volume 0 (2 * π) :=
    (continuous_const.mul (continuous_const.add ((hPc.mul continuous_const).div_const 2))
      ).intervalIntegrable _ _
  have hb : ‖∫ θ in (0 : ℝ)..2 * π, (bndTerm ζ 1 φ ρ θ - 2 * ρ * φ (circleMap 0 ρ θ))‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, K * (σ / 2 + poisson (circleMap 0 ρ θ) ζ * σ / 2) :=
    intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall fun θ _ => norm_bndTerm_one_sub_le hζ hR hφ hC₀ hC₁ hρ0 hρ.2 θ) hg
  have hi : IntervalIntegrable (fun θ => poisson (circleMap 0 ρ θ) ζ * σ / 2) volume 0
      (2 * π) := ((hPc.mul continuous_const).div_const 2).intervalIntegrable _ _
  have hgi : ∫ θ in (0 : ℝ)..2 * π, K * (σ / 2 + poisson (circleMap 0 ρ θ) ζ * σ / 2) =
      K * (2 * π * σ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      hi, intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_mul_const, integral_poisson_circle hζ hρ0 hρ.2]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hgi, intervalIntegral.integral_sub hint1 hint2] at hb
  rw [dist_comm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ.1]
  have hK : 0 ≤ K * (2 * π * σ) := (norm_nonneg _).trans hb
  calc ρ * ‖(∫ θ in (0 : ℝ)..2 * π, bndTerm ζ 1 φ ρ θ) -
        ∫ θ in (0 : ℝ)..2 * π, 2 * (ρ : ℂ) * φ (circleMap 0 ρ θ)‖ ≤ 1 * (K * (2 * π * σ)) :=
      mul_le_mul hρ.2.le hb (norm_nonneg _) zero_le_one
    _ = K * (2 * π * σ) := one_mul _

/-! ## Exhaustion of the disc -/

theorem tendsto_setIntegral_ball {f : ℂ → ℂ} (hf : IntegrableOn f (ball (0 : ℂ) 1)) :
    Tendsto (fun ρ : ℝ => ∫ v in ball (0 : ℂ) ρ, f v) (𝓝[<] 1)
      (𝓝 (∫ v in ball (0 : ℂ) 1, f v)) := by
  have e : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∫ v in ball (0 : ℂ) 1, (ball (0 : ℂ) ρ).indicator f v =
      ∫ v in ball (0 : ℂ) ρ, f v := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_right.2 (ball_subset_ball (show ρ ≤ (1 : ℝ) from le_of_lt hρ))]
  refine Tendsto.congr' e ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖f v‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun ρ => hf.aestronglyMeasurable.indicator measurableSet_ball
  · exact Eventually.of_forall fun ρ =>
      Eventually.of_forall fun v => norm_indicator_le_norm_self _ _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    have hv' : ‖v‖ < 1 := by simpa using hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hv'] with ρ hρ
    rw [indicator_of_mem (by simpa using hρ.1)]

end RudinDiag.WP2
