/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Measures

/-!
# Convexity of the circle moments `x ↦ ∫_𝕋 |b + √x ζ|^p dm(ζ)`

For `2 < p` and `b ∈ ℂ` the function `x ↦ ∫_𝕋 |b + √x ζ|^p dm(ζ)` is strictly convex on
`[0,∞)` (`strictConvexOn_circleMoment`).  This is the only analytic input of the upper bound in
Khinchin's inequality for Steinhaus variables (`RudinDiag.Applications.KhinchinUpper`).

With `v = b + r e^{iθ}`, `N_p(r) = ∫₀^{2π} |v|^p dθ` and
`R_p(r) = r ∫₀^{2π} |v|^{p-2} ⟨v, e^{iθ}⟩ dθ`, differentiation under the integral and integration of
a `θ`-derivative over a period give `N_p' = (p/r) R_p` and `R_p' = p r N_{p-2}`.  Two applications
of the first derivative test for convexity give the result.

Blueprint: `blueprint/modules/14-khinchin-upper-douglas-boundary.md`, §2.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped Real

namespace RudinDiag

/-! ### Derivatives of powers of the norm along curves -/

/-- The derivative of `|v|^p` along a curve, for `1 < p` or `v ≠ 0`. -/
private theorem hasDerivAt_norm_rpow_curve {v : ℝ → ℂ} {v' : ℂ} {t p : ℝ}
    (hv : HasDerivAt v v' t) (h : 1 < p ∨ v t ≠ 0) :
    HasDerivAt (fun τ => ‖v τ‖ ^ p) (p * (‖v t‖ ^ (p - 2) * inner ℝ (v t) v')) t := by
  by_cases h0 : v t = 0
  · have hp : 1 < p := h.resolve_right fun h' => h' h0
    refine ((hasFDerivAt_norm_rpow (v t) hp).comp_hasDerivAt t hv).congr_deriv ?_
    simp [mul_assoc]
  · have h1 := hv.norm_sq.rpow_const (p := p / 2) (Or.inl (by positivity))
    have e : ∀ x : ℂ, (‖x‖ ^ 2) ^ (p / 2) = ‖x‖ ^ p := fun x => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
      congr 1
      push_cast
      ring
    simp only [e] at h1
    refine h1.congr_deriv ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 by push_cast; ring]
    ring

/-- The derivative of `|v|^s ⟨v, u⟩` along a curve, for `0 < s` or `v ≠ 0`. -/
private theorem hasDerivAt_norm_rpow_mul_inner {v u : ℝ → ℂ} {v' u' : ℂ} {t s : ℝ}
    (hv : HasDerivAt v v' t) (hu : HasDerivAt u u' t) (h : 0 < s ∨ v t ≠ 0) :
    HasDerivAt (fun τ => ‖v τ‖ ^ s * inner ℝ (v τ) (u τ))
      (‖v t‖ ^ s * (inner ℝ (v t) u' + inner ℝ v' (u t)) +
        s * (‖v t‖ ^ (s - 2) * inner ℝ (v t) v') * inner ℝ (v t) (u t)) t := by
  have hi : HasDerivAt (fun τ => (inner ℝ (v τ) (u τ) : ℝ))
      (inner ℝ (v t) u' + inner ℝ v' (u t)) t := hv.inner ℝ hu
  by_cases h0 : v t = 0
  · have hs : 0 < s := h.resolve_right fun h' => h' h0
    have hg : Tendsto (fun τ => ‖v τ‖ ^ s) (𝓝 t) (𝓝 0) := by
      have := (hv.continuousAt.norm.rpow_const (Or.inr hs.le) : ContinuousAt _ t).tendsto
      simpa [h0, hs.ne'] using this
    have hO := hi.isBigO_sub
    simp only [h0, inner_zero_left, sub_zero] at hO
    have ho := (Asymptotics.isLittleO_one_iff ℝ).2 hg |>.mul_isBigO hO
    simp only [h0, inner_zero_left, norm_zero, Real.zero_rpow hs.ne', zero_mul, mul_zero, add_zero]
    rw [hasDerivAt_iff_isLittleO]
    simpa [h0] using ho
  · refine ((hasDerivAt_norm_rpow_curve (p := s) hv (Or.inr h0)).mul hi).congr_deriv ?_
    ring

/-! ### The circle moments and their radial derivatives -/

/-- `N_p(r) = ∫₀^{2π} |b + r e^{iθ}|^p dθ`. -/
private def mom (b : ℂ) (p r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖b + r * circleMap 0 1 θ‖ ^ p

/-- `∫₀^{2π} |v|^{p-2} ⟨v, e^{iθ}⟩ dθ`, `v = b + r e^{iθ}`; `R_p(r)` is `r` times this. -/
private def rad (b : ℂ) (p r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) *
    inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ)

private theorem norm_circle (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp

private theorem norm_v_le (b : ℂ) (r θ : ℝ) : ‖b + r * circleMap 0 1 θ‖ ≤ ‖b‖ + |r| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circle, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem le_norm_v (b : ℂ) (r θ : ℝ) : ‖b‖ - |r| ≤ ‖b + r * circleMap 0 1 θ‖ := by
  have h := norm_sub_norm_le b (-(r * circleMap 0 1 θ))
  rwa [norm_neg, sub_neg_eq_add, norm_mul, norm_circle, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h

private theorem v_ne_zero {b : ℂ} {r : ℝ} (h : |r| < ‖b‖) (θ : ℝ) :
    b + r * circleMap 0 1 θ ≠ 0 := by
  have := le_norm_v b r θ
  exact norm_pos_iff.1 (by linarith)

private theorem continuous_v (b : ℂ) (r : ℝ) :
    Continuous fun θ : ℝ => b + r * circleMap 0 1 θ :=
  continuous_const.add (continuous_const.mul (continuous_circleMap 0 1))

private theorem abs_inner_circle_le (v : ℂ) (θ : ℝ) :
    |(inner ℝ v (circleMap 0 1 θ) : ℝ)| ≤ ‖v‖ := by
  simpa using abs_real_inner_le_norm v (circleMap 0 1 θ)

/-- A radius `δ > 0` such that `|v|^s` is bounded for radii in `(r - δ, r + δ)`, and such that the
nondegeneracy condition persists there. -/
private theorem exists_bound (b : ℂ) {s r : ℝ} (h : 0 < s ∨ |r| < ‖b‖) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ L ≥ 0, ∀ ρ ∈ ball r δ, (0 < s ∨ |ρ| < ‖b‖) ∧ |ρ| ≤ L ∧
      ∀ θ, ‖b + ρ * circleMap 0 1 θ‖ ^ s ≤ C ∧ ‖b + ρ * circleMap 0 1 θ‖ ≤ L := by
  have habs : ∀ {ρ δ : ℝ}, ρ ∈ ball r δ → |ρ| < |r| + δ := by
    intro ρ δ hρ
    rw [mem_ball, Real.dist_eq] at hρ
    have := abs_sub_abs_le_abs_sub ρ r
    linarith
  rcases lt_or_ge 0 s with hs | hs
  · refine ⟨1, one_pos, (‖b‖ + (|r| + 1)) ^ s, by positivity, ‖b‖ + (|r| + 1), by positivity,
      fun ρ hρ => ⟨Or.inl hs, ?_, fun θ => ?_⟩⟩
    · linarith [habs hρ, norm_nonneg b]
    · have hle : ‖b + ρ * circleMap 0 1 θ‖ ≤ ‖b‖ + (|r| + 1) :=
        (norm_v_le b ρ θ).trans (by linarith [habs hρ])
      exact ⟨Real.rpow_le_rpow (norm_nonneg _) hle hs.le, hle⟩
  · have hr : |r| < ‖b‖ := h.resolve_left (not_lt.2 hs)
    set δ : ℝ := (‖b‖ - |r|) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    refine ⟨δ, hδ0, δ ^ s, by positivity, ‖b‖ + ‖b‖, by positivity, fun ρ hρ => ?_⟩
    have hρ' : |ρ| < ‖b‖ - δ := by have := habs hρ; rw [hδ] at this ⊢; linarith
    refine ⟨Or.inr (by linarith), by linarith [norm_nonneg b], fun θ => ⟨?_, ?_⟩⟩
    · exact Real.rpow_le_rpow_of_nonpos hδ0 (by linarith [le_norm_v b ρ θ]) hs
    · exact (norm_v_le b ρ θ).trans (by linarith)

private theorem continuous_norm_v_rpow {b : ℂ} {s r : ℝ} (h : 0 ≤ s ∨ |r| < ‖b‖) :
    Continuous fun θ : ℝ => ‖b + r * circleMap 0 1 θ‖ ^ s := by
  refine (continuous_v b r).norm.rpow_const fun θ => ?_
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl (norm_ne_zero_iff.2 (v_ne_zero h θ))

private theorem continuous_inner_v (b : ℂ) (r : ℝ) : Continuous fun θ : ℝ =>
    (inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) :=
  (continuous_v b r).inner (continuous_circleMap 0 1)

private theorem hasDerivAt_v_radius (b : ℂ) (r θ : ℝ) :
    HasDerivAt (fun ρ : ℝ => b + ρ * circleMap 0 1 θ) (circleMap 0 1 θ) r := by
  have h := (((hasDerivAt_id r).ofReal_comp).mul_const (circleMap 0 1 θ)).const_add b
  simpa using h

/-- `N_p' = p ∫ |v|^{p-2} ⟨v, e^{iθ}⟩ dθ`. -/
private theorem hasDerivAt_mom {b : ℂ} {p r : ℝ} (h : 2 < p ∨ |r| < ‖b‖) :
    HasDerivAt (mom b p) (p * rad b p r) r := by
  have h' : 0 < p - 2 ∨ |r| < ‖b‖ := h.imp_left fun h => by linarith
  obtain ⟨δ, hδ, C, hC, L, hL, hb⟩ := exists_bound b h'
  have hcond : ∀ ρ ∈ ball r δ, 0 ≤ p ∨ |ρ| < ‖b‖ := fun ρ hρ =>
    (hb ρ hρ).1.imp_left fun h => by linarith
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (x₀ := r) (s := ball r δ)
    (F := fun (ρ : ℝ) θ => ‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ p)
    (F' := fun (ρ : ℝ) θ => p * (‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ (p - 2) *
      inner ℝ (b + (ρ : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ)))
    (bound := fun _ => |p| * (C * L)) (ball_mem_nhds r hδ)
    (by
      filter_upwards [ball_mem_nhds r hδ] with ρ hρ
      exact (continuous_norm_v_rpow (hcond ρ hρ)).aestronglyMeasurable)
    ((continuous_norm_v_rpow (hcond r (mem_ball_self hδ))).intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_norm_v_rpow (h'.imp_left le_of_lt)).mul
      (continuous_inner_v b r))).aestronglyMeasurable)
    (Eventually.of_forall fun θ _ ρ hρ => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ρ hρ => ?_)
  · refine key.2.congr_deriv ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  · obtain ⟨-, -, hθ⟩ := hb ρ hρ
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    gcongr
    · exact (hθ θ).1
    · exact (abs_inner_circle_le _ θ).trans (hθ θ).2
  · refine hasDerivAt_norm_rpow_curve (hasDerivAt_v_radius b ρ θ) ?_
    rcases (hb ρ hρ).1 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (v_ne_zero h1 θ)

/-- `⟨v, e⟩² + ⟨v, ie⟩² = |v|²` for `|e| = 1`. -/
private theorem inner_sq_add_inner_sq (v : ℂ) (θ : ℝ) :
    (inner ℝ v (circleMap 0 1 θ) : ℝ) ^ 2 + (inner ℝ v (circleMap 0 1 θ * I) : ℝ) ^ 2 =
      ‖v‖ ^ 2 := by
  have h : (circleMap 0 1 θ).re * (circleMap 0 1 θ).re +
      (circleMap 0 1 θ).im * (circleMap 0 1 θ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_circle, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.inner, mul_re, conj_re, conj_im, mul_im, I_re, I_im]
  linear_combination (v.re * v.re + v.im * v.im) * h

/-- The radial derivative of `r |v|^{p-2} ⟨v, e^{iθ}⟩`. -/
private def radDeriv (b : ℂ) (p r θ : ℝ) : ℝ :=
  ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) * inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) +
    r * (‖b + r * circleMap 0 1 θ‖ ^ (p - 2) + (p - 2) *
      (‖b + r * circleMap 0 1 θ‖ ^ (p - 2 - 2) *
        (inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) ^ 2))

/-- `|v|^{s-2} |v|² = |v|^s` for `s ≠ 0` or `v ≠ 0`. -/
private theorem norm_rpow_sub_two_mul {v : ℂ} {s : ℝ} (h : 0 < s ∨ v ≠ 0) :
    ‖v‖ ^ (s - 2) * ‖v‖ ^ 2 = ‖v‖ ^ s := by
  by_cases h0 : v = 0
  · have hs : 0 < s := h.resolve_right fun h' => h' h0
    simp [h0, hs.ne']
  · rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 h0)]
    congr 1
    push_cast
    ring

private theorem norm_rpow_mul_inner_sq_le {v : ℂ} {s : ℝ} (h : 0 < s ∨ v ≠ 0) (θ : ℝ) :
    ‖v‖ ^ (s - 2) * (inner ℝ v (circleMap 0 1 θ) : ℝ) ^ 2 ≤ ‖v‖ ^ s := by
  rw [← norm_rpow_sub_two_mul h]
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (abs_inner_circle_le v θ)).1
    (abs_le.1 (abs_inner_circle_le v θ)).2) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem measurable_radDeriv (b : ℂ) (p r : ℝ) : Measurable (radDeriv b p r) := by
  have h1 := (continuous_v b r).measurable.norm
  have h2 := (continuous_inner_v b r).measurable
  exact ((h1.pow_const _).mul h2).add (((h1.pow_const _).add
    (((h1.pow_const _).mul (h2.pow_const 2)).const_mul _)).const_mul _)

private theorem abs_radDeriv_le {b : ℂ} {p r θ C L : ℝ}
    (h : 0 < p - 2 ∨ b + r * circleMap 0 1 θ ≠ 0) (hC : 0 ≤ C)
    (h1 : ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) ≤ C) (h2 : ‖b + r * circleMap 0 1 θ‖ ≤ L)
    (h3 : |r| ≤ L) : |radDeriv b p r θ| ≤ C * L + L * (C + |p - 2| * C) := by
  have hL : 0 ≤ L := (abs_nonneg r).trans h3
  have hn : 0 ≤ ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have h4 := norm_rpow_mul_inner_sq_le h θ
  have h5 : 0 ≤ ‖b + r * circleMap 0 1 θ‖ ^ (p - 2 - 2) *
      (inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) ^ 2 := by positivity
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul h1 ((abs_inner_circle_le _ θ).trans h2) (abs_nonneg _) hC
  · rw [abs_mul]
    refine mul_le_mul h3 ((abs_add_le _ _).trans ?_) (abs_nonneg _) hL
    rw [abs_mul, abs_of_nonneg hn, abs_of_nonneg h5]
    gcongr
    exact h4.trans h1

/-- The integral of `∂_r (r |v|^{p-2} ⟨v, e^{iθ}⟩)` over a period: this function differs from
`p r |v|^{p-2}` by the `θ`-derivative of the periodic function `|v|^{p-2} ⟨v, i e^{iθ}⟩`. -/
private theorem integral_radDeriv {b : ℂ} {p r : ℝ} (h : 0 < p - 2 ∨ |r| < ‖b‖)
    (hint : IntervalIntegrable (radDeriv b p r) volume 0 (2 * π)) :
    ∫ θ in (0 : ℝ)..2 * π, radDeriv b p r θ = p * r * mom b (p - 2) r := by
  have hv : ∀ θ, 0 < p - 2 ∨ b + r * circleMap 0 1 θ ≠ 0 := fun θ =>
    h.imp_right fun h => v_ne_zero h θ
  set k : ℝ → ℝ := fun θ => ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) *
    inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ * I) with hk
  have hcont : Continuous fun θ : ℝ => ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) :=
    continuous_norm_v_rpow (h.imp_left le_of_lt)
  have hderiv : ∀ θ, HasDerivAt k
      (p * r * ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) - radDeriv b p r θ) θ := by
    intro θ
    have he : HasDerivAt (circleMap 0 1) (circleMap 0 1 θ * I) θ := hasDerivAt_circleMap 0 1 θ
    have h1 : HasDerivAt (fun θ : ℝ => b + r * circleMap 0 1 θ) (r * (circleMap 0 1 θ * I)) θ :=
      (he.const_mul (r : ℂ)).const_add b
    have h2 : HasDerivAt (fun θ : ℝ => circleMap 0 1 θ * I) (-circleMap 0 1 θ) θ :=
      (he.mul_const I).congr_deriv (by rw [mul_assoc, I_mul_I, mul_neg_one])
    refine (hasDerivAt_norm_rpow_mul_inner h1 h2 (hv θ)).congr_deriv ?_
    have e1 : ∀ x y : ℂ, (inner ℝ x ((r : ℂ) * y) : ℝ) = r * inner ℝ x y := fun x y => by
      rw [← Complex.real_smul, real_inner_smul_right]
    have e2 : ∀ x y : ℂ, (inner ℝ ((r : ℂ) * x) y : ℝ) = r * inner ℝ x y := fun x y => by
      rw [← Complex.real_smul, real_inner_smul_left]
    have e3 : (inner ℝ (circleMap 0 1 θ * I) (circleMap 0 1 θ * I) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_mul, norm_circle, norm_I, one_mul, one_pow]
    have e4 := inner_sq_add_inner_sq (b + r * circleMap 0 1 θ) θ
    have e5 := norm_rpow_sub_two_mul (hv θ)
    rw [e1, e2, e3, inner_neg_right, radDeriv]
    set V := b + r * circleMap 0 1 θ
    set A : ℝ := inner ℝ V (circleMap 0 1 θ)
    set B : ℝ := inner ℝ V (circleMap 0 1 θ * I)
    linear_combination ((p - 2) * r * ‖V‖ ^ (p - 2 - 2)) * e4 + ((p - 2) * r) * e5
  have hint' : IntervalIntegrable (fun θ => p * r * ‖b + r * circleMap 0 1 θ‖ ^ (p - 2))
      volume 0 (2 * π) := (continuous_const.mul hcont).intervalIntegrable _ _
  have hper : k (2 * π) = k 0 := by
    have : circleMap 0 1 (2 * π) = circleMap 0 1 0 := by
      simpa using periodic_circleMap 0 1 0
    simp only [hk, this]
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun θ _ => hderiv θ) (hint'.sub hint)
  rw [hper, sub_self, intervalIntegral.integral_sub hint' hint,
    intervalIntegral.integral_const_mul] at hzero
  rw [mom]
  linarith

/-- `R_p' = p r N_{p-2}`. -/
private theorem hasDerivAt_mul_rad {b : ℂ} {p r : ℝ} (h : 2 < p ∨ |r| < ‖b‖) :
    HasDerivAt (fun ρ => ρ * rad b p ρ) (p * r * mom b (p - 2) r) r := by
  have h' : 0 < p - 2 ∨ |r| < ‖b‖ := h.imp_left fun h => by linarith
  obtain ⟨δ, hδ, C, hC, L, hL, hb⟩ := exists_bound b h'
  have hcond : ∀ ρ ∈ ball r δ, ∀ θ, 0 < p - 2 ∨ b + ρ * circleMap 0 1 θ ≠ 0 := fun ρ hρ θ =>
    (hb ρ hρ).1.imp_right fun h => v_ne_zero h θ
  have hcont : ∀ ρ ∈ ball r δ, Continuous fun θ : ℝ =>
      ρ * (‖b + ρ * circleMap 0 1 θ‖ ^ (p - 2) *
        inner ℝ (b + ρ * circleMap 0 1 θ) (circleMap 0 1 θ)) := fun ρ hρ =>
    continuous_const.mul ((continuous_norm_v_rpow ((hb ρ hρ).1.imp_left le_of_lt)).mul
      (continuous_inner_v b ρ))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (x₀ := r) (s := ball r δ)
    (F := fun (ρ : ℝ) θ => ρ * (‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ (p - 2) *
      inner ℝ (b + (ρ : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ)))
    (F' := fun (ρ : ℝ) θ => radDeriv b p ρ θ)
    (bound := fun _ => C * L + L * (C + |p - 2| * C)) (ball_mem_nhds r hδ)
    (by
      filter_upwards [ball_mem_nhds r hδ] with ρ hρ
      exact (hcont ρ hρ).aestronglyMeasurable)
    ((hcont r (mem_ball_self hδ)).intervalIntegrable _ _)
    (measurable_radDeriv b p r).aestronglyMeasurable
    (Eventually.of_forall fun θ _ ρ hρ => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ρ hρ => ?_)
  · have e : (fun ρ => ρ * rad b p ρ) = fun ρ : ℝ => ∫ θ in (0 : ℝ)..2 * π,
        ρ * (‖b + ρ * circleMap 0 1 θ‖ ^ (p - 2) *
          inner ℝ (b + ρ * circleMap 0 1 θ) (circleMap 0 1 θ)) := by
      funext ρ
      rw [intervalIntegral.integral_const_mul, rad]
    rw [e, ← integral_radDeriv h' key.1]
    exact key.2
  · obtain ⟨-, h3, hθ⟩ := hb ρ hρ
    exact abs_radDeriv_le (hcond ρ hρ θ) hC (hθ θ).1 (hθ θ).2 h3
  · refine ((hasDerivAt_id ρ).mul (hasDerivAt_norm_rpow_mul_inner (hasDerivAt_v_radius b ρ θ)
      (hasDerivAt_const ρ (circleMap 0 1 θ)) (hcond ρ hρ θ))).congr_deriv ?_
    have e3 : (inner ℝ (circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_circle, one_pow]
    rw [radDeriv, e3, inner_zero_right, id]
    ring

/-! ### Strict monotonicity of the moments -/

private theorem mom_pos {b : ℂ} {q r : ℝ} (h : |r| < ‖b‖) : 0 < mom b q r :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_norm_v_rpow (Or.inr h)).intervalIntegrable _ _)
    (fun θ => Real.rpow_pos_of_pos (norm_pos_iff.2 (v_ne_zero h θ)) _) (by positivity)

private theorem continuous_mom {b : ℂ} {q : ℝ} (hq : 0 ≤ q) : Continuous (mom b q) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ρ θ : ℝ => ‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ q) ?_ 0 (2 * π)
  exact ((continuous_const.add ((continuous_ofReal.comp continuous_fst).mul
    ((continuous_circleMap 0 1).comp continuous_snd))).norm).rpow_const fun _ => Or.inr hq

/-- On `[0,|b|]` the moment increases, by the two derivative formulas. -/
private theorem strictMonoOn_mom_Icc (b : ℂ) {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (mom b q) (Icc 0 ‖b‖) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_mom hq.le).continuousOn ?_
  intro r hr
  rw [interior_Icc] at hr
  have habs : ∀ ρ ∈ Icc 0 r, |ρ| < ‖b‖ := fun ρ hρ => by
    rw [abs_of_nonneg hρ.1]; exact hρ.2.trans_lt hr.2
  rw [(hasDerivAt_mom (Or.inr (habs r (right_mem_Icc.2 hr.1.le)))).deriv]
  have hflux : StrictMonoOn (fun ρ => ρ * rad b q ρ) (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun ρ hρ =>
      (hasDerivAt_mul_rad (Or.inr (habs ρ hρ))).continuousAt.continuousWithinAt) ?_
    intro ρ hρ
    rw [interior_Icc] at hρ
    have hρ' := habs ρ (Ioo_subset_Icc_self hρ)
    rw [(hasDerivAt_mul_rad (Or.inr hρ')).deriv]
    exact mul_pos (mul_pos hq hρ.1) (mom_pos hρ')
  have h := hflux (left_mem_Icc.2 hr.1.le) (right_mem_Icc.2 hr.1.le) hr.1
  simp only [zero_mul] at h
  exact mul_pos hq (pos_of_mul_pos_right h hr.1.le)

/-- On `[|b|,∞)` the moment increases, because `|b + r e^{iθ}|` increases. -/
private theorem strictMonoOn_mom_Ici (b : ℂ) {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (mom b q) (Ici ‖b‖) := by
  intro r hr r' _ hrr'
  rw [mem_Ici] at hr
  have hlt : ∀ θ, ‖b + r * circleMap 0 1 θ‖ ^ q < ‖b + r' * circleMap 0 1 θ‖ ^ q := by
    intro θ
    refine Real.rpow_lt_rpow (norm_nonneg _) ?_ hq
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have e : ∀ ρ : ℝ, ‖b + ρ * circleMap 0 1 θ‖ ^ 2 =
        ‖b‖ ^ 2 + 2 * (ρ * inner ℝ b (circleMap 0 1 θ)) + ρ ^ 2 := by
      intro ρ
      rw [norm_add_sq_real, ← Complex.real_smul, real_inner_smul_right, norm_smul, norm_circle,
        mul_one, Real.norm_eq_abs, sq_abs]
    have hi := (abs_le.1 (abs_inner_circle_le b θ)).1
    rw [e, e]
    nlinarith [mul_nonneg (sub_nonneg.2 hrr'.le)
      (by linarith : 0 ≤ r + inner ℝ b (circleMap 0 1 θ)), mul_pos (sub_pos.2 hrr')
      (sub_pos.2 hrr')]
  have hc : ∀ ρ : ℝ, Continuous fun θ : ℝ => ‖b + ρ * circleMap 0 1 θ‖ ^ q := fun ρ =>
    continuous_norm_v_rpow (Or.inl hq.le)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    (hc r).continuousOn (hc r').continuousOn (fun θ _ => (hlt θ).le)
    ⟨0, left_mem_Icc.2 (by positivity), hlt 0⟩

/-- For `0 < q`, `r ↦ ∫₀^{2π} |b + r e^{iθ}|^q dθ` is strictly increasing on `[0,∞)`. -/
private theorem strictMonoOn_mom (b : ℂ) {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (mom b q) (Ici 0) := by
  have h := (strictMonoOn_mom_Icc b hq).union (strictMonoOn_mom_Ici b hq)
    (isGreatest_Icc (norm_nonneg b)) isLeast_Ici
  rwa [Icc_union_Ici_eq_Ici (norm_nonneg b)] at h

/-! ### Strict convexity -/

private theorem strictConvexOn_mom_sqrt {p : ℝ} (hp : 2 < p) (b : ℂ) :
    StrictConvexOn ℝ (Ici 0) fun x : ℝ => mom b p (√x) := by
  have hp0 : 0 < p := by linarith
  -- `S(x) = R_p(√x)` is strictly convex
  set S : ℝ → ℝ := fun x => √x * rad b p (√x) with hS
  have hSderiv : ∀ x, 0 < x → HasDerivAt S (p / 2 * mom b (p - 2) (√x)) x := by
    intro x hx
    have hx' : 0 < √x := Real.sqrt_pos.2 hx
    refine ((hasDerivAt_mul_rad (b := b) (r := √x) (Or.inl hp)).comp x
      (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
    field_simp
  have hScont : Continuous S :=
    (continuous_iff_continuousAt.2 fun r =>
      (hasDerivAt_mul_rad (b := b) (r := r) (Or.inl hp)).continuousAt).comp Real.continuous_sqrt
  have hSconv : StrictConvexOn ℝ (Ici 0) S := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hScont.continuousOn ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hSderiv x hx).deriv, (hSderiv y hy).deriv]
    exact mul_lt_mul_of_pos_left (strictMonoOn_mom b (by linarith) (Real.sqrt_nonneg x)
      (Real.sqrt_nonneg y) (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)) (by positivity)
  -- the derivative of the moment is `(p/2) S(x)/x`
  have hderiv : ∀ x, 0 < x → HasDerivAt (fun x : ℝ => mom b p (√x)) (p / 2 * (S x / x)) x := by
    intro x hx
    have hx' : 0 < √x := Real.sqrt_pos.2 hx
    refine ((hasDerivAt_mom (b := b) (r := √x) (Or.inl hp)).comp x
      (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
    have hxx : x = √x * √x := (Real.mul_self_sqrt hx.le).symm
    simp only [hS]
    rw [div_eq_mul_inv (√x * _) x, hxx, Real.sqrt_mul_self hx'.le]
    field_simp
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    ((continuous_mom hp0.le).comp Real.continuous_sqrt).continuousOn ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
  have h := hSconv.secant_strict_mono (a := 0) (x := x) (y := y) self_mem_Ici hx.le hy.le
    hx.ne' hy.ne' hxy
  have hS0 : S 0 = 0 := by simp [hS]
  rw [hS0, sub_zero, sub_zero, sub_zero, sub_zero] at h
  exact mul_lt_mul_of_pos_left h (by positivity)

private theorem circleMoment_eq {p : ℝ} (hp : 0 ≤ p) (b : ℂ) (r : ℝ) :
    ∫ ζ, ‖b + (r : ℂ) * ζ‖ ^ p ∂circleMeasure = (2 * π)⁻¹ * mom b p r := by
  have hc : Continuous fun ζ : ℂ => ‖b + (r : ℂ) * ζ‖ ^ p :=
    (by fun_prop : Continuous fun ζ : ℂ => ‖b + (r : ℂ) * ζ‖).rpow_const fun _ => Or.inr hp
  rw [integral_circleMeasure hc.aestronglyMeasurable, Real.circleAverage_def, smul_eq_mul]
  rfl

/-- **Strict convexity of the circle moments.** For `2 < p` and `b ∈ ℂ` the function
`x ↦ ∫_𝕋 |b + √x ζ|^p dm(ζ)` is strictly convex on `[0,∞)`. -/
theorem strictConvexOn_circleMoment {p : ℝ} (hp : 2 < p) (b : ℂ) :
    StrictConvexOn ℝ (Ici 0) fun x : ℝ => ∫ ζ, ‖b + (√x : ℂ) * ζ‖ ^ p ∂circleMeasure := by
  simp only [circleMoment_eq (by linarith : 0 ≤ p) b]
  have h := strictConvexOn_mom_sqrt hp b
  have hπ : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  refine ⟨h.1, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have h2 := mul_lt_mul_of_pos_left (h.2 hx hy hxy hs ht hst) hπ
  simp only [smul_eq_mul] at h2 ⊢
  linarith

/-- The circle moments are continuous in `x` (with `√x = 0` for `x < 0`). -/
theorem continuous_circleMoment {p : ℝ} (hp : 0 ≤ p) (b : ℂ) :
    Continuous fun x : ℝ => ∫ ζ, ‖b + (√x : ℂ) * ζ‖ ^ p ∂circleMeasure := by
  simp only [circleMoment_eq hp b]
  exact continuous_const.mul ((continuous_mom hp).comp Real.continuous_sqrt)

end RudinDiag
