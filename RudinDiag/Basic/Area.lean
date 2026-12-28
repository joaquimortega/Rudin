/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# Area of the image of a univalent function

For `a` holomorphic and injective on `𝔻`, `area(a(𝔻)) = ∫_𝔻 |a'|² dA = π ‖a'‖²_{A²(𝔻)}`.
In particular `a(𝔻)` has finite area if and only if `a' ∈ A²(𝔻)`.  We also show that the
divided difference of a univalent function has no zeros (so that `(a[z₁,z₂])^{2/p}` has an
analytic branch).

Blueprint: `blueprint/modules/01-basic.md`.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal Real

namespace RudinDiag

/-- The real determinant of multiplication by `c` on `ℂ = ℝ²` is `|c|²`. -/
private theorem det_smul_one (c : ℂ) :
    ((c • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).det = Complex.normSq c := by
  have : ((c • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).toLinearMap = Algebra.lmul ℝ ℂ c := by
    ext x; simp
  rw [ContinuousLinearMap.det, this, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- The area formula for univalent holomorphic maps of the disc. -/
theorem volume_image_eq {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) :
    volume (a '' unitDisc) = ENNReal.ofReal π * bergmanNormPow 2 2 (deriv a) := by
  have hf' : ∀ x ∈ unitDisc, HasFDerivWithinAt a (deriv a x • (1 : ℂ →L[ℝ] ℂ)) unitDisc x :=
    fun x hx => ((ha x hx).differentiableAt.hasDerivAt.complexToReal_fderiv).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball hf' hinj]
  have hw2 : weightedDiskMeasure 2 = diskMeasure := by
    have : (fun w => ENNReal.ofReal (diskWeight 2 w)) = 1 := by
      funext w; norm_num [diskWeight]
    rw [weightedDiskMeasure, this, withDensity_one]
  rw [bergmanNormPow, hw2, diskMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, one_mul]
  refine setLIntegral_congr_fun measurableSet_ball fun x _ => ?_
  rw [det_smul_one, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
  norm_num

/-- An analytic function with a nonvanishing value has a local analytic `m`-th root. -/
private theorem exists_analyticAt_pow_eq {G : ℂ → ℂ} {w₀ : ℂ} (hG : AnalyticAt ℂ G w₀)
    (h0 : G w₀ ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h w₀ ∧ h w₀ ≠ 0 ∧ ∀ᶠ w in 𝓝 w₀, G w = h w ^ m := by
  set c : ℂ := G w₀ ^ ((m : ℂ)⁻¹)
  refine ⟨fun w => c * (G w / G w₀) ^ ((m : ℂ)⁻¹), ?_, ?_, ?_⟩
  · refine analyticAt_const.mul ((hG.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp [h0, Complex.one_mem_slitPlane]
  · simp only [div_self h0, one_cpow, mul_one, c]
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => h0 h.1
  · refine Eventually.of_forall fun w => ?_
    rw [mul_pow, cpow_nat_inv_pow _ hm, cpow_nat_inv_pow _ hm]
    field_simp

/-- The derivative of a univalent holomorphic function does not vanish. -/
theorem deriv_ne_zero_of_injOn {a : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (ha : AnalyticOnNhd ℂ a U) (hinj : InjOn a U) {w : ℂ} (hw : w ∈ U) : deriv a w ≠ 0 := by
  intro hd
  have haw := ha w hw
  -- `a - a w` is not eventually zero near `w`
  have hnz : ¬∀ᶠ z in 𝓝 w, a z - a w = 0 := by
    intro hev
    have : ∀ᶠ z in 𝓝[≠] w, (a z - a w = 0 ∧ z ∈ U) ∧ z ≠ w :=
      ((hev.and (hU.mem_nhds hw)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨z, ⟨hz0, hzU⟩, hzne⟩ := this.exists
    exact hzne (hinj hzU hw (sub_eq_zero.1 hz0))
  obtain ⟨m, G, hG, hG0, hGeq⟩ :=
    (haw.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnz
  simp only [Pi.sub_apply, smul_eq_mul] at hGeq
  -- the order of the zero is at least two
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · exfalso
      interval_cases m
      · have := hGeq.self_of_nhds
        simp only [sub_self, pow_zero, one_mul] at this
        exact hG0 this.symm
      · have hda : HasDerivAt (fun z => a w + (z - w) * G z) (G w) w := by
          have := (((hasDerivAt_id w).sub_const w).fun_mul
            hG.differentiableAt.hasDerivAt).const_add (a w)
          exact this.congr_deriv (by simp)
        have hev : (fun z => a w + (z - w) * G z) =ᶠ[𝓝 w] a := by
          filter_upwards [hGeq] with z hz
          linear_combination -hz
        have := hda.deriv
        rw [hev.deriv_eq] at this
        exact hG0 (this ▸ hd)
    · exact hm
  have hm0 : m ≠ 0 := by omega
  obtain ⟨h, hh, hh0, hheq⟩ := exists_analyticAt_pow_eq hG hG0 hm0
  set k : ℂ → ℂ := fun z => (z - w) * h z
  have hk : HasStrictDerivAt k (h w) w := by
    have hka : AnalyticAt ℂ k w := (analyticAt_id.sub analyticAt_const).mul hh
    have hkd : HasDerivAt k (h w) w := by
      have := ((hasDerivAt_id w).sub_const w).fun_mul hh.differentiableAt.hasDerivAt
      exact this.congr_deriv (by simp)
    have := hka.hasStrictDerivAt
    rwa [hkd.deriv] at this
  have hkw : k w = 0 := by simp [k]
  have hloc : ∀ᶠ z in 𝓝 w, a z = a w + k z ^ m ∧ z ∈ U := by
    filter_upwards [hGeq, hheq, hU.mem_nhds hw] with z hz1 hz2 hzU
    refine ⟨?_, hzU⟩
    simp only [k]
    rw [mul_pow, ← hz2, ← hz1]; ring
  have himg : k '' {z | a z = a w + k z ^ m ∧ z ∈ U} ∈ 𝓝 (0 : ℂ) := by
    rw [← hkw, ← hk.map_nhds_eq hh0]
    exact image_mem_map hloc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
  set ζ : ℂ := exp (2 * π * I / m)
  have hζ := Complex.isPrimitiveRoot_exp m hm0
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm0
  set x₁ : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hx₁ : x₁ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx₂ : x₁ * ζ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hζn, mul_one]
    exact mem_ball_zero_iff.1 hx₁
  obtain ⟨v₁, ⟨hv₁a, hv₁U⟩, hv₁k⟩ := hball hx₁
  obtain ⟨v₂, ⟨hv₂a, hv₂U⟩, hv₂k⟩ := hball hx₂
  have heq : a v₁ = a v₂ := by
    rw [hv₁a, hv₂a, hv₁k, hv₂k, mul_pow, hζ.pow_eq_one, mul_one]
  have hv : v₁ = v₂ := hinj hv₁U hv₂U heq
  have hx₁0 : x₁ ≠ 0 := by
    simp only [x₁, ne_eq, ofReal_eq_zero]; positivity
  apply hζ1
  have : x₁ = x₁ * ζ := by rw [← hv₂k, ← hv, hv₁k]
  exact (mul_eq_left₀ hx₁0).1 this.symm

/-- The divided difference of a univalent function has no zeros in the bidisc. -/
theorem divDiff₂_ne_zero_of_injOn {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) {z : ℂ × ℂ} (hz : z ∈ bidisc) : divDiff₂ a z ≠ 0 := by
  obtain ⟨z₁, z₂⟩ := z
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  have h₁ : z₁ ∈ unitDisc := mem_ball_zero_iff.2 hz.1
  have h₂ : z₂ ∈ unitDisc := mem_ball_zero_iff.2 hz.2
  by_cases he : z₁ = z₂
  · subst he
    rw [divDiff₂, dslope_same]
    exact deriv_ne_zero_of_injOn isOpen_ball ha hinj h₁
  · rw [divDiff₂, dslope_of_ne _ he, slope_def_module]
    refine smul_ne_zero (inv_ne_zero (sub_ne_zero.2 he)) (sub_ne_zero.2 fun h => he ?_)
    exact hinj h₁ h₂ h

/-- Conversely, if the divided difference has no zeros, then `a` is univalent. -/
theorem injOn_of_divDiff₂_ne_zero {a : ℂ → ℂ} (h : ∀ z ∈ bidisc, divDiff₂ a z ≠ 0) :
    InjOn a unitDisc := by
  intro z₁ h₁ z₂ h₂ he
  by_contra hne
  refine h (z₁, z₂) ?_ ?_
  · simp only [mem_ball_zero_iff] at h₁ h₂ ⊢
    rw [Prod.norm_def]
    exact max_lt h₁ h₂
  · simp [divDiff₂, dslope_of_ne _ hne, slope_def_module, he]

end RudinDiag
