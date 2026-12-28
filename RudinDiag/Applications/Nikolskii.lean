/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.MainBidisc

/-!
# Corollary 4.1: a sharp Nikolskii-type estimate for polynomials

For `2 < p` and a polynomial `P` of degree at most `n`,
`‖P‖_{L^∞(𝕋)} ≤ (np/2 + 1)^{1/p} ‖P‖_{L^p(𝕋)}`; we state it as
`|P(ζ)|^p ≤ (np/2+1) ∫_𝕋 |P|^p dm` for every `ζ ∈ 𝕋`.  The trigonometric version
`‖T‖_∞ ≤ (np+1)^{1/p} ‖T‖_p` for `T = ∑_{|k| ≤ n} c_k e^{ikθ}` follows.

Blueprint: `blueprint/modules/13-applications.md`.
-/

public noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-! ### The homogeneous polynomial attached to `P` and `ζ` -/

/-- `f(z₁,z₂) = ∑_{k ≤ n} c_k ζ^k z₁^k z₂^{n-k}`, homogeneous of degree `n`. -/
private def nikHom (P : Polynomial ℂ) (n : ℕ) (ζ : ℂ) (z : ℂ × ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), P.coeff k * ζ ^ k * z.1 ^ k * z.2 ^ (n - k)

private theorem analyticOnNhd_nikHom (P : Polynomial ℂ) (n : ℕ) (ζ : ℂ) (s : Set (ℂ × ℂ)) :
    AnalyticOnNhd ℂ (nikHom P n ζ) s := by
  intro z _
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((analyticAt_const.mul analyticAt_const).mul (analyticAt_fst.pow k)).mul
      (analyticAt_snd.pow _)

/-- `D f(w) = P(ζ) w^n`. -/
private theorem diag₂_nikHom {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) (ζ w : ℂ) :
    diag₂ (nikHom P n ζ) w = P.eval ζ * w ^ n := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) ζ, Finset.sum_mul, diag₂, nikHom]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [mul_assoc, pow_mul_pow_sub w hk']

/-- On a slice `z₂ = ξ ≠ 0`: `f(w, ξ) = ξ^n P(ζ ξ⁻¹ w)`. -/
private theorem nikHom_slice {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) (ζ : ℂ)
    {ξ : ℂ} (hξ : ξ ≠ 0) (w : ℂ) :
    nikHom P n ζ (w, ξ) = ξ ^ n * P.eval (ζ * ξ⁻¹ * w) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum, nikHom]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [pow_sub₀ ξ hξ hk', mul_pow, mul_pow, inv_pow]
  ring

/-- `∫_{𝕋²} |f|^p dm₂ = ∫_𝕋 |P|^p dm` (Tonelli and rotation invariance of `m`). -/
private theorem lintegral_nikHom {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (p : ℝ) :
    ∫⁻ z, ‖nikHom P n ζ z‖ₑ ^ p ∂torusMeasure₂ = ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure := by
  have hPc : Continuous fun ξ => P.eval ξ := P.continuous
  have hmeas : Measurable fun z => ‖nikHom P n ζ z‖ₑ ^ p := by
    have : Continuous (nikHom P n ζ) := by unfold nikHom; fun_prop
    exact (this.measurable.eNorm).pow_const _
  rw [lintegral_torusMeasure₂ hmeas.aemeasurable]
  have hin : ∀ᵐ ξ ∂circleMeasure, ∫⁻ w, ‖nikHom P n ζ (w, ξ)‖ₑ ^ p ∂circleMeasure =
      ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
    have hc : ‖ζ * ξ⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hζ, hξ]; norm_num
    have hm : Measurable fun w => ‖P.eval w‖ₑ ^ p := (hPc.measurable.eNorm).pow_const _
    calc ∫⁻ w, ‖nikHom P n ζ (w, ξ)‖ₑ ^ p ∂circleMeasure
        = ∫⁻ w, ‖P.eval (ζ * ξ⁻¹ * w)‖ₑ ^ p ∂circleMeasure := by
          refine lintegral_congr fun w => ?_
          rw [nikHom_slice hP ζ hξ0, eNorm_mul, eNorm_pow, ← ofReal_norm, hξ]
          simp
      _ = ∫⁻ w, ‖P.eval w‖ₑ ^ p ∂(circleMeasure.map fun w => ζ * ξ⁻¹ * w) :=
          (lintegral_map hm (measurable_const_mul _)).symm
      _ = ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure := by rw [circleMeasure_map_mul hc]
  rw [lintegral_congr_ae hin, lintegral_const, measure_univ, mul_one]

/-- `‖D f‖^p_{A^p} = |P(ζ)|^p / (np/2 + 1)`, by `(eq:binom)` with `d = 2`, `s = np/2`. -/
private theorem bergmanNormPow_nikHom {p : ℝ} (hp : 0 ≤ p) {n : ℕ} {P : Polynomial ℂ}
    (hP : P.natDegree ≤ n) (ζ : ℂ) :
    bergmanNormPow 2 p (diag₂ (nikHom P n ζ)) =
      ‖P.eval ζ‖ₑ ^ p * ENNReal.ofReal (1 / (n * p / 2 + 1)) := by
  have hs : (0 : ℝ) ≤ n * p / 2 := by positivity
  have hbin := lintegral_enorm_rpow_weightedDiskMeasure (d := 2) le_rfl
    (s := n * p / 2) (by linarith)
  have hG : Real.Gamma ((2 : ℕ) : ℝ) * Real.Gamma (1 + n * p / 2) /
      Real.Gamma ((2 : ℕ) + n * p / 2) = 1 / (n * p / 2 + 1) := by
    have h2 : ((2 : ℕ) : ℝ) + n * p / 2 = (1 + n * p / 2) + 1 := by push_cast; ring
    have hpos : 0 < Real.Gamma (1 + n * p / 2) := Real.Gamma_pos_of_pos (by linarith)
    rw [h2, Real.Gamma_add_one (by linarith), Nat.cast_ofNat, Real.Gamma_two]
    field_simp
    ring
  rw [hG, show 2 * ((n : ℝ) * p / 2) = n * p by ring] at hbin
  unfold bergmanNormPow
  simp_rw [diag₂_nikHom hP, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp, eNorm_pow,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top)]
  rw [hbin]

/-- `∫_𝕋 |P|^p dm < ∞`. -/
private theorem lintegral_eval_lt_top {p : ℝ} (hp : 0 ≤ p) (P : Polynomial ℂ) :
    ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure < ⊤ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hae : ∀ᵐ ξ ∂circleMeasure, ‖P.eval ξ‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC ξ (by simpa using hξ))
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top

/-- The Bochner integral of `|P|^p` against `m` is the real part of the `lintegral`. -/
private theorem integral_eval_eq {p : ℝ} (hp : 0 ≤ p) (P : Polynomial ℂ) :
    ∫ ξ, ‖P.eval ξ‖ ^ p ∂circleMeasure = (∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ξ => by positivity)
    ((P.continuous.norm.rpow_const fun _ => Or.inr hp).aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

/-- **Corollary 4.1.** -/
theorem nikolskii {p : ℝ} (hp : 2 < p) {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖P.eval ζ‖ ^ p ≤ (n * p / 2 + 1) * ∫ ξ, ‖P.eval ξ‖ ^ p ∂circleMeasure := by
  have hp0 : 0 ≤ p := by linarith
  have hc : 0 < (n : ℝ) * p / 2 + 1 := by positivity
  have hmain := diag_bergman_le_hardy hp.le (analyticOnNhd_nikHom P n ζ bidisc)
  rw [bergmanNormPow_nikHom hp0 hP,
    hardyNormPow₂_eq_lintegral ⟨2, by norm_num, analyticOnNhd_nikHom P n ζ _⟩ (by linarith),
    lintegral_nikHom hP hζ, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_iff_le_toReal (lintegral_eval_lt_top hp0 P).ne] at hmain
  rw [integral_eval_eq hp0]
  rw [mul_one_div, div_le_iff₀ hc] at hmain
  linarith

/-- The trigonometric-polynomial version. -/
theorem nikolskii_trig {p : ℝ} (hp : 2 < p) (n : ℕ) (c : ℤ → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ζ ^ k‖ ^ p ≤
      (n * p + 1) * ∫ ξ, ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ξ ^ k‖ ^ p ∂circleMeasure := by
  set T : ℂ → ℂ := fun ξ => ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ξ ^ k with hT
  set Q : Polynomial ℂ := ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    Polynomial.C (c k) * Polynomial.X ^ (k + n).toNat with hQdef
  have hQ : Q.natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_Icc.1 hk
    omega
  have hQT : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖Q.eval ξ‖ = ‖T ξ‖ := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
    have hev : Q.eval ξ = ξ ^ n * T ξ := by
      simp only [hQdef, hT, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h0 : 0 ≤ k + n := by have := Finset.mem_Icc.1 hk; omega
      rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_add₀ hξ0, zpow_natCast]
      ring
    rw [hev, norm_mul, norm_pow, hξ, one_pow, one_mul]
  have hint : ∫ ξ, ‖Q.eval ξ‖ ^ p ∂circleMeasure = ∫ ξ, ‖T ξ‖ ^ p ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    rw [hQT ξ hξ]
  have h := nikolskii hp hQ hζ
  rw [hQT ζ hζ, hint] at h
  convert h using 2
  push_cast
  ring

end RudinDiag
