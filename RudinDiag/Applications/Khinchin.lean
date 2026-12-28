/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Polydisc

/-!
# Corollary 4.2: a lower bound in Khinchin's inequality for Steinhaus variables

`B_{p,d} = sup_{‖a‖₂ = 1} ‖∑ aⱼ zⱼ‖_{H^p(𝔻^d)}`; we work with `B_{p,d}^p` and prove the lower
bound `d^{p/2} Γ(d) Γ(1+p/2)/Γ(d+p/2) < B_{p,d}^p` of Corollary 4.2.  The upper bound
`B_{p,d}^p < Γ(1+p/2)`, which the paper quotes from [BOCS2023, Lemma 5.1], is proved in
`RudinDiag.Applications.KhinchinUpper`.

Blueprint: `blueprint/modules/13-applications.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Topology
open scoped ENNReal

namespace RudinDiag

/-- `B_{p,d}^p`, the `p`-th power of the best constant in Khinchin's inequality. -/
def khinchinConstPow (p : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1), hardyNormPow d p (fun z => ∑ j, a j * z j)

/-- For linear polynomials the Hardy norm is the torus integral, i.e. `𝔼|∑ aⱼ Zⱼ|^p` for
independent Steinhaus variables `Zⱼ`. -/
theorem hardyNormPow_linear {d : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) = ∫⁻ ζ, ‖∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d := by
  set I := ∫⁻ ζ, ‖∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d
  have hr : ∀ r : ℝ, ∫⁻ z, ‖∑ j, a j * (r • z) j‖ₑ ^ p ∂torusMeasure d = ‖(r : ℂ)‖ₑ ^ p * I := by
    intro r
    have hlin : ∀ z : Fin d → ℂ, ∑ j, a j * (r • z) j = (r : ℂ) * ∑ j, a j * z j := by
      intro z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, Complex.real_smul]
      ring
    simp_rw [hlin, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top)
  unfold hardyNormPow
  simp_rw [hr]
  refine le_antisymm (iSup₂_le fun r hr => ?_) ?_
  · have h1 : ‖(r : ℂ)‖ₑ ^ p ≤ 1 := by
      refine ENNReal.rpow_le_one ?_ hp.le
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact ENNReal.ofReal_le_one.2 hr.2.le
    calc ‖(r : ℂ)‖ₑ ^ p * I ≤ 1 * I := by gcongr
      _ = I := one_mul I
  · have hc : Continuous fun r : ℝ => ‖(r : ℂ)‖ₑ ^ p :=
      ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp Complex.continuous_ofReal)
    have ht : Filter.Tendsto (fun r : ℝ => ‖(r : ℂ)‖ₑ ^ p * I) (𝓝[<] 1) (𝓝 I) := by
      have h0 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simp only [Complex.ofReal_one, eNorm_one, ENNReal.one_rpow] at h0
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inl one_ne_zero)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) => ‖(r : ℂ)‖ₑ ^ p * I) r hr

/-- The strict inequality for `z₁ + ⋯ + z_d`. -/
theorem hardyNormPow_sum_gt {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < hardyNormPow d p (fun z => ∑ j, z j) := by
  have hp0 : 0 < p := by linarith
  set f : (Fin d → ℂ) → ℂ := fun z => ∑ j, z j with hfdef
  have hf : AnalyticOnNhd ℂ f (polydisc d) := fun z _ =>
    Finset.analyticAt_fun_sum _ fun j _ => (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin d => ℂ) j).analyticAt z
  have hB : bergmanNormPow d p (diag f) = ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d *
      Real.Gamma (1 + p / 2) / Real.Gamma (d + p / 2)) := by
    have hbin := lintegral_enorm_rpow_weightedDiskMeasure hd (s := p / 2) (by linarith)
    rw [show 2 * (p / 2) = p by ring] at hbin
    have hdiag : ∀ w, diag f w = (d : ℂ) * w := fun w => by simp [hfdef, diag]
    unfold bergmanNormPow
    simp_rw [hdiag, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top), hbin,
      ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg d)
        hp0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hle := polydisc_bergman_le_hardy hd hp.le hf
  rw [hB] at hle
  refine lt_of_le_of_ne hle fun heq => ?_
  have hfin : hardyNormPow d p f < ⊤ := by
    have hlin := hardyNormPow_linear (d := d) hp0 (fun _ => 1)
    simp only [one_mul] at hlin
    rw [hlin]
    have hae : ∀ᵐ ζ ∂torusMeasure d, ‖∑ j, ζ j‖ₑ ^ p ≤ ENNReal.ofReal d ^ p := by
      filter_upwards [ae_torusMeasure_norm_eq_one d] with ζ hζ
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
      simp [hζ]
    refine (lintegral_mono_ae hae).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hne : ¬ EqOn f 0 (polydisc d) := by
    intro h
    have hz : (fun _ : Fin d => (1 / 2 : ℂ)) ∈ polydisc d := by
      rw [mem_ball_zero_iff]
      refine (pi_norm_const_le _).trans_lt ?_
      norm_num
    have h0 := h hz
    simp only [hfdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h0
    norm_num at h0
    omega
  have hnz := ne_zero_of_polydisc_eq hd hp hf hfin (by rw [hB]; exact heq) hne 0
    (mem_ball_self one_pos)
  exact hnz (by simp [hfdef])

/-- **Corollary 4.2** (lower bound). -/
theorem khinchin_lower_bound {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < khinchinConstPow p d := by
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c : ℝ := (d : ℝ) ^ (-(1 / 2 : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hd0 _
  set a : Fin d → ℂ := fun _ => (c : ℂ) with ha
  have hnorm : ∑ j, ‖a j‖ ^ 2 = 1 := by
    simp only [ha, Complex.norm_real, Real.norm_of_nonneg hc0.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      mul_inv_cancel₀ hd0.ne']
  have hlin : hardyNormPow d p (fun z => ∑ j, a j * z j) =
      ENNReal.ofReal (c ^ p) * hardyNormPow d p (fun z => ∑ j, z j) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hc0.le hp0.le, ← Real.norm_of_nonneg hc0.le,
      ← Complex.norm_real, ofReal_norm, ← hardyNormPow_smul hp0.le]
    congr 1
    funext z
    rw [Finset.mul_sum]
  have hcp : c ^ p * ((d : ℝ) ^ p * Real.Gamma d * Real.Gamma (1 + p / 2) /
      Real.Gamma (d + p / 2)) = (d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2) := by
    rw [hc, ← Real.rpow_mul hd0.le, mul_div_assoc, mul_div_assoc, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add hd0]
    congr 3
    ring
  have hcne : ENNReal.ofReal (c ^ p) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2))
      = ENNReal.ofReal (c ^ p) * ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d *
          Real.Gamma (1 + p / 2) / Real.Gamma (d + p / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hcp]
    _ < ENNReal.ofReal (c ^ p) * hardyNormPow d p (fun z => ∑ j, z j) :=
        (ENNReal.mul_lt_mul_iff_right hcne ENNReal.ofReal_ne_top).2 (hardyNormPow_sum_gt hp hd)
    _ = hardyNormPow d p (fun z => ∑ j, a j * z j) := hlin.symm
    _ ≤ khinchinConstPow p d :=
        le_iSup₂ (f := fun (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1) =>
          hardyNormPow d p fun z => ∑ j, a j * z j) a hnorm

end RudinDiag
