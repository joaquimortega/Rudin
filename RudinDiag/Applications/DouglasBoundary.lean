/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Applications.Douglas

/-!
# Corollary 4.3 in the boundary form, for every `a` with `a' ∈ A^p`

Let `a` be holomorphic in `𝔻` with `a' ∈ A^p(𝔻)`, `1 ≤ p`.  Then the radial limit
`a(ζ) = lim_{r → 1⁻} a(rζ)` (`radialLimit a ζ`) exists for almost every `ζ ∈ 𝕋`, because the
radial variation `V(ζ) = ∫₀¹ |a'(tζ)| dt` is in `L^p(𝕋)`, and
`‖a[z₁,z₂]‖^p_{H^p(𝔻²)} = ∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`.
With the Hardy-norm forms of `RudinDiag.Applications.Douglas` this gives Corollary 4.3 exactly
as in the paper (`2 < p`), and Douglas' formula (`p = 2`) for every `a` with `a' ∈ A²`.

The proof uses only monotonicity of circle means in one variable, applied to the two slices of
`a[z₁,z₂]`, with dominated convergence, Tonelli and Fatou's lemma.

Blueprint: `blueprint/modules/14-khinchin-upper-douglas-boundary.md`, §4.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The boundary value `a(ζ) = lim_{r → 1⁻} a(rζ)` (a junk value if the limit does not exist;
see `ae_tendsto_radialLimit`). -/
def radialLimit (a : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) fun r : ℝ => a (r * ζ)

/-! ### The radial variation -/

/-- The radial variation `V(ζ) = ∫₀¹ |a'(tζ)| dt`. -/
private def radialVariation (a : ℂ → ℂ) (ζ : ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ

private theorem measurable_enorm_deriv_mul (a : ℂ → ℂ) :
    Measurable fun x : ℂ × ℝ => ‖deriv a (x.2 * x.1)‖ₑ :=
  ((measurable_deriv a).comp
    ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_fst)).eNorm

private theorem measurable_radialVariation (a : ℂ → ℂ) : Measurable (radialVariation a) :=
  (measurable_enorm_deriv_mul a).lintegral_prod_right

private theorem ofReal_mul_mem_unitDisc' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : (r : ℂ) * ζ ∈ unitDisc := by
  rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact hr1

/-- Jensen: `V(ζ)^p ≤ ∫₀¹ |a'(tζ)|^p dt`. -/
private theorem radialVariation_rpow_le {p : ℝ} (hp : 1 ≤ p) (a : ℂ → ℂ) (ζ : ℂ) :
    radialVariation a ζ ^ p ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hm : AEStronglyMeasurable (fun t : ℝ => deriv a (t * ζ))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((measurable_deriv a).comp
      (Complex.measurable_ofReal.mul_const ζ)).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_of_exponent_le
    (f := fun t : ℝ => deriv a (t * ζ)) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
  rw [eLpNorm_one_eq_lintegral_eNorm hm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0)
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le] at h
  calc radialVariation a ζ ^ p
      ≤ ((∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- The radial variation is in `L^p(𝕋)`. -/
private theorem lintegral_radialVariation_lt_top {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∫⁻ ζ, radialVariation a ζ ^ p ∂circleMeasure < ⊤ := by
  have hp0 : 0 < p := by linarith
  -- `a'` is bounded on the disc of radius `1/2`
  have hcont : ContinuousOn (deriv a) (closedBall 0 (1 / 2)) :=
    ha.deriv.continuousOn.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hcont
  have hmeas : Measurable fun x : ℂ × ℝ => ‖deriv a (x.2 * x.1)‖ₑ ^ p :=
    (measurable_enorm_deriv_mul a).pow_const p
  have hg : Measurable fun w : ℂ => ‖deriv a w‖ₑ ^ p := (measurable_deriv a).eNorm.pow_const p
  set J : ℝ → ℝ≥0∞ := fun t => ∫⁻ ζ, ‖deriv a (t * ζ)‖ₑ ^ p ∂circleMeasure with hJ
  have hJle : ∀ t ∈ Ioo (0 : ℝ) 1, J t ≤ ENNReal.ofReal K ^ p + ENNReal.ofReal (2 * t) * J t := by
    intro t ht
    rcases le_total t (1 / 2) with h | h
    · refine le_add_right ?_
      have hae : ∀ᵐ ζ ∂circleMeasure, ‖deriv a (t * ζ)‖ₑ ^ p ≤ ENNReal.ofReal K ^ p := by
        filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (hK _ ?_)
        rw [mem_closedBall_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact h
      refine (lintegral_mono_ae hae).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    · refine le_add_left ?_
      calc J t = 1 * J t := (one_mul _).symm
        _ ≤ ENNReal.ofReal (2 * t) * J t := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ ζ, radialVariation a ζ ^ p ∂circleMeasure
      ≤ ∫⁻ ζ, (∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p) ∂circleMeasure :=
        lintegral_mono fun ζ => radialVariation_rpow_le hp a ζ
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, J t :=
        lintegral_lintegral_swap (f := fun (ζ : ℂ) (t : ℝ) => ‖deriv a (t * ζ)‖ₑ ^ p)
          hmeas.aemeasurable
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal K ^ p + ENNReal.ofReal (2 * t) * J t) :=
        setLIntegral_mono' measurableSet_Ioo hJle
    _ = ENNReal.ofReal K ^ p + ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure := by
        rw [lintegral_add_left measurable_const, lintegral_diskMeasure_polar hg]
        simp [hJ]
    _ < ⊤ := ENNReal.add_lt_top.2
        ⟨ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top, hfin⟩

/-- `(C + V)^p K` is integrable. -/
private theorem lintegral_add_radialVariation_ne_top {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤)
    {C K : ℝ≥0∞} (hC : C ≠ ⊤) (hK : K ≠ ⊤) :
    ∫⁻ ζ, ((C + radialVariation a ζ) * K) ^ p ∂circleMeasure ≠ ⊤ := by
  have hp0 : 0 ≤ p := by linarith
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  have hle : ∀ ζ, ((C + radialVariation a ζ) * K) ^ p ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (C ^ p + radialVariation a ζ ^ p) * K ^ p := by
    intro ζ
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    gcongr
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 hK),
    lintegral_const_mul' _ _ h2, lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg hp0 hC, (lintegral_radialVariation_lt_top hp ha hfin).ne⟩))
    (ENNReal.rpow_ne_top_of_nonneg hp0 hK)

/-! ### Radial limits -/

/-- `a(rζ) = a(0) + ∫₀^r a'(tζ) ζ dt`. -/
private theorem eq_add_integral_deriv {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    a (r * ζ) = a 0 + ∫ t in (0 : ℝ)..r, deriv a (t * ζ) * ζ := by
  have hmem : ∀ t ∈ uIcc 0 r, (t : ℂ) * ζ ∈ unitDisc := by
    intro t ht
    rw [uIcc_of_le hr0] at ht
    exact ofReal_mul_mem_unitDisc' ht.1 (ht.2.trans_lt hr1) hζ
  have hd : ∀ t ∈ uIcc 0 r, HasDerivAt (fun t : ℝ => a (t * ζ)) (deriv a (t * ζ) * ζ) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const ζ
    exact (ha _ (hmem t ht)).differentiableAt.hasDerivAt.comp t h1
  have hc : ContinuousOn (fun t : ℝ => deriv a (t * ζ) * ζ) (uIcc 0 r) :=
    (ha.deriv.continuousOn.comp (by fun_prop) hmem).mul continuousOn_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

/-- If `V(ζ) < ∞`, then `|a(rζ)| ≤ |a(0)| + V(ζ)` for `0 ≤ r < 1`. -/
private theorem enorm_le_add_radialVariation {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖a (r * ζ)‖ₑ ≤ ‖a 0‖ₑ + radialVariation a ζ := by
  rw [eq_add_integral_deriv ha hζ hr0 hr1]
  refine (eNorm_add_le _ _).trans ?_
  gcongr
  rw [intervalIntegral.integral_of_le hr0]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hζ' : ‖ζ‖ₑ = 1 := by rw [← ofReal_norm, hζ, ENNReal.ofReal_one]
  simp only [eNorm_mul, hζ', mul_one]
  exact lintegral_mono_set (Ioc_subset_Ioo_right hr1)

/-- If `V(ζ) < ∞`, then `a(rζ)` has a limit as `r → 1⁻`. -/
private theorem tendsto_radialLimit_of_ne_top {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hV : radialVariation a ζ ≠ ⊤) :
    Tendsto (fun r : ℝ => a (r * ζ)) (𝓝[<] 1) (𝓝 (radialLimit a ζ)) := by
  have hζ' : ‖ζ‖ₑ = 1 := by rw [← ofReal_norm, hζ, ENNReal.ofReal_one]
  have hmeas : Measurable fun t : ℝ => deriv a (t * ζ) * ζ :=
    ((measurable_deriv a).comp (Complex.measurable_ofReal.mul_const ζ)).mul_const ζ
  have hint : IntegrableOn (fun t : ℝ => deriv a (t * ζ) * ζ) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_mul, hζ', mul_one]
    exact lt_top_iff_ne_top.2 hV
  have hcont := (intervalIntegral.continuousOn_primitive_interval hint) 1 right_mem_uIcc
  refine tendsto_nhds_limUnder ⟨a 0 + ∫ t in (0 : ℝ)..1, deriv a (t * ζ) * ζ, ?_⟩
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[uIcc 0 1] 1 := by
    rw [uIcc_of_le zero_le_one, ← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((tendsto_const_nhds (x := a 0)).add (hcont.tendsto.mono_left hle)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (eq_add_integral_deriv ha hζ hr.1.le hr.2).symm

/-- If `a' ∈ A^p(𝔻)`, `1 ≤ p`, then `a` has a radial limit `a(ζ)` at almost every `ζ ∈ 𝕋`. -/
theorem ae_tendsto_radialLimit {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∀ᵐ ζ ∂circleMeasure,
      Tendsto (fun r : ℝ => a (r * ζ)) (𝓝[<] 1) (𝓝 (radialLimit a ζ)) := by
  have hp0 : 0 < p := by linarith
  filter_upwards [ae_circleMeasure_norm_eq_one,
    ae_lt_top ((measurable_radialVariation a).pow_const p)
      (lintegral_radialVariation_lt_top hp ha hfin).ne] with ζ hζ hV
  exact tendsto_radialLimit_of_ne_top ha hζ fun h => by
    rw [h, ENNReal.top_rpow_of_pos hp0] at hV
    exact lt_irrefl _ hV

/-- The dilation `ζ ↦ a(rζ)` is a.e. measurable. -/
private theorem aemeasurable_dilation {a : ℂ → ℂ} (ha : ContinuousOn a unitDisc) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : AEMeasurable (fun ζ : ℂ => a (r * ζ)) circleMeasure := by
  refine ⟨fun ζ => unitDisc.indicator a (r * ζ),
    (measurable_indicator_unitDisc ha).comp (measurable_const_mul _), ?_⟩
  filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
  rw [indicator_of_mem (ofReal_mul_mem_unitDisc' hr0 hr1 hζ)]

private theorem aemeasurable_radialLimit {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    AEMeasurable (radialLimit a) circleMeasure := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hlim' : Tendsto u atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hu n).2⟩
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => aemeasurable_dilation ha.continuousOn (hu n).1.le (hu n).2) ?_
  filter_upwards [ae_tendsto_radialLimit hp ha hfin] with ζ hζ
  exact hζ.comp hlim'

/-! ### Slices -/

private theorem tendsto_ofReal_mul_nhdsLT (ζ : ℂ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
  have h : Tendsto (fun ρ : ℝ => (ρ : ℂ) * ζ) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * ζ)) :=
    (Complex.continuous_ofReal.mul continuous_const).tendsto 1
  rw [Complex.ofReal_one, one_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Limit form of the monotonicity of circle means. -/
private theorem lintegral_mean_le_boundary {h H : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h unitDisc)
    {p : ℝ} (hp : 1 ≤ p) {M : ℂ → ℝ≥0∞} (hM : ∫⁻ ζ, M ζ ∂circleMeasure ≠ ⊤)
    (hbound : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ∀ᵐ ζ ∂circleMeasure, ‖h (ρ * ζ)‖ₑ ^ p ≤ M ζ)
    (hlim : ∀ᵐ ζ ∂circleMeasure, Tendsto (fun ρ : ℝ => h (ρ * ζ)) (𝓝[<] 1) (𝓝 (H ζ)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖h (r * ζ)‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ ζ, ‖H ζ‖ₑ ^ p ∂circleMeasure := by
  have ht : Tendsto (fun ρ : ℝ => ∫⁻ ζ, ‖h (ρ * ζ)‖ₑ ^ p ∂circleMeasure) (𝓝[<] 1)
      (𝓝 (∫⁻ ζ, ‖H ζ‖ₑ ^ p ∂circleMeasure)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' M ?_ hbound hM ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      exact (aemeasurable_dilation hh.continuousOn hρ.1.le hρ.2).eNorm.pow_const p
    · filter_upwards [hlim] with ζ hζ
      exact (ENNReal.continuous_rpow_const.tendsto _).comp hζ.eNorm
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ
  exact circle_mean_mono hh hp hr0 hρ.1.le hρ.2

/-- `|x / y| ≤ K |x|` if `K⁻¹ ≤ |y|`. -/
private theorem enorm_div_le_mul {x y : ℂ} {δ : ℝ} (hδ : 0 < δ) (hy : δ ≤ ‖y‖) {X : ℝ≥0∞}
    (hx : ‖x‖ₑ ≤ X) : ‖x / y‖ₑ ≤ X * ENNReal.ofReal δ⁻¹ := by
  rw [div_eq_mul_inv, eNorm_mul]
  gcongr
  rw [← ofReal_norm, norm_inv]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ hy)

/-- `|ζ - ξ| ≤ |ζ - (1+ε) ξ|` on the unit circle. -/
private theorem norm_sub_le_norm_sub_mul {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) {ε : ℝ}
    (hε : 0 ≤ ε) : ‖ζ - ξ‖ ≤ ‖ζ - ((1 + ε : ℝ) : ℂ) * ξ‖ := by
  have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  have h2 : ξ.re * ξ.re + ξ.im * ξ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hξ, one_pow]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
  have h3 : ζ.re * ξ.re + ζ.im * ξ.im ≤ 1 := by
    nlinarith [sq_nonneg (ζ.re - ξ.re), sq_nonneg (ζ.im - ξ.im)]
  nlinarith [mul_nonneg hε (sub_nonneg.2 h3), mul_nonneg hε hε]

section Slices

variable {p : ℝ} {a : ℂ → ℂ}

/-- First slice, with the pole moved off the closed disc. -/
private theorem lintegral_slice_fst_aux (hp : 1 ≤ p) (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (c : ℂ) {ε : ℝ}
    (hε : 0 < ε) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖(a (r * ζ) - c) / (r * ζ - ((1 + ε : ℝ) : ℂ) * ξ)‖ₑ ^ p ∂circleMeasure ≤
      ∫⁻ ζ, ‖(radialLimit a ζ - c) / (ζ - ξ)‖ₑ ^ p ∂circleMeasure := by
  have hp0 : 0 ≤ p := by linarith
  set l : ℂ := ((1 + ε : ℝ) : ℂ) * ξ with hl
  have hln : ‖l‖ = 1 + ε := by
    rw [hl, norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hdist : ∀ z : ℂ, ‖z‖ ≤ 1 → ε ≤ ‖z - l‖ := by
    intro z hz
    have := norm_sub_norm_le l z
    rw [norm_sub_rev, hln] at this
    linarith
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → z - l ≠ 0 := fun z hz h => by
    have := hdist z hz
    rw [h, norm_zero] at this
    linarith
  have hh : AnalyticOnNhd ℂ (fun z => (a z - c) / (z - l)) unitDisc := fun z hz =>
    ((ha z hz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (hne z (mem_ball_zero_iff.1 hz).le)
  have hM := lintegral_add_radialVariation_ne_top hp ha hfin
    (C := ‖a 0‖ₑ + ‖c‖ₑ) (K := ENNReal.ofReal ε⁻¹)
    (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, eNorm_ne_top⟩) ENNReal.ofReal_ne_top
  refine (lintegral_mean_le_boundary (H := fun ζ => (radialLimit a ζ - c) / (ζ - l)) hh hp hM
    ?_ ?_ hr0 hr1).trans ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    refine ENNReal.rpow_le_rpow (enorm_div_le_mul hε (hdist _
      (mem_ball_zero_iff.1 (ofReal_mul_mem_unitDisc' hρ.1.le hρ.2 hζ)).le) ?_) hp0
    calc ‖a (ρ * ζ) - c‖ₑ ≤ ‖a (ρ * ζ)‖ₑ + ‖c‖ₑ := eNorm_sub_le
      _ ≤ ‖a 0‖ₑ + radialVariation a ζ + ‖c‖ₑ := by
          gcongr
          exact enorm_le_add_radialVariation ha hζ hρ.1.le hρ.2
      _ = ‖a 0‖ₑ + ‖c‖ₑ + radialVariation a ζ := by ring
  · filter_upwards [ae_circleMeasure_norm_eq_one, ae_tendsto_radialLimit hp ha hfin] with ζ hζ hlim
    have hρ := tendsto_ofReal_mul_nhdsLT ζ
    exact (hlim.sub_const c).div (hρ.sub_const l) (hne ζ hζ.le)
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_circleMeasure_norm_eq_one,
      (compl_mem_ae_iff.2 (measure_singleton ξ) : ∀ᵐ ζ ∂circleMeasure, ζ ∉ ({ξ} : Set ℂ))]
      with ζ hζ hζξ
    have hpos : 0 < ‖ζ - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hζξ h)
    refine ENNReal.rpow_le_rpow ?_ hp0
    rw [← ofReal_norm, ← ofReal_norm, norm_div, norm_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (norm_nonneg _) hpos
      (norm_sub_le_norm_sub_mul hζ hξ hε.le))

/-- First slice: `∫ |(a(rζ)-c)/(rζ-ξ)|^p dm(ζ) ≤ ∫ |(a(ζ)-c)/(ζ-ξ)|^p dm(ζ)` for `ξ ∈ 𝕋`. -/
private theorem lintegral_slice_fst_le (hp : 1 ≤ p) (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (c : ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖(a (r * ζ) - c) / (r * ζ - ξ)‖ₑ ^ p ∂circleMeasure ≤
      ∫⁻ ζ, ‖(radialLimit a ζ - c) / (ζ - ξ)‖ₑ ^ p ∂circleMeasure := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → ℂ → ℝ≥0∞ := fun n ζ =>
    ‖(a (r * ζ) - c) / (r * ζ - ((1 + ε n : ℝ) : ℂ) * ξ)‖ₑ ^ p with hF
  have hmeas : ∀ n, AEMeasurable (F n) circleMeasure := fun n =>
    (((aemeasurable_dilation ha.continuousOn hr0 hr1).sub_const c).div
      ((measurable_const_mul _).sub_const _).aemeasurable).eNorm.pow_const p
  have hlim : ∀ᵐ ζ ∂circleMeasure, ‖(a (r * ζ) - c) / (r * ζ - ξ)‖ₑ ^ p =
      liminf (fun n => F n ζ) atTop := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    have hne : (r : ℂ) * ζ - ξ ≠ 0 := by
      intro h
      have h1 := mem_ball_zero_iff.1 (ofReal_mul_mem_unitDisc' hr0 hr1 hζ)
      rw [sub_eq_zero.1 h, hξ] at h1
      exact lt_irrefl _ h1
    have h1 : Tendsto (fun n => (r : ℂ) * ζ - ((1 + ε n : ℝ) : ℂ) * ξ) atTop
        (𝓝 ((r : ℂ) * ζ - ξ)) := by
      have h2 := ((Complex.continuous_ofReal.tendsto _).comp (hεlim.const_add 1)).mul_const ξ
      rw [add_zero, Complex.ofReal_one, one_mul] at h2
      exact h2.const_sub _
    exact (((ENNReal.continuous_rpow_const.tendsto _).comp
      ((tendsto_const_nhds.div h1 hne).eNorm)).liminf_eq).symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' hmeas).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
  exact lintegral_slice_fst_aux hp ha hfin hξ c (hε n) hr0 hr1

/-- Off the diagonal, `a[w,v]` is the difference quotient. -/
private theorem divDiff₂_mk_of_ne (a : ℂ → ℂ) {w v : ℂ} (h : w ≠ v) :
    divDiff₂ a (w, v) = (a w - a v) / (w - v) := by
  rw [eq_div_iff (sub_ne_zero.2 h), mul_comm]
  exact sub_mul_divDiff₂ a (w, v)

/-- Second slice: `∫ |a[w,rζ]|^p dm(ζ) ≤ ∫ |(a(w)-a(ζ))/(w-ζ)|^p dm(ζ)` for `w ∈ 𝔻`. -/
private theorem lintegral_slice_snd_le (hp : 1 ≤ p) (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) {w : ℂ} (hw : w ∈ unitDisc)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖divDiff₂ a (w, r * ζ)‖ₑ ^ p ∂circleMeasure ≤
      ∫⁻ ζ, ‖(a w - radialLimit a ζ) / (w - ζ)‖ₑ ^ p ∂circleMeasure := by
  have hp0 : 0 ≤ p := by linarith
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hh : AnalyticOnNhd ℂ (fun z => divDiff₂ a (w, z)) unitDisc := by
    intro z hz
    have hmem : (w, z) ∈ bidisc := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hw1 (mem_ball_zero_iff.1 hz)
    exact AnalyticAt.fun_comp (f := fun z : ℂ => (w, z)) (analyticOnNhd_divDiff₂ ha _ hmem)
      (analyticAt_const.prod analyticAt_id)
  set δ : ℝ := (1 - ‖w‖) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hdist : ∀ ρ : ℝ, (1 + ‖w‖) / 2 < ρ → ∀ ζ : ℂ, ‖ζ‖ = 1 → δ ≤ ‖w - ρ * ζ‖ := by
    intro ρ hρ ζ hζ
    have h := norm_sub_norm_le ((ρ : ℂ) * ζ) w
    have hρ0 : 0 ≤ ρ := by linarith [norm_nonneg w]
    rw [norm_sub_rev, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0] at h
    rw [hδdef]
    linarith
  have hne : ∀ ρ : ℝ, (1 + ‖w‖) / 2 < ρ → ∀ ζ : ℂ, ‖ζ‖ = 1 → w ≠ ρ * ζ := by
    intro ρ hρ ζ hζ h
    have := hdist ρ hρ ζ hζ
    rw [← h, sub_self, norm_zero] at this
    linarith
  have hM := lintegral_add_radialVariation_ne_top hp ha hfin
    (C := ‖a w‖ₑ + ‖a 0‖ₑ) (K := ENNReal.ofReal δ⁻¹)
    (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, eNorm_ne_top⟩) ENNReal.ofReal_ne_top
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo ((1 + ‖w‖) / 2) 1 :=
    Ioo_mem_nhdsLT (by linarith)
  refine lintegral_mean_le_boundary hh hp hM ?_ ?_ hr0 hr1
  · filter_upwards [hev] with ρ hρ
    have hρ0 : 0 ≤ ρ := by linarith [norm_nonneg w, hρ.1]
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    rw [divDiff₂_mk_of_ne a (hne ρ hρ.1 ζ hζ)]
    refine ENNReal.rpow_le_rpow (enorm_div_le_mul hδ (hdist ρ hρ.1 ζ hζ) ?_) hp0
    calc ‖a w - a (ρ * ζ)‖ₑ ≤ ‖a w‖ₑ + ‖a (ρ * ζ)‖ₑ := eNorm_sub_le
      _ ≤ ‖a w‖ₑ + (‖a 0‖ₑ + radialVariation a ζ) := by
          gcongr
          exact enorm_le_add_radialVariation ha hζ hρ0 hρ.2
      _ = ‖a w‖ₑ + ‖a 0‖ₑ + radialVariation a ζ := by ring
  · filter_upwards [ae_circleMeasure_norm_eq_one, ae_tendsto_radialLimit hp ha hfin] with ζ hζ hlim
    have hρ := tendsto_ofReal_mul_nhdsLT ζ
    have hwζ : w - ζ ≠ 0 := sub_ne_zero.2 fun h => by rw [h, hζ] at hw1; exact lt_irrefl _ hw1
    refine ((hlim.const_sub (a w)).div (hρ.const_sub w) hwζ).congr' ?_
    filter_upwards [hev] with ρ hρ
    exact (divDiff₂_mk_of_ne a (hne ρ hρ.1 ζ hζ)).symm

end Slices

/-! ### The Hardy norm of `a[z₁,z₂]` is a boundary integral -/

private theorem real_smul_prod (r : ℝ) (z : ℂ × ℂ) :
    r • z = ((r : ℂ) * z.1, (r : ℂ) * z.2) := by
  ext <;> simp

/-- The dilation `z ↦ |a[rz]|^p` is a.e. measurable on the torus. -/
private theorem aemeasurable_divDiff₂_smul {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) (p : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AEMeasurable (fun z : ℂ × ℂ => ‖divDiff₂ a (r • z)‖ₑ ^ p) torusMeasure₂ := by
  refine aemeasurable_torusMeasure₂_of_continuousOn (U := (fun z : ℂ × ℂ => r • z) ⁻¹' bidisc)
    (isOpen_ball.preimage (continuous_const_smul r)) (fun z h1 h2 => ?_) ?_
  · rw [mem_preimage, mem_ball_zero_iff, norm_smul, Prod.norm_def, h1, h2, max_self, mul_one,
      Real.norm_of_nonneg hr0]
    exact hr1
  · exact ENNReal.continuous_rpow_const.comp_continuousOn
      (((analyticOnNhd_divDiff₂ ha).continuousOn.comp (continuous_const_smul r).continuousOn
        fun z hz => hz).eNorm)

/-- The boundary difference quotient is a.e. measurable. -/
private theorem aemeasurable_boundary_quotient {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    AEMeasurable (fun ζ : ℂ × ℂ =>
      ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p) torusMeasure₂ := by
  have hR := aemeasurable_radialLimit hp ha hfin
  have h1 : AEMeasurable (fun ζ : ℂ × ℂ => radialLimit a ζ.1) torusMeasure₂ :=
    hR.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun ζ : ℂ × ℂ => radialLimit a ζ.2) torusMeasure₂ :=
    hR.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ((h1.sub h2).div (measurable_fst.sub measurable_snd).aemeasurable).eNorm.pow_const p

/-- The mixed quotient `(a(rζ₁)-a(ζ₂))/(rζ₁-ζ₂)` is a.e. measurable. -/
private theorem aemeasurable_mixed_quotient {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AEMeasurable (fun ζ : ℂ × ℂ =>
      ‖(a (r * ζ.1) - radialLimit a ζ.2) / (r * ζ.1 - ζ.2)‖ₑ ^ p) torusMeasure₂ := by
  have h1 : AEMeasurable (fun ζ : ℂ × ℂ => a (r * ζ.1)) torusMeasure₂ :=
    (aemeasurable_dilation ha.continuousOn hr0 hr1).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun ζ : ℂ × ℂ => radialLimit a ζ.2) torusMeasure₂ :=
    (aemeasurable_radialLimit hp ha hfin).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have h3 : Measurable fun ζ : ℂ × ℂ => (r : ℂ) * ζ.1 - ζ.2 :=
    (measurable_fst.const_mul (r : ℂ)).sub measurable_snd
  exact ((h1.sub h2).div h3.aemeasurable).eNorm.pow_const p

/-- Every torus mean of `|a[z₁,z₂]|^p` is at most the boundary integral. -/
private theorem lintegral_divDiff₂_smul_le {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ z, ‖divDiff₂ a (r • z)‖ₑ ^ p ∂torusMeasure₂ ≤
      ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  have h1 : ∫⁻ z, ‖divDiff₂ a (r • z)‖ₑ ^ p ∂torusMeasure₂ =
      ∫⁻ x, ∫⁻ y, ‖divDiff₂ a (r * x, r * y)‖ₑ ^ p ∂circleMeasure ∂circleMeasure := by
    have h := aemeasurable_divDiff₂_smul ha p hr0 hr1
    simp only [real_smul_prod] at h ⊢
    exact lintegral_prod _ h
  have h2 : ∫⁻ x, ∫⁻ y, ‖(a (r * x) - radialLimit a y) / (r * x - y)‖ₑ ^ p
        ∂circleMeasure ∂circleMeasure =
      ∫⁻ y, ∫⁻ x, ‖(a (r * x) - radialLimit a y) / (r * x - y)‖ₑ ^ p
        ∂circleMeasure ∂circleMeasure :=
    lintegral_lintegral_swap (aemeasurable_mixed_quotient hp ha hfin hr0 hr1)
  rw [h1, lintegral_torusMeasure₂ (aemeasurable_boundary_quotient hp ha hfin)]
  refine le_trans (lintegral_mono_ae ?_) (h2.trans_le (lintegral_mono_ae ?_))
  · filter_upwards [ae_circleMeasure_norm_eq_one] with x hx
    exact lintegral_slice_snd_le hp ha hfin (ofReal_mul_mem_unitDisc' hr0 hr1 hx) hr0 hr1
  · filter_upwards [ae_circleMeasure_norm_eq_one] with y hy
    exact lintegral_slice_fst_le hp ha hfin hy _ hr0 hr1

/-- Radial limits of `a[z₁,z₂]` at almost every point of the torus. -/
private theorem ae_tendsto_divDiff₂_smul {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∀ᵐ ζ ∂torusMeasure₂, Tendsto (fun r : ℝ => divDiff₂ a (r • ζ)) (𝓝[<] 1)
      (𝓝 ((radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2))) := by
  have hae := ae_tendsto_radialLimit hp ha hfin
  have hae₁ : ∀ᵐ ζ ∂torusMeasure₂,
      Tendsto (fun r : ℝ => a (r * ζ.1)) (𝓝[<] 1) (𝓝 (radialLimit a ζ.1)) :=
    (Measure.quasiMeasurePreserving_fst (μ := circleMeasure) (ν := circleMeasure)).ae hae
  have hae₂ : ∀ᵐ ζ ∂torusMeasure₂,
      Tendsto (fun r : ℝ => a (r * ζ.2)) (𝓝[<] 1) (𝓝 (radialLimit a ζ.2)) :=
    (Measure.quasiMeasurePreserving_snd (μ := circleMeasure) (ν := circleMeasure)).ae hae
  filter_upwards [hae₁, hae₂, ae_torusMeasure₂_ne] with ζ h1 h2 hne
  have hden := (tendsto_ofReal_mul_nhdsLT ζ.1).sub (tendsto_ofReal_mul_nhdsLT ζ.2)
  refine ((h1.sub h2).div hden (sub_ne_zero.2 hne)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hrne : (r : ℂ) * ζ.1 ≠ r * ζ.2 := fun h =>
    hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h)
  rw [real_smul_prod]
  exact (divDiff₂_mk_of_ne a hrne).symm

/-- **The Hardy norm of a divided difference as a boundary integral.** If `a' ∈ A^p(𝔻)`,
`1 ≤ p`, then `‖a[z₁,z₂]‖^p_{H^p(𝔻²)} = ∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂` in `[0,∞]`,
where `a(ζ)` is the radial limit. -/
theorem hardyNormPow₂_divDiff₂_eq_radialLimit {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    hardyNormPow₂ p (divDiff₂ a) =
      ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  refine le_antisymm (iSup₂_le fun r hr =>
    lintegral_divDiff₂_smul_le hp ha hfin hr.1.le hr.2) ?_
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hlim' : Tendsto u atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hu n).2⟩
  have hFatou : ∀ᵐ ζ ∂torusMeasure₂,
      ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p =
        liminf (fun n => ‖divDiff₂ a (u n • ζ)‖ₑ ^ p) atTop := by
    filter_upwards [ae_tendsto_divDiff₂_smul hp ha hfin] with ζ hζ
    exact (((ENNReal.continuous_rpow_const.tendsto _).comp
      (hζ.comp hlim').eNorm).liminf_eq).symm
  rw [lintegral_congr_ae hFatou]
  refine (lintegral_liminf_le' fun n =>
    aemeasurable_divDiff₂_smul ha p (hu n).1.le (hu n).2).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
  exact lintegral_le_hardyNormPow₂ (divDiff₂ a) (hu n)

/-! ### Corollary 4.3 and Douglas' formula -/

/-- **Corollary 4.3**, inequality `(eq:boundary)`: if `2 < p` and `a' ∈ A^p(𝔻)`, then
`∫_𝔻 |a'|^p dμ ≤ ∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`, where `a(ζ)` is the radial limit, which
exists for a.e. `ζ ∈ 𝕋` (`ae_tendsto_radialLimit`). -/
theorem douglas_radialLimit_le {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure ≤
      ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  have h := douglas_le hp.le ha
  rwa [bergmanNormPow, weightedDiskMeasure_two,
    hardyNormPow₂_divDiff₂_eq_radialLimit (by linarith) ha hfin] at h

/-- **Corollary 4.3**, equality in `(eq:boundary)`: if `2 < p` and `a' ∈ A^p(𝔻)`, equality holds
if and only if `a` is affine. -/
theorem douglas_radialLimit_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure =
        ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  have h := douglas_eq_iff hp ha (by rwa [bergmanNormPow, weightedDiskMeasure_two])
  rwa [bergmanNormPow, weightedDiskMeasure_two,
    hardyNormPow₂_divDiff₂_eq_radialLimit (by linarith) ha hfin] at h

/-- **Douglas' formula** for every `a` with `a' ∈ A²(𝔻)` (paper, l. 453):
`∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|² dm₂ = ∫_𝔻 |a'|² dμ`. -/
theorem douglas_formula_radialLimit {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure < ⊤) :
    ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ (2 : ℝ) ∂torusMeasure₂ =
      ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure := by
  have h := hardyNormPow₂_divDiff₂ ha
  rwa [hardyNormPow₂_divDiff₂_eq_radialLimit one_le_two ha hfin, bergmanNormPow,
    weightedDiskMeasure_two] at h

end RudinDiag
