/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# Basic properties of the measures `m`, `μ`, `μ_k`, `ν_k`, `m_d`

Probability, support, the link with Mathlib's `Real.circleAverage`, polar coordinates for
`μ`, rotation invariance of `m`, the splitting `m_{n+1} = m × m_n`, and the moment formula
`(eq:binom)`.

Blueprint: `blueprint/modules/01-basic.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real

namespace RudinDiag

instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  constructor
  rw [circleMeasure, smul_apply, Measure.map_apply (continuous_circleMap 0 1).measurable
    MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

instance isProbabilityMeasure_diskMeasure : IsProbabilityMeasure diskMeasure := by
  constructor
  rw [diskMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

instance isFiniteMeasure_weightedDiskMeasure (k : ℕ) :
    IsFiniteMeasure (weightedDiskMeasure k) := by
  refine isFiniteMeasure_withDensity ?_
  have hae : ∀ᵐ w ∂diskMeasure, ENNReal.ofReal (diskWeight k w) ≤ ENNReal.ofReal k := by
    have : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc := by
      rw [diskMeasure]
      exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)
    filter_upwards [this] with w hw
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖w‖ < 1 := by simpa using hw
    have h0 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 : (1 - ‖w‖ ^ 2) ^ (k - 2) ≤ 1 := pow_le_one₀ h0 (by nlinarith [norm_nonneg w])
    have h3 : 0 ≤ (1 - ‖w‖ ^ 2) ^ (k - 2) := pow_nonneg h0 _
    unfold diskWeight
    rcases Nat.lt_or_ge k 1 with hk | hk
    · interval_cases k; simp
    · have : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      nlinarith
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hae)
  simp

instance isFiniteMeasure_chainMeasure (k : ℕ) : IsFiniteMeasure (chainMeasure k) := by
  unfold chainMeasure; split_ifs <;> infer_instance

instance isProbabilityMeasure_torusMeasure (d : ℕ) : IsProbabilityMeasure (torusMeasure d) := by
  unfold torusMeasure; infer_instance

instance isProbabilityMeasure_torusMeasure₂ : IsProbabilityMeasure torusMeasure₂ := by
  unfold torusMeasure₂; infer_instance

theorem weightedDiskMeasure_two : weightedDiskMeasure 2 = diskMeasure := by
  have : (fun w => ENNReal.ofReal (diskWeight 2 w)) = 1 := by
    funext w; norm_num [diskWeight]
  rw [weightedDiskMeasure, this, withDensity_one]

theorem chainMeasure_one : chainMeasure 1 = circleMeasure := by
  simp [chainMeasure]

theorem chainMeasure_of_two_le {k : ℕ} (hk : 2 ≤ k) : chainMeasure k = weightedDiskMeasure k := by
  rw [chainMeasure, ite_eq_right (by omega)]

/-- `m` is concentrated on the unit circle. -/
theorem ae_circleMeasure_norm_eq_one : ∀ᵐ ζ ∂circleMeasure, ‖ζ‖ = 1 := by
  rw [circleMeasure]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (continuous_circleMap 0 1).aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Eventually.of_forall fun θ => by simp

/-- `m` has no atoms. -/
instance nullSingletonClass_circleMeasure : NullSingletonClass circleMeasure := by
  constructor
  intro x
  rw [circleMeasure, smul_apply, Measure.map_apply (continuous_circleMap 0 1).measurable
    (measurableSet_singleton x), Measure.restrict_apply' measurableSet_Ioc, smul_eq_mul]
  have : (circleMap 0 1 ⁻¹' {x} ∩ Ioc 0 (2 * π)).Subsingleton := by
    intro a ha b hb
    have hinj := injOn_circleMap_of_abs_sub_le (c := 0) one_ne_zero
      (a := 0) (b := 2 * π) (by simp [abs_of_pos Real.pi_pos])
    have hle : (0 : ℝ) ≤ 2 * π := by positivity
    refine hinj ?_ ?_ (ha.1.trans hb.1.symm)
    · rw [Set.uIoc_of_le hle]; exact ha.2
    · rw [Set.uIoc_of_le hle]; exact hb.2
  simp [this.measure_zero]

/-- `μ_k` is concentrated on the open unit disc. -/
theorem ae_weightedDiskMeasure_mem {k : ℕ} : ∀ᵐ w ∂weightedDiskMeasure k, w ∈ unitDisc := by
  rw [weightedDiskMeasure]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [diskMeasure]
  exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)

theorem ae_diskMeasure_mem : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc := by
  rw [diskMeasure]
  exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)

/-- `m_d` is concentrated on the torus `𝕋^d`. -/
theorem ae_torusMeasure_norm_eq_one (d : ℕ) : ∀ᵐ z ∂torusMeasure d, ∀ j, ‖z j‖ = 1 := by
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => circleMeasure) (i := j))
    ae_circleMeasure_norm_eq_one

theorem ae_torusMeasure₂_norm_eq_one : ∀ᵐ z ∂torusMeasure₂, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := circleMeasure)
    (ν := circleMeasure)).ae ae_circleMeasure_norm_eq_one
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := circleMeasure)
    (ν := circleMeasure)).ae ae_circleMeasure_norm_eq_one
  exact h1.and h2

/-- The diagonal of `𝕋²` is `m₂`-null (`m` has no atoms). -/
theorem ae_torusMeasure₂_ne : ∀ᵐ z ∂torusMeasure₂, z.1 ≠ z.2 := by
  have hs : MeasurableSet {z : ℂ × ℂ | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [torusMeasure₂, Measure.measure_prod_null hs]
  refine Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {z : ℂ × ℂ | z.1 = z.2} = {x} := by
    ext y; simp [eq_comm]
  simp [this]

/-- A function continuous on an open neighbourhood of the torus is `m_d`-a.e. measurable. -/
theorem aemeasurable_torusMeasure_of_continuousOn {d : ℕ} {F : (Fin d → ℂ) → ℝ≥0∞}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hT : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) → z ∈ U)
    (hF : ContinuousOn F U) : AEMeasurable F (torusMeasure d) := by
  have h := hF.aemeasurable (μ := torusMeasure d) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    ((ae_torusMeasure_norm_eq_one d).mono fun z hz => hT z hz)] at h

theorem aemeasurable_torusMeasure₂_of_continuousOn {F : ℂ × ℂ → ℝ≥0∞} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hT : ∀ z : ℂ × ℂ, ‖z.1‖ = 1 → ‖z.2‖ = 1 → z ∈ U) (hF : ContinuousOn F U) :
    AEMeasurable F torusMeasure₂ := by
  have h := hF.aemeasurable (μ := torusMeasure₂) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_torusMeasure₂_norm_eq_one.mono fun z hz => hT z hz.1 hz.2)] at h

theorem aemeasurable_circleMeasure_of_continuousOn {F : ℂ → ℝ≥0∞} {U : Set ℂ} (hU : IsOpen U)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U) (hF : ContinuousOn F U) : AEMeasurable F circleMeasure := by
  have h := hF.aemeasurable (μ := circleMeasure) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_circleMeasure_norm_eq_one.mono fun z hz => hT z hz)] at h

theorem aemeasurable_weightedDiskMeasure_of_continuousOn {k : ℕ} {F : ℂ → ℝ≥0∞}
    (hF : ContinuousOn F unitDisc) : AEMeasurable F (weightedDiskMeasure k) := by
  have h := hF.aemeasurable (μ := weightedDiskMeasure k) isOpen_ball.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ae_weightedDiskMeasure_mem] at h

/-- Base-point independence of the circle parametrization. -/
theorem setLIntegral_Ioc_circleMap (F : ℂ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ θ in Ioc t (t + 2 * π), F (circleMap 0 1 θ) =
      ∫⁻ θ in Ioc 0 (2 * π), F (circleMap 0 1 θ) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun θ => F (circleMap 0 1 θ)) (2 * π) :=
    fun θ => by simp [periodic_circleMap 0 1 θ]
  have h1 := AddCircle.lintegral_preimage (2 * π) t hper.lift
  have h2 := AddCircle.lintegral_preimage (2 * π) 0 hper.lift
  simp only [zero_add] at h2
  simp only [Function.Periodic.lift_coe] at h1 h2
  rw [h1, h2]

/-- Scaling of Lebesgue measure on `ℂ`. -/
theorem lintegral_comp_ofReal_mul {F : ℂ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    ∫⁻ w, F ((r : ℂ) * w) = ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ v, F v := by
  have h := Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne'
  rw [Complex.finrank_real_complex] at h
  have := lintegral_map_equiv F (MeasurableEquiv.smul₀ r hr.ne' : ℂ ≃ᵐ ℂ) (μ := volume)
  have e : (⇑(MeasurableEquiv.smul₀ r hr.ne' : ℂ ≃ᵐ ℂ)) = fun x : ℂ => r • x := by
    funext x; simp
  rw [e, h, lintegral_smul_measure] at this
  simp only [Complex.real_smul] at this
  rw [← this, abs_of_pos (by positivity), smul_eq_mul]

/-- Integrals against `m` are Mathlib circle averages. -/
theorem integral_circleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → E} (hf : AEStronglyMeasurable f circleMeasure) :
    ∫ ζ, f ζ ∂circleMeasure = Real.circleAverage f 0 1 := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  have hf' := hf.mono_ac (Measure.absolutelyContinuous_smul hc)
  rw [integral_smul_measure, integral_map (continuous_circleMap 0 1).aemeasurable hf',
    Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]

theorem lintegral_circleMeasure {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f circleMeasure) :
    ∫⁻ ζ, f ζ ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), f (circleMap 0 1 θ) := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  rw [lintegral_smul_measure, lintegral_map' ((aemeasurable_smul_measure_iff hc).1 hf)
    (continuous_circleMap 0 1).aemeasurable, smul_eq_mul]

/-- `m` charges every nonempty relatively open arc: positivity on open sets meeting `𝕋`. -/
theorem circleMeasure_pos_of_isOpen {U : Set ℂ} (hU : IsOpen U) (hne : ∃ z ∈ U, ‖z‖ = 1) :
    0 < circleMeasure U := by
  obtain ⟨z, hzU, hz⟩ := hne
  set α := arg z
  have hzα : circleMap 0 1 α = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    simpa [circleMap] using this
  have hmeas : Measurable (U.indicator (1 : ℂ → ℝ≥0∞)) :=
    measurable_one.indicator hU.measurableSet
  rw [← lintegral_indicator_one hU.measurableSet, lintegral_circleMeasure hmeas.aemeasurable,
    ← setLIntegral_Ioc_circleMap _ (α - π)]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ne_of_gt ?_)
  set V := circleMap 0 1 ⁻¹' U ∩ Ioo (α - π) (α + π)
  have hpre : MeasurableSet (circleMap 0 1 ⁻¹' U) :=
    (hU.preimage (continuous_circleMap 0 1)).measurableSet
  have hV : IsOpen V := (hU.preimage (continuous_circleMap 0 1)).inter isOpen_Ioo
  have hαV : α ∈ V := ⟨by simpa [hzα] using hzU, by constructor <;> linarith [Real.pi_pos]⟩
  have hsub : V ⊆ circleMap 0 1 ⁻¹' U ∩ Ioc (α - π) (α - π + 2 * π) := by
    rintro θ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by linarith⟩
  calc 0 < volume V := hV.measure_pos volume ⟨α, hαV⟩
    _ ≤ volume (circleMap 0 1 ⁻¹' U ∩ Ioc (α - π) (α - π + 2 * π)) := measure_mono hsub
    _ = ∫⁻ θ in Ioc (α - π) (α - π + 2 * π), U.indicator 1 (circleMap 0 1 θ) := by
      have : (fun θ => U.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ)) =
          (circleMap 0 1 ⁻¹' U).indicator 1 := by
        funext θ; exact (Set.indicator_comp_right (circleMap 0 1) (x := θ)).symm
      rw [this, lintegral_indicator_one hpre, Measure.restrict_apply hpre]

/-- `m_d` charges every open set meeting `𝕋^d`. -/
theorem torusMeasure_pos_of_isOpen {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hne : ∃ z ∈ U, ∀ j, ‖z j‖ = 1) : 0 < torusMeasure d U := by
  obtain ⟨z, hzU, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hzU
  have hpi : (Set.univ.pi fun j => ball (z j) ε) ⊆ U := by
    rw [← ball_pi z hε]; exact hball
  refine lt_of_lt_of_le ?_ (measure_mono hpi)
  rw [torusMeasure, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  exact (circleMeasure_pos_of_isOpen isOpen_ball ⟨z j, mem_ball_self hε, hz j⟩).ne'

/-- `μ ⊗ μ` charges every nonempty open subset of the bidisc. -/
theorem diskMeasure_prod_pos_of_isOpen {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hsub : U ⊆ bidisc)
    (hne : U.Nonempty) : 0 < (diskMeasure.prod diskMeasure) U := by
  obtain ⟨⟨z₁, z₂⟩, hzU⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hzU
  have hz := hsub hzU
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  rw [← ball_prod_same] at hball
  refine lt_of_lt_of_le ?_ (measure_mono hball)
  rw [Measure.prod_prod]
  have key : ∀ w ∈ unitDisc, 0 < diskMeasure (ball w ε) := by
    intro w hw
    rw [diskMeasure, smul_apply, Measure.restrict_apply measurableSet_ball, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ne_of_gt ?_)
    exact (isOpen_ball.inter isOpen_ball).measure_pos volume ⟨w, mem_ball_self hε, hw⟩
  exact ENNReal.mul_pos (key z₁ (mem_ball_zero_iff.2 hz.1)).ne'
    (key z₂ (mem_ball_zero_iff.2 hz.2)).ne'

/-- Rotation invariance of `m`. -/
theorem circleMeasure_map_mul {c : ℂ} (hc : ‖c‖ = 1) :
    circleMeasure.map (fun ζ => c * ζ) = circleMeasure := by
  set α := arg c
  have hcα : c = circleMap 0 1 α := by
    have := Complex.norm_mul_exp_arg_mul_I c
    rw [hc] at this
    simpa [circleMap] using this.symm
  have hmul : Measurable fun ζ : ℂ => c * ζ := measurable_const_mul c
  ext s hs
  rw [Measure.map_apply hmul hs, ← lintegral_indicator_one (hmul hs), ← lintegral_indicator_one hs,
    lintegral_circleMeasure ((measurable_one.indicator (hmul hs)).aemeasurable),
    lintegral_circleMeasure ((measurable_one.indicator hs).aemeasurable)]
  congr 1
  have h1 : ∀ θ, ((fun ζ => c * ζ) ⁻¹' s).indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ) =
      s.indicator 1 (circleMap 0 1 (θ + α)) := by
    intro θ
    have : c * circleMap 0 1 θ = circleMap 0 1 (θ + α) := by
      rw [hcα]
      simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [← this]
    exact Set.indicator_comp_right (fun ζ => c * ζ) (g := (1 : ℂ → ℝ≥0∞)) (x := circleMap 0 1 θ)
  have h2 : ∫⁻ θ in Ioc 0 (2 * π), s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 (θ + α)) =
      ∫⁻ θ in Ioc α (α + 2 * π), s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ) := by
    have := (measurePreserving_add_right volume α).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight α) (fun θ => s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ))
      (Ioc α (α + 2 * π))
    rw [Set.preimage_add_const_Ioc] at this
    simpa using this
  simp_rw [h1]
  rw [h2, setLIntegral_Ioc_circleMap]

/-- Mathlib's inverse polar coordinates in terms of `circleMap`. -/
private theorem polarCoord_symm_eq_mul_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 * circleMap 0 1 p.2 := by
  simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Polar coordinates for `μ`: `∫_𝔻 f dμ = ∫₀¹ 2r ∫_𝕋 f(rζ) dm(ζ) dr`. -/
theorem lintegral_diskMeasure_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂diskMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ∫⁻ ζ, f (r * ζ) ∂circleMeasure := by
  set H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 • unitDisc.indicator f
    (Complex.polarCoord.symm p)
  have hsymm : ⇑Complex.polarCoord.symm = fun p : ℝ × ℝ => (p.1 : ℂ) * circleMap 0 1 p.2 :=
    funext polarCoord_symm_eq_mul_circleMap
  have hH : Measurable H := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    refine (hf.indicator measurableSet_ball).comp ?_
    rw [hsymm]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * circleMap 0 1 p.2).measurable
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (hx.2.trans_le hx')
  have hnorm : ∀ p : ℝ × ℝ, ‖Complex.polarCoord.symm p‖ = |p.1| := fun p => by
    rw [polarCoord_symm_eq_mul_circleMap]; simp
  have hzero : ∫⁻ x in Ici (1 : ℝ), ∫⁻ y in Ioo (-π) π, H (x, y) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_).trans lintegral_zero
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    have : Complex.polarCoord.symm (x, y) ∉ unitDisc := by
      rw [mem_ball_zero_iff, hnorm, not_lt]
      exact hx.trans (le_abs_self x)
    simp only [H]
    rw [Set.indicator_of_notMem this, smul_zero]
  have hc : (ENNReal.ofReal π)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp [Real.pi_pos])
  rw [diskMeasure, lintegral_smul_measure, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable,
    ← Set.Ioo_union_Ici_eq_Ioi zero_lt_one, lintegral_union measurableSet_Ici hdisj, hzero,
    add_zero, smul_eq_mul, ← lintegral_const_mul' _ _ hc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hmeas : Measurable fun ζ : ℂ => f (r * ζ) := hf.comp (measurable_const_mul _)
  have h1 : ∫⁻ y in Ioo (-π) π, H (r, y) =
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have : Complex.polarCoord.symm (r, y) ∈ unitDisc := by
      rw [mem_ball_zero_iff, hnorm, abs_of_pos hr.1]; exact hr.2
    simp only [H]
    rw [Set.indicator_of_mem this, polarCoord_symm_eq_mul_circleMap, smul_eq_mul]
  have h2 : ∫⁻ ζ, f (r * ζ) ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ) := by
    have hcirc := setLIntegral_Ioc_circleMap (fun z => f (r * z)) (-π)
    rw [show -π + 2 * π = π by ring] at hcirc
    rw [lintegral_circleMeasure hmeas.aemeasurable, ← hcirc, setLIntegral_congr Ioo_ae_eq_Ioc]
  rw [h1, h2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.ofReal_ne_top)]
  have h22 : ENNReal.ofReal 2 * (ENNReal.ofReal 2)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ))
      = (ENNReal.ofReal 2 * (ENNReal.ofReal 2)⁻¹) * ((ENNReal.ofReal π)⁻¹ *
          (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ))) := by
        rw [h22, one_mul]
    _ = _ := by ring


theorem lintegral_weightedDiskMeasure {k : ℕ} (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f w ∂weightedDiskMeasure k =
      ∫⁻ w, ENNReal.ofReal (diskWeight k w) * f w ∂diskMeasure := by
  have hmeas : Measurable fun w => ENNReal.ofReal (diskWeight k w) :=
    ENNReal.measurable_ofReal.comp (by unfold diskWeight; fun_prop)
  rw [weightedDiskMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- The splitting `m_{n+1} ≅ m × m_n` along `Fin.cons`. -/
theorem lintegral_torusMeasure_succ {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℝ≥0∞}
    (hf : AEMeasurable f (torusMeasure (n + 1))) :
    ∫⁻ z, f z ∂torusMeasure (n + 1) =
      ∫⁻ ζ, ∫⁻ w, f (Fin.cons w ζ) ∂circleMeasure ∂torusMeasure n := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => circleMeasure) 0
  have e' := e.symm
  unfold torusMeasure at hf ⊢
  rw [← e'.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hf' : AEMeasurable (fun x => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm x))
      (circleMeasure.prod (Measure.pi fun _ : Fin n => circleMeasure)) :=
    hf.comp_quasiMeasurePreserving e'.quasiMeasurePreserving
  rw [lintegral_prod_symm _ hf']
  congr 1; ext ζ; congr 1; ext w
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem lintegral_torusMeasure₂ {f : ℂ × ℂ → ℝ≥0∞} (hf : AEMeasurable f torusMeasure₂) :
    ∫⁻ z, f z ∂torusMeasure₂ = ∫⁻ ζ, ∫⁻ w, f (w, ζ) ∂circleMeasure ∂circleMeasure :=
  lintegral_prod_symm _ hf

/-- Permutations of the coordinates preserve `m_d`. -/
theorem measurePreserving_torusMeasure_perm (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun z : Fin d → ℂ => z ∘ σ) (torusMeasure d) (torusMeasure d) := by
  have h := measurePreserving_arrowCongr' (fun _ : Fin d => circleMeasure)
    (fun _ : Fin d => circleMeasure) σ.symm (MeasurableEquiv.refl ℂ)
    (fun _ => MeasurePreserving.id _)
  unfold torusMeasure
  convert h using 1
  ext z i
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

/-- The Beta integral `∫₀¹ t^s (1-t)^n dt = Γ(s+1)Γ(n+1)/Γ(s+n+2)` in `ℝ≥0∞` form. -/
private theorem lintegral_beta {s : ℝ} (hs : -1 < s) (n : ℕ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ s * (1 - t) ^ n) =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (n + 1) / Real.Gamma (s + n + 2)) := by
  have hα : 0 < s + 1 := by linarith
  have hβ : (0 : ℝ) < n + 1 := by positivity
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  rw [ProbabilityTheory.lintegral_betaPDF] at h
  have hB := ProbabilityTheory.beta_pos hα hβ
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1) *
      t ^ (s + 1 - 1) * (1 - t) ^ ((n : ℝ) + 1 - 1)) =
      ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)) *
        ENNReal.ofReal (t ^ s * (1 - t) ^ n) := by
    intro t ht
    rw [← ENNReal.ofReal_mul (by positivity), add_sub_cancel_right, add_sub_cancel_right,
      Real.rpow_natCast, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top] at h
  have hB' : ProbabilityTheory.beta (s + 1) (n + 1) =
      Real.Gamma (s + 1) * Real.Gamma (n + 1) / Real.Gamma (s + n + 2) := by
    rw [ProbabilityTheory.beta]; congr 2; ring
  have hc0 : ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)) ≠ 0 := by simp [hB]
  rw [← hB']
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ s * (1 - t) ^ n)
      = (ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)))⁻¹ *
          (ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)) *
            ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ s * (1 - t) ^ n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h, mul_one, one_div, ENNReal.ofReal_inv_of_pos hB, inv_inv]

/-- `(eq:binom)` in `ℝ≥0∞` form; the case `s = 0` gives that `μ_d` is a probability measure. -/
theorem lintegral_enorm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫⁻ w, ‖w‖ₑ ^ (2 * s) ∂weightedDiskMeasure d =
      ENNReal.ofReal (Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s)) := by
  have hd1 : (1 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((d - 1) * (t ^ s * (1 - t) ^ (d - 2)))
  have hmeasF : Measurable fun w : ℂ => ENNReal.ofReal (diskWeight d w) * ‖w‖ₑ ^ (2 * s) :=
    (ENNReal.measurable_ofReal.comp (by unfold diskWeight; fun_prop)).mul
      (measurable_eNorm.pow_const _)
  rw [lintegral_weightedDiskMeasure, lintegral_diskMeasure_polar hmeasF]
  have h1 : ∀ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ∫⁻ ζ, ENNReal.ofReal
      (diskWeight d (r * ζ)) * ‖(r : ℂ) * ζ‖ₑ ^ (2 * s) ∂circleMeasure =
        ENNReal.ofReal |2 * r| * g (r ^ 2) := by
    intro r hr
    have hae : ∀ᵐ ζ ∂circleMeasure, ENNReal.ofReal (diskWeight d (r * ζ)) *
        ‖(r : ℂ) * ζ‖ₑ ^ (2 * s) = g (r ^ 2) := by
      filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
      have hn : ‖(r : ℂ) * ζ‖ = r := by
        rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have hw : 0 ≤ diskWeight d (r * ζ) := by
        rw [diskWeight, hn]
        have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        positivity
      rw [← ofReal_norm, hn, ENNReal.ofReal_rpow_of_pos hr.1, ← ENNReal.ofReal_mul hw,
        diskWeight, hn]
      simp only [g]
      congr 1
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]
      push_cast
      ring
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one,
      abs_of_pos (by linarith [hr.1] : (0 : ℝ) < 2 * r)]
  rw [setLIntegral_congr_fun measurableSet_Ioo h1]
  have himg : (fun r : ℝ => r ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨pow_pos hr.1 2, by nlinarith [hr.1, hr.2]⟩
    · intro ht
      refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.2 ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩
      rw [Real.sqrt_lt' one_pos]; simpa using ht.2
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioo 0 1) := fun a ha b hb h =>
    (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 h
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ => by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  rw [← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj g, himg]
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, g t = ENNReal.ofReal (d - 1) *
      ENNReal.ofReal (t ^ s * (1 - t) ^ (d - 2)) := fun t _ =>
    ENNReal.ofReal_mul (by linarith)
  rw [setLIntegral_congr_fun measurableSet_Ioo hg, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_beta hs, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  have hcast : ((d - 2 : ℕ) : ℝ) = d - 2 := by
    rw [Nat.cast_sub hd]; norm_num
  rw [hcast, show (d : ℝ) - 2 + 1 = d - 1 by ring, show s + (d - 2) + 2 = d + s by ring,
    show 1 + s = s + 1 by ring]
  have hG : Real.Gamma d = (d - 1) * Real.Gamma (d - 1) := by
    rw [← Real.Gamma_add_one (by linarith)]; ring_nf
  rw [hG]
  ring

theorem isProbabilityMeasure_weightedDiskMeasure {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (weightedDiskMeasure k) := by
  constructor
  have h := lintegral_enorm_rpow_weightedDiskMeasure hk (s := 0) (by norm_num)
  simp only [mul_zero, ENNReal.rpow_zero, lintegral_one, add_zero] at h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [h, Real.Gamma_one, mul_one, div_self (Real.Gamma_pos_of_pos hk0).ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_chainMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (chainMeasure k) := by
  rcases eq_or_lt_of_le hk with h | h
  · subst h; rw [chainMeasure_one]; infer_instance
  · rw [chainMeasure_of_two_le h]; exact isProbabilityMeasure_weightedDiskMeasure h

/-- **(eq:binom)**: `∫_𝔻 |w|^{2s} dμ_d = Γ(d)Γ(1+s)/Γ(d+s)` for `s > -1`, `d ≥ 2`. -/
theorem integral_norm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫ w, ‖w‖ ^ (2 * s) ∂weightedDiskMeasure d =
      Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpos : 0 ≤ Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s) :=
    (div_pos (mul_pos (Real.Gamma_pos_of_pos hd0) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))).le
  have hdisk : ∀ᵐ w ∂diskMeasure, w ≠ 0 := by
    rw [diskMeasure]
    exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_of_ae (Measure.ae_ne volume 0))
  have hae0 : ∀ᵐ w ∂weightedDiskMeasure d, w ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le hdisk
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => by positivity)
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable]
  have : ∫⁻ w, ENNReal.ofReal (‖w‖ ^ (2 * s)) ∂weightedDiskMeasure d =
      ∫⁻ w, ‖w‖ₑ ^ (2 * s) ∂weightedDiskMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae0] with w hw
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hw)]
  rw [this, lintegral_enorm_rpow_weightedDiskMeasure hd hs, ENNReal.toReal_ofReal hpos]

/-- The case `s = n` of `(eq:binom)`: `∫_𝔻 |w|^{2n} dμ_d = 1 / binom(n+d-1, n)`. -/
theorem integral_norm_pow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫ w, ‖w‖ ^ (2 * n) ∂weightedDiskMeasure d = 1 / ((n + d - 1).choose n : ℝ) := by
  have h := integral_norm_rpow_weightedDiskMeasure hd (s := n)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc : (fun w : ℂ => ‖w‖ ^ (2 * (n : ℝ))) = fun w => ‖w‖ ^ (2 * n) := by
    funext w
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  rw [hc] at h
  rw [h]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have e1 : Real.Gamma ((k + 1 : ℕ) : ℝ) = k.factorial := by
    rw [Nat.cast_succ]; exact Real.Gamma_nat_eq_factorial k
  have e2 : Real.Gamma (1 + n) = n.factorial := by
    rw [add_comm]; exact Real.Gamma_nat_eq_factorial n
  have e3 : Real.Gamma ((k + 1 : ℕ) + n) = (n + k).factorial := by
    rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
  have e4 : n + (k + 1) - 1 = n + k := by omega
  have e5 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
  rw [Nat.add_sub_cancel_left] at e5
  rw [e1, e2, e3, e4, ← e5]
  push_cast
  have : ((n + k).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n k)).ne'
  field_simp

end RudinDiag
