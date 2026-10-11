/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Basic properties of the measures `m`, `μ`, `μ_k`, `ν_k`, `m_d`

Probability, support, the link with Mathlib's `Real.circleAverage`, polar coordinates for
`μ`, rotation invariance of `m`, the splitting `m_{n+1} = m × m_n`, and the moment formula
`(eq:binom)`.

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real

namespace RudinDiag

instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  sorry

instance isProbabilityMeasure_diskMeasure : IsProbabilityMeasure diskMeasure := by
  sorry

theorem isProbabilityMeasure_weightedDiskMeasure {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (weightedDiskMeasure k) := by
  sorry

theorem isProbabilityMeasure_chainMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (chainMeasure k) := by
  sorry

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
  sorry

instance isProbabilityMeasure_torusMeasure₂ : IsProbabilityMeasure torusMeasure₂ := by
  sorry

theorem weightedDiskMeasure_two : weightedDiskMeasure 2 = diskMeasure := by
  sorry

theorem chainMeasure_one : chainMeasure 1 = circleMeasure := by
  simp [chainMeasure]

theorem chainMeasure_of_two_le {k : ℕ} (hk : 2 ≤ k) : chainMeasure k = weightedDiskMeasure k := by
  rw [chainMeasure, if_neg (by omega)]

/-- `m` is concentrated on the unit circle. -/
theorem ae_circleMeasure_norm_eq_one : ∀ᵐ ζ ∂circleMeasure, ‖ζ‖ = 1 := by
  sorry

/-- `μ_k` is concentrated on the open unit disc. -/
theorem ae_weightedDiskMeasure_mem {k : ℕ} : ∀ᵐ w ∂weightedDiskMeasure k, w ∈ unitDisc := by
  sorry

theorem ae_diskMeasure_mem : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc := by
  sorry

/-- `m_d` is concentrated on the torus `𝕋^d`. -/
theorem ae_torusMeasure_norm_eq_one (d : ℕ) : ∀ᵐ z ∂torusMeasure d, ∀ j, ‖z j‖ = 1 := by
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => circleMeasure) (i := j))
    ae_circleMeasure_norm_eq_one

theorem ae_torusMeasure₂_norm_eq_one : ∀ᵐ z ∂torusMeasure₂, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 := by
  sorry

/-- The diagonal of `𝕋²` is `m₂`-null (`m` has no atoms). -/
theorem ae_torusMeasure₂_ne : ∀ᵐ z ∂torusMeasure₂, z.1 ≠ z.2 := by
  sorry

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
  sorry

theorem aemeasurable_circleMeasure_of_continuousOn {F : ℂ → ℝ≥0∞} {U : Set ℂ} (hU : IsOpen U)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U) (hF : ContinuousOn F U) : AEMeasurable F circleMeasure := by
  sorry

theorem aemeasurable_weightedDiskMeasure_of_continuousOn {k : ℕ} {F : ℂ → ℝ≥0∞}
    (hF : ContinuousOn F unitDisc) : AEMeasurable F (weightedDiskMeasure k) := by
  sorry

/-- `m` charges every nonempty relatively open arc: positivity on open sets meeting `𝕋`. -/
theorem circleMeasure_pos_of_isOpen {U : Set ℂ} (hU : IsOpen U) (hne : ∃ z ∈ U, ‖z‖ = 1) :
    0 < circleMeasure U := by
  sorry

/-- `m_d` charges every open set meeting `𝕋^d`. -/
theorem torusMeasure_pos_of_isOpen {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hne : ∃ z ∈ U, ∀ j, ‖z j‖ = 1) : 0 < torusMeasure d U := by
  sorry

/-- `μ ⊗ μ` charges every nonempty open subset of the bidisc. -/
theorem diskMeasure_prod_pos_of_isOpen {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hsub : U ⊆ bidisc)
    (hne : U.Nonempty) : 0 < (diskMeasure.prod diskMeasure) U := by
  sorry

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
  sorry

theorem lintegral_circleMeasure {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f circleMeasure) :
    ∫⁻ ζ, f ζ ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), f (circleMap 0 1 θ) := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  rw [lintegral_smul_measure, lintegral_map' ((aemeasurable_smul_measure_iff hc).1 hf)
    (continuous_circleMap 0 1).aemeasurable, smul_eq_mul]

/-- Rotation invariance of `m`. -/
theorem circleMeasure_map_mul {c : ℂ} (hc : ‖c‖ = 1) :
    circleMeasure.map (fun ζ => c * ζ) = circleMeasure := by
  sorry

/-- Polar coordinates for `μ`: `∫_𝔻 f dμ = ∫₀¹ 2r ∫_𝕋 f(rζ) dm(ζ) dr`. -/
theorem lintegral_diskMeasure_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂diskMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ∫⁻ ζ, f (r * ζ) ∂circleMeasure := by
  sorry

theorem lintegral_weightedDiskMeasure {k : ℕ} (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f w ∂weightedDiskMeasure k =
      ∫⁻ w, ENNReal.ofReal (diskWeight k w) * f w ∂diskMeasure := by
  sorry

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
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl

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

/-- `(eq:binom)` in `ℝ≥0∞` form; the case `s = 0` gives that `μ_d` is a probability measure. -/
theorem lintegral_enorm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫⁻ w, ‖w‖ₑ ^ (2 * s) ∂weightedDiskMeasure d =
      ENNReal.ofReal (Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s)) := by
  sorry

/-- **(eq:binom)**: `∫_𝔻 |w|^{2s} dμ_d = Γ(d)Γ(1+s)/Γ(d+s)` for `s > -1`, `d ≥ 2`. -/
theorem integral_norm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫ w, ‖w‖ ^ (2 * s) ∂weightedDiskMeasure d =
      Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s) := by
  sorry

/-- The case `s = n` of `(eq:binom)`: `∫_𝔻 |w|^{2n} dμ_d = 1 / binom(n+d-1, n)`. -/
theorem integral_norm_pow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫ w, ‖w‖ ^ (2 * n) ∂weightedDiskMeasure d = 1 / ((n + d - 1).choose n : ℝ) := by
  sorry

end RudinDiag
