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

/-- Integrals against `m` are Mathlib circle averages. -/
theorem integral_circleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → E} (hf : AEStronglyMeasurable f circleMeasure) :
    ∫ ζ, f ζ ∂circleMeasure = Real.circleAverage f 0 1 := by
  sorry

theorem lintegral_circleMeasure {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ζ, f ζ ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), f (circleMap 0 1 θ) := by
  sorry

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
    (hf : Measurable f) :
    ∫⁻ z, f z ∂torusMeasure (n + 1) =
      ∫⁻ ζ, ∫⁻ w, f (Fin.cons w ζ) ∂circleMeasure ∂torusMeasure n := by
  sorry

theorem lintegral_torusMeasure₂ {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂torusMeasure₂ = ∫⁻ ζ, ∫⁻ w, f (w, ζ) ∂circleMeasure ∂circleMeasure := by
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
