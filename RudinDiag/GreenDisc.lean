/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Measures
import RudinDiag.Wirtinger

/-!
# Green's formulas on the unit disc (Lemmas 2.1 and 3.3)

* `green_representation` — Lemma 2.1(a), the Green representation formula
  `φ(w) = ∫_𝕋 φ P(w,·) dm + ½ ∫_𝔻 G(w,·) Δφ dμ`;
* `green_boundary` — Lemma 2.1(b), the local Douglas formula
  `∫_𝕋 φ dm = ¼ ∫_𝔻 P(w,ζ) Δ(|w-ζ|² φ(w)) dμ(w)`;
* `green_boundary_weighted` — Lemma 3.3, its weighted analogue for `k ≥ 3`;
* `green_boundary_chain` — the uniform statement for `k ≥ 2` with `ν_{k-1}`.

The proofs (blueprint) use Green's second identity on centred discs `|w| < ρ`, proved in
polar coordinates, together with explicit limits `ρ → 1⁻` and a mollification of the
logarithmic singularity.

Blueprint: `blueprint/modules/05-green-disc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian ENNReal Real

namespace RudinDiag

/-! ## The kernels -/

theorem poisson_pos {w ζ : ℂ} (hw : w ∈ unitDisc) (hζ : ‖ζ‖ = 1) : 0 < poisson w ζ := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hne : ζ - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hζ; linarith
  unfold poisson
  apply div_pos
  · nlinarith [norm_nonneg w]
  · positivity

theorem integral_poisson {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ ζ, poisson w ζ ∂circleMeasure = 1 := by
  sorry

theorem greenFn_symm (z₁ z₂ : ℂ) : greenFn z₁ z₂ = greenFn z₂ z₁ := by
  unfold greenFn
  congr 1
  rw [norm_div, norm_div, norm_sub_rev z₁ z₂]
  congr 1
  rw [← Complex.norm_conj (1 - z₁ * conj z₂)]
  simp [map_sub, mul_comm]

/-- `|1 - z₁ z̄₂|² - |z₁ - z₂|² = (1 - |z₁|²)(1 - |z₂|²)`. -/
theorem normSq_one_sub_mul_conj_sub (z₁ z₂ : ℂ) :
    ‖1 - z₁ * conj z₂‖ ^ 2 - ‖z₁ - z₂‖ ^ 2 = (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem greenFn_neg {z₁ z₂ : ℂ} (h₁ : z₁ ∈ unitDisc) (h₂ : z₂ ∈ unitDisc) (h : z₁ ≠ z₂) :
    greenFn z₁ z₂ < 0 := by
  have n₁ : ‖z₁‖ < 1 := by simpa using h₁
  have n₂ : ‖z₂‖ < 1 := by simpa using h₂
  have hpos : 0 < (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg z₁, norm_nonneg z₂]
  have key := normSq_one_sub_mul_conj_sub z₁ z₂
  have hd : 0 < ‖z₁ - z₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hlt : ‖z₁ - z₂‖ < ‖1 - z₁ * conj z₂‖ := by
    nlinarith [norm_nonneg (1 - z₁ * conj z₂)]
  unfold greenFn
  rw [norm_div]
  apply Real.log_neg (div_pos hd (hd.trans hlt))
  rw [div_lt_one (hd.trans hlt)]
  exact hlt

theorem greenFn_nonpos {z₁ z₂ : ℂ} (h₁ : z₁ ∈ unitDisc) (h₂ : z₂ ∈ unitDisc) :
    greenFn z₁ z₂ ≤ 0 := by
  rcases eq_or_ne z₁ z₂ with rfl | h
  · simp [greenFn]
  · exact (greenFn_neg h₁ h₂ h).le

/-- `P(·,ζ)` has circle means `1` on circles `|v| = ρ < 1` (mean-value property). -/
theorem circleAverage_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.circleAverage (fun v => poisson v ζ) 0 ρ = 1 := by
  sorry

theorem integrable_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Integrable (fun w => poisson w ζ) diskMeasure := by
  sorry

theorem integral_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, poisson w ζ ∂diskMeasure = 1 := by
  sorry

theorem integrable_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    Integrable (fun v => greenFn w v) diskMeasure := by
  sorry

/-! ## Tools -/

/-- Polar coordinates on a centred disc. -/
theorem integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {ρ : ℝ} :
    ∫ v in ball (0 : ℂ) ρ, f v =
      ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2) := by
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm, ht,
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
  congr 1
  ext ⟨r, θ⟩
  have hc : (Complex.polarCoord.symm (r, θ)) = circleMap 0 r θ := by
    simp [circleMap, Complex.exp_mul_I]
  have hn : ‖circleMap 0 r θ‖ = |r| := by simp
  simp only [indicator, mem_prod, mem_Ioi, mem_Ioo, mem_ball, dist_zero_right, hc, hn]
  by_cases h1 : 0 < r
  · rw [abs_of_pos h1]
    by_cases h2 : r < ρ <;> by_cases h3 : -π < θ ∧ θ < π <;> simp [h1, h2, h3]
  · simp [h1]

/-- **Lemma G**: Green's second identity on the centred disc `|v| < ρ`. -/
theorem integral_ball_green_second {A B : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hA : ContDiffOn ℝ 2 A (ball 0 ρ')) (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) :
    ∫ v in ball (0 : ℂ) ρ, (A v * Δ B v - B v * Δ A v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) := by
  sorry

/-- The approximate identity `2η/(|v-w|²+η)²`, with `η = c⁻²`, `c → ∞`. -/
theorem tendsto_integral_mollifier {ψ : ℂ → ℂ} {w : ℂ} (hw : w ∈ unitDisc)
    (hψ : ContinuousOn ψ (closedBall 0 1)) :
    Tendsto (fun c : ℝ => ∫ v in unitDisc,
        ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * ψ v)
      atTop (𝓝 (2 * π * ψ w)) := by
  sorry

/-- `Δ(|v-ζ|^{2k-2} φ) = |v-ζ|^{2k-4} W̃_k φ` (one-variable `W_k`), valid at every point. -/
theorem laplacian_norm_sub_pow_mul {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ} {ζ v : ℂ}
    (hφ : ContDiffAt ℝ 2 φ v) :
    Δ (fun x => ((‖x - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ x) v =
      ((‖v - ζ‖ ^ (2 * k - 4) : ℝ) : ℂ) *
        (4 * (((k : ℂ) - 1) ^ 2 * φ v +
          ((k : ℂ) - 1) * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
          ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)) := by
  sorry

/-! ## Green's formulas -/

/-- **Lemma 2.1(a)** (Green representation formula). -/
theorem green_representation {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {w : ℂ} (hw : w ∈ unitDisc) :
    φ w = ∫ ζ, (poisson w ζ : ℂ) * φ ζ ∂circleMeasure +
      (1 / 2 : ℂ) * ∫ v, (greenFn w v : ℂ) * Δ φ v ∂diskMeasure := by
  sorry

/-- `∫_𝔻 G(w,v) dμ(v) = (|w|²-1)/2`. -/
theorem integral_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ v, greenFn w v ∂diskMeasure = (‖w‖ ^ 2 - 1) / 2 := by
  sorry

theorem integrable_greenFn_prod :
    Integrable (fun z : ℂ × ℂ => greenFn z.1 z.2) (diskMeasure.prod diskMeasure) := by
  sorry

/-- **Lemma 2.1(b)** (local Douglas formula). -/
theorem green_boundary {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ ξ, φ ξ ∂circleMeasure =
      (1 / 4 : ℂ) * ∫ w, (poisson w ζ : ℂ) * Δ (fun v => ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * φ v) w
        ∂diskMeasure := by
  sorry

/-- **Lemma 3.3** (weighted local Douglas formula), `k ≥ 3`. -/
theorem green_boundary_weighted {k : ℕ} (hk : 3 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂weightedDiskMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  sorry

/-- Uniform version of Lemmas 2.1(b) and 3.3: for `k ≥ 2`, with `ν₁ = m` and `ν_k = μ_k`. -/
theorem green_boundary_chain {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂chainMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  sorry

end RudinDiag
