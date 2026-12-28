/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.HardyBergman
public import RudinDiag.DividedDifference
public import RudinDiag.WP6.Coefficients

/-!
# The case `p = 2` (Theorems 2.2 and 3.1)

Rudin's coefficient argument: the homogeneous expansion `f = ∑ P_n`, orthogonality of the
`P_n` on the torus and of `wⁿ` in `L²(μ_d)`, the moment formula `(eq:binom)`, and the
Cauchy–Schwarz inequality over `{|α| = n}`, whose cardinality is `binom(n+d-1, n)`.

Theorem 2.2 is deduced from the case `d = 2` of Theorem 3.1.

The norms are computed exactly, in `ℝ≥0∞`, following the route of the blueprint revision:
* `hasSum_radial`: `f(cz) = ∑ cⁿ Pₙ(z)` along complex lines (one-variable Taylor theory);
* Parseval on the circle for power series of radius `> 1`;
* Hardy side: averaging over the diagonal rotations `ζ ↦ xζ` of `𝕋^d` and Parseval in `x`
  give `∫|f(sζ)|² dm_d = ∑ s^{2n} ∫|Pₙ|² dm_d`, hence `‖f‖²_{H²} = ∑ ∫|Pₙ|² dm_d`;
* Bergman side: polar coordinates and Parseval on circles give
  `‖D_d f‖²_{A²_d} = ∑ |Pₙ(1,…,1)|² / binom(n+d-1,n)`;
* in each degree, the monomial expansion `Pₙ = ∑_{|α|=n} c_α ζ^α`, orthogonality on `𝕋^d`
  and the variance identity give `|∑ c_α|²/N ≤ ∑ |c_α|²` with equality iff `Pₙ ∈ ℂ hₙ`.

Blueprint: `blueprint/modules/09-rudin-p2.md`.
-/

public noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped ENNReal NNReal Real ComplexConjugate Nat

namespace RudinDiag

open RudinDiag.WP6

/-! ### Orthogonality and Parseval on the circle -/

/-- `∫₀^{2π} e^{-imθ} e^{inθ} dθ = 2π δ_{mn}`. -/
private theorem intervalIntegral_conj_pow_mul_pow (m n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, conj (circleMap 0 1 θ) ^ m * circleMap 0 1 θ ^ n =
      if m = n then (2 * π : ℂ) else 0 := by
  have e : ∀ θ : ℝ, conj (circleMap 0 1 θ) ^ m * circleMap 0 1 θ ^ n =
      exp (((n : ℂ) - m) * I * θ) := fun θ => by
    rw [circleMap, zero_add, ofReal_one, one_mul, ← exp_conj, map_mul, conj_ofReal, conj_I,
      ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    congr 1
    ring
  simp_rw [e]
  split_ifs with h
  · subst h
    simp
  · have hc : ((n : ℂ) - m) * I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast Ne.symm h)) I_ne_zero
    have h1 : exp (((n : ℂ) - m) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I ((n : ℤ) - m)]
      congr 1
      push_cast
      ring
    rw [integral_exp_mul_complex hc, h1]
    simp

/-- Orthogonality of the monomials in `L²(m)`. -/
private theorem integral_circleMeasure_conj_pow_mul_pow (m n : ℕ) :
    ∫ x, conj x ^ m * x ^ n ∂circleMeasure = if m = n then 1 else 0 := by
  have hc : Continuous fun x : ℂ => conj x ^ m * x ^ n :=
    (continuous_conj.pow m).mul (continuous_pow n)
  rw [integral_circleMeasure hc.aestronglyMeasurable, Real.circleAverage_def,
    intervalIntegral_conj_pow_mul_pow]
  split_ifs
  · rw [Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]
    field_simp
  · simp

/-- `m` is concentrated on the closed unit disc. -/
private theorem ae_circleMeasure_mem_closedBall_one :
    ∀ᵐ x ∂circleMeasure, x ∈ closedBall (0 : ℂ) 1 :=
  ae_circleMeasure_norm_eq_one.mono fun x hx => by simp [hx]

/-- Functions continuous on the closed disc are `m`-a.e. strongly measurable. -/
private theorem aestronglyMeasurable_circleMeasure {E : Type*} [NormedAddCommGroup E] {F : ℂ → E}
    (hF : ContinuousOn F (closedBall 0 1)) :
    AEStronglyMeasurable F circleMeasure := by
  have h := hF.aestronglyMeasurable (μ := circleMeasure) measurableSet_closedBall
  rwa [Measure.restrict_eq_self_of_ae_mem ae_circleMeasure_mem_closedBall_one] at h

/-- Termwise integration over the circle under a uniform summable bound. -/
private theorem hasSum_integral_circleMeasure {F : ℕ → ℂ → ℂ} {S : ℂ → ℂ} {u : ℕ → ℝ}
    (hu : Summable u)
    (hF : ∀ n, ContinuousOn (F n) (closedBall 0 1)) (hb : ∀ n x, ‖x‖ = 1 → ‖F n x‖ ≤ u n)
    (hS : ∀ x, ‖x‖ = 1 → HasSum (fun n => F n x) (S x)) :
    HasSum (fun n => ∫ x, F n x ∂circleMeasure) (∫ x, S x ∂circleMeasure) := by
  refine hasSum_integral_of_dominated_convergence (fun n _ => u n)
    (fun n => aestronglyMeasurable_circleMeasure (hF n))
    (fun n => ae_circleMeasure_norm_eq_one.mono fun x hx => hb n x hx)
    (Eventually.of_forall fun _ => hu) (integrable_const _)
    (ae_circleMeasure_norm_eq_one.mono fun x hx => hS x hx)

/-- **Parseval** on the circle for a power series converging on a disc of radius `R > 1`. -/
private theorem lintegral_circleMeasure_enorm_sq {g : ℂ → ℂ} {b : ℕ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : ∀ x : ℂ, ‖x‖ < R → HasSum (fun n => b n * x ^ n) (g x)) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂circleMeasure = ∑' n, ‖b n‖ₑ ^ 2 := by
  -- absolute summability of the coefficients
  have hb : Summable fun n => ‖b n‖ := by
    set x₀ : ℝ := (1 + R) / 2
    have hx₀ : 1 < x₀ := by simp only [x₀]; linarith
    have hx₀R : x₀ < R := by simp only [x₀]; linarith
    have hs := (hg x₀ (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith))
    have ht := hs.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    have hev : ∀ᶠ n in atTop, ‖b n * (x₀ : ℂ) ^ n‖ ≤ 1 :=
      ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
    refine Summable.of_norm_bounded_eventually (g := fun n => x₀⁻¹ ^ n)
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hx₀)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev] with n hn
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hn
    rw [norm_norm, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact hn
  set B := ∑' n, ‖b n‖ with hB
  set G : ℂ → ℂ := fun x => ∑' n, b n * x ^ n with hG
  have hterm : ∀ n x, ‖x‖ ≤ 1 → ‖b n * x ^ n‖ ≤ ‖b n‖ := fun n x hx => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  have hGs : ∀ x, ‖x‖ ≤ 1 → HasSum (fun n => b n * x ^ n) (G x) := fun x hx =>
    (Summable.of_norm_bounded hb fun n => hterm n x hx).hasSum
  have hGc : ContinuousOn G (closedBall 0 1) :=
    continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) hb
      fun n x hx => hterm n x (by simpa using hx)
  have hGB : ∀ x, ‖x‖ ≤ 1 → ‖G x‖ ≤ B := fun x hx =>
    (hGs x hx).norm_le_of_bounded hb.hasSum fun n => hterm n x hx
  have hgG : ∀ᵐ x ∂circleMeasure, g x = G x :=
    ae_circleMeasure_norm_eq_one.mono fun x hx => (hg x (by linarith)).unique (hGs x hx.le)
  -- `∫ x̄^m G = b m`
  have h1 : ∀ m, ∫ x, conj x ^ m * G x ∂circleMeasure = b m := by
    intro m
    have hs := hasSum_integral_circleMeasure (F := fun n x => conj x ^ m * (b n * x ^ n))
      (S := fun x => conj x ^ m * G x) hb
      (fun n =>
        ((continuous_conj.pow m).mul (continuous_const.mul (continuous_pow n))).continuousOn)
      (fun n x hx => by
        rw [norm_mul, norm_pow, Complex.norm_conj, hx, one_pow, one_mul]
        exact hterm n x hx.le)
      (fun x hx => (hGs x hx.le).mul_left _)
    have e : ∀ n, ∫ x, conj x ^ m * (b n * x ^ n) ∂circleMeasure = if n = m then b m else 0 := by
      intro n
      simp_rw [mul_left_comm (conj _ ^ m)]
      rw [integral_const_mul, integral_circleMeasure_conj_pow_mul_pow]
      by_cases h : n = m
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [e] at hs
    exact hs.unique (hasSum_ite_eq m (b m))
  -- `∫ |G|² = ∑ |b m|²`
  have h2 : HasSum (fun m => conj (b m) * b m) (∫ x, conj (G x) * G x ∂circleMeasure) := by
    have hs := hasSum_integral_circleMeasure (F := fun m x => conj (b m) * (conj x ^ m * G x))
      (S := fun x => conj (G x) * G x) (u := fun m => ‖b m‖ * B) (hb.mul_right B)
      (fun m => continuousOn_const.mul (((continuous_conj.pow m).continuousOn).mul hGc))
      (fun m x hx => by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj, hx, one_pow,
          one_mul]
        exact mul_le_mul_of_nonneg_left (hGB x hx.le) (norm_nonneg _))
      (fun x hx => by
        have := (Complex.hasSum_conj'.2 (hGs x hx.le)).mul_right (G x)
        refine this.congr_fun fun m => ?_
        simp only [map_mul, map_pow]
        ring)
    refine hs.congr_fun fun m => ?_
    rw [integral_const_mul, h1]
  have hsq : Summable fun n => ‖b n‖ ^ 2 :=
    (hb.mul_left B).of_nonneg_of_le (fun n => sq_nonneg _) fun n => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb.le_tsum n fun j _ => norm_nonneg _) (norm_nonneg _)
  have h3 : ∫ x, ‖G x‖ ^ 2 ∂circleMeasure = ∑' n, ‖b n‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ofReal_tsum]
    simp_rw [Complex.ofReal_pow, ← Complex.conj_mul']
    exact h2.tsum_eq.symm
  have hint : Integrable (fun x => ‖G x‖ ^ 2) circleMeasure := by
    refine Integrable.of_bound (aestronglyMeasurable_circleMeasure (hGc.norm.pow 2)) (B ^ 2)
      (ae_circleMeasure_norm_eq_one.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGB x hx.le) 2
  calc ∫⁻ x, ‖g x‖ₑ ^ 2 ∂circleMeasure = ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂circleMeasure := by
        refine lintegral_congr_ae (hgG.mono fun x hx => ?_)
        dsimp only
        rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∑' n, ‖b n‖ ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => sq_nonneg _), h3]
    _ = ∑' n, ‖b n‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsq]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]


/-! ### Orthogonality on the torus -/

/-- Orthogonality of the monomials `ζ^α` in `L²(m_d)`. -/
private theorem integral_torusMeasure_monomial (d : ℕ) (α β : Fin d → ℕ) :
    ∫ ζ, conj (∏ j, ζ j ^ α j) * ∏ j, ζ j ^ β j ∂torusMeasure d = if α = β then 1 else 0 := by
  have e : ∀ ζ : Fin d → ℂ, conj (∏ j, ζ j ^ α j) * ∏ j, ζ j ^ β j =
      ∏ j, (conj (ζ j) ^ α j * ζ j ^ β j) := fun ζ => by
    rw [map_prod, ← Finset.prod_mul_distrib]
    simp only [map_pow]
  simp_rw [e]
  rw [torusMeasure, integral_fintype_prod_eq_prod (fun j x => conj x ^ α j * x ^ β j)]
  simp_rw [integral_circleMeasure_conj_pow_mul_pow, Fintype.prod_boole]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (funext h1) h2
  · exact absurd (fun j => congrFun h2 j) h1
  · rfl

/-- Continuous functions are `m_d`-integrable (`m_d` is a finite measure carried by `𝕋^d`). -/
private theorem integrable_torusMeasure_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : (Fin d → ℂ) → E} (hF : Continuous F) : Integrable F (torusMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin d => isCompact_sphere (0 : ℂ) 1)
    |>.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C
    ((ae_torusMeasure_norm_eq_one d).mono fun ζ hζ => hC ζ fun j _ => ?_)
  simpa using hζ j

/-- Parseval for polynomials on the torus. -/
private theorem integral_torusMeasure_norm_sq_sum (d : ℕ) (T : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℂ) :
    ∫ ζ, ‖∑ α ∈ T, c α * ∏ j, ζ j ^ α j‖ ^ 2 ∂torusMeasure d = ∑ α ∈ T, ‖c α‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, map_mul, Finset.sum_mul_sum]
  have hint : ∀ α β : Fin d → ℕ, Integrable (fun ζ : Fin d → ℂ =>
      conj (c α) * conj (∏ j, ζ j ^ α j) * (c β * ∏ j, ζ j ^ β j)) (torusMeasure d) :=
    fun α β => integrable_torusMeasure_of_continuous (by fun_prop)
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint α β]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => hint α β]
  have e : ∀ β, ∫ ζ, conj (c α) * conj (∏ j, ζ j ^ α j) * (c β * ∏ j, ζ j ^ β j)
      ∂torusMeasure d = if α = β then conj (c α) * c α else 0 := fun β => by
    simp_rw [mul_mul_mul_comm (conj (c α)), integral_const_mul,
      integral_torusMeasure_monomial]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  simp_rw [e]
  rw [Finset.sum_ite_eq, ite_eq_left ‹_›]


/-! ### The radial expansion -/

/-- The radial expansion `f(c z) = ∑ cⁿ pₙ(z,…,z)` along complex lines through `0`, for any power
series `p` of `f` at `0`, whenever `|c| ‖z‖_∞ < 1` (no assumption `z ∈ 𝔻^d`). -/
theorem hasSum_radial {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d))
    {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r)
    {z : Fin d → ℂ} {c : ℂ} (hz : ‖c‖ * ‖z‖ < 1) :
    HasSum (fun n => c ^ n * p n (fun _ => z)) (f (c • z)) := by
  -- a radius `R > ‖c‖` with `R ‖z‖ < 1`
  obtain ⟨ε, hε, hεR⟩ := Metric.eventually_nhds_iff.1
    (((continuous_id.mul continuous_const).tendsto ‖c‖).eventually (gt_mem_nhds hz))
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖c‖ + ε / 2 := ⟨_, rfl⟩
  have hcR : ‖c‖ < R := by linarith
  have hR : R * ‖z‖ < 1 := hεR (by rw [Real.dist_eq, hRdef, abs_of_pos] <;> linarith)
  set L : ℂ →L[ℂ] (Fin d → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hL : ∀ x, L x = x • z := fun x => rfl
  have hgd : DifferentiableOn ℂ (f ∘ L) (ball 0 R) := by
    intro x hx
    have hxz : L x ∈ polydisc d := by
      rw [hL, mem_ball_zero_iff, norm_smul]
      have : ‖x‖ < R := by simpa using hx
      calc ‖x‖ * ‖z‖ ≤ R * ‖z‖ := mul_le_mul_of_nonneg_right this.le (norm_nonneg _)
        _ < 1 := hR
    exact ((hf _ hxz).differentiableAt.comp x L.differentiableAt).differentiableWithinAt
  have hT := Complex.hasSum_taylorSeries_on_ball hgd (show c ∈ ball (0 : ℂ) R by simpa using hcR)
  have hp' : HasFPowerSeriesOnBall f p (L 0) r := by rwa [map_zero]
  have hq := hp'.compContinuousLinearMap
  have hcoef : ∀ n, iteratedDeriv n (f ∘ L) 0 = n ! * p n (fun _ => z) := by
    intro n
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hq.factorial_smul (1 : ℂ) n, nsmul_eq_mul,
      FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 2
    funext l
    simp [hL]
  have := hT.congr_fun (g := fun n => c ^ n * p n (fun _ => z)) fun n => by
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [hcoef, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp
  simpa [hL] using this

/-! ### Rotations of the torus and the Hardy norm -/

/-- Rotation invariance of `m_d` along the diagonal: `ζ ↦ cζ`, `|c| = 1`. -/
private theorem torusMeasure_map_diagRotation {d : ℕ} {c : ℂ} (hc : ‖c‖ = 1) :
    (torusMeasure d).map (fun ζ => c • ζ) = torusMeasure d := by
  have hm : ∀ _ : Fin d, AEMeasurable (fun x : ℂ => c * x) circleMeasure :=
    fun _ => (measurable_const_mul c).aemeasurable
  have : ∀ _ : Fin d, SigmaFinite (circleMeasure.map fun x : ℂ => c * x) := fun _ => by
    rw [circleMeasure_map_mul hc]
    infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin d => circleMeasure) (f := fun _ x => c * x) hm
  simp only [circleMeasure_map_mul hc] at h
  exact h

/-- Integrals against `m_d` are invariant under the diagonal rotations. -/
private theorem lintegral_torusMeasure_diagRotation {d : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (F : (Fin d → ℂ) → ℝ≥0∞) :
    ∫⁻ ζ, F (c • ζ) ∂torusMeasure d = ∫⁻ ζ, F ζ ∂torusMeasure d := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  conv_rhs => rw [← torusMeasure_map_diagRotation (d := d) hc]
  have := lintegral_map_equiv F (MeasurableEquiv.smul₀ c hc0 : (Fin d → ℂ) ≃ᵐ (Fin d → ℂ))
    (μ := torusMeasure d)
  rw [MeasurableEquiv.coe_smul₀] at this
  exact this.symm

/-- The dilated torus integrals as series: `∫|f(sζ)|² dm_d = ∑ s^{2n} ∫|Pₙ|² dm_d`. -/
private theorem lintegral_torusMeasure_dilation {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ ζ, ‖f (s • ζ)‖ₑ ^ 2 ∂torusMeasure d =
      ∑' n, ‖(s : ℂ) ^ n‖ₑ ^ 2 * ∫⁻ ζ, ‖p n (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d := by
  set F : (Fin d → ℂ) → ℝ≥0∞ := fun ζ => ‖f (s • ζ)‖ₑ ^ 2 with hF
  -- averaging over the rotations `ζ ↦ xζ`
  have h1 : ∫⁻ x, ∫⁻ ζ, F (x • ζ) ∂torusMeasure d ∂circleMeasure =
      ∫⁻ ζ, F ζ ∂torusMeasure d := by
    rw [lintegral_congr_ae (ae_circleMeasure_norm_eq_one.mono fun x hx =>
      lintegral_torusMeasure_diagRotation hx F), lintegral_const, measure_univ, mul_one]
  -- measurability of `(x, ζ) ↦ F (x • ζ)`
  have hmeas : AEMeasurable (Function.uncurry fun x ζ => F (x • ζ))
      (circleMeasure.prod (torusMeasure d)) := by
    set U : Set (ℂ × (Fin d → ℂ)) := {q | s • (q.1 • q.2) ∈ polydisc d}
    have hmap : Continuous fun q : ℂ × (Fin d → ℂ) => s • (q.1 • q.2) := by fun_prop
    have hU : IsOpen U := isOpen_ball.preimage hmap
    have hcont : ContinuousOn (fun q : ℂ × (Fin d → ℂ) => f (s • (q.1 • q.2))) U :=
      hf.continuousOn.comp hmap.continuousOn fun q hq => hq
    have hae : ∀ᵐ q ∂circleMeasure.prod (torusMeasure d), q ∈ U := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := circleMeasure)
        (ν := torusMeasure d)).ae ae_circleMeasure_norm_eq_one
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := circleMeasure)
        (ν := torusMeasure d)).ae (ae_torusMeasure_norm_eq_one d)
      filter_upwards [h1, h2] with q hq1 hq2
      have hq : ‖q.2‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hq2 j).le
      simp only [U, mem_ofPred_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le, hq1,
        one_mul]
      calc s * ‖q.2‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hq hs0.le
        _ < 1 := by linarith
    have h := ((hcont.aemeasurable (μ := circleMeasure.prod (torusMeasure d))
      hU.measurableSet).eNorm.pow_const 2 :)
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
  rw [← h1, lintegral_lintegral_swap hmeas]
  -- Parseval in the rotation variable
  have hP : ∀ n, Continuous fun ζ : Fin d → ℂ => p n (fun _ => ζ) := fun n =>
    (p n).cont.comp (continuous_pi fun _ => continuous_id)
  have h2 : ∀ᵐ ζ ∂torusMeasure d, ∫⁻ x, F (x • ζ) ∂circleMeasure =
      ∑' n, ‖(s : ℂ) ^ n * p n (fun _ => ζ)‖ₑ ^ 2 := by
    filter_upwards [ae_torusMeasure_norm_eq_one d] with ζ hζ
    have hζ1 : ‖ζ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hζ j).le
    refine lintegral_circleMeasure_enorm_sq (R := s⁻¹) (one_lt_inv₀ hs0 |>.2 hs1) fun x hx => ?_
    have hc : ‖(s : ℂ) * x‖ * ‖ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      calc s * ‖x‖ * ‖ζ‖ ≤ s * ‖x‖ * 1 := by gcongr
        _ < s * s⁻¹ := by rw [mul_one]; gcongr
        _ = 1 := mul_inv_cancel₀ hs0.ne'
    have := hasSum_radial hf hp hc
    rw [mul_smul, Complex.coe_smul] at this
    exact this.congr_fun fun n => by ring
  rw [lintegral_congr_ae h2, lintegral_tsum fun n =>
    (((hP n).const_mul _).eNorm.measurable.pow_const 2).aemeasurable]
  refine tsum_congr fun n => ?_
  simp_rw [eNorm_mul, mul_pow]
  exact lintegral_const_mul _ ((hP n).eNorm.measurable.pow_const 2)

/-- `‖f‖²_{H²(𝔻^d)} = ∑ₙ ∫ |Pₙ|² dm_d`. -/
private theorem hardyNormPow_two_eq_tsum {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r) :
    hardyNormPow d 2 f = ∑' n, ∫⁻ ζ, ‖p n (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d := by
  set S : ℕ → ℝ≥0∞ := fun n => ∫⁻ ζ, ‖p n (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d
  have hH : hardyNormPow d 2 f = ⨆ s ∈ Ioo (0 : ℝ) 1, ∑' n, ‖(s : ℂ) ^ n‖ₑ ^ 2 * S n := by
    simp only [hardyNormPow, ENNReal.rpow_two]
    exact iSup_congr fun s => iSup_congr fun hs => lintegral_torusMeasure_dilation hf hp hs.1 hs.2
  rw [hH]
  apply le_antisymm
  · refine iSup₂_le fun s hs => tsum_le_tsum fun n => ?_
    have h1 : ‖(s : ℂ) ^ n‖ₑ ^ 2 ≤ 1 := by
      rw [eNorm_pow, ← pow_mul]
      refine pow_le_one₀ (by positivity) ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact ENNReal.ofReal_le_one.2 hs.2.le
    calc ‖(s : ℂ) ^ n‖ₑ ^ 2 * S n ≤ 1 * S n := mul_le_mul_left h1 _
      _ = S n := one_mul _
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have ht : Tendsto (fun s : ℝ => ∑ n ∈ Finset.range N, ‖(s : ℂ) ^ n‖ₑ ^ 2 * S n)
        (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, S n)) := by
      refine tendsto_finsetSum _ fun n _ => ?_
      have hc : Continuous fun s : ℝ => ‖(s : ℂ) ^ n‖ₑ ^ 2 := by fun_prop
      have h1 : Tendsto (fun s : ℝ => ‖(s : ℂ) ^ n‖ₑ ^ 2) (𝓝[<] 1) (𝓝 1) := by
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero) (b := S n)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact (sum_le_tsum _).trans
      (le_iSup₂ (f := fun s (_ : s ∈ Ioo (0 : ℝ) 1) => ∑' n, ‖(s : ℂ) ^ n‖ₑ ^ 2 * S n) s hs)

/-! ### The Bergman norm -/

/-- Polar coordinates for `μ_k` with the radial weight pulled out of the circle integral. -/
private theorem lintegral_weightedDiskMeasure_polar_radial (k : ℕ) {F : ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ w, F w ∂weightedDiskMeasure k = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * t) *
      (ENNReal.ofReal (diskWeight k t) * ∫⁻ ζ, F (t * ζ) ∂circleMeasure) := by
  have hW : Continuous (diskWeight k) := by unfold diskWeight; fun_prop
  have hm : Measurable fun w => ENNReal.ofReal (diskWeight k w) * F w :=
    hW.measurable.ennreal_ofReal.mul hF
  rw [lintegral_weightedDiskMeasure, lintegral_diskMeasure_polar hm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_circleMeasure_norm_eq_one.mono fun ζ hζ => ?_)
  simp only [diskWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hζ, mul_one]

/-- The Bergman norm of a power series: `‖g‖²_{A²_k} = ∑ |σₙ|² ∫|w|^{2n} dμ_k`. -/
private theorem bergmanNormPow_two_eq_tsum (k : ℕ) {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc)
    {σ : ℕ → ℂ} (hs : ∀ w ∈ unitDisc, HasSum (fun n => σ n * w ^ n) (g w)) :
    bergmanNormPow k 2 g = ∑' n, ‖σ n‖ₑ ^ 2 * ∫⁻ w, ‖w ^ n‖ₑ ^ 2 ∂weightedDiskMeasure k := by
  set G := unitDisc.indicator g
  have hGm : Measurable G := measurable_indicator_unitDisc hg
  have hm : ∀ n, Measurable fun w : ℂ => ‖σ n * w ^ n‖ₑ ^ 2 := fun n =>
    ((measurable_const.mul (measurable_id.pow_const n)).eNorm).pow_const 2
  set F₂ : ℂ → ℝ≥0∞ := fun w => ∑' n, ‖σ n * w ^ n‖ₑ ^ 2
  have hF₂m : Measurable F₂ := Measurable.tsum hm
  have e1 : bergmanNormPow k 2 g = ∫⁻ w, ‖G w‖ₑ ^ 2 ∂weightedDiskMeasure k := by
    rw [bergmanNormPow]
    refine lintegral_congr_ae (ae_weightedDiskMeasure_mem.mono fun w hw => ?_)
    simp [G, Set.indicator_of_mem hw]
  have e2 : ∫⁻ w, ‖G w‖ₑ ^ 2 ∂weightedDiskMeasure k = ∫⁻ w, F₂ w ∂weightedDiskMeasure k := by
    rw [lintegral_weightedDiskMeasure_polar_radial k (hGm.eNorm.pow_const 2),
      lintegral_weightedDiskMeasure_polar_radial k hF₂m]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hP : ∫⁻ ζ, ‖G (t * ζ)‖ₑ ^ 2 ∂circleMeasure = ∑' n, ‖σ n * (t : ℂ) ^ n‖ₑ ^ 2 := by
      refine lintegral_circleMeasure_enorm_sq (R := t⁻¹) ((one_lt_inv₀ ht.1).2 ht.2)
        fun x hx => ?_
      have htx : (t : ℂ) * x ∈ unitDisc := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        calc t * ‖x‖ < t * t⁻¹ := by gcongr; exact ht.1
          _ = 1 := mul_inv_cancel₀ ht.1.ne'
      rw [show G (t * x) = g (t * x) from Set.indicator_of_mem htx g]
      exact (hs _ htx).congr_fun fun n => by ring
    have hQ : ∫⁻ ζ, F₂ (t * ζ) ∂circleMeasure = ∑' n, ‖σ n * (t : ℂ) ^ n‖ₑ ^ 2 := by
      rw [lintegral_congr_ae (ae_circleMeasure_norm_eq_one.mono fun ζ hζ => ?_), lintegral_const,
        measure_univ, mul_one]
      have hζ' : ‖ζ‖ₑ = 1 := by rw [← ofReal_norm, hζ, ENNReal.ofReal_one]
      simp only [F₂, eNorm_mul, eNorm_pow, hζ', mul_one, mul_pow]
    rw [hP, hQ]
  rw [e1, e2, lintegral_tsum fun n => (hm n).aemeasurable]
  refine tsum_congr fun n => ?_
  simp_rw [eNorm_mul, mul_pow]
  exact lintegral_const_mul _ (((measurable_id.pow_const n).eNorm).pow_const 2)

/-- The moments `∫ |w|^{2n} dμ_d = 1/binom(n+d-1, n)` (`eq:binom`). -/
private theorem lintegral_enorm_pow_sq_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫⁻ w, ‖w ^ n‖ₑ ^ 2 ∂weightedDiskMeasure d =
      ENNReal.ofReal (1 / ((n + d - 1).choose n : ℝ)) := by
  have hint : Integrable (fun w : ℂ => ‖w‖ ^ (2 * n)) (weightedDiskMeasure d) := by
    refine Integrable.of_bound
      ((by fun_prop : Continuous fun w : ℂ => ‖w‖ ^ (2 * n)).aestronglyMeasurable) 1
      (ae_weightedDiskMeasure_mem.mono fun w hw => ?_)
    have : ‖w‖ < 1 := by simpa using hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) this.le
  rw [← integral_norm_pow_weightedDiskMeasure hd n,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => by positivity)]
  refine lintegral_congr fun w => ?_
  rw [eNorm_pow, ← pow_mul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), mul_comm]

/-- Scaling of the Bergman norm. -/
private theorem bergmanNormPow_two_const_mul (k : ℕ) (c : ℂ) (g : ℂ → ℂ) :
    bergmanNormPow k 2 (fun w => c * g w) = ‖c‖ₑ ^ 2 * bergmanNormPow k 2 g := by
  simp only [bergmanNormPow, ENNReal.rpow_two, eNorm_mul, mul_pow]
  exact lintegral_const_mul' _ _ (by simp)

/-! ### The per-degree inequality -/

/-- Parseval for polynomials on the torus, in `ℝ≥0∞`. -/
private theorem lintegral_torusMeasure_enorm_sq_sum (d : ℕ) (T : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℂ) :
    ∫⁻ ζ, ‖∑ α ∈ T, c α * ∏ j, ζ j ^ α j‖ₑ ^ 2 ∂torusMeasure d =
      ENNReal.ofReal (∑ α ∈ T, ‖c α‖ ^ 2) := by
  have hc : Continuous fun ζ : Fin d → ℂ => ‖∑ α ∈ T, c α * ∏ j, ζ j ^ α j‖ ^ 2 := by fun_prop
  rw [← integral_torusMeasure_norm_sq_sum d T c,
    ofReal_integral_eq_lintegral_ofReal (integrable_torusMeasure_of_continuous hc)
      (Eventually.of_forall fun ζ => by positivity)]
  refine lintegral_congr fun ζ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The binomial count `N = binom(n+d-1, n)` as a real number. -/
private theorem card_antidiagonalTuple_real (d n : ℕ) :
    ((Finset.Nat.antidiagonalTuple d n).card : ℝ) = ((n + d - 1).choose n : ℝ) := by
  rw [card_antidiagonalTuple]

/-- Rudin's Cauchy–Schwarz step in degree `n`: `|σ|²/N ≤ ∫|P|² dm_d`, `σ = P(1,…,1)`. -/
private theorem enorm_sq_mul_le_lintegral {d n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) :
    ‖q (fun _ => 1)‖ₑ ^ 2 * ENNReal.ofReal (1 / ((n + d - 1).choose n : ℝ)) ≤
      ∫⁻ ζ, ‖q (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d := by
  obtain ⟨c, hc⟩ := exists_monomial_expansion q
  rw [lintegral_congr fun ζ => by rw [hc ζ], lintegral_torusMeasure_enorm_sq_sum, hc 1]
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← div_eq_mul_one_div, ← card_antidiagonalTuple_real]
  exact ENNReal.ofReal_le_ofReal (norm_sum_sq_div_card_le _ c)

/-- The equality case: `P = (σ/N) hₙ`. -/
private theorem eq_completeHom_of_enorm_sq_mul_eq {d n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ)
    (h : ‖q (fun _ => 1)‖ₑ ^ 2 * ENNReal.ofReal (1 / ((n + d - 1).choose n : ℝ)) =
      ∫⁻ ζ, ‖q (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d) (ζ : Fin d → ℂ) :
    q (fun _ => ζ) = q (fun _ => 1) / ((n + d - 1).choose n : ℂ) * completeHom n ζ := by
  obtain ⟨c, hc⟩ := exists_monomial_expansion q
  rw [lintegral_congr fun ζ => by rw [hc ζ], lintegral_torusMeasure_enorm_sq_sum, hc 1] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← div_eq_mul_one_div, ← card_antidiagonalTuple_real,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
  have hmean := eq_mean_of_norm_sum_sq_div_card_eq _ c h
  rw [hc ζ, hc 1, completeHom, Finset.mul_sum]
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hmean α hα, card_antidiagonalTuple]

/-- Conversely, multiples of `hₙ` give equality, and `∫|b hₙ|² dm_d = N |b|²`. -/
private theorem enorm_sq_mul_eq_of_eq_completeHom {d n : ℕ} (hd : 1 ≤ d)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) (b : ℂ)
    (hq : ∀ ζ, q (fun _ => ζ) = b * completeHom n ζ) :
    ‖q (fun _ => 1)‖ₑ ^ 2 * ENNReal.ofReal (1 / ((n + d - 1).choose n : ℝ)) =
        ∫⁻ ζ, ‖q (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d ∧
      ∫⁻ ζ, ‖q (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d =
        ENNReal.ofReal (((n + d - 1).choose n : ℝ) * ‖b‖ ^ 2) := by
  have hN : (0 : ℝ) < ((n + d - 1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h2 : ∫⁻ ζ, ‖q (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d =
      ENNReal.ofReal (((n + d - 1).choose n : ℝ) * ‖b‖ ^ 2) := by
    rw [lintegral_congr fun ζ => by rw [hq ζ, completeHom, Finset.mul_sum],
      lintegral_torusMeasure_enorm_sq_sum, Finset.sum_const, nsmul_eq_mul,
      card_antidiagonalTuple_real]
  refine ⟨?_, h2⟩
  rw [h2, hq 1]
  have h1 : completeHom n (1 : Fin d → ℂ) = ((n + d - 1).choose n : ℂ) := by
    have := completeHom_const (d := d) n (1 : ℂ)
    rw [one_pow, mul_one] at this
    exact this
  rw [h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), norm_mul, Complex.norm_natCast]
  congr 1
  field_simp

/-! ### Theorem 3.1 -/

/-- `‖D_d f‖²_{A²_d} = ∑ₙ |Pₙ(1,…,1)|²/binom(n+d-1,n)`. -/
private theorem bergmanNormPow_diag_eq_tsum {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r) :
    bergmanNormPow d 2 (diag f) = ∑' n, ‖p n (fun _ => 1)‖ₑ ^ 2 *
      ENNReal.ofReal (1 / ((n + d - 1).choose n : ℝ)) := by
  have hconst : ∀ w ∈ unitDisc, (fun _ : Fin d => w) ∈ polydisc d := fun w hw =>
    mem_ball_zero_iff.2 ((pi_norm_lt_iff zero_lt_one).2 fun _ => by simpa using hw)
  have hg : ContinuousOn (diag f) unitDisc :=
    hf.continuousOn.comp (continuous_pi fun _ => continuous_id).continuousOn hconst
  have h1 : ‖(1 : Fin d → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have hs : ∀ w ∈ unitDisc, HasSum (fun n => p n (fun _ => 1) * w ^ n) (diag f w) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have := hasSum_radial hf hp (z := 1) (c := w)
      (by calc ‖w‖ * ‖(1 : Fin d → ℂ)‖ ≤ ‖w‖ * 1 := by gcongr
            _ < 1 := by rwa [mul_one])
    have e : w • (1 : Fin d → ℂ) = fun _ => w := by funext; simp
    rw [e] at this
    exact this.congr_fun fun n => mul_comm _ _
  rw [bergmanNormPow_two_eq_tsum d hg hs]
  simp_rw [lintegral_enorm_pow_sq_weightedDiskMeasure hd]

/-- **Theorem 3.1**, inequality. -/
theorem rudin_polydisc_le {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    bergmanNormPow d 2 (diag f) ≤ hardyNormPow d 2 f := by
  obtain ⟨p, r, hp⟩ := hf 0 (mem_ball_self one_pos)
  rw [bergmanNormPow_diag_eq_tsum hd hf hp, hardyNormPow_two_eq_tsum hf hp]
  exact tsum_le_tsum fun n => enorm_sq_mul_le_lintegral (p n)

/-- If `f = a[·]` on the polydisc, the homogeneous parts are `Pₙ = a_{n+d-1} hₙ`. -/
private theorem eq_completeHom_of_eqOn_divDiff {d : ℕ} (hd : 1 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfa : EqOn f (divDiff a) (polydisc d)) (n : ℕ)
    (ζ : Fin d → ℂ) :
    p n (fun _ => ζ) =
      iteratedDeriv (n + d - 1) a 0 / ((n + d - 1)! : ℂ) * completeHom n ζ := by
  have hε : (0 : ℝ) < 1 / (‖ζ‖ + 1) := by positivity
  have hsmall : ∀ x ∈ ball (0 : ℂ) (1 / (‖ζ‖ + 1)), ‖x‖ * ‖ζ‖ < 1 := by
    intro x hx
    have hx' : ‖x‖ < 1 / (‖ζ‖ + 1) := by simpa using hx
    rw [lt_div_iff₀ (by positivity)] at hx'
    nlinarith [norm_nonneg x]
  have h := coeff_unique hε (g := fun x => f (x • ζ)) (u := fun n => p n (fun _ => ζ))
    (v := fun n => iteratedDeriv (n + d - 1) a 0 / ((n + d - 1)! : ℂ) * completeHom n ζ)
    (fun x hx => (hasSum_radial hf hp (hsmall x hx)).congr_fun fun n => mul_comm _ _)
    (fun x hx => by
      have hxζ : x • ζ ∈ polydisc d := by
        rw [mem_ball_zero_iff, norm_smul]
        exact hsmall x hx
      rw [hfa hxζ]
      refine (hasSum_divDiff hd ha hxζ).congr_fun fun n => ?_
      rw [completeHom_smul]
      ring)
  exact congrFun h n

/-- The converse direction of Theorem 3.1 and the norm identity for divided differences. -/
private theorem bergmanNormPow_diag_eq_of_eqOn_divDiff {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfa : EqOn f (divDiff a) (polydisc d)) :
    bergmanNormPow d 2 (diag f) = hardyNormPow d 2 f := by
  obtain ⟨p, r, hp⟩ := hf 0 (mem_ball_self one_pos)
  rw [bergmanNormPow_diag_eq_tsum hd hf hp, hardyNormPow_two_eq_tsum hf hp]
  exact tsum_congr fun n => (enorm_sq_mul_eq_of_eq_completeHom (by omega) (p n) _
    (eq_completeHom_of_eqOn_divDiff (by omega) hf hp ha hfa n)).1

/-- **Theorem 3.1**, equality cases. -/
theorem rudin_polydisc_eq_iff {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) (hH2 : hardyNormPow d 2 f < ⊤) :
    bergmanNormPow d 2 (diag f) = hardyNormPow d 2 f ↔
      ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧
        bergmanNormPow d 2 (iteratedDeriv (d - 1) a) < ⊤ ∧ EqOn f (divDiff a) (polydisc d) := by
  refine ⟨fun hBH => ?_, fun ⟨a, ha, _, hfa⟩ => bergmanNormPow_diag_eq_of_eqOn_divDiff hd hf ha hfa⟩
  obtain ⟨p, r, hp⟩ := hf 0 (mem_ball_self one_pos)
  set N : ℕ → ℝ := fun n => ((n + d - 1).choose n : ℝ)
  set S : ℕ → ℝ≥0∞ := fun n => ∫⁻ ζ, ‖p n (fun _ => ζ)‖ₑ ^ 2 ∂torusMeasure d
  set T : ℕ → ℝ≥0∞ := fun n => ‖p n (fun _ => 1)‖ₑ ^ 2 * ENNReal.ofReal (1 / N n)
  have hB : bergmanNormPow d 2 (diag f) = ∑' n, T n := bergmanNormPow_diag_eq_tsum hd hf hp
  have hH : hardyNormPow d 2 f = ∑' n, S n := hardyNormPow_two_eq_tsum hf hp
  have hTS : ∀ n, T n ≤ S n := fun n => enorm_sq_mul_le_lintegral (p n)
  -- equality in every degree
  have heq : ∀ n, T n = S n := by
    by_contra hne
    obtain ⟨n, hn⟩ := not_forall.1 hne
    have hlt := ENNReal.tsum_lt_tsum (hB ▸ hBH ▸ hH ▸ hH2.ne) hTS (lt_of_le_of_ne (hTS n) hn)
    rw [← hB, ← hH, hBH] at hlt
    exact lt_irrefl _ hlt
  -- `Pₙ = bₙ hₙ`
  set b : ℕ → ℂ := fun n => p n (fun _ => 1) / ((n + d - 1).choose n : ℂ)
  have hPb : ∀ n ζ, p n (fun _ => ζ) = b n * completeHom n ζ := fun n ζ =>
    eq_completeHom_of_enorm_sq_mul_eq (p n) (heq n) ζ
  -- the `bₙ` are bounded
  set K : ℝ := (hardyNormPow d 2 f).toReal + 1
  have hb : ∀ n, ‖b n‖ ≤ K := by
    intro n
    have hS := (enorm_sq_mul_eq_of_eq_completeHom (by omega) (p n) (b n) (hPb n)).2
    have hle : S n ≤ hardyNormPow d 2 f := hH ▸ le_tsum _ n
    rw [show S n = _ from hS, ENNReal.ofReal_le_iff_le_toReal hH2.ne] at hle
    have hN : (1 : ℝ) ≤ ((n + d - 1).choose n : ℝ) := by
      exact_mod_cast (Nat.choose_pos (by omega) : 0 < (n + d - 1).choose n)
    have : ‖b n‖ ^ 2 ≤ (hardyNormPow d 2 f).toReal := by nlinarith [sq_nonneg ‖b n‖]
    simp only [K]
    nlinarith [sq_nonneg (‖b n‖ - 1)]
  have hK : 0 ≤ K := by positivity
  -- the function `a(w) = ∑ bₙ w^{n+d-1}`
  set A : ℕ → ℂ := fun m => if d - 1 ≤ m then b (m - (d - 1)) else 0
  set Pa := FormalMultilinearSeries.ofScalars ℂ A
  have hA : ∀ m, ‖A m‖ ≤ K := fun m => by
    simp only [A]
    split_ifs
    · exact hb _
    · simpa using hK
  have hrad : 1 ≤ Pa.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => Pa.le_radius_of_bound K fun m => ?_
    have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.1 ht).le
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc ‖A m‖ * (t : ℝ) ^ m ≤ K * 1 :=
          mul_le_mul (hA m) (pow_le_one₀ t.property ht1) (by positivity) hK
      _ = K := mul_one K
  have hPa : HasFPowerSeriesOnBall Pa.sum Pa 0 1 :=
    (Pa.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono one_pos hrad
  have ha : AnalyticOnNhd ℂ Pa.sum unitDisc := fun w hw =>
    hPa.analyticAt_of_mem (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hw)
  have hfa : EqOn f (divDiff Pa.sum) (polydisc d) := by
    intro z hz
    have hz1 : ‖(1 : ℂ)‖ * ‖z‖ < 1 := by simpa using hz
    have h1 := hasSum_radial hf hp hz1
    rw [one_smul] at h1
    refine h1.unique ((hasSum_divDiff_of_hasFPowerSeriesOnBall (by omega) hPa hz).congr_fun
      fun n => ?_)
    rw [one_pow, one_mul, hPb n z, FormalMultilinearSeries.coeff_ofScalars]
    simp only [A, ite_eq_left (show d - 1 ≤ n + d - 1 by omega),
      show n + d - 1 - (d - 1) = n by omega]
  refine ⟨Pa.sum, ha, ?_, hfa⟩
  -- `a^{(d-1)} = (d-1)! D_d f` on the disc
  have hdiag : EqOn (iteratedDeriv (d - 1) Pa.sum) (fun w => ((d - 1)! : ℂ) * diag f w)
      unitDisc := by
    intro w hw
    have hwz : (fun _ : Fin d => w) ∈ polydisc d :=
      mem_ball_zero_iff.2 ((pi_norm_lt_iff zero_lt_one).2 fun _ => by simpa using hw)
    have := divDiff_diag (by omega) ha hw (d := d)
    rw [← hfa hwz] at this
    have hfact : ((d - 1)! : ℂ) ≠ 0 := by exact_mod_cast (d - 1).factorial_ne_zero
    simp only [diag, this]
    field_simp
  rw [bergmanNormPow_congr hdiag, bergmanNormPow_two_const_mul, hBH]
  exact ENNReal.mul_lt_top (by simp) hH2

/-! ### Theorem 2.2 -/

/-- Transport of analyticity from the bidisc `𝔻² ⊆ ℂ × ℂ` to `polydisc 2`. -/
private theorem analyticOnNhd_comp_fin_two {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (fun z : Fin 2 → ℂ => f (z 0, z 1)) (polydisc 2) := by
  intro z hz
  set L : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).toContinuousLinearMap
  have hL : ∀ z, L z = (z 0, z 1) := fun z => rfl
  have hLz : L z ∈ bidisc := by
    have hz1 : ‖z‖ < 1 := by simpa using hz
    rw [hL, mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((norm_le_pi_norm z 0).trans_lt hz1) ((norm_le_pi_norm z 1).trans_lt hz1)
  exact (hf (L z) hLz).comp (L.analyticAt z)

/-- **Theorem 2.2** (Rudin), inequality. -/
theorem rudin_bidisc_le {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    bergmanNormPow 2 2 (diag₂ f) ≤ hardyNormPow₂ 2 f := by
  have h := rudin_polydisc_le le_rfl (analyticOnNhd_comp_fin_two hf)
  rw [hardyNormPow_fin_two] at h
  exact h

/-- **Theorem 2.2** (Rudin), equality cases. -/
theorem rudin_bidisc_eq_iff {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hH2 : hardyNormPow₂ 2 f < ⊤) :
    bergmanNormPow 2 2 (diag₂ f) = hardyNormPow₂ 2 f ↔
      ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ bergmanNormPow 2 2 (deriv a) < ⊤ ∧
        EqOn f (divDiff₂ a) bidisc := by
  have h := rudin_polydisc_eq_iff le_rfl (analyticOnNhd_comp_fin_two hf)
    (by rwa [hardyNormPow_fin_two])
  rw [hardyNormPow_fin_two] at h
  refine h.trans ⟨fun ⟨a, ha, hb, he⟩ => ⟨a, ha, by simpa [iteratedDeriv_one] using hb, ?_⟩,
    fun ⟨a, ha, hb, he⟩ => ⟨a, ha, by simpa [iteratedDeriv_one] using hb, ?_⟩⟩
  · intro w hw
    have hw' : ‖w.1‖ < 1 ∧ ‖w.2‖ < 1 := by
      have : ‖w‖ < 1 := by simpa using hw
      exact ⟨(norm_fst_le w).trans_lt this, (norm_snd_le w).trans_lt this⟩
    have hz : ![w.1, w.2] ∈ polydisc 2 := by
      refine mem_ball_zero_iff.2 ((pi_norm_lt_iff zero_lt_one).2 fun j => ?_)
      fin_cases j
      · simpa using hw'.1
      · simpa using hw'.2
    have := he hz
    rw [divDiff_fin_two ha hz] at this
    simpa using this
  · intro z hz
    rw [divDiff_fin_two ha hz]
    have hz1 : ‖z‖ < 1 := by simpa using hz
    exact he (mem_ball_zero_iff.2 (by
      rw [Prod.norm_def]
      exact max_lt ((norm_le_pi_norm z 0).trans_lt hz1) ((norm_le_pi_norm z 1).trans_lt hz1)))

/-- The norm identity for divided differences: `‖a[z₁,z₂]‖²_{H²} = ‖a'‖²_{A²}`. -/
theorem hardyNormPow₂_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    hardyNormPow₂ 2 (divDiff₂ a) = bergmanNormPow 2 2 (deriv a) := by
  calc hardyNormPow₂ 2 (divDiff₂ a)
      = hardyNormPow 2 2 (fun z => divDiff₂ a (z 0, z 1)) := (hardyNormPow_fin_two 2 _).symm
    _ = hardyNormPow 2 2 (divDiff a) :=
        hardyNormPow_congr fun z hz => (divDiff_fin_two ha hz).symm
    _ = bergmanNormPow 2 2 (diag (divDiff a)) :=
        (bergmanNormPow_diag_eq_of_eqOn_divDiff le_rfl (analyticOnNhd_divDiff ha) ha
          fun _ _ => rfl).symm
    _ = bergmanNormPow 2 2 (deriv a) := bergmanNormPow_congr fun w hw => by
        rw [diag, divDiff_diag (d := 2) (by norm_num) ha hw]
        simp [iteratedDeriv_one]

/-- The norm identity for divided differences of order `d-1`:
`‖a[z₁,…,z_d]‖²_{H²(𝔻^d)} = ‖D_d(a[·])‖²_{A²_d} = ‖a^{(d-1)}/(d-1)!‖²_{A²_d}`. -/
theorem hardyNormPow_divDiff {d : ℕ} (hd : 2 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    hardyNormPow d 2 (divDiff (d := d) a) = bergmanNormPow d 2 (diag (divDiff (d := d) a)) :=
  (bergmanNormPow_diag_eq_of_eqOn_divDiff hd (analyticOnNhd_divDiff ha) ha fun _ _ => rfl).symm

end RudinDiag
