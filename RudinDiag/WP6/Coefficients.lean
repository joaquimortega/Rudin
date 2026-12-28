/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.DividedDifference

/-!
# Coefficient tools for the case `p = 2`

Helpers for `RudinDiag.RudinPolydisc` that only use Mathlib:
* uniqueness of the coefficients of a one-variable power series;
* the expansion `q(ζ,…,ζ) = ∑_{|α| = n} c_α ζ^α` of the diagonal of a multilinear map;
* homogeneity of `h_n`;
* the variance identity `∑ |c_α - b|² = ∑ |c_α|² - |∑ c_α|²/N`, `b = (∑ c_α)/N`, which is the
  Cauchy–Schwarz step of Theorem 3.1 together with its equality case.

All declarations live in the namespace `RudinDiag.WP6`, so that they cannot clash with
declarations of the modules that import `RudinDiag.RudinPolydisc`.

Blueprint: `blueprint/modules/09-rudin-p2.md`.
-/

@[expose] public noncomputable section

open Complex Set Filter Topology Metric
open scoped BigOperators Nat NNReal ENNReal

namespace RudinDiag.WP6

/-! ### One-variable power series -/

/-- A function given by a power series on a disc has that power series. -/
theorem hasFPowerSeriesOnBall_ofScalars_of_hasSum {g : ℂ → ℂ} {b : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ ball (0 : ℂ) ε, HasSum (fun n => b n * x ^ n) (g x)) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 (ENNReal.ofReal ε) where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    have hs' : (s : ℝ) < ε := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hε] at hs
    have hsum := (h s (by simpa [abs_of_nonneg s.property] using hs')).summable
    refine (FormalMultilinearSeries.ofScalars ℂ b).le_radius_of_tendsto (l := 0) ?_
    have := hsum.tendsto_atTop_zero.norm
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using this
  r_pos := ENNReal.ofReal_pos.2 hε
  hasSum := fun {y} hy => by
    rw [Metric.eball_ofReal] at hy
    rw [zero_add]
    refine (h y hy).congr_fun fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Uniqueness of the coefficients of a one-variable power series. -/
theorem coeff_unique {g : ℂ → ℂ} {u v : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ x ∈ ball (0 : ℂ) ε, HasSum (fun n => u n * x ^ n) (g x))
    (hv : ∀ x ∈ ball (0 : ℂ) ε, HasSum (fun n => v n * x ^ n) (g x)) : u = v := by
  have hv' := (hasFPowerSeriesOnBall_ofScalars_of_hasSum hε hv).hasFPowerSeriesAt
  have h := (hasFPowerSeriesOnBall_ofScalars_of_hasSum hε hu).hasFPowerSeriesAt
    |>.eq_formalMultilinearSeries hv'
  funext n
  have := congrArg (fun P => FormalMultilinearSeries.coeff P n) h
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

/-! ### Monomial expansion -/

/-- The counting function `α(i)_j = #{l | i l = j}` of `i : Fin n → Fin d`. -/
def countTuple {d n : ℕ} (i : Fin n → Fin d) : Fin d → ℕ :=
  fun j => (Finset.univ.filter fun l => i l = j).card

/-- `|α(i)| = n`. -/
theorem countTuple_mem {d n : ℕ} (i : Fin n → Fin d) :
    countTuple i ∈ Finset.Nat.antidiagonalTuple d n := by
  rw [Finset.Nat.mem_antidiagonalTuple]
  unfold countTuple
  rw [← Finset.card_eq_sum_card_fiberwise (fun l _ => Finset.mem_univ (i l)), Finset.card_univ,
    Fintype.card_fin]

/-- `∏ₗ z_{i(l)} = z^{α(i)}`. -/
theorem prod_comp_eq_prod_pow_countTuple {d n : ℕ} (i : Fin n → Fin d) (z : Fin d → ℂ) :
    ∏ l, z (i l) = ∏ j, z j ^ countTuple i j := by
  rw [← Finset.prod_fiberwise' Finset.univ i z]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_const, countTuple]

/-- The diagonal of a multilinear map on `(ℂ^d)^n` is a homogeneous polynomial of degree `n`:
`q(ζ,…,ζ) = ∑_{|α| = n} c_α ζ^α`. -/
theorem exists_monomial_expansion {d n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) :
    ∃ c : (Fin d → ℕ) → ℂ, ∀ ζ : Fin d → ℂ,
      q (fun _ => ζ) = ∑ α ∈ Finset.Nat.antidiagonalTuple d n, c α * ∏ j, ζ j ^ α j := by
  classical
  refine ⟨fun α => ∑ i ∈ Finset.univ.filter (fun i : Fin n → Fin d => countTuple i = α),
    q fun l => Pi.single (i l) 1, fun ζ => ?_⟩
  have hζ : ζ = ∑ j, ζ j • Pi.single (M := fun _ => ℂ) j 1 := pi_eq_sum_univ' ζ
  have e1 : q (fun _ => ζ) =
      ∑ i : Fin n → Fin d, (∏ l, ζ (i l)) * q fun l => Pi.single (i l) 1 := by
    conv_lhs => rw [hζ]
    rw [q.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [q.map_smul_univ (fun l => ζ (i l)) fun l => Pi.single (i l) 1, smul_eq_mul]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := countTuple)
    (t := Finset.Nat.antidiagonalTuple d n) fun i _ => countTuple_mem i]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2.symm, prod_comp_eq_prod_pow_countTuple, mul_comm]

/-- Homogeneity `h_n(λz) = λⁿ h_n(z)`. -/
theorem completeHom_smul {d : ℕ} (n : ℕ) (c : ℂ) (z : Fin d → ℂ) :
    completeHom n (c • z) = c ^ n * completeHom n z := by
  rw [completeHom, completeHom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.1 hα]

/-! ### The variance identity -/

/-- `∑ |c_α - b|² = ∑ |c_α|² - |∑ c_α|²/N` with `b = (∑ c_α)/N`, `N = #T`. -/
theorem sum_norm_sub_sq {ι : Type*} (T : Finset ι) (c : ι → ℂ) (hT : T.Nonempty) :
    ∑ α ∈ T, ‖c α - (∑ β ∈ T, c β) / T.card‖ ^ 2 =
      ∑ α ∈ T, ‖c α‖ ^ 2 - ‖∑ β ∈ T, c β‖ ^ 2 / T.card := by
  set σ := ∑ β ∈ T, c β
  set N : ℝ := (T.card : ℝ)
  have hN : (0 : ℝ) < N := by simpa [N] using hT.card_pos
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp_rw [Complex.sq_norm, Complex.normSq_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul]
  have hb : ((σ * (starRingEnd ℂ) (σ / (T.card : ℂ))).re) = Complex.normSq σ / N := by
    rw [map_div₀, Complex.conj_natCast, ← mul_div_assoc, Complex.mul_conj,
      show ((T.card : ℂ)) = ((N : ℝ) : ℂ) by simp [N], ← Complex.ofReal_div, Complex.ofReal_re]
  rw [Complex.normSq_div, hb,
    show Complex.normSq (T.card : ℂ) = N ^ 2 by simp [N, Complex.normSq_natCast, sq]]
  field_simp
  ring

/-- Cauchy–Schwarz: `|∑ c_α|² ≤ N ∑ |c_α|²`. -/
theorem norm_sum_sq_div_card_le {ι : Type*} (T : Finset ι) (c : ι → ℂ) :
    ‖∑ β ∈ T, c β‖ ^ 2 / T.card ≤ ∑ α ∈ T, ‖c α‖ ^ 2 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  · have h := sum_norm_sub_sq T c hT
    have h0 : 0 ≤ ∑ α ∈ T, ‖c α - (∑ β ∈ T, c β) / T.card‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

/-- The equality case of Cauchy–Schwarz: all `c_α` are equal to their mean. -/
theorem eq_mean_of_norm_sum_sq_div_card_eq {ι : Type*} (T : Finset ι) (c : ι → ℂ)
    (h : ‖∑ β ∈ T, c β‖ ^ 2 / T.card = ∑ α ∈ T, ‖c α‖ ^ 2) :
    ∀ α ∈ T, c α = (∑ β ∈ T, c β) / T.card := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  · have h' := sum_norm_sub_sq T c hT
    rw [← h, sub_self] at h'
    intro α hα
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h' α hα
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
    exact this

end RudinDiag.WP6
