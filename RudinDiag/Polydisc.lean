/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.MainBidisc

/-!
# Theorem 3.2: contractivity of `D_d : H^p(𝔻^d) → A^p_d(𝔻)` for `p ≥ 2`, and its extremals

The variables are restricted to the diagonal one at a time.  With `ν₁ = m` and `ν_k = μ_k`
we use the chain integrals `J_k^{(n)}(g) = ∫_{𝕋^n} ∫ |g(w,ζ)|^p dν_k(w) dm_n(ζ)` and the
merging step `J_{k+1}^{(n)}(g(w, w, ζ)) ≤ J_k^{(n+1)}(g)`.

Blueprint: `blueprint/modules/12-polydisc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The chain integrals `J_k^{(n)}(g) = ∫_{𝕋^n} ∫ |g(w,ζ)|^p dν_k(w) dm_n(ζ)`. -/
def chainIntegral (k n : ℕ) (p : ℝ) (g : ℂ × (Fin n → ℂ) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure k ∂torusMeasure n

/-- One merging step of the chain `(eq:chain)`. -/
theorem chainIntegral_merge_le {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p)
    {g : ℂ × (Fin (n + 1) → ℂ) → ℂ} (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    chainIntegral (k + 1) n p (fun x => g (x.1, Fin.cons x.1 x.2)) ≤
      chainIntegral k (n + 1) p g := by
  sorry

/-- The full restriction chain `(eq:chain)` from level `k`. -/
theorem chainIntegral_full_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p) (n : ℕ)
    {g : ℂ × (Fin n → ℂ) → ℂ} (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, fun _ => w)‖ₑ ^ p ∂chainMeasure (k + n) ≤ chainIntegral k n p g := by
  sorry

/-- Permutation invariance of the Hardy norm (the diagonal is invariant by `rfl`). -/
theorem hardyNormPow_comp_perm {d : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin d)) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => f (z ∘ σ)) = hardyNormPow d p f := by
  sorry

/-- The function `h` of the proof of Theorem 3.2, built from the variables `z₀, z₁`. -/
def hPair (q : ℝ) {n : ℕ} (f : (Fin (n + 2) → ℂ) → ℂ) (z : Fin (n + 2) → ℂ) : ℂ :=
  hq q (fun x : ℂ × ℂ => f (Fin.cons x.1 (Fin.cons x.2 (Fin.tail (Fin.tail z))))) (z 0, z 1)

theorem analyticOnNhd_hPair (q : ℝ) {n : ℕ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) :
    AnalyticOnNhd ℂ (hPair q f) (polydisc (n + 2)) := by
  sorry

/-- Zeros of `F` at which `h_q F ≠ 0` form a `μ ⊗ μ`-null set.  (On a slice where
`F(z₁,·) ≡ 0` also `∂₂F(z₁,·) ≡ 0`, so `h_q F = 0`; otherwise the zeros of the slice are
`μ`-null.)  Needed in Step B of Theorem 3.2 when `⌊p - 2⌋ = 0`, i.e. `2 < p < 3`. -/
theorem ae_hq_eq_zero_of_eq_zero (q : ℝ) {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F bidisc) :
    ∀ᵐ z ∂(diskMeasure.prod diskMeasure), F z = 0 → hq q F z = 0 := by
  sorry

/-- Steps A–B: for an extremal, `h` (built from `z₀, z₁`) vanishes identically. -/
theorem hPair_eq_zero_of_eq {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) :
    ∀ z ∈ polydisc (n + 2), hPair (p / 2) f z = 0 := by
  sorry

/-- **Theorem 3.2**, inequality `(eq:maindbound)`; valid for all `2 ≤ p`. -/
theorem polydisc_bergman_le_hardy {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    bergmanNormPow d p (diag f) ≤ hardyNormPow d p f := by
  sorry

/-- Extremals for `p > 2` have no zeros in the polydisc. -/
theorem ne_zero_of_polydisc_eq {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) (hHp : hardyNormPow d p f < ⊤)
    (heq : bergmanNormPow d p (diag f) = hardyNormPow d p f) (hne : ¬ EqOn f 0 (polydisc d)) :
    ∀ z ∈ polydisc d, f z ≠ 0 := by
  sorry

/-- **Theorem 3.2**, equality cases (`2 < p`).  The nonvanishing clause is implied by the
logarithm clause; it is kept for fidelity with the paper. -/
theorem polydisc_bergman_eq_hardy_iff {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) (hHp : hardyNormPow d p f < ⊤) :
    bergmanNormPow d p (diag f) = hardyNormPow d p f ↔
      EqOn f 0 (polydisc d) ∨
        ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧
          bergmanNormPow d 2 (iteratedDeriv (d - 1) a) < ⊤ ∧
          (∀ z ∈ polydisc d, divDiff a z ≠ 0) ∧
          ∃ ℓ : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ ℓ (polydisc d) ∧
            (∀ z ∈ polydisc d, exp (ℓ z) = divDiff a z) ∧
            ∀ z ∈ polydisc d, f z = exp (((2 / p : ℝ) : ℂ) * ℓ z) := by
  sorry

end RudinDiag
