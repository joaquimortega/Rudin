/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Divided differences

Properties of `a[z₁,…,z_d]` (`eq:dd`): agreement with `(a(z₁)-a(z₂))/(z₁-z₂)` for `d = 2`,
the diagonal value `a^{(d-1)}/(d-1)!`, the divided differences of monomials
(complete homogeneous symmetric polynomials), analyticity of `a[z₁,z₂]` on the bidisc, and
`D* a' = a[z₁,z₂]`.

Blueprint: `blueprint/modules/08-divided-differences.md`.
-/

noncomputable section

open Complex Set Filter Topology Metric
open scoped BigOperators Nat

namespace RudinDiag

/-- The complete homogeneous symmetric polynomial `h_n(z) = ∑_{|α| = n} z^α`. -/
def completeHom {d : ℕ} (n : ℕ) (z : Fin d → ℂ) : ℂ :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple d n, ∏ j, z j ^ α j

/-- Stars and bars: `#{α ∈ ℕ^d : |α| = n} = binom(n+d-1, n)`. -/
theorem card_antidiagonalTuple (d n : ℕ) :
    (Finset.Nat.antidiagonalTuple d n).card = (n + d - 1).choose n := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin d))) n
  rw [Finset.finsuppAntidiag, Finset.card_map, Finset.card_attach,
    Finset.piAntidiag_univ_fin_eq_antidiagonalTuple] at h
  rw [h, Finset.card_univ, Fintype.card_fin, add_comm]

/-- The recursion `h_n(z₀, z') = ∑_{k ≤ n} z₀^k h_{n-k}(z')`. -/
theorem completeHom_cons {d : ℕ} (n : ℕ) (z₀ : ℂ) (z : Fin d → ℂ) :
    completeHom n (Fin.cons z₀ z : Fin (d + 1) → ℂ) =
      ∑ k ∈ Finset.range (n + 1), z₀ ^ k * completeHom (n - k) z := by
  sorry

/-- `h_n(w,…,w) = binom(n+d-1, n) wⁿ`. -/
theorem completeHom_const {d : ℕ} (n : ℕ) (w : ℂ) :
    completeHom n (fun _ : Fin d => w) = ((n + d - 1).choose n : ℂ) * w ^ n := by
  sorry

/-- The expansion `a[z] = ∑ₙ a_{n+d-1} hₙ(z)`, where `a_m = a^{(m)}(0)/m!` are the Taylor
coefficients of `a` at `0`. -/
theorem hasSum_divDiff {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => iteratedDeriv (n + d - 1) a 0 / ((n + d - 1)! : ℂ) * completeHom n z)
      (divDiff a z) := by
  sorry

/-- The expansion for an arbitrary power series of `a` at `0` with radius `≥ 1`. -/
theorem hasSum_divDiff_of_hasFPowerSeriesOnBall {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ}
    {P : FormalMultilinearSeries ℂ ℂ ℂ} (ha : HasFPowerSeriesOnBall a P 0 1)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => P.coeff (n + d - 1) * completeHom n z) (divDiff a z) := by
  sorry

/-- `a[z₁,…,z_d]` is holomorphic on the polydisc (paper, l. 253). -/
theorem analyticOnNhd_divDiff {d : ℕ} {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff (d := d) a) (polydisc d) := by
  sorry

/-- For `d = 2` the contour definition agrees with the difference quotient. -/
theorem divDiff_fin_two {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : Fin 2 → ℂ}
    (hz : z ∈ polydisc 2) : divDiff a z = divDiff₂ a (z 0, z 1) := by
  sorry

/-- `a[w,…,w] = a^{(d-1)}(w)/(d-1)!`. -/
theorem divDiff_diag {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {w : ℂ} (hw : w ∈ unitDisc) :
    divDiff a (fun _ : Fin d => w) = iteratedDeriv (d - 1) a w / ((d - 1)! : ℂ) := by
  sorry

/-- The divided difference of the monomial `w^{n+d-1}` is `h_n`. -/
theorem divDiff_monomial {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    divDiff (fun w => w ^ (n + d - 1)) z = completeHom n z := by
  sorry

/-- Divided differences are symmetric. -/
theorem divDiff_perm {d : ℕ} (a : ℂ → ℂ) (σ : Equiv.Perm (Fin d)) (z : Fin d → ℂ) :
    divDiff a (z ∘ σ) = divDiff a z := by
  sorry

/-- `a[z₁,z₂]` is holomorphic on the bidisc. -/
theorem analyticOnNhd_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff₂ a) bidisc := by
  sorry

/-- `(z₁ - z₂) a[z₁,z₂] = a(z₁) - a(z₂)`. -/
theorem sub_mul_divDiff₂ (a : ℂ → ℂ) (z : ℂ × ℂ) :
    (z.1 - z.2) * divDiff₂ a z = a z.1 - a z.2 := by
  simpa [divDiff₂, smul_eq_mul] using sub_smul_dslope a z.2 z.1

theorem divDiff₂_diag (a : ℂ → ℂ) (w : ℂ) : divDiff₂ a (w, w) = deriv a w := by
  simp [divDiff₂]

/-- `D* a' = a[z₁,z₂]` on the bidisc (`eq:adjoint`). -/
theorem diagAdjoint_deriv {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : diagAdjoint (deriv a) z = divDiff₂ a z := by
  sorry

/-- `D D* g = g`. -/
theorem diagAdjoint_diag (g : ℂ → ℂ) (w : ℂ) : diagAdjoint g (w, w) = g w := by
  sorry

end RudinDiag
