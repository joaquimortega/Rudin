/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Operators
import RudinDiag.OneVar
import RudinDiag.Basic.HolLog

/-!
# Rigidity (Lemma 2.5)

If `f` is holomorphic in `𝔻²`, `q > 1`, and `𝓛(f^q) ≡ 0` on `{f ≠ 0}` for every local branch
of `f^q`, then either `Df ≡ 0` or `f` has no zeros in `𝔻²`.  The branch condition is
equivalent to the vanishing of the analytic function `h_q f` (`Operators.lean`).

The paper's appeal to "a nontrivial analytic function in `𝔻²` has no isolated zeros" is
replaced by a minimum-modulus argument (`not_isolated_zero`).

Blueprint: `blueprint/modules/07-rigidity.md`.
-/

noncomputable section

open Complex Set Filter Topology Metric

namespace RudinDiag

/-- A holomorphic function of two variables has no isolated zeros. -/
theorem not_isolated_zero {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ × ℂ} (hz : z ∈ U) (h0 : f z = 0) :
    ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
  sorry

/-- **Lemma 2.5**, analytic form: `h_q f ≡ 0` on `𝔻²` forces `Df ≡ 0` or `f` zero-free. -/
theorem rigidity {q : ℝ} (hq1 : 1 < q) {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hh : ∀ z ∈ bidisc, hq q f z = 0) :
    (∀ w ∈ unitDisc, f (w, w) = 0) ∨ ∀ z ∈ bidisc, f z ≠ 0 := by
  sorry

/-- **Lemma 2.5**, as stated in the paper: the hypothesis is that `𝓛(F) = 0` on every open
`V ⊆ 𝔻² ∩ {f ≠ 0}` for every local branch `F = exp(q ℓ)` of `f^q` (`exp ℓ = f` on `V`). -/
theorem rigidity_of_branches {q : ℝ} (hq1 : 1 < q) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc)
    (hL : ∀ V : Set (ℂ × ℂ), IsOpen V → V ⊆ bidisc → (∀ z ∈ V, f z ≠ 0) →
      ∀ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ V → (∀ z ∈ V, exp (ℓ z) = f z) →
        ∀ z ∈ V, Lop (-1) 1 (fun x => exp (q * ℓ x)) z = 0) :
    (∀ w ∈ unitDisc, f (w, w) = 0) ∨ ∀ z ∈ bidisc, f z ≠ 0 := by
  sorry

end RudinDiag
