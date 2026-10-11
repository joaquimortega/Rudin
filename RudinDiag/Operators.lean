/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Wirtinger

/-!
# The operators `𝓛`, `𝓛̄`, `𝒬` and their weighted versions

For constants `c₁ c₂ : ℂ` we consider
`𝓛_{c₁,c₂} u = (z₁ - z₂) ∂₁∂₂u + c₁ ∂₁u + c₂ ∂₂u`,
`𝓛̄_{c₁,c₂} u = (z̄₁ - z̄₂) ∂̄₁∂̄₂u + c̄₁ ∂̄₁u + c̄₂ ∂̄₂u`, and `𝒬 = 𝓛 𝓛̄`.

* `𝓛 = 𝓛_{-1,1}` is the paper's `𝓛u = ∂₁∂₂((z₁-z₂)u)` (`Lop_eq_paper`);
* `𝓛_k = 𝓛_{-1,k-1}` is the paper's `(eq:Lkdef)` (`Lop_weighted_eq_paper`);
* `𝒬 = 𝒬_{-1,1}`, `𝒬_k = 𝒬_{-1,k-1}`.

Blueprint: `blueprint/modules/03-operators.md`.
-/

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian

namespace RudinDiag

/-- `𝓛_{c₁,c₂} u = (z₁ - z₂) ∂₁∂₂u + c₁ ∂₁u + c₂ ∂₂u`. -/
def Lop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (z.1 - z.2) * d₁ (d₂ u) z + c₁ * d₁ u z + c₂ * d₂ u z

/-- `𝓛̄_{c₁,c₂} u = (z̄₁ - z̄₂) ∂̄₁∂̄₂u + c̄₁ ∂̄₁u + c̄₂ ∂̄₂u`. -/
def LbarOp (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  conj (z.1 - z.2) * d₁b (d₂b u) z + conj c₁ * d₁b u z + conj c₂ * d₂b u z

/-- `𝒬_{c₁,c₂} = 𝓛_{c₁,c₂} 𝓛̄_{c₁,c₂}`. -/
def Qop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  Lop c₁ c₂ (LbarOp c₁ c₂ u)

/-- The weight index of `𝓛_k`: the constants are `c₁ = -1`, `c₂ = k - 1`. -/
abbrev weightConst (k : ℕ) : ℂ := (k : ℂ) - 1

/-- The paper's `𝓛 u = ∂₁∂₂((z₁-z₂)u)`, for `u` of class `C²` near `z`. -/
theorem Lop_eq_paper {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Lop (-1) 1 u z = d₁ (d₂ fun x => (x.1 - x.2) * u x) z := by
  sorry

/-- The paper's `(eq:Lkdef)` off the diagonal:
`𝓛_k u = ∂₂((z₁-z₂)^{2-k} ∂₁((z₁-z₂)^{k-1} u))`. -/
theorem Lop_weighted_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hz : z.1 ≠ z.2) :
    Lop (-1) (weightConst k) u z =
      d₂ (fun x => (x.1 - x.2) ^ (2 - (k : ℤ)) *
        d₁ (fun y => (y.1 - y.2) ^ (k - 1) * u y) x) z := by
  sorry

/-- `𝓛` and `𝓛̄` commute on `C⁴` functions, so `𝒬 = 𝓛𝓛̄ = 𝓛̄𝓛`. -/
theorem Qop_eq_Lbar_L (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    Qop c₁ c₂ u z = LbarOp c₁ c₂ (Lop c₁ c₂ u) z := by
  sorry

/-- The regular function `W_k u = |z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u)`, written without
negative powers:
`W_k u = 4((k-1)² u + (k-1)((z̄₁-z̄₂) ∂̄₁u + (z₁-z₂) ∂₁u) + |z₁-z₂|² ∂₁∂̄₁u)`. -/
def Wk (k : ℕ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  4 * (((k : ℂ) - 1) ^ 2 * u z +
    ((k : ℂ) - 1) * (conj (z.1 - z.2) * d₁b u z + (z.1 - z.2) * d₁ u z) +
    ((‖z.1 - z.2‖ ^ 2 : ℝ) : ℂ) * d₁ (d₁b u) z)

/-- `W_k u` agrees with `|z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u)` off the diagonal. -/
theorem Wk_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hz : z.1 ≠ z.2) :
    Wk k u z = ((‖z.1 - z.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
      lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z := by
  sorry

/-- The form of `Wk_eq_paper` used in the proof of Lemma 3.4, valid everywhere:
`Δ₁(|z₁-z₂|^{2k-2} u) = |z₁-z₂|^{2k-4} W_k u`. -/
theorem lap₁_normPow_mul_eq {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z =
      ((‖z.1 - z.2‖ ^ (2 * k - 4) : ℝ) : ℂ) * Wk k u z := by
  sorry

/-- For `k = 2`: `W₂ u = Δ₁(|z₁-z₂|² u)` everywhere. -/
theorem Wk_two_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Wk 2 u z = lap₁ (fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) z := by
  sorry

/-- On the diagonal, `W_k u(w,w) = 4(k-1)² u(w,w)`. -/
theorem Wk_diag (k : ℕ) (u : ℂ × ℂ → ℂ) (w : ℂ) :
    Wk k u (w, w) = 4 * ((k : ℂ) - 1) ^ 2 * u (w, w) := by
  sorry

/-- `16 𝒬_k u = Δ₂ W_k u` everywhere, for `u` of class `C⁴` near `z`. -/
theorem sixteen_Qop_eq_lap₂_Wk {k : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 4 u z) :
    16 * Qop (-1) (weightConst k) u z = lap₂ (Wk k u) z := by
  sorry

/-- The paper's identity `16 𝒬_k u = Δ₂(|z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u))`, off the
diagonal. -/
theorem sixteen_Qop_weighted_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 4 u z) (hz : z.1 ≠ z.2) :
    16 * Qop (-1) (weightConst k) u z =
      lap₂ (fun x => ((‖x.1 - x.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
        lap₁ (fun y => ((‖y.1 - y.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u y) x) z := by
  sorry

/-- The identity `16 𝒬u = Δ₁Δ₂(|z₁-z₂|² u)` from the introduction. -/
theorem sixteen_Qop_eq_lap_lap {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    16 * Qop (-1) 1 u z = lap₁ (lap₂ fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) z := by
  sorry

/-- `𝓛̄ v = conj (𝓛 (conj v))`, with no hypotheses. -/
theorem LbarOp_eq_conj_Lop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    LbarOp c₁ c₂ u z = conj (Lop c₁ c₂ (fun x => conj (u x)) z) := by
  sorry

/-- For real-valued `u`, `𝒬u = 𝓛(conj (𝓛u))`. -/
theorem Qop_eq_Lop_conj_Lop_of_real (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} (hu : ∀ x, conj (u x) = u x)
    (z : ℂ × ℂ) : Qop c₁ c₂ u z = Lop c₁ c₂ (fun x => conj (Lop c₁ c₂ u x)) z := by
  sorry

/-- `𝓛` only depends on the germ. -/
theorem Lop_congr {c₁ c₂ : ℂ} {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    Lop c₁ c₂ u z = Lop c₁ c₂ v z := by
  sorry

/-- `𝓛_{c₁,c₂} f` is holomorphic where `f` is. -/
theorem analyticOnNhd_Lop (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (Lop c₁ c₂ f) U := by
  sorry

theorem contDiffAt_Wk (k : ℕ) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ (n + 2) u z) : ContDiffAt ℝ n (Wk k u) z := by
  sorry

theorem continuousAt_Qop (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    ContinuousAt (Qop c₁ c₂ u) z := by
  sorry

/-- `𝒬|f|² = |𝓛f|²` for holomorphic `f`. -/
theorem Qop_normSq {c₁ c₂ : ℂ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Qop c₁ c₂ (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) z = ((‖Lop c₁ c₂ f z‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- Dilations: `𝓛(f_r)(z) = r (𝓛f)(r z)` for the dilation `f_r(z) = f(r z)`. -/
theorem Lop_dilation {c₁ c₂ : ℂ} {f : ℂ × ℂ → ℂ} {r : ℝ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f (r • z)) :
    Lop c₁ c₂ (fun x => f (r • x)) z = r * Lop c₁ c₂ f (r • z) := by
  sorry

/-! ## The function `h_q` -/

/-- `h_q f = f · 𝓛f + (q-1)(z₁-z₂) ∂₁f ∂₂f` (for holomorphic `f` this is analytic, and
`𝓛(f^q) = q f^{q-2} h_q f` on `{f ≠ 0}`). -/
def hq (q : ℝ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  f z * Lop (-1) 1 f z + ((q : ℂ) - 1) * (z.1 - z.2) * d₁ f z * d₂ f z

/-- `h_q f` is analytic where `f` is. -/
theorem analyticOnNhd_hq {q : ℝ} {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (hq q f) U := by
  sorry

/-- Explicit form of `h_q f` through complex derivatives (gives the joint analyticity of
parametric versions, as needed for Theorem 3.2). -/
theorem hq_eq_fderiv {q : ℝ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    hq q f z = f z * ((z.1 - z.2) * fderiv ℂ (fun x => fderiv ℂ f x (0, 1)) z (1, 0)
        - fderiv ℂ f z (1, 0) + fderiv ℂ f z (0, 1)) +
      ((q : ℂ) - 1) * (z.1 - z.2) * fderiv ℂ f z (1, 0) * fderiv ℂ f z (0, 1) := by
  sorry

/-- For an analytic logarithm `ℓ` of `f` on an open set `V`, `exp(qℓ)` is a branch of `f^q` and
`𝓛(exp(qℓ)) = q exp((q-2)ℓ) h_q f` on `V`. -/
theorem Lop_exp_mul_log {q : ℝ} {f ℓ : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hℓ : AnalyticOnNhd ℂ ℓ V) (hexp : ∀ z ∈ V, exp (ℓ z) = f z)
    {z : ℂ × ℂ} (hz : z ∈ V) :
    Lop (-1) 1 (fun x => exp (q * ℓ x)) z = q * exp ((q - 2) * ℓ z) * hq q f z := by
  sorry

/-- Swapping the variables changes the sign of `h_q`. -/
theorem hq_swap {q : ℝ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z.swap) :
    hq q (fun x => f x.swap) z = -hq q f z.swap := by
  sorry

/-- Dilations: `h_q(f_r)(z) = r · (h_q f)(r z)`. -/
theorem hq_dilation {q : ℝ} {f : ℂ × ℂ → ℂ} {r : ℝ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f (r • z)) :
    hq q (fun x => f (r • x)) z = r * hq q f (r • z) := by
  sorry

end RudinDiag
