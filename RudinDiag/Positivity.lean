/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Operators

/-!
# Positivity of `𝒬 (|f|² + ε)^{p/2}` (Lemmas 2.3 and 3.5)

For `q ≥ 1`, `ε > 0` and holomorphic `f`, we compute `𝒬_{c₁,c₂} (|f|²+ε)^q` explicitly
(`eq:quadratic`) as a Hermitian quadratic form in `𝓛f` and `E = (z₁-z₂)∂₁f∂₂f`, and deduce
that it is nonnegative.  We also compute its limit as `ε → 0⁺` at points where `f ≠ 0`.

The constants `c₁, c₂` are arbitrary complex numbers; the paper needs `(c₁,c₂) = (-1,1)`
(Lemma 2.3) and `(c₁,c₂) = (-1,k-1)` (Lemma 3.5).  The paper assumes `2 < p`; the
computation only needs `2 ≤ p` (`q ≥ 1`).

Blueprint: `blueprint/modules/04-positivity.md`.
-/

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace RudinDiag

/-- `A_ε(x) = (x φ'(x))'` for `φ(x) = (x+ε)^q`: `A_ε(x) = q (x+ε)^{q-2} (q x + ε)`. -/
def coeffA (q ε x : ℝ) : ℝ := q * (x + ε) ^ (q - 2) * (q * x + ε)

/-- `B_ε = A_ε'`: `B_ε(x) = q (q-1) (x+ε)^{q-3} (q x + 2ε)`. -/
def coeffB (q ε x : ℝ) : ℝ := q * (q - 1) * (x + ε) ^ (q - 3) * (q * x + 2 * ε)

/-- `C_ε = (x B_ε)'`: `C_ε(x) = q (q-1) (x+ε)^{q-4} (q(q-1)x² + 4(q-1)ε x + 2ε²)`. -/
def coeffC (q ε x : ℝ) : ℝ :=
  q * (q - 1) * (x + ε) ^ (q - 4) * (q * (q - 1) * x ^ 2 + 4 * (q - 1) * ε * x + 2 * ε ^ 2)

/-- The defining relations of `A_ε, B_ε, C_ε` as derivatives (for `x > -ε`). -/
theorem coeffA_eq_deriv {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffA q ε x = deriv (fun y => y * (q * (y + ε) ^ (q - 1))) x := by
  sorry

theorem coeffB_eq_deriv {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffB q ε x = deriv (coeffA q ε) x := by
  sorry

theorem coeffC_eq_deriv {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffC q ε x = deriv (fun y => y * coeffB q ε y) x := by
  sorry

/-- The discriminant identity of Lemma 2.3:
`A C - x B² = q²(q-1) ε (x+ε)^{2q-6} (2ε² + 2qεx + q(q-1)x²)`. -/
theorem coeff_discriminant {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffA q ε x * coeffC q ε x - x * coeffB q ε x ^ 2 =
      q ^ 2 * (q - 1) * ε * (x + ε) ^ (2 * q - 6) *
        (2 * ε ^ 2 + 2 * q * ε * x + q * (q - 1) * x ^ 2) := by
  sorry

/-- The regularized power `u_ε = (|f|² + ε)^q`, as a complex-valued function. -/
def regPow (q ε : ℝ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (((‖f z‖ ^ 2 + ε) ^ q : ℝ) : ℂ)

/-- The analytic function `E = (z₁-z₂) ∂₁f ∂₂f`. -/
def crossTerm (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := (z.1 - z.2) * d₁ f z * d₂ f z

/-- `u_ε` is smooth (of every order, including `ω`) where `f` is holomorphic. -/
theorem contDiffAt_regPow {n : WithTop ℕ∞} {q ε : ℝ} (hε : 0 < ε) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) : ContDiffAt ℝ n (regPow q ε f) z := by
  sorry

theorem contDiffOn_regPow {n : WithTop ℕ∞} {q ε : ℝ} (hε : 0 < ε) {f : ℂ × ℂ → ℂ}
    {U : Set (ℂ × ℂ)} (hf : AnalyticOnNhd ℂ f U) : ContDiffOn ℝ n (regPow q ε f) U := by
  sorry

theorem analyticOnNhd_crossTerm {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (crossTerm f) U := by
  sorry

/-- **(eq:chainrule)**: `𝓛 u_ε = φ'(|f|²) f̄ 𝓛f + φ''(|f|²) f̄² E`. -/
theorem Lop_regPow {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Lop c₁ c₂ (regPow q ε f) z =
      ((q * (‖f z‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * conj (f z) * Lop c₁ c₂ f z +
        ((q * (q - 1) * (‖f z‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * conj (f z) ^ 2 * crossTerm f z := by
  sorry

/-- The explicit formula `(eq:quadratic)`:
`𝒬 u_ε = A_ε |𝓛f|² + 2 Re(f B_ε 𝓛f Ē) + C_ε |E|²`, evaluated at `x = |f|²`. -/
theorem Qop_regPow {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ}
    {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    Qop c₁ c₂ (regPow q ε f) z =
      ((coeffA q ε (‖f z‖ ^ 2) * ‖Lop c₁ c₂ f z‖ ^ 2 +
        2 * (f z * coeffB q ε (‖f z‖ ^ 2) * Lop c₁ c₂ f z * conj (crossTerm f z)).re +
        coeffC q ε (‖f z‖ ^ 2) * ‖crossTerm f z‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- **Lemmas 2.3 and 3.5.** For `2 ≤ p`, `ε > 0` and `f` holomorphic near `z`,
`𝒬_{c₁,c₂} (|f|² + ε)^{p/2} ≥ 0` (a nonnegative real number). -/
theorem Qop_regPow_nonneg {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (c₁ c₂ : ℂ)
    {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    0 ≤ Qop c₁ c₂ (regPow (p / 2) ε f) z := by
  sorry

/-- The paper's Lemma 2.3 (`𝒬 = 𝒬_{-1,1}`), on the closed bidisc neighbourhood. -/
theorem positivity_bidisc {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) {f : ℂ × ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) {z : ℂ × ℂ} (hz : z ∈ Metric.ball 0 R) :
    0 ≤ Qop (-1) 1 (regPow (p / 2) ε f) z :=
  Qop_regPow_nonneg hp.le hε _ _ (hf z hz)

/-- The paper's Lemma 3.5 (`𝒬_k = 𝒬_{-1,k-1}`). -/
theorem positivity_weighted {p ε : ℝ} (hp : 2 < p) {k : ℕ} (_hk : 3 ≤ k) (hε : 0 < ε)
    {f : ℂ × ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) {z : ℂ × ℂ}
    (hz : z ∈ Metric.ball 0 R) :
    0 ≤ Qop (-1) (weightConst k) (regPow (p / 2) ε f) z :=
  Qop_regPow_nonneg hp.le hε _ _ (hf z hz)

/-- `h_q` for general constants: `f 𝓛_{c₁,c₂} f + (q-1)(z₁-z₂)∂₁f∂₂f`. -/
def hqc (q : ℝ) (c₁ c₂ : ℂ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  f z * Lop c₁ c₂ f z + ((q : ℂ) - 1) * crossTerm f z

theorem hqc_neg_one_one (q : ℝ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : hqc q (-1) 1 f z = hq q f z := by
  sorry

/-- The limit `ε → 0⁺` at a point where `f ≠ 0`:
`𝒬 (|f|²+ε)^q → q² |f|^{2q-4} |h_q f|²`. -/
theorem tendsto_Qop_regPow (q : ℝ) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    Tendsto (fun ε => Qop c₁ c₂ (regPow q ε f) z) (𝓝[>] 0)
      (𝓝 (((q ^ 2 * ‖f z‖ ^ (2 * q - 4) * ‖hqc q c₁ c₂ f z‖ ^ 2 : ℝ) : ℂ))) := by
  sorry

/-- The limit in the paper's form `|𝓛 F|²` for a local branch `F = exp(q ℓ)` of `f^q`
(proof of Theorem 1.1). -/
theorem tendsto_Qop_regPow_branch {q : ℝ} {f ℓ : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hℓ : AnalyticOnNhd ℂ ℓ V) (hexp : ∀ z ∈ V, exp (ℓ z) = f z)
    {z : ℂ × ℂ} (hz : z ∈ V) :
    Tendsto (fun ε => Qop (-1) 1 (regPow q ε f) z) (𝓝[>] 0)
      (𝓝 ((‖Lop (-1) 1 (fun x => exp (q * ℓ x)) z‖ ^ 2 : ℝ) : ℂ)) := by
  sorry

end RudinDiag
