# 04 — Positivity of $\mathcal Q(|f|^2+\varepsilon)^{p/2}$ (Lemmas 2.3 and 3.5)

**Lean module:** `RudinDiag.Positivity`.

**Source:** Lemma 2.3 and its proof (`eq:chainrule`, `eq:quadratic`, the discriminant
identity), the paragraph before Lemma 3.5 and Lemma 3.5; the limit
$\lim_{\varepsilon\to0}\mathcal Q(|f_r|^2+\varepsilon)^{p/2}=|\mathcal L F_r|^2$ in the proof of
Theorem 1.1.

**Depends on:** `Operators` (hence `Wirtinger`).
**Used by:** `Defect`.

## 1. Statements and dependencies

Throughout $q\ge1$, $\varepsilon>0$, $c_1,c_2\in\mathbb C$, $f$ holomorphic near $z$,
$x=|f(z)|^2$, $X=\mathcal L_{c_1,c_2}f(z)$, $E=$ `crossTerm f z` $=\delta\,\partial_1f\,\partial_2f$,
$u_\varepsilon=$ `regPow q ε f` $=(|f|^2+\varepsilon)^q$.

| Lean | Statement | Uses |
| --- | --- | --- |
| `coeffA`, `coeffB`, `coeffC` | closed forms of $A_\varepsilon=(x\varphi')'$, $B_\varepsilon=A_\varepsilon'$, $C_\varepsilon=(xB_\varepsilon)'$, $\varphi=(x+\varepsilon)^q$ | — |
| `coeffA_eq_deriv`, `coeffB_eq_deriv`, `coeffC_eq_deriv` | the closed forms are these derivatives | `Real.hasDerivAt_rpow_const` |
| `coeff_discriminant` | $A C-xB^2=q^2(q-1)\varepsilon(x+\varepsilon)^{2q-6}(2\varepsilon^2+2q\varepsilon x+q(q-1)x^2)$ | `rpow` algebra, `ring` |
| `Qop_regPow` | **eq:quadratic**: $\mathcal Qu_\varepsilon=A|X|^2+2\Re(fBX\bar E)+C|E|^2$ | Wirtinger rules, `Qop_eq_Lbar_L` |
| `Qop_regPow_nonneg` | **Lemmas 2.3, 3.5**: $\mathcal Q_{c_1,c_2}u_\varepsilon\ge0$ | previous, discriminant |
| `positivity_bidisc`, `positivity_weighted` | paper's formulations | previous |
| `hqc`, `hqc_neg_one_one` | $h_q$ for general constants; agrees with `hq` | — |
| `tendsto_Qop_regPow` | $\mathcal Qu_\varepsilon\to q^2|f|^{2q-4}|h_qf|^2$ as $\varepsilon\to0^+$, if $f(z)\ne0$ | `Qop_regPow`, continuity of `rpow` |

## 2. The coefficients

With $\varphi(x)=(x+\varepsilon)^q$, $\varphi'=q(x+\varepsilon)^{q-1}$:
$$A=(x\varphi')'=q(x+\varepsilon)^{q-2}(qx+\varepsilon),\quad
B=A'=q(q-1)(x+\varepsilon)^{q-3}(qx+2\varepsilon),$$
$$C=(xB)'=q(q-1)(x+\varepsilon)^{q-4}\big(q(q-1)x^2+4(q-1)\varepsilon x+2\varepsilon^2\big).$$
Each is obtained by differentiating the previous closed form (`Real.hasDerivAt_rpow_const`,
valid since $x+\varepsilon>0$) and simplifying with
$(x+\varepsilon)^{a}=(x+\varepsilon)(x+\varepsilon)^{a-1}$ (`Real.rpow_sub_one`, `Real.rpow_add`).

*Discriminant.* Factor $q^2(q-1)(x+\varepsilon)^{2q-6}$ out of $AC$ and $xB^2$ (`Real.rpow_add`);
the remaining polynomial identity is
$(qx+\varepsilon)(q(q-1)x^2+4(q-1)\varepsilon x+2\varepsilon^2)-(q-1)x(qx+2\varepsilon)^2
=\varepsilon(q(q-1)x^2+2q\varepsilon x+2\varepsilon^2)$, a `ring` identity (checked in
`scripts/checks/symbolic_identities.py`). For $q\ge1$, $\varepsilon>0$, $x\ge0$ the right side is
$\ge0$, and $A>0$.

## 3. Proof of `Qop_regPow` (eq:quadratic)

Let $F=\bar f$ (antiholomorphic: $\partial_jF=0$, $\bar\partial_jF=\overline{\partial_jf}$) and
$x=fF=|f|^2$. Near $z$ write $u_\varepsilon=\Psi(x)$ with $\Psi(t)=(t+\varepsilon)^{q}$
(complex power), holomorphic on $\Re t>-\varepsilon$, which contains the values $x\ge0$; on
the reals $\Psi$ agrees with $\varphi$ and $\Psi^{(m)}$ with $\varphi^{(m)}$
(`Complex.ofReal_cpow`). The chain rule with a holomorphic outer function
(`wirt_comp`/`wirtBar_comp`) applies.

**Step 1 (eq:chainrule).** $\partial_jx=F\partial_jf$, so $\partial_ju=\varphi'(x)F\partial_jf$ and
$\partial_1\partial_2u=\varphi''(x)F^2\partial_1f\partial_2f+\varphi'(x)F\partial_1\partial_2f$. Hence
$$\mathcal L_cu=\varphi'(x)\,F\,X+\varphi''(x)\,F^2\,E,\qquad X=\mathcal L_cf,\ E=\delta\partial_1f\partial_2f,$$
an identity of functions on a neighbourhood of $z$; $X$ and $E$ are holomorphic.

**Step 2 (antiholomorphic derivatives).** For a smooth real function $\chi$ and $m\ge1$,
$\bar\partial_jx=f\,\bar\partial_jF$ gives
$$\bar\partial_j(\chi(x)F^m)=(x\chi'(x)+m\chi(x))F^{m-1}\bar\partial_jF .$$
Applying this twice:
* $\chi=\varphi'$, $m=1$: $\bar\partial_j(\varphi'F)=A\,\bar\partial_jF$ and
  $\bar\partial_1\bar\partial_2(\varphi'F)=fB\,\bar\partial_1F\bar\partial_2F+A\,\bar\partial_1\bar\partial_2F$;
* $\chi=\varphi''$, $m=2$: $\bar\partial_j(\varphi''F^2)=B\,F\,\bar\partial_jF$ and
  $\bar\partial_1\bar\partial_2(\varphi''F^2)=C\,\bar\partial_1F\bar\partial_2F+B\,F\,\bar\partial_1\bar\partial_2F$,

because $x\varphi''+\varphi'=A$ and $x\varphi'''+2\varphi''=B$ (first derivatives), while for the
second derivatives $\bar\partial_1(A(x)\bar\partial_2F)=A'(x)\,f\,\bar\partial_1F\bar\partial_2F+A\,\bar\partial_1\bar\partial_2F$
with $A'=B$, and $\bar\partial_1(B(x)F\bar\partial_2F)=(xB'+B)\bar\partial_1F\bar\partial_2F+BF\bar\partial_1\bar\partial_2F$
with $xB'+B=(xB)'=C$. Since $\bar{\mathcal L}F=\overline{\mathcal Lf}$ and
$\bar\delta\,\bar\partial_1F\,\bar\partial_2F=\bar E$,
$$\bar{\mathcal L}(\varphi'F)=A\,\bar X+fB\,\bar E,\qquad
\bar{\mathcal L}(\varphi''F^2)=\bar fB\,\bar X+C\,\bar E .$$

**Step 3.** $\bar{\mathcal L}(Gh)=h\,\bar{\mathcal L}G$ for $h$ holomorphic. By `Qop_eq_Lbar_L`
($u_\varepsilon$ is $C^\infty$ near $z$) and Step 1,
$$\mathcal Q_cu=\bar{\mathcal L}(\mathcal Lu)=X\,\bar{\mathcal L}(\varphi'F)+E\,\bar{\mathcal L}(\varphi''F^2)
=A|X|^2+fBX\bar E+\bar fB\bar XE+C|E|^2=A|X|^2+2\Re(fBX\bar E)+C|E|^2,$$
using that $B$ is real. All coefficients are evaluated at $x=|f(z)|^2$.

## 4. Positivity (Lemmas 2.3 and 3.5)

With $A>0$ and $B$ real, the identity
$$A\big(A|X|^2+2\Re(fBX\bar E)+C|E|^2\big)=|AX+\bar fBE|^2+(AC-xB^2)|E|^2$$
($\overline{\bar fBE}=fB\bar E$, $|f|^2=x$) is the completion of the square in the paper.
The discriminant is $\ge0$, so $\mathcal Qu_\varepsilon$ is a nonnegative real number, i.e.
`0 ≤ Qop c₁ c₂ (regPow (p/2) ε f) z` in `ComplexOrder` (real part $\ge0$, imaginary part
$0$). Only $q=p/2\ge1$ is used: for $q=1$, $A=1$, $B=C=0$ and $\mathcal Q|f|^2+\varepsilon=|\mathcal Lf|^2$.

The paper's remark that "the proof only uses that $\mathcal L$ is of the form
$\delta\partial_1\partial_2+c_1\partial_1+c_2\partial_2$" is reflected by stating everything for
arbitrary $c_1,c_2\in\mathbb C$ (the conjugate constants in $\bar{\mathcal L}$ make Step 2 work).

## 5. The limit $\varepsilon\to0^+$

Fix $z$ with $f(z)\ne0$, i.e. $x>0$. In `Qop_regPow` only $A,B,C$ depend on $\varepsilon$, and
by continuity of `rpow` at the positive base $x$:
$A\to q^2x^{q-1}$, $B\to q^2(q-1)x^{q-2}$, $C\to q^2(q-1)^2x^{q-2}$. The limit is
$$q^2x^{q-2}\big(x|X|^2+2(q-1)\Re(fX\bar E)+(q-1)^2|E|^2\big)=q^2x^{q-2}|fX+(q-1)E|^2
=q^2|f|^{2q-4}|h_qf|^2 .$$
This replaces the paper's use of local branches $F_r$ of $f_r^{p/2}$: by `Lop_exp_mul_log`,
$|\mathcal LF_r|^2=q^2|f_r|^{2q-4}|h_qf_r|^2$ for any branch.

## 6. Revisions after review (reviews/blueprint-review-02-04-calculus.md)

* **Simpler route (adopted):** for real-valued `u`, `𝓛̄u = conj(𝓛u)`, hence `𝒬u = 𝓛(conj(𝓛u))`
  (`Qop_eq_Lop_conj_Lop_of_real`). Conjugating `eq:chainrule` (`Lop_regPow`) gives
  `conj(𝓛u) = φ' f X̄ + φ'' f² Ē`, and the holomorphic mirror of Step 2,
  `∂ⱼ(χ(x) f^m) = (xχ' + mχ) f^{m-1} ∂ⱼf`, gives `𝓛(φ'f) = AX + f̄BE`, `𝓛(φ''f²) = fBX + CE`. This yields
  `eq:quadratic` without the commutation `𝓛𝓛̄ = 𝓛̄𝓛` (no fourth-order symmetry needed).
* The chain rule needed has a **real** outer function (`wirt_ofReal_comp`); the earlier suggestion of a
  holomorphic `Ψ(t) = (t+ε)^q` covered only `φ` itself.
* `Qop_regPow` and `tendsto_Qop_regPow` hold for every real `q` (hypothesis `1 ≤ q` dropped).
* New statements: `contDiffAt_regPow`, `contDiffOn_regPow` (needed by module 10 to feed `u_ε` into
  `green_bidisc_chain`), `analyticOnNhd_crossTerm`, `Lop_regPow` (**eq:chainrule**), and
  `tendsto_Qop_regPow_branch` (the paper's limit `|𝓛F_r|²` for branches).
* Needed ingredients for §5: `(‖f‖²)^{q-2} = ‖f‖^{2q-4}` (`Real.rpow_natCast`, `Real.rpow_mul`) and
  `Real.continuousAt_rpow_const` at the positive base.

## Exact Lean declarations

<!-- lean-source: RudinDiag/Positivity.lean -->
```lean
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
```
<!-- /lean-source -->
