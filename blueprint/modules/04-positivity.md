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
module

public import RudinDiag.Operators

/-!
# Positivity of `𝒬 (|f|² + ε)^{p/2}` (Lemmas 2.3 and 3.5)

For `q ≥ 1`, `ε > 0` and holomorphic `f`, we compute `𝒬_{c₁,c₂} (|f|²+ε)^q` explicitly
(`eq:quadratic`) as a Hermitian quadratic form in `𝓛f` and `E = (z₁-z₂)∂₁f∂₂f`, and deduce
that it is nonnegative.  We also compute its limit as `ε → 0⁺` at points where `f ≠ 0`.

The constants `c₁, c₂` are arbitrary complex numbers; the paper needs `(c₁,c₂) = (-1,1)`
(Lemma 2.3) and `(c₁,c₂) = (-1,k-1)` (Lemma 3.5).  The paper assumes `2 < p`; the
computation only needs `2 ≤ p` (`q ≥ 1`).

The proof of `eq:quadratic` follows the route of blueprint 04 §6: since `u_ε` is real-valued,
`𝒬u_ε = 𝓛(conj (𝓛u_ε))` (`Qop_eq_Lop_conj_Lop_of_real`); by `eq:chainrule` (`Lop_regPow`),
`conj (𝓛u_ε) = φ'(|f|²) f · conj X + φ''(|f|²) f² · conj E` with `X = 𝓛f`; the antiholomorphic
factors `conj X`, `conj E` behave as constants (`Lop_mul_conj`), and
`𝓛(φ' f) = A X + B f̄ E`, `𝓛(φ'' f²) = B f X + C E`.

Blueprint: `blueprint/modules/04-positivity.md`.
-/

@[expose] public noncomputable section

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

/-! ### Real calculus for the coefficients -/

/-- The derivative of `B_ε`. -/
private def coeffB' (q ε x : ℝ) : ℝ :=
  q * (q - 1) * ((q - 3) * (x + ε) ^ (q - 4) * (q * x + 2 * ε) + (x + ε) ^ (q - 3) * q)

private theorem hasDerivAt_shift_rpow {ε t : ℝ} (ht : 0 < t + ε) (p : ℝ) :
    HasDerivAt (fun s => (s + ε) ^ p) (p * (t + ε) ^ (p - 1)) t := by
  simpa using ((hasDerivAt_id t).add_const ε).rpow_const (p := p) (Or.inl ht.ne')

/-- `t^{b+1} = t^b t` for `t > 0`, with the exponents given up to a ring identity. -/
private theorem rpow_eq_rpow_mul {t : ℝ} (ht : 0 < t) {a b : ℝ} (h : a = b + 1) :
    t ^ a = t ^ b * t := by
  rw [h, Real.rpow_add_one ht.ne']

/-- `(t+ε)^{q-1}`, `(t+ε)^{q-2}` and `(t+ε)^{q-3}` in terms of `(t+ε)^{q-4}`. -/
private theorem rpow_shift_eqs {q t : ℝ} (ht : 0 < t) :
    t ^ (q - 1) = t ^ (q - 4) * t * t * t ∧ t ^ (q - 2) = t ^ (q - 4) * t * t ∧
      t ^ (q - 3) = t ^ (q - 4) * t := by
  have h3 : t ^ (q - 3) = t ^ (q - 4) * t := rpow_eq_rpow_mul ht (by ring)
  have h2 : t ^ (q - 2) = t ^ (q - 3) * t := rpow_eq_rpow_mul ht (by ring)
  have h1 : t ^ (q - 1) = t ^ (q - 2) * t := rpow_eq_rpow_mul ht (by ring)
  refine ⟨?_, ?_, h3⟩
  · rw [h1, h2, h3]
  · rw [h2, h3]

/-- `φ = (·+ε)^q` has derivative `φ' = q(·+ε)^{q-1}`. -/
private theorem hasDerivAt_phi {q ε t : ℝ} (ht : 0 < t + ε) :
    HasDerivAt (fun s => (s + ε) ^ q) (q * (t + ε) ^ (q - 1)) t :=
  hasDerivAt_shift_rpow ht q

/-- `φ'` has derivative `φ'' = q(q-1)(·+ε)^{q-2}`. -/
private theorem hasDerivAt_phi₁ {q ε t : ℝ} (ht : 0 < t + ε) :
    HasDerivAt (fun s => q * (s + ε) ^ (q - 1)) (q * (q - 1) * (t + ε) ^ (q - 2)) t := by
  refine ((hasDerivAt_shift_rpow ht (q - 1)).const_mul q).congr_deriv ?_
  rw [show q - 1 - 1 = q - 2 by ring]
  ring

/-- `φ''` has derivative `φ''' = q(q-1)(q-2)(·+ε)^{q-3}`. -/
private theorem hasDerivAt_phi₂ {q ε t : ℝ} (ht : 0 < t + ε) :
    HasDerivAt (fun s => q * (q - 1) * (s + ε) ^ (q - 2))
      (q * (q - 1) * (q - 2) * (t + ε) ^ (q - 3)) t := by
  refine ((hasDerivAt_shift_rpow ht (q - 2)).const_mul (q * (q - 1))).congr_deriv ?_
  rw [show q - 2 - 1 = q - 3 by ring]
  ring

private theorem hasDerivAt_coeffA {q ε t : ℝ} (ht : 0 < t + ε) :
    HasDerivAt (coeffA q ε) (coeffB q ε t) t := by
  have h := ((hasDerivAt_shift_rpow ht (q - 2)).const_mul q).fun_mul
    (((hasDerivAt_id' t).const_mul q).add_const ε)
  refine h.congr_deriv ?_
  obtain ⟨-, h2, h3⟩ := rpow_shift_eqs (q := q) ht
  rw [coeffB, show q - 2 - 1 = q - 3 by ring, h2, h3]
  ring

private theorem hasDerivAt_coeffB {q ε t : ℝ} (ht : 0 < t + ε) :
    HasDerivAt (coeffB q ε) (coeffB' q ε t) t := by
  have h := ((hasDerivAt_shift_rpow ht (q - 3)).const_mul (q * (q - 1))).fun_mul
    (((hasDerivAt_id' t).const_mul q).add_const (2 * ε))
  refine h.congr_deriv ?_
  rw [coeffB', show q - 3 - 1 = q - 4 by ring]
  ring

/-- `A = x φ'' + φ'`. -/
private theorem coeffA_eq {q ε t : ℝ} (ht : 0 < t + ε) :
    coeffA q ε t = t * (q * (q - 1) * (t + ε) ^ (q - 2)) + q * (t + ε) ^ (q - 1) := by
  obtain ⟨h1, h2, -⟩ := rpow_shift_eqs (q := q) ht
  rw [coeffA, h1, h2]
  ring

/-- `B = x φ''' + 2 φ''`. -/
private theorem coeffB_eq {q ε t : ℝ} (ht : 0 < t + ε) :
    coeffB q ε t = t * (q * (q - 1) * (q - 2) * (t + ε) ^ (q - 3)) +
      2 * (q * (q - 1) * (t + ε) ^ (q - 2)) := by
  obtain ⟨-, h2, h3⟩ := rpow_shift_eqs (q := q) ht
  rw [coeffB, h2, h3]
  ring

/-- `C = x B' + B`. -/
private theorem coeffC_eq {q ε t : ℝ} (ht : 0 < t + ε) :
    coeffC q ε t = t * coeffB' q ε t + coeffB q ε t := by
  obtain ⟨-, -, h3⟩ := rpow_shift_eqs (q := q) ht
  rw [coeffC, coeffB', coeffB, h3]
  ring

/-- The defining relations of `A_ε, B_ε, C_ε` as derivatives (for `x > -ε`). -/
theorem coeffA_eq_deriv {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffA q ε x = deriv (fun y => y * (q * (y + ε) ^ (q - 1))) x := by
  rw [((hasDerivAt_id' x).fun_mul (hasDerivAt_phi₁ hx)).deriv, coeffA_eq hx]
  ring

theorem coeffB_eq_deriv {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffB q ε x = deriv (coeffA q ε) x :=
  (hasDerivAt_coeffA hx).deriv.symm

theorem coeffC_eq_deriv {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffC q ε x = deriv (fun y => y * coeffB q ε y) x := by
  rw [((hasDerivAt_id' x).fun_mul (hasDerivAt_coeffB hx)).deriv, coeffC_eq hx]
  ring

/-- The discriminant identity of Lemma 2.3:
`A C - x B² = q²(q-1) ε (x+ε)^{2q-6} (2ε² + 2qεx + q(q-1)x²)`. -/
theorem coeff_discriminant {q ε x : ℝ} (hx : 0 < x + ε) :
    coeffA q ε x * coeffC q ε x - x * coeffB q ε x ^ 2 =
      q ^ 2 * (q - 1) * ε * (x + ε) ^ (2 * q - 6) *
        (2 * ε ^ 2 + 2 * q * ε * x + q * (q - 1) * x ^ 2) := by
  obtain ⟨-, h2, h3⟩ := rpow_shift_eqs (q := q) hx
  have h6 : (x + ε) ^ (2 * q - 6) = (x + ε) ^ (q - 4) * (x + ε) ^ (q - 4) * (x + ε) * (x + ε) := by
    rw [show 2 * q - 6 = (q - 4) + (q - 4) + 1 + 1 by ring, Real.rpow_add_one hx.ne',
      Real.rpow_add_one hx.ne', Real.rpow_add hx]
  rw [coeffA, coeffB, coeffC, h2, h3, h6]
  ring

/-- The regularized power `u_ε = (|f|² + ε)^q`, as a complex-valued function. -/
def regPow (q ε : ℝ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (((‖f z‖ ^ 2 + ε) ^ q : ℝ) : ℂ)

/-- The analytic function `E = (z₁-z₂) ∂₁f ∂₂f`. -/
def crossTerm (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := (z.1 - z.2) * d₁ f z * d₂ f z

/-- `u_ε` is smooth (of every order, including `ω`) where `f` is holomorphic. -/
theorem contDiffAt_regPow {n : WithTop ℕ∞} {q ε : ℝ} (hε : 0 < ε) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) : ContDiffAt ℝ n (regPow q ε f) z := by
  unfold regPow
  have hf' : ContDiffAt ℝ n f z := (hf.contDiffAt (n := n)).restrict_scalars ℝ
  have hn : ContDiffAt ℝ n (fun x => ‖f x‖ ^ 2 + ε) z :=
    ((contDiff_norm_sq ℝ).contDiffAt.comp z hf').add contDiffAt_const
  have hpos : ‖f z‖ ^ 2 + ε ≠ 0 := by positivity
  have := (Real.contDiffAt_rpow_const_of_ne (p := q) (n := n) hpos).comp z hn
  exact ofRealCLM.contDiff.contDiffAt.comp z this

theorem contDiffOn_regPow {n : WithTop ℕ∞} {q ε : ℝ} (hε : 0 < ε) {f : ℂ × ℂ → ℂ}
    {U : Set (ℂ × ℂ)} (hf : AnalyticOnNhd ℂ f U) : ContDiffOn ℝ n (regPow q ε f) U :=
  fun x hx => (contDiffAt_regPow hε (hf x hx)).contDiffWithinAt

theorem analyticAt_crossTerm {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (crossTerm f) z := by
  have hδ : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1 - x.2) z := analyticAt_fst.sub analyticAt_snd
  exact (hδ.mul (analyticAt_d₁ hf)).mul (analyticAt_d₂ hf)

theorem analyticOnNhd_crossTerm {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (_hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (crossTerm f) U :=
  fun x hx => analyticAt_crossTerm (hf x hx)

/-! ### Wirtinger derivatives of functions of `|f|²` -/

section NormSq

variable {f : ℂ × ℂ → ℂ} {y : ℂ × ℂ}

private theorem differentiableAt_normSq (hf : DifferentiableAt ℂ f y) :
    DifferentiableAt ℝ (fun x => ‖f x‖ ^ 2) y :=
  (hf.restrictScalars ℝ).norm_sq ℂ

private theorem differentiableAt_ofReal_comp_normSq {χ : ℝ → ℝ} (hf : DifferentiableAt ℂ f y)
    (hχ : DifferentiableAt ℝ χ (‖f y‖ ^ 2)) :
    DifferentiableAt ℝ (fun x => ((χ (‖f x‖ ^ 2) : ℝ) : ℂ)) y :=
  ofRealCLM.differentiableAt.comp y (hχ.comp y (differentiableAt_normSq hf))

private theorem normSq_eq_fun (f : ℂ × ℂ → ℂ) :
    (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) = fun x => f x * conj (f x) :=
  funext fun x => ofReal_norm_sq_eq_mul_conj (f x)

/-- `∂₁ χ(|f|²) = χ'(|f|²) f̄ ∂₁f` for holomorphic `f`. -/
private theorem d₁_ofReal_comp_normSq {χ : ℝ → ℝ} (hf : DifferentiableAt ℂ f y)
    (hχ : DifferentiableAt ℝ χ (‖f y‖ ^ 2)) :
    d₁ (fun x => ((χ (‖f x‖ ^ 2) : ℝ) : ℂ)) y =
      ((deriv χ (‖f y‖ ^ 2) : ℝ) : ℂ) * conj (f y) * d₁ f y := by
  have hfr : DifferentiableAt ℝ f y := hf.restrictScalars ℝ
  rw [d₁_ofReal_comp (g := fun x => ‖f x‖ ^ 2) hχ (differentiableAt_normSq hf), normSq_eq_fun,
    d₁_mul hfr (differentiableAt_conj hfr), d₁_conj_of_differentiableAt hf]
  ring

/-- `∂₂ χ(|f|²) = χ'(|f|²) f̄ ∂₂f` for holomorphic `f`. -/
private theorem d₂_ofReal_comp_normSq {χ : ℝ → ℝ} (hf : DifferentiableAt ℂ f y)
    (hχ : DifferentiableAt ℝ χ (‖f y‖ ^ 2)) :
    d₂ (fun x => ((χ (‖f x‖ ^ 2) : ℝ) : ℂ)) y =
      ((deriv χ (‖f y‖ ^ 2) : ℝ) : ℂ) * conj (f y) * d₂ f y := by
  have hfr : DifferentiableAt ℝ f y := hf.restrictScalars ℝ
  rw [d₂_ofReal_comp (g := fun x => ‖f x‖ ^ 2) hχ (differentiableAt_normSq hf), normSq_eq_fun,
    d₂_mul hfr (differentiableAt_conj hfr), d₂_conj_of_differentiableAt hf]
  ring

private theorem d₁_ofReal_comp_normSq_mul {χ : ℝ → ℝ} {h : ℂ × ℂ → ℂ}
    (hf : DifferentiableAt ℂ f y) (hχ : DifferentiableAt ℝ χ (‖f y‖ ^ 2))
    (hh : DifferentiableAt ℝ h y) :
    d₁ (fun x => ((χ (‖f x‖ ^ 2) : ℝ) : ℂ) * h x) y =
      ((deriv χ (‖f y‖ ^ 2) : ℝ) : ℂ) * conj (f y) * d₁ f y * h y +
        ((χ (‖f y‖ ^ 2) : ℝ) : ℂ) * d₁ h y := by
  rw [d₁_mul (differentiableAt_ofReal_comp_normSq hf hχ) hh, d₁_ofReal_comp_normSq hf hχ]

private theorem d₂_ofReal_comp_normSq_mul {χ : ℝ → ℝ} {h : ℂ × ℂ → ℂ}
    (hf : DifferentiableAt ℂ f y) (hχ : DifferentiableAt ℝ χ (‖f y‖ ^ 2))
    (hh : DifferentiableAt ℝ h y) :
    d₂ (fun x => ((χ (‖f x‖ ^ 2) : ℝ) : ℂ) * h x) y =
      ((deriv χ (‖f y‖ ^ 2) : ℝ) : ℂ) * conj (f y) * d₂ f y * h y +
        ((χ (‖f y‖ ^ 2) : ℝ) : ℂ) * d₂ h y := by
  rw [d₂_mul (differentiableAt_ofReal_comp_normSq hf hχ) hh, d₂_ofReal_comp_normSq hf hχ]

private theorem normSq_add_pos {ε : ℝ} (hε : 0 < ε) (w : ℂ) : 0 < ‖w‖ ^ 2 + ε := by
  positivity

end NormSq

/-- **(eq:chainrule)**: `𝓛 u_ε = φ'(|f|²) f̄ 𝓛f + φ''(|f|²) f̄² E`. -/
theorem Lop_regPow {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Lop c₁ c₂ (regPow q ε f) z =
      ((q * (‖f z‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * conj (f z) * Lop c₁ c₂ f z +
        ((q * (q - 1) * (‖f z‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * conj (f z) ^ 2 * crossTerm f z := by
  have e : regPow q ε f = fun x => (((fun s => (s + ε) ^ q) (‖f x‖ ^ 2) : ℝ) : ℂ) := rfl
  have hd : ∀ y, DifferentiableAt ℂ f y →
      d₂ (regPow q ε f) y = ((q * (‖f y‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * (conj (f y) * d₂ f y) := by
    intro y hy
    have hφ := hasDerivAt_phi (q := q) (normSq_add_pos hε (f y))
    rw [e, d₂_ofReal_comp_normSq hy hφ.differentiableAt, hφ.deriv]
    ring
  have hev : d₂ (regPow q ε f) =ᶠ[𝓝 z]
      fun y => ((q * (‖f y‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * (conj (f y) * d₂ f y) := by
    filter_upwards [hf.eventually_analyticAt] with y hy using hd y hy.differentiableAt
  have hfz := hf.differentiableAt
  have hfr : DifferentiableAt ℝ f z := hfz.restrictScalars ℝ
  have hd₂ : DifferentiableAt ℝ (d₂ f) z :=
    (analyticAt_d₂ hf).differentiableAt.restrictScalars ℝ
  have hφ := hasDerivAt_phi (q := q) (normSq_add_pos hε (f z))
  have hφ₁ := hasDerivAt_phi₁ (q := q) (normSq_add_pos hε (f z))
  rw [Lop, Lop, d₁_congr_nhds hev, hd z hfz,
    d₁_ofReal_comp_normSq_mul (h := fun y => conj (f y) * d₂ f y) hfz hφ₁.differentiableAt
      ((differentiableAt_conj hfr).fun_mul hd₂),
    hφ₁.deriv, d₁_mul (differentiableAt_conj hfr) hd₂, d₁_conj_of_differentiableAt hfz, e,
    d₁_ofReal_comp_normSq hfz hφ.differentiableAt, hφ.deriv, crossTerm]
  ring

/-- `𝓛(φ'(|f|²) f) = A X + B f̄ E`. -/
private theorem Lop_G₁ {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Lop c₁ c₂ (fun x => ((q * (‖f x‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * f x) z =
      (coeffA q ε (‖f z‖ ^ 2) : ℂ) * Lop c₁ c₂ f z +
        (coeffB q ε (‖f z‖ ^ 2) : ℂ) * conj (f z) * crossTerm f z := by
  have hd : ∀ y, DifferentiableAt ℂ f y →
      d₁ (fun x => ((q * (‖f x‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * f x) y =
        (coeffA q ε (‖f y‖ ^ 2) : ℂ) * d₁ f y ∧
      d₂ (fun x => ((q * (‖f x‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * f x) y =
        (coeffA q ε (‖f y‖ ^ 2) : ℂ) * d₂ f y := by
    intro y hy
    have hpos := normSq_add_pos hε (f y)
    have hφ₁ := hasDerivAt_phi₁ (q := q) hpos
    have hyr : DifferentiableAt ℝ f y := hy.restrictScalars ℝ
    rw [d₁_ofReal_comp_normSq_mul (χ := fun s => q * (s + ε) ^ (q - 1)) hy
        hφ₁.differentiableAt hyr,
      d₂_ofReal_comp_normSq_mul (χ := fun s => q * (s + ε) ^ (q - 1)) hy
        hφ₁.differentiableAt hyr, hφ₁.deriv, coeffA_eq hpos]
    push_cast
    rw [← Complex.mul_conj']
    constructor <;> ring
  have hev : d₂ (fun x => ((q * (‖f x‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * f x) =ᶠ[𝓝 z]
      fun y => (coeffA q ε (‖f y‖ ^ 2) : ℂ) * d₂ f y := by
    filter_upwards [hf.eventually_analyticAt] with y hy using (hd y hy.differentiableAt).2
  have hfz := hf.differentiableAt
  have hd₂ : DifferentiableAt ℝ (d₂ f) z :=
    (analyticAt_d₂ hf).differentiableAt.restrictScalars ℝ
  have hA := hasDerivAt_coeffA (q := q) (normSq_add_pos hε (f z))
  rw [Lop, d₁_congr_nhds hev, d₁_ofReal_comp_normSq_mul hfz hA.differentiableAt hd₂, hA.deriv,
    (hd z hfz).1, (hd z hfz).2, Lop, crossTerm]
  ring

/-- `𝓛(φ''(|f|²) f²) = B f X + C E`. -/
private theorem Lop_G₂ {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Lop c₁ c₂ (fun x => ((q * (q - 1) * (‖f x‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * f x ^ 2) z =
      (coeffB q ε (‖f z‖ ^ 2) : ℂ) * f z * Lop c₁ c₂ f z +
        (coeffC q ε (‖f z‖ ^ 2) : ℂ) * crossTerm f z := by
  have hd : ∀ y, DifferentiableAt ℂ f y →
      d₁ (fun x => ((q * (q - 1) * (‖f x‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * f x ^ 2) y =
        (coeffB q ε (‖f y‖ ^ 2) : ℂ) * (f y * d₁ f y) ∧
      d₂ (fun x => ((q * (q - 1) * (‖f x‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * f x ^ 2) y =
        (coeffB q ε (‖f y‖ ^ 2) : ℂ) * (f y * d₂ f y) := by
    intro y hy
    have hpos := normSq_add_pos hε (f y)
    have hφ₂ := hasDerivAt_phi₂ (q := q) hpos
    have hyr : DifferentiableAt ℝ f y := hy.restrictScalars ℝ
    rw [d₁_ofReal_comp_normSq_mul (χ := fun s => q * (q - 1) * (s + ε) ^ (q - 2))
        (h := fun x => f x ^ 2) hy hφ₂.differentiableAt (hyr.fun_pow 2),
      d₂_ofReal_comp_normSq_mul (χ := fun s => q * (q - 1) * (s + ε) ^ (q - 2))
        (h := fun x => f x ^ 2) hy hφ₂.differentiableAt (hyr.fun_pow 2), hφ₂.deriv, d₁_pow hyr,
      d₂_pow hyr, coeffB_eq hpos]
    push_cast
    rw [← Complex.mul_conj']
    constructor <;> ring
  have hev : d₂ (fun x => ((q * (q - 1) * (‖f x‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * f x ^ 2) =ᶠ[𝓝 z]
      fun y => (coeffB q ε (‖f y‖ ^ 2) : ℂ) * (f y * d₂ f y) := by
    filter_upwards [hf.eventually_analyticAt] with y hy using (hd y hy.differentiableAt).2
  have hfz := hf.differentiableAt
  have hfr : DifferentiableAt ℝ f z := hfz.restrictScalars ℝ
  have hd₂ : DifferentiableAt ℝ (d₂ f) z :=
    (analyticAt_d₂ hf).differentiableAt.restrictScalars ℝ
  have hpos := normSq_add_pos hε (f z)
  have hB := hasDerivAt_coeffB (q := q) hpos
  rw [Lop, d₁_congr_nhds hev, d₁_ofReal_comp_normSq_mul (h := fun x => f x * d₂ f x) hfz
    hB.differentiableAt (hfr.fun_mul hd₂),
    hB.deriv, d₁_mul hfr hd₂, (hd z hfz).1, (hd z hfz).2, Lop, crossTerm, coeffC_eq hpos]
  push_cast
  rw [← Complex.mul_conj']
  ring

/-- The explicit formula `(eq:quadratic)`:
`𝒬 u_ε = A_ε |𝓛f|² + 2 Re(f B_ε 𝓛f Ē) + C_ε |E|²`, evaluated at `x = |f|²`. -/
theorem Qop_regPow {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ}
    {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    Qop c₁ c₂ (regPow q ε f) z =
      ((coeffA q ε (‖f z‖ ^ 2) * ‖Lop c₁ c₂ f z‖ ^ 2 +
        2 * (f z * coeffB q ε (‖f z‖ ^ 2) * Lop c₁ c₂ f z * conj (crossTerm f z)).re +
        coeffC q ε (‖f z‖ ^ 2) * ‖crossTerm f z‖ ^ 2 : ℝ) : ℂ) := by
  have hreal : ∀ x, conj (regPow q ε f x) = regPow q ε f x := fun x => conj_ofReal _
  have hev : (fun x => conj (Lop c₁ c₂ (regPow q ε f) x)) =ᶠ[𝓝 z] fun x =>
      ((q * (‖f x‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * f x * conj (Lop c₁ c₂ f x) +
        ((q * (q - 1) * (‖f x‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * f x ^ 2 *
          conj (crossTerm f x) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    rw [Lop_regPow hε c₁ c₂ hy]
    simp only [map_add, map_mul, conj_ofReal, conj_conj, map_pow]
  have hR : ∀ (c a : ℝ), ContDiffAt ℝ 2 (fun x => ((c * (‖f x‖ ^ 2 + ε) ^ a : ℝ) : ℂ)) z := by
    intro c a
    have hf' : ContDiffAt ℝ 2 f z := hf.contDiffAt.restrict_scalars ℝ
    have hn : ContDiffAt ℝ 2 (fun x => ‖f x‖ ^ 2 + ε) z :=
      ((contDiff_norm_sq ℝ).contDiffAt.comp z hf').add contDiffAt_const
    have hpos : ‖f z‖ ^ 2 + ε ≠ 0 := by positivity
    have := (Real.contDiffAt_rpow_const_of_ne (p := a) (n := 2) hpos).comp z hn
    exact ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul this)
  have hC₁ : ContDiffAt ℝ 2 (fun x => ((q * (‖f x‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * f x) z :=
    (hR q (q - 1)).mul (hf.contDiffAt.restrict_scalars ℝ)
  have hC₂ : ContDiffAt ℝ 2
      (fun x => ((q * (q - 1) * (‖f x‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * f x ^ 2) z :=
    (hR (q * (q - 1)) (q - 2)).mul ((hf.contDiffAt.restrict_scalars ℝ).pow 2)
  have hX := analyticAt_Lop c₁ c₂ hf
  have hE := analyticAt_crossTerm hf
  have hX' : ContDiffAt ℝ 2 (fun x => conj (Lop c₁ c₂ f x)) z :=
    contDiffAt_conj (hX.contDiffAt.restrict_scalars ℝ)
  have hE' : ContDiffAt ℝ 2 (fun x => conj (crossTerm f x)) z :=
    contDiffAt_conj (hE.contDiffAt.restrict_scalars ℝ)
  rw [Qop_eq_Lop_conj_Lop_of_real _ _ hreal, Lop_congr hev, Lop_add _ _ (hC₁.mul hX')
    (hC₂.mul hE'), Lop_mul_conj _ _ hC₁ hX, Lop_mul_conj _ _ hC₂ hE, Lop_G₁ hε _ _ hf,
    Lop_G₂ hε _ _ hf]
  push_cast
  rw [re_eq_add_conj]
  simp only [map_mul, conj_ofReal, conj_conj, ← Complex.mul_conj']
  ring

/-- The completion of the square in the proof of Lemma 2.3. -/
private theorem complete_square (a b c : ℝ) (w X E : ℂ) :
    a * (a * ‖X‖ ^ 2 + 2 * (w * b * X * conj E).re + c * ‖E‖ ^ 2) =
      ‖a * X + conj w * b * E‖ ^ 2 + (a * c - ‖w‖ ^ 2 * b ^ 2) * ‖E‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [re_eq_add_conj]
  simp only [map_mul, map_add, conj_ofReal, conj_conj, ← Complex.mul_conj']
  ring

/-- **Lemmas 2.3 and 3.5.** For `2 ≤ p`, `ε > 0` and `f` holomorphic near `z`,
`𝒬_{c₁,c₂} (|f|² + ε)^{p/2} ≥ 0` (a nonnegative real number). -/
theorem Qop_regPow_nonneg {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (c₁ c₂ : ℂ)
    {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    0 ≤ Qop c₁ c₂ (regPow (p / 2) ε f) z := by
  rw [Qop_regPow hε c₁ c₂ hf, Complex.zero_le_real]
  have hq : 1 ≤ p / 2 := by linarith
  have hx : 0 ≤ ‖f z‖ ^ 2 := sq_nonneg _
  have hxε : 0 < ‖f z‖ ^ 2 + ε := by linarith
  have hA : 0 < coeffA (p / 2) ε (‖f z‖ ^ 2) := by
    rw [coeffA]
    have := Real.rpow_pos_of_pos hxε (p / 2 - 2)
    have : 0 < p / 2 * ‖f z‖ ^ 2 + ε := by nlinarith
    positivity
  have hD : 0 ≤ coeffA (p / 2) ε (‖f z‖ ^ 2) * coeffC (p / 2) ε (‖f z‖ ^ 2) -
      ‖f z‖ ^ 2 * coeffB (p / 2) ε (‖f z‖ ^ 2) ^ 2 := by
    rw [coeff_discriminant hxε]
    have := Real.rpow_pos_of_pos hxε (2 * (p / 2) - 6)
    have : 0 ≤ p / 2 - 1 := by linarith
    have : 0 ≤ 2 * ε ^ 2 + 2 * (p / 2) * ε * ‖f z‖ ^ 2 + p / 2 * (p / 2 - 1) * (‖f z‖ ^ 2) ^ 2 := by
      positivity
    positivity
  refine nonneg_of_mul_nonneg_right ?_ hA
  rw [complete_square]
  positivity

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
  rw [hqc, hq, crossTerm]
  ring

/-- `(|w|²)^{q-2} = |w|^{2q-4}`. -/
private theorem sq_rpow_eq (w : ℂ) (q : ℝ) : (‖w‖ ^ 2) ^ (q - 2) = ‖w‖ ^ (2 * q - 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
  congr 1
  push_cast
  ring

/-- The value at `ε = 0` of the right-hand side of `eq:quadratic`. -/
private theorem limit_identity (q : ℝ) (w X E : ℂ) (hw : w ≠ 0) :
    coeffA q 0 (‖w‖ ^ 2) * ‖X‖ ^ 2 + 2 * (w * coeffB q 0 (‖w‖ ^ 2) * X * conj E).re +
      coeffC q 0 (‖w‖ ^ 2) * ‖E‖ ^ 2 =
        q ^ 2 * ‖w‖ ^ (2 * q - 4) * ‖w * X + ((q : ℂ) - 1) * E‖ ^ 2 := by
  have hx : 0 < ‖w‖ ^ 2 := by positivity
  obtain ⟨-, h2, h3⟩ := rpow_shift_eqs (q := q) hx
  rw [← sq_rpow_eq]
  simp only [coeffA, coeffB, coeffC, add_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [h2, h3]
  apply Complex.ofReal_injective
  push_cast
  rw [re_eq_add_conj]
  simp only [map_mul, map_add, map_sub, map_one, conj_ofReal, conj_conj, ← Complex.mul_conj']
  ring

/-- The limit `ε → 0⁺` at a point where `f ≠ 0`:
`𝒬 (|f|²+ε)^q → q² |f|^{2q-4} |h_q f|²`. -/
theorem tendsto_Qop_regPow (q : ℝ) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    Tendsto (fun ε => Qop c₁ c₂ (regPow q ε f) z) (𝓝[>] 0)
      (𝓝 (((q ^ 2 * ‖f z‖ ^ (2 * q - 4) * ‖hqc q c₁ c₂ f z‖ ^ 2 : ℝ) : ℂ))) := by
  let F : ℝ → ℝ := fun ε => coeffA q ε (‖f z‖ ^ 2) * ‖Lop c₁ c₂ f z‖ ^ 2 +
    2 * (f z * coeffB q ε (‖f z‖ ^ 2) * Lop c₁ c₂ f z * conj (crossTerm f z)).re +
    coeffC q ε (‖f z‖ ^ 2) * ‖crossTerm f z‖ ^ 2
  have hcont : ContinuousAt F 0 := by
    have hcoeff : ∀ X : ℝ, 0 < X → ContinuousAt (fun ε => coeffA q ε X) 0 ∧
        ContinuousAt (fun ε => coeffB q ε X) 0 ∧ ContinuousAt (fun ε => coeffC q ε X) 0 := by
      intro X hX
      have hsum : ContinuousAt (fun ε : ℝ => X + ε) 0 := by fun_prop
      have hb : ∀ a : ℝ, ContinuousAt (fun ε : ℝ => (X + ε) ^ a) 0 := fun a =>
        hsum.rpow_const (Or.inl (by rw [add_zero]; exact hX.ne'))
      have hA : ContinuousAt (fun ε : ℝ => q * X + ε) 0 := by fun_prop
      have hB : ContinuousAt (fun ε : ℝ => q * X + 2 * ε) 0 := by fun_prop
      have hC : ContinuousAt (fun ε : ℝ =>
          q * (q - 1) * X ^ 2 + 4 * (q - 1) * ε * X + 2 * ε ^ 2) 0 := by fun_prop
      exact ⟨(continuousAt_const.mul (hb (q - 2))).mul hA,
        (continuousAt_const.mul (hb (q - 3))).mul hB,
        (continuousAt_const.mul (hb (q - 4))).mul hC⟩
    obtain ⟨hA, hB, hC⟩ := hcoeff _ (pow_pos (norm_pos_iff.2 hz) 2)
    have hcross := Complex.continuous_re.continuousAt.comp
      (((continuousAt_const (y := f z)).mul
        (Complex.continuous_ofReal.continuousAt.comp hB)).mul
          (continuousAt_const (y := Lop c₁ c₂ f z)) |>.mul
            (continuousAt_const (y := conj (crossTerm f z))))
    exact ((hA.mul continuousAt_const).add (continuousAt_const.mul hcross)).add
      (hC.mul continuousAt_const)
  have hlim : Tendsto (fun ε => (F ε : ℂ)) (𝓝[>] 0) (𝓝 (F 0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
  have hF0 : F 0 = q ^ 2 * ‖f z‖ ^ (2 * q - 4) * ‖hqc q c₁ c₂ f z‖ ^ 2 := by
    simp only [F, hqc]
    exact limit_identity q (f z) (Lop c₁ c₂ f z) (crossTerm f z) hz
  rw [← hF0]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (Qop_regPow hε c₁ c₂ hf).symm

/-- The limit in the paper's form `|𝓛 F|²` for a local branch `F = exp(q ℓ)` of `f^q`
(proof of Theorem 1.1). -/
theorem tendsto_Qop_regPow_branch {q : ℝ} {f ℓ : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hℓ : AnalyticOnNhd ℂ ℓ V) (hexp : ∀ z ∈ V, exp (ℓ z) = f z)
    {z : ℂ × ℂ} (hz : z ∈ V) :
    Tendsto (fun ε => Qop (-1) 1 (regPow q ε f) z) (𝓝[>] 0)
      (𝓝 ((‖Lop (-1) 1 (fun x => exp (q * ℓ x)) z‖ ^ 2 : ℝ) : ℂ)) := by
  have hfz : f z ≠ 0 := by
    rw [← hexp z hz]
    exact Complex.exp_ne_zero _
  have hval : q ^ 2 * ‖f z‖ ^ (2 * q - 4) * ‖hqc q (-1) 1 f z‖ ^ 2 =
      ‖Lop (-1) 1 (fun x => exp (q * ℓ x)) z‖ ^ 2 := by
    rw [Lop_exp_mul_log hV hf hℓ hexp hz, hqc_neg_one_one, norm_mul, norm_mul, ← hexp z hz,
      Complex.norm_exp, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, ← Real.exp_mul]
    have hre : ((q - 2 : ℂ) * ℓ z).re = (q - 2) * (ℓ z).re := by
      simp [Complex.mul_re]
    rw [hre]
    have hsq : Real.exp ((q - 2) * (ℓ z).re) ^ 2 = Real.exp ((ℓ z).re * (2 * q - 4)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, hsq, sq_abs]
  rw [← hval]
  exact tendsto_Qop_regPow q (-1) 1 (hf z hz) hfz

end RudinDiag
```
<!-- /lean-source -->
