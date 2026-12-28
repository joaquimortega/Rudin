# 02 — Wirtinger calculus

**Lean module:** `RudinDiag.Wirtinger`.

**Source:** §1 ("Let $\partial_j$ and $\overline{\partial_j}$ stand for the Wirtinger derivatives
with respect to the variables $z_j$"); the identities $\Delta_j=4\partial_j\bar\partial_j$,
$\partial_j|f|^2=\bar f\,\partial_jf$, $\bar\partial_j|f|^2=f\,\overline{\partial_jf}$ used in the
proofs of Lemmas 1.2, 2.3, 3.4 and 3.5.

**Depends on:** `Basic.Defs` (Mathlib's `fderiv`, `Δ`, symmetry of second derivatives).
**Used by:** `Operators`, `Positivity`, `GreenDisc`, `GreenBidisc`, `Rigidity`.

Mathlib has no Wirtinger derivatives; this module provides a small, self-contained API.

## 1. Definitions

For $\varphi:\mathbb C\to\mathbb C$ and $z\in\mathbb C$ let $D\varphi(z)$ = `fderiv ℝ φ z`
(an $\mathbb R$-linear map $\mathbb C\to\mathbb C$, junk $0$ if $\varphi$ is not differentiable),
$\alpha=D\varphi(z)1$, $\beta=D\varphi(z)i$, and
$$\partial\varphi(z)=\tfrac12(\alpha-i\beta),\qquad\bar\partial\varphi(z)=\tfrac12(\alpha+i\beta)
\qquad(\texttt{wirt},\ \texttt{wirtBar}).$$
For $u:\mathbb C^2\to\mathbb C$ the partial operators act on slices:
`d₁ u z = wirt (fun w => u (w, z.2)) z.1`, `d₁b`, `d₂`, `d₂b` likewise, and
`lap₁ u z = Δ (fun w => u (w, z.2)) z.1`, `lap₂` likewise, where `Δ` is Mathlib's Laplacian
(`InnerProductSpace.laplacian`), which on $\mathbb C$ is
`iteratedFDeriv ℝ 2 φ z ![1,1] + iteratedFDeriv ℝ 2 φ z ![I,I]`
(`laplacian_eq_iteratedFDeriv_complexPlane`), i.e. $\varphi_{xx}+\varphi_{yy}$.

**Key identity.** If $\varphi$ is differentiable at $z$ then for all $v\in\mathbb C$
$$D\varphi(z)v=\partial\varphi(z)\,v+\bar\partial\varphi(z)\,\bar v. \tag{W}$$
Indeed both sides are $\mathbb R$-linear in $v$; at $v=1$ the right side is
$\frac12(\alpha-i\beta)+\frac12(\alpha+i\beta)=\alpha$ and at $v=i$ it is
$\frac i2(\alpha-i\beta)-\frac i2(\alpha+i\beta)=\beta$.

## 2. Statements and dependencies

| Lean | Statement | Proof uses |
| --- | --- | --- |
| `wirt_congr`, `wirtBar_congr` | depend only on the germ | `Filter.EventuallyEq.fderiv_eq` |
| `wirt_of_differentiableAt`, `wirtBar_of_differentiableAt` | holomorphic: $\partial\varphi=\varphi'$, $\bar\partial\varphi=0$ | `HasDerivAt.complexToReal_fderiv` |
| `wirt_conj`, `wirtBar_conj` | $\partial\bar\varphi=\overline{\bar\partial\varphi}$, $\bar\partial\bar\varphi=\overline{\partial\varphi}$ | `fderiv` of `conjCLE ∘ φ` |
| `wirt_add`, `wirt_const_mul`, … | linearity over $\mathbb C$ | `fderiv_add`, `fderiv_const_mul` |
| `wirt_mul`, `wirtBar_mul` | Leibniz | `fderiv_mul` |
| `wirt_comp`, `wirtBar_comp` | holomorphic outer $F$: factor $F'(\varphi)$ | chain rule, (W) |
| `wirt_comp_holomorphic`, `wirtBar_comp_holomorphic` | holomorphic inner $g$: factors $g'$, $\overline{g'}$ | chain rule, (W) |
| `wirt_wirtBar_comm` | $\partial\bar\partial=\bar\partial\partial$ on $C^2$ | `ContDiffAt.isSymmSndFDerivAt` |
| `laplacian_eq_four_wirt_wirtBar` | $\Delta=4\partial\bar\partial$ on $C^2$ | previous, `iteratedFDeriv_two_apply` |
| `contDiffAt_wirt`, `contDiffAt_wirtBar` | $C^{n+1}\Rightarrow C^n$ | `ContDiffAt.fderiv_right` |
| `d₁_eq_fderiv`, … | partials via the joint derivative | chain rule for `w ↦ (w, z.2)` |
| `contDiffAt_d₁`, … | $C^{n+1}\Rightarrow C^n$ | previous |
| `d₁_d₂_comm`, `d₁b_d₂b_comm`, `d₁_d₂b_comm`, `d₁b_d₂_comm`, `d₁_d₁b_comm`, `d₂_d₂b_comm` | mixed partials commute on $C^2$ | symmetry of $D^2u$ |
| `lap₁_eq`, `lap₂_eq` | $\Delta_j=4\partial_j\bar\partial_j$ | one-variable identity on slices |
| `d₁b_of_differentiableAt`, `d₁_of_differentiableAt`, … | holomorphic in two variables | slices are holomorphic |

## 3. Proofs

**Germs.** `fderiv ℝ φ z` only depends on the germ of $\varphi$ at $z$.

**Holomorphic functions.** If $\varphi$ is $\mathbb C$-differentiable at $z$ with derivative
$c$, then $D\varphi(z)v=cv$, so $\alpha=c$, $\beta=ic$, $\partial\varphi=\frac12(c-i\cdot ic)=c$
and $\bar\partial\varphi=\frac12(c+i\cdot ic)=0$.

**Conjugation.** $D(\bar\varphi)(z)=\overline{\,\cdot\,}\circ D\varphi(z)$, so $\alpha,\beta$ are
replaced by $\bar\alpha,\bar\beta$ and $\partial\bar\varphi=\frac12(\bar\alpha-i\bar\beta)
=\overline{\tfrac12(\alpha+i\beta)}=\overline{\bar\partial\varphi}$. (If $\varphi$ is not
differentiable neither is $\bar\varphi$ and both sides vanish; the hypothesis is harmless.)

**Linearity and Leibniz.** $D(\varphi\psi)(z)v=D\varphi(z)v\,\psi(z)+\varphi(z)\,D\psi(z)v$;
$\partial,\bar\partial$ are $\mathbb C$-linear in the pair $(\alpha,\beta)$.

**Chain rules.** For $F$ holomorphic at $\varphi(z)$:
$D(F\circ\varphi)(z)v=F'(\varphi(z))\,D\varphi(z)v$, so both Wirtinger derivatives are
multiplied by $F'(\varphi(z))$. For $g$ holomorphic at $z$ with $g'(z)=a$:
$D(\varphi\circ g)(z)v=D\varphi(g(z))(av)$; by (W) this is
$\partial\varphi\,av+\bar\partial\varphi\,\bar a\bar v$, so
$\partial(\varphi\circ g)=(\partial\varphi\circ g)\,a$ and
$\bar\partial(\varphi\circ g)=(\bar\partial\varphi\circ g)\,\bar a$.

**Second derivatives.** Let $\varphi$ be $C^2$ at $z$ (hence $C^2$, in particular
differentiable, on a neighbourhood). Write $B(v,w)=$ `fderiv ℝ (fderiv ℝ φ) z v w`; it is
symmetric (`ContDiffAt.isSymmSndFDerivAt`, `minSmoothness ℝ 2 = 2`). Near $z$,
$\bar\partial\varphi=\frac12(D\varphi(\cdot)1+iD\varphi(\cdot)i)$, whose derivative at $z$ in
direction $v$ is $\frac12(B(v,1)+iB(v,i))$. Hence
$$\partial\bar\partial\varphi(z)=\tfrac14\big[B(1,1)+iB(1,i)-iB(i,1)+B(i,i)\big]
=\tfrac14\big[B(1,1)+B(i,i)\big],$$
and the same value is obtained for $\bar\partial\partial\varphi(z)$. Since
`iteratedFDeriv ℝ 2 φ z ![v,w] = B(v,w)` (`iteratedFDeriv_two_apply`),
$\Delta\varphi(z)=B(1,1)+B(i,i)=4\partial\bar\partial\varphi(z)$.

**Regularity.** By definition `wirt φ = fun z => (fderiv ℝ φ z 1 - I * fderiv ℝ φ z I)/2`,
and `fderiv ℝ φ` is $C^n$ at $z$ if $\varphi$ is $C^{n+1}$ there.

**Two variables.** For $\iota(w)=(w,z_2)$, $D(u\circ\iota)(z_1)v=Du(z)(v,0)$ when $u$ is
differentiable at $z$; this gives `d₁_eq_fderiv` and its siblings, and shows that near any
point where $u$ is $C^{n+1}$ the function `d₁ u` coincides with
$x\mapsto\frac12(Du(x)(1,0)-iDu(x)(i,0))$, which is $C^n$. Every mixed second partial at $z$
is a fixed $\mathbb C$-linear combination of the values $D^2u(z)(a,b)$ with
$a\in\{(1,0),(i,0)\}$, $b\in\{(0,1),(0,i)\}$ (or both in the same slot); exchanging the
order of the two operators exchanges $a$ and $b$, so symmetry of $D^2u(z)$ gives the six
commutation rules.

**Slice Laplacians.** By definition `d₁ (d₁b u) z` is literally
`wirt (wirtBar (fun w => u (w, z.2))) z.1`, because the second coordinate of `(w, z.2)` is
`z.2`. So `lap₁_eq` is the one-variable identity applied to the $C^2$ slice
$w\mapsto u(w,z_2)$.

**Holomorphic functions of two variables.** If $f$ is $\mathbb C$-differentiable at $z$,
the slice $w\mapsto f(w,z_2)$ is $\mathbb C$-differentiable at $z_1$ with derivative
`fderiv ℂ f z (1,0)`, so `d₁ f z = fderiv ℂ f z (1,0)` and `d₁b f z = 0`.

## 4. Lemmas to add during implementation

The downstream calculus (modules 03, 04) needs two-variable versions of the product,
conjugation and chain rules (`d₁_mul`, `d₁b_conj`, `d₂_comp`, …), obtained from the
one-variable ones on slices, and **neighbourhood versions** (`EqOn` on an open set $V$):
to differentiate a computed first derivative once more one needs the formula on a
neighbourhood, not only at a point. Recommended pattern: state rules as
`∀ x ∈ V, d₁ (fun y => u y * v y) x = …` for $V$ open, with hypotheses
`ContDiffOn ℝ n u V`, and conclude pointwise statements by `wirt_congr`.

For a holomorphic $f$ on an open set $V$, the functions `d₁ f`, `d₂ f`, `d₁ (d₂ f)` are again
holomorphic on $V$ (they coincide on $V$ with `fun x => fderiv ℂ f x (1,0)` etc., and
`AnalyticOnNhd.fderiv`).

## 5. Revisions after review (reviews/blueprint-review-02-04-calculus.md)

No statement was false. Adopted:
* `wirt_conj`, `wirtBar_conj` are now unconditional.
* New API: real-outer chain rules `wirt_ofReal_comp`, `wirtBar_ofReal_comp` (needed for
  `χ(|f|²)` with real `χ ∈ {φ', φ'', A, B}`); two-variable germ congruence `d₁_congr_nhds`, …,
  `lap₂_congr_nhds`, `Filter.EventuallyEq.d₁`, …; definitional swap rules `d₁_comp_swap`, …;
  `analyticOnNhd_d₁`, `analyticOnNhd_d₂`, `deriv_slice₁`, `deriv_slice₂`.
* **Pattern:** do *not* restate every rule on open sets. Use the pointwise rules together with
  `ContDiffAt.eventually` / `AnalyticAt.eventually_analyticAt` and `filter_upwards` to get
  `=ᶠ[𝓝 z]` versions, then the congruence lemmas to differentiate once more.
* Roughly 40 further small lemmas will be needed by modules 03–04 (two-variable Leibniz/sum rules,
  derivatives of `δ = z₁ - z₂` and `δ̄`, `d₁ |f|² = f̄ d₁ f`, dilation rule, eventual commutation,
  `lap₁_lap₂_comm`); they are WP1-internal helpers (list in the review, §5.A).

## Exact Lean declarations

<!-- lean-source: RudinDiag/Wirtinger.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# Wirtinger calculus

Wirtinger derivatives `∂ = (∂ₓ - i ∂ᵧ)/2` and `∂̄ = (∂ₓ + i ∂ᵧ)/2` of functions `ℂ → ℂ`,
defined through the real Fréchet derivative, and their partial versions for functions of
two complex variables `ℂ × ℂ → ℂ`.  The Laplacian is Mathlib's `Δ`
(`InnerProductSpace.laplacian`).

These operators are total functions: where the function is not real-differentiable they
return junk values (Mathlib's `fderiv` is `0` there).  All calculus rules carry the
appropriate differentiability hypotheses.

Besides the statements of the blueprint, this file provides the calculus API used by
`RudinDiag.Operators` and `RudinDiag.Positivity`: two-variable Leibniz, sum and chain rules,
derivatives of `z₁ - z₂` and of its conjugate, conjugation rules, and eventual (germ) versions
of the commutation rules.  Second-order commutation is proved once for the general
first-order operators `wop a b s` (`wop_comm`), of which all Wirtinger derivatives are
instances (`PW`).

Blueprint: `blueprint/modules/02-wirtinger.md`.
-/

@[expose] public noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian

namespace RudinDiag

/-! ## One variable -/

/-- The Wirtinger derivative `∂φ = (∂ₓφ - i ∂ᵧφ)/2`. -/
def wirt (φ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ φ z 1 - I * fderiv ℝ φ z I) / 2

/-- The conjugate Wirtinger derivative `∂̄φ = (∂ₓφ + i ∂ᵧφ)/2`. -/
def wirtBar (φ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) / 2

/-- Every real-linear map `L : ℂ → ℂ` is `v ↦ a v + b v̄` with `a = (L 1 - i L i)/2` and
`b = (L 1 + i L i)/2`. -/
theorem clm_apply_eq (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = (L 1 - I * L I) / 2 * v + (L 1 + I * L I) / 2 * conj v := by
  have h1 : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  have h2 : L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L I := by
    conv_lhs => rw [h1]
    rw [map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]
  have h3 : conj v = (v.re : ℂ) - v.im * I := by apply Complex.ext <;> simp
  have h4 : v = (v.re : ℂ) + v.im * I := (Complex.re_add_im v).symm
  rw [h2]
  linear_combination (-(L 1 - I * L I) / 2) * h4 + (-(L 1 + I * L I) / 2) * h3 +
    (v.im * L I) * I_sq

/-- The identity `Dφ(z) v = ∂φ(z) v + ∂̄φ(z) v̄` (it holds for every `φ`). -/
theorem fderiv_apply_eq_wirt (φ : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ φ z v = wirt φ z * v + wirtBar φ z * conj v :=
  clm_apply_eq _ _

theorem wirt_congr {φ ψ : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) : wirt φ z = wirt ψ z := by
  simp only [wirt, h.fderiv_eq]

theorem wirtBar_congr {φ ψ : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    wirtBar φ z = wirtBar ψ z := by
  simp only [wirtBar, h.fderiv_eq]

/-- For a complex-differentiable function, `∂φ = φ'`. -/
theorem wirt_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ φ z) :
    wirt φ z = deriv φ z := by
  simp only [wirt, h.hasDerivAt.complexToReal_fderiv.fderiv, smul_apply, one_apply_eq_self,
    smul_eq_mul]
  linear_combination (-deriv φ z / 2) * I_sq

/-- For a complex-differentiable function, `∂̄φ = 0`. -/
theorem wirtBar_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ φ z) :
    wirtBar φ z = 0 := by
  simp only [wirtBar, h.hasDerivAt.complexToReal_fderiv.fderiv, smul_apply, one_apply_eq_self,
    smul_eq_mul]
  linear_combination (deriv φ z / 2) * I_sq

theorem wirt_conj (φ : ℂ → ℂ) (z : ℂ) :
    wirt (fun w => conj (φ w)) z = conj (wirtBar φ z) := by
  have : (fun w => conj (φ w)) = conjCLE ∘ φ := rfl
  simp only [wirt, wirtBar, this, conjCLE.comp_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

theorem wirtBar_conj (φ : ℂ → ℂ) (z : ℂ) :
    wirtBar (fun w => conj (φ w)) z = conj (wirt φ z) := by
  have : (fun w => conj (φ w)) = conjCLE ∘ φ := rfl
  simp only [wirt, wirtBar, this, conjCLE.comp_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_div₀, map_sub, map_mul, conj_I, map_ofNat]
  ring

theorem wirt_add {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) : wirt (fun w => φ w + ψ w) z = wirt φ z + wirt ψ z := by
  simp only [wirt, fderiv_fun_add hφ hψ, add_apply]
  ring

theorem wirtBar_add {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirtBar (fun w => φ w + ψ w) z = wirtBar φ z + wirtBar ψ z := by
  simp only [wirtBar, fderiv_fun_add hφ hψ, add_apply]
  ring

theorem wirt_sub {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) : wirt (fun w => φ w - ψ w) z = wirt φ z - wirt ψ z := by
  simp only [wirt, fderiv_fun_sub hφ hψ, sub_apply]
  ring

theorem wirtBar_sub {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirtBar (fun w => φ w - ψ w) z = wirtBar φ z - wirtBar ψ z := by
  simp only [wirtBar, fderiv_fun_sub hφ hψ, sub_apply]
  ring

theorem wirt_neg (φ : ℂ → ℂ) (z : ℂ) : wirt (fun w => -φ w) z = -wirt φ z := by
  simp only [wirt, fderiv_fun_neg, neg_apply]
  ring

theorem wirtBar_neg (φ : ℂ → ℂ) (z : ℂ) : wirtBar (fun w => -φ w) z = -wirtBar φ z := by
  simp only [wirtBar, fderiv_fun_neg, neg_apply]
  ring

theorem wirt_const (c z : ℂ) : wirt (fun _ => c) z = 0 := by
  simp only [wirt, fderiv_const_apply, zero_apply, mul_zero, sub_zero, zero_div]

theorem wirtBar_const (c z : ℂ) : wirtBar (fun _ => c) z = 0 := by
  simp only [wirtBar, fderiv_const_apply, zero_apply, mul_zero, add_zero, zero_div]

theorem wirt_const_mul (c : ℂ) {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    wirt (fun w => c * φ w) z = c * wirt φ z := by
  simp only [wirt, fderiv_const_mul hφ, smul_apply, smul_eq_mul]
  ring

theorem wirtBar_const_mul (c : ℂ) {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    wirtBar (fun w => c * φ w) z = c * wirtBar φ z := by
  simp only [wirtBar, fderiv_const_mul hφ, smul_apply, smul_eq_mul]
  ring

/-- Leibniz rule for `∂`. -/
theorem wirt_mul {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirt (fun w => φ w * ψ w) z = wirt φ z * ψ z + φ z * wirt ψ z := by
  simp only [wirt, fderiv_fun_mul hφ hψ, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Leibniz rule for `∂̄`. -/
theorem wirtBar_mul {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirtBar (fun w => φ w * ψ w) z = wirtBar φ z * ψ z + φ z * wirtBar ψ z := by
  simp only [wirtBar, fderiv_fun_mul hφ hψ, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Chain rule with a holomorphic outer function. -/
theorem wirt_comp {F φ : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F (φ z))
    (hφ : DifferentiableAt ℝ φ z) : wirt (fun w => F (φ w)) z = deriv F (φ z) * wirt φ z := by
  have h := hF.hasDerivAt.complexToReal_fderiv.comp z hφ.hasFDerivAt
  have e : (fun w => F (φ w)) = F ∘ φ := rfl
  simp only [wirt, e, h.fderiv, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    smul_eq_mul]
  ring

/-- Chain rule with a holomorphic outer function. -/
theorem wirtBar_comp {F φ : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F (φ z))
    (hφ : DifferentiableAt ℝ φ z) :
    wirtBar (fun w => F (φ w)) z = deriv F (φ z) * wirtBar φ z := by
  have h := hF.hasDerivAt.complexToReal_fderiv.comp z hφ.hasFDerivAt
  have e : (fun w => F (φ w)) = F ∘ φ := rfl
  simp only [wirtBar, e, h.fderiv, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    smul_eq_mul]
  ring

/-- The real derivative of `w ↦ (χ (g w) : ℂ)` for a real outer function `χ`. -/
private theorem fderiv_ofReal_comp_apply {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun w => (χ (g w) : ℂ)) z v =
      ((deriv χ (g z) : ℝ) : ℂ) * fderiv ℝ (fun w => (g w : ℂ)) z v := by
  have h1 : HasFDerivAt (fun w => χ (g w)) ((deriv χ (g z)) • fderiv ℝ g z) z :=
    hχ.hasDerivAt.comp_hasFDerivAt z hg.hasFDerivAt
  have h2 := ofRealCLM.hasFDerivAt.comp z h1
  have h3 := ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt
  have e1 : (fun w => (χ (g w) : ℂ)) = ofRealCLM ∘ (fun w => χ (g w)) := rfl
  have e2 : (fun w => (g w : ℂ)) = ofRealCLM ∘ g := rfl
  simp only [e1, e2, h2.fderiv, h3.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    smul_eq_mul, ofRealCLM_apply, ofReal_mul]

/-- Chain rule with a real outer function applied to a real-valued function. -/
theorem wirt_ofReal_comp {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    wirt (fun w => (χ (g w) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * wirt (fun w => (g w : ℂ)) z := by
  simp only [wirt, fderiv_ofReal_comp_apply hχ hg]
  ring

theorem wirtBar_ofReal_comp {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    wirtBar (fun w => (χ (g w) : ℂ)) z =
      ((deriv χ (g z) : ℝ) : ℂ) * wirtBar (fun w => (g w : ℂ)) z := by
  simp only [wirtBar, fderiv_ofReal_comp_apply hχ hg]
  ring

/-- Chain rule with a holomorphic inner function. -/
theorem wirt_comp_holomorphic {φ g : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (g z))
    (hg : DifferentiableAt ℂ g z) : wirt (fun w => φ (g w)) z = wirt φ (g z) * deriv g z := by
  have h := hφ.hasFDerivAt.comp z hg.hasDerivAt.complexToReal_fderiv
  have e : (fun w => φ (g w)) = φ ∘ g := rfl
  simp only [wirt, e, h.fderiv, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    smul_eq_mul]
  rw [mul_one, clm_apply_eq (fderiv ℝ φ (g z)) (deriv g z),
    clm_apply_eq (fderiv ℝ φ (g z)) (_ * I)]
  simp only [map_mul, conj_I]
  linear_combination (((fderiv ℝ φ (g z) 1 + I * fderiv ℝ φ (g z) I) / 2 * conj (deriv g z) -
    (fderiv ℝ φ (g z) 1 - I * fderiv ℝ φ (g z) I) / 2 * deriv g z) / 2) * I_sq

/-- Chain rule with a holomorphic inner function. -/
theorem wirtBar_comp_holomorphic {φ g : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (g z))
    (hg : DifferentiableAt ℂ g z) :
    wirtBar (fun w => φ (g w)) z = wirtBar φ (g z) * conj (deriv g z) := by
  have h := hφ.hasFDerivAt.comp z hg.hasDerivAt.complexToReal_fderiv
  have e : (fun w => φ (g w)) = φ ∘ g := rfl
  simp only [wirtBar, e, h.fderiv, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    smul_eq_mul]
  rw [mul_one, clm_apply_eq (fderiv ℝ φ (g z)) (deriv g z),
    clm_apply_eq (fderiv ℝ φ (g z)) (_ * I)]
  simp only [map_mul, conj_I]
  linear_combination (((fderiv ℝ φ (g z) 1 - I * fderiv ℝ φ (g z) I) / 2 * deriv g z -
    (fderiv ℝ φ (g z) 1 + I * fderiv ℝ φ (g z) I) / 2 * conj (deriv g z)) / 2) * I_sq

/-! ### First-order operators `u ↦ (Du a + s Du b)/2`

All Wirtinger derivatives (in one or two variables) are of this form at points of
differentiability.  Commutation of two such operators on `C²` functions is a consequence of
the symmetry of the second derivative. -/

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order operator `u ↦ (Du(x) a + s Du(x) b) / 2`. -/
def wop (a b : E) (s : ℂ) (u : E → ℂ) (x : E) : ℂ :=
  (fderiv ℝ u x a + s * fderiv ℝ u x b) / 2

private theorem hasFDerivAt_wop {a b : E} {s : ℂ} {u : E → ℂ} {z : E}
    (hd : DifferentiableAt ℝ (fderiv ℝ u) z) :
    HasFDerivAt (wop a b s u) ((2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ a).comp
      (fderiv ℝ (fderiv ℝ u) z) + s • (ContinuousLinearMap.apply ℝ ℂ b).comp
        (fderiv ℝ (fderiv ℝ u) z))) z := by
  have h1 := (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp z hd.hasFDerivAt
  have h2 := (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp z hd.hasFDerivAt
  have e : wop a b s u = fun x => (2 : ℂ)⁻¹ * (fderiv ℝ u x a + s * fderiv ℝ u x b) := by
    funext x
    rw [wop, div_eq_inv_mul]
  rw [e]
  exact (h1.add (h2.const_mul s)).const_mul (2 : ℂ)⁻¹

theorem differentiableAt_wop {a b : E} {s : ℂ} {u : E → ℂ} {z : E}
    (hd : DifferentiableAt ℝ (fderiv ℝ u) z) : DifferentiableAt ℝ (wop a b s u) z :=
  (hasFDerivAt_wop hd).differentiableAt

theorem fderiv_wop_apply {a b : E} {s : ℂ} {u : E → ℂ} {z : E}
    (hd : DifferentiableAt ℝ (fderiv ℝ u) z) (v : E) :
    fderiv ℝ (wop a b s u) z v =
      (fderiv ℝ (fderiv ℝ u) z v a + s * fderiv ℝ (fderiv ℝ u) z v b) / 2 := by
  rw [(hasFDerivAt_wop hd).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

/-- Second-order operators of the form `wop ∘ wop` commute when the second derivative is
symmetric. -/
theorem wop_comm {a b a' b' : E} {s s' : ℂ} {u : E → ℂ} {z : E}
    (hs : IsSymmSndFDerivAt ℝ u z) (hd : DifferentiableAt ℝ (fderiv ℝ u) z) :
    wop a b s (wop a' b' s' u) z = wop a' b' s' (wop a b s u) z := by
  simp only [wop, fderiv_wop_apply hd]
  rw [hs a a', hs a b', hs b a', hs b b']
  ring

theorem contDiffAt_wop {n : ℕ} {a b : E} {s : ℂ} {u : E → ℂ} {z : E}
    (h : ContDiffAt ℝ (n + 1) u z) : ContDiffAt ℝ n (wop a b s u) z := by
  have hf : ContDiffAt ℝ n (fderiv ℝ u) z := h.fderiv_right le_rfl
  exact ((hf.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hf.clm_apply contDiffAt_const))).div_const 2

/-- A `C²` function has a differentiable derivative. -/
theorem differentiableAt_fderiv_of_contDiffAt {u : E → ℂ} {z : E} (h : ContDiffAt ℝ 2 u z) :
    DifferentiableAt ℝ (fderiv ℝ u) z :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

/-- A function that is `C^{n+1}` at `z` is differentiable near `z`. -/
theorem eventually_differentiableAt_of_contDiffAt {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} {z : E} (h : ContDiffAt ℝ (n + 1) u z) :
    ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ u x :=
  (h.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by simp)

end Directional

theorem wirt_eq_wop : wirt = wop (1 : ℂ) I (-I) := by
  funext φ z
  simp only [wirt, wop]
  ring

theorem wirtBar_eq_wop : wirtBar = wop (1 : ℂ) I I := rfl

/-- Mixed Wirtinger derivatives commute for `C²` functions. -/
theorem wirt_wirtBar_comm {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    wirt (wirtBar φ) z = wirtBar (wirt φ) z := by
  rw [wirt_eq_wop, wirtBar_eq_wop]
  exact wop_comm (h.isSymmSndFDerivAt (by simp)) (differentiableAt_fderiv_of_contDiffAt h)

/-- `Δ = 4 ∂ ∂̄` for `C²` functions. -/
theorem laplacian_eq_four_wirt_wirtBar {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    Δ φ z = 4 * wirt (wirtBar φ) z := by
  have hs := h.isSymmSndFDerivAt (by simp)
  have hd := differentiableAt_fderiv_of_contDiffAt h
  rw [laplacian_eq_iteratedFDeriv_complexPlane, wirt_eq_wop, wirtBar_eq_wop]
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    wop, fderiv_wop_apply hd]
  rw [hs 1 I]
  linear_combination (fderiv ℝ (fderiv ℝ φ) z I I) * I_sq

theorem contDiffAt_wirt {n : ℕ} {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ (n + 1) φ z) :
    ContDiffAt ℝ n (wirt φ) z := by
  rw [wirt_eq_wop]
  exact contDiffAt_wop h

theorem contDiffAt_wirtBar {n : ℕ} {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ (n + 1) φ z) :
    ContDiffAt ℝ n (wirtBar φ) z :=
  contDiffAt_wop h

/-! ## Two variables: partial Wirtinger derivatives -/

/-- `∂₁u(z) = ∂(w ↦ u(w, z₂))(z₁)`. -/
def d₁ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirt (fun w => u (w, z.2)) z.1

/-- `∂̄₁u(z) = ∂̄(w ↦ u(w, z₂))(z₁)`. -/
def d₁b (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirtBar (fun w => u (w, z.2)) z.1

/-- `∂₂u(z) = ∂(w ↦ u(z₁, w))(z₂)`. -/
def d₂ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirt (fun w => u (z.1, w)) z.2

/-- `∂̄₂u(z) = ∂̄(w ↦ u(z₁, w))(z₂)`. -/
def d₂b (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirtBar (fun w => u (z.1, w)) z.2

/-- The Laplacian `Δ₁` in the first variable. -/
def lap₁ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := Δ (fun w => u (w, z.2)) z.1

/-- The Laplacian `Δ₂` in the second variable. -/
def lap₂ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := Δ (fun w => u (z.1, w)) z.2

/-! ### Slices -/

section Slices

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

theorem hasFDerivAt_slice₁ {u : E₁ × E₂ → F} {L : E₁ × E₂ →L[𝕜] F} {z : E₁ × E₂}
    (h : HasFDerivAt u L z) :
    HasFDerivAt (fun w => u (w, z.2)) (L.comp (ContinuousLinearMap.inl 𝕜 E₁ E₂)) z.1 :=
  h.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)

theorem hasFDerivAt_slice₂ {u : E₁ × E₂ → F} {L : E₁ × E₂ →L[𝕜] F} {z : E₁ × E₂}
    (h : HasFDerivAt u L z) :
    HasFDerivAt (fun w => u (z.1, w)) (L.comp (ContinuousLinearMap.inr 𝕜 E₁ E₂)) z.2 :=
  h.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)

theorem differentiableAt_slice₁ {u : E₁ × E₂ → F} {z : E₁ × E₂} (h : DifferentiableAt 𝕜 u z) :
    DifferentiableAt 𝕜 (fun w => u (w, z.2)) z.1 :=
  (hasFDerivAt_slice₁ h.hasFDerivAt).differentiableAt

theorem differentiableAt_slice₂ {u : E₁ × E₂ → F} {z : E₁ × E₂} (h : DifferentiableAt 𝕜 u z) :
    DifferentiableAt 𝕜 (fun w => u (z.1, w)) z.2 :=
  (hasFDerivAt_slice₂ h.hasFDerivAt).differentiableAt

theorem tendsto_slice₁ (z : E₁ × E₂) : Tendsto (fun w : E₁ => (w, z.2)) (𝓝 z.1) (𝓝 z) := by
  have : Continuous (fun w : E₁ => (w, z.2)) := by fun_prop
  simpa using this.tendsto z.1

theorem tendsto_slice₂ (z : E₁ × E₂) : Tendsto (fun w : E₂ => (z.1, w)) (𝓝 z.2) (𝓝 z) := by
  have : Continuous (fun w : E₂ => (z.1, w)) := by fun_prop
  simpa using this.tendsto z.2

end Slices

/-! ### Germ congruence -/

theorem d₁_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : d₁ u z = d₁ v z :=
  wirt_congr ((tendsto_slice₁ z).eventually h)

theorem d₁b_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    d₁b u z = d₁b v z :=
  wirtBar_congr ((tendsto_slice₁ z).eventually h)

theorem d₂_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : d₂ u z = d₂ v z :=
  wirt_congr ((tendsto_slice₂ z).eventually h)

theorem d₂b_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    d₂b u z = d₂b v z :=
  wirtBar_congr ((tendsto_slice₂ z).eventually h)

theorem lap₁_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    lap₁ u z = lap₁ v z :=
  (laplacian_congr_nhds (f₁ := fun w => u (w, z.2)) (f₂ := fun w => v (w, z.2))
    ((tendsto_slice₁ z).eventually h)).self_of_nhds

theorem lap₂_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    lap₂ u z = lap₂ v z :=
  (laplacian_congr_nhds (f₁ := fun w => u (z.1, w)) (f₂ := fun w => v (z.1, w))
    ((tendsto_slice₂ z).eventually h)).self_of_nhds

theorem _root_.Filter.EventuallyEq.d₁ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₁ u =ᶠ[𝓝 z] RudinDiag.d₁ v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using d₁_congr_nhds hy

theorem _root_.Filter.EventuallyEq.d₁b {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₁b u =ᶠ[𝓝 z] RudinDiag.d₁b v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using d₁b_congr_nhds hy

theorem _root_.Filter.EventuallyEq.d₂ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₂ u =ᶠ[𝓝 z] RudinDiag.d₂ v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using d₂_congr_nhds hy

theorem _root_.Filter.EventuallyEq.d₂b {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₂b u =ᶠ[𝓝 z] RudinDiag.d₂b v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using d₂b_congr_nhds hy

theorem _root_.Filter.EventuallyEq.lap₁ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.lap₁ u =ᶠ[𝓝 z] RudinDiag.lap₁ v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using lap₁_congr_nhds hy

theorem _root_.Filter.EventuallyEq.lap₂ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.lap₂ u =ᶠ[𝓝 z] RudinDiag.lap₂ v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using lap₂_congr_nhds hy

/-! ### Swapping the variables (definitional) -/

theorem d₁_comp_swap (u : ℂ × ℂ → ℂ) : d₁ (fun x => u x.swap) = fun x => d₂ u x.swap := rfl

theorem d₂_comp_swap (u : ℂ × ℂ → ℂ) : d₂ (fun x => u x.swap) = fun x => d₁ u x.swap := rfl

theorem d₁b_comp_swap (u : ℂ × ℂ → ℂ) : d₁b (fun x => u x.swap) = fun x => d₂b u x.swap := rfl

theorem d₂b_comp_swap (u : ℂ × ℂ → ℂ) : d₂b (fun x => u x.swap) = fun x => d₁b u x.swap := rfl

/-- The partial Wirtinger derivatives in terms of the joint real derivative. -/
theorem d₁_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₁ u z = (fderiv ℝ u z (1, 0) - I * fderiv ℝ u z (I, 0)) / 2 := by
  simp only [d₁, wirt, (hasFDerivAt_slice₁ h.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]

theorem d₁b_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₁b u z = (fderiv ℝ u z (1, 0) + I * fderiv ℝ u z (I, 0)) / 2 := by
  simp only [d₁b, wirtBar, (hasFDerivAt_slice₁ h.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

theorem d₂_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₂ u z = (fderiv ℝ u z (0, 1) - I * fderiv ℝ u z (0, I)) / 2 := by
  simp only [d₂, wirt, (hasFDerivAt_slice₂ h.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

theorem d₂b_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₂b u z = (fderiv ℝ u z (0, 1) + I * fderiv ℝ u z (0, I)) / 2 := by
  simp only [d₂b, wirtBar, (hasFDerivAt_slice₂ h.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-! ### The four partial operators as instances of `wop` -/

/-- Labels for the four partial Wirtinger operators `∂₁, ∂̄₁, ∂₂, ∂̄₂`. -/
inductive PW
  | d1
  | d1b
  | d2
  | d2b

namespace PW

/-- The operator with a given label. -/
def op : PW → (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ
  | d1 => RudinDiag.d₁
  | d1b => RudinDiag.d₁b
  | d2 => RudinDiag.d₂
  | d2b => RudinDiag.d₂b

/-- First direction. -/
def a : PW → ℂ × ℂ
  | d1 => (1, 0)
  | d1b => (1, 0)
  | d2 => (0, 1)
  | d2b => (0, 1)

/-- Second direction. -/
def b : PW → ℂ × ℂ
  | d1 => (I, 0)
  | d1b => (I, 0)
  | d2 => (0, I)
  | d2b => (0, I)

/-- The coefficient of the second direction. -/
def s : PW → ℂ
  | d1 => -I
  | d1b => I
  | d2 => -I
  | d2b => I

theorem op_eq_wop (o : PW) {u : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (h : DifferentiableAt ℝ u x) :
    o.op u x = wop o.a o.b o.s u x := by
  cases o <;> simp only [op, a, b, s, wop, d₁_eq_fderiv h, d₁b_eq_fderiv h, d₂_eq_fderiv h,
      d₂b_eq_fderiv h] <;> ring

theorem congr_nhds (o : PW) {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    o.op u z = o.op v z := by
  cases o
  · exact d₁_congr_nhds h
  · exact d₁b_congr_nhds h
  · exact d₂_congr_nhds h
  · exact d₂b_congr_nhds h

theorem eventuallyEq_wop (o : PW) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ u x) : o.op u =ᶠ[𝓝 z] wop o.a o.b o.s u :=
  h.mono fun _ hx => o.op_eq_wop hx

theorem contDiffAt (o : PW) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (h : ContDiffAt ℝ (n + 1) u z) : ContDiffAt ℝ n (o.op u) z :=
  (contDiffAt_wop h).congr_of_eventuallyEq
    (o.eventuallyEq_wop (eventually_differentiableAt_of_contDiffAt h))

/-- Any two partial Wirtinger operators commute on `C²` functions. -/
theorem comm (o o' : PW) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    o.op (o'.op u) z = o'.op (o.op u) z := by
  have hev := eventually_differentiableAt_of_contDiffAt (n := 1) h
  have hd := differentiableAt_fderiv_of_contDiffAt h
  rw [o.congr_nhds (o'.eventuallyEq_wop hev), o'.congr_nhds (o.eventuallyEq_wop hev),
    o.op_eq_wop (differentiableAt_wop hd), o'.op_eq_wop (differentiableAt_wop hd)]
  exact wop_comm (h.isSymmSndFDerivAt (by simp)) hd

/-- Eventual form of `PW.comm`. -/
theorem comm_eventually (o o' : PW) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    o.op (o'.op u) =ᶠ[𝓝 z] o'.op (o.op u) := by
  filter_upwards [h.eventually (by simp)] with y hy using comm o o' hy

end PW

theorem contDiffAt_d₁ {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₁ u) z :=
  PW.d1.contDiffAt h

theorem contDiffAt_d₁b {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₁b u) z :=
  PW.d1b.contDiffAt h

theorem contDiffAt_d₂ {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₂ u) z :=
  PW.d2.contDiffAt h

theorem contDiffAt_d₂b {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₂b u) z :=
  PW.d2b.contDiffAt h

/-- Partial Wirtinger derivatives commute for `C²` functions (all six pairs are recorded). -/
theorem d₁_d₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₂ u) z = d₂ (d₁ u) z :=
  PW.comm .d1 .d2 h

theorem d₁b_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁b (d₂b u) z = d₂b (d₁b u) z :=
  PW.comm .d1b .d2b h

theorem d₁_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₂b u) z = d₂b (d₁ u) z :=
  PW.comm .d1 .d2b h

theorem d₁b_d₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁b (d₂ u) z = d₂ (d₁b u) z :=
  PW.comm .d1b .d2 h

theorem d₁_d₁b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₁b u) z = d₁b (d₁ u) z :=
  PW.comm .d1 .d1b h

theorem d₂_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₂ (d₂b u) z = d₂b (d₂ u) z :=
  PW.comm .d2 .d2b h

theorem lap₁_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    lap₁ u z = 4 * d₁ (d₁b u) z :=
  laplacian_eq_four_wirt_wirtBar (h.comp z.1 (contDiffAt_id.prodMk contDiffAt_const))

theorem lap₂_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    lap₂ u z = 4 * d₂ (d₂b u) z :=
  laplacian_eq_four_wirt_wirtBar (h.comp z.2 (contDiffAt_const.prodMk contDiffAt_id))

/-! ### Holomorphic functions of two variables -/

theorem hasDerivAt_slice₁_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (h : DifferentiableAt ℂ f z) :
    HasDerivAt (fun w => f (w, z.2)) (fderiv ℂ f z (1, 0)) z.1 := by
  simpa using (hasFDerivAt_slice₁ h.hasFDerivAt).hasDerivAt

theorem hasDerivAt_slice₂_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (h : DifferentiableAt ℂ f z) :
    HasDerivAt (fun w => f (z.1, w)) (fderiv ℂ f z (0, 1)) z.2 := by
  simpa using (hasFDerivAt_slice₂ h.hasFDerivAt).hasDerivAt

/-- For a holomorphic function of two variables, `∂̄ⱼ f = 0` and `∂ⱼ f` is the complex
partial derivative. -/
theorem d₁b_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₁b f z = 0 :=
  wirtBar_of_differentiableAt (hasDerivAt_slice₁_of_differentiableAt h).differentiableAt

theorem d₂b_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₂b f z = 0 :=
  wirtBar_of_differentiableAt (hasDerivAt_slice₂_of_differentiableAt h).differentiableAt

theorem d₁_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₁ f z = fderiv ℂ f z (1, 0) :=
  (wirt_of_differentiableAt (hasDerivAt_slice₁_of_differentiableAt h).differentiableAt).trans
    (hasDerivAt_slice₁_of_differentiableAt h).deriv

theorem d₂_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₂ f z = fderiv ℂ f z (0, 1) :=
  (wirt_of_differentiableAt (hasDerivAt_slice₂_of_differentiableAt h).differentiableAt).trans
    (hasDerivAt_slice₂_of_differentiableAt h).deriv

theorem d₁_eventuallyEq_fderiv {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    d₁ f =ᶠ[𝓝 z] fun x => fderiv ℂ f x (1, 0) := by
  filter_upwards [hf.eventually_analyticAt] with x hx using
    d₁_of_differentiableAt hx.differentiableAt

theorem d₂_eventuallyEq_fderiv {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    d₂ f =ᶠ[𝓝 z] fun x => fderiv ℂ f x (0, 1) := by
  filter_upwards [hf.eventually_analyticAt] with x hx using
    d₂_of_differentiableAt hx.differentiableAt

theorem d₁b_eventuallyEq_zero {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    d₁b f =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [hf.eventually_analyticAt] with x hx using
    d₁b_of_differentiableAt hx.differentiableAt

theorem d₂b_eventuallyEq_zero {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    d₂b f =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [hf.eventually_analyticAt] with x hx using
    d₂b_of_differentiableAt hx.differentiableAt

/-- The partial derivatives of a function analytic at `z` are analytic at `z`. -/
theorem analyticAt_d₁ {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (d₁ f) z := by
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  have hfV : AnalyticOnNhd ℂ f V := fun x hx => hV hx
  have h1 : AnalyticAt ℂ (fun x => fderiv ℂ f x (1, 0)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp
      (hfV.fderiv z hzV)
  exact h1.congr (d₁_eventuallyEq_fderiv hf).symm

theorem analyticAt_d₂ {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (d₂ f) z := by
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  have hfV : AnalyticOnNhd ℂ f V := fun x hx => hV hx
  have h1 : AnalyticAt ℂ (fun x => fderiv ℂ f x (0, 1)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
      (hfV.fderiv z hzV)
  exact h1.congr (d₂_eventuallyEq_fderiv hf).symm

/-- The partial derivatives of a holomorphic function are holomorphic. -/
theorem analyticOnNhd_d₁ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (_hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (d₁ f) U :=
  fun x hx => analyticAt_d₁ (hf x hx)

theorem analyticOnNhd_d₂ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (_hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (d₂ f) U :=
  fun x hx => analyticAt_d₂ (hf x hx)

/-- Derivatives of slices of a holomorphic function. -/
theorem deriv_slice₁ {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) :
    deriv (fun w => u (w, z.2)) z.1 = d₁ u z :=
  (hasDerivAt_slice₁_of_differentiableAt hu.differentiableAt).deriv.trans
    (d₁_of_differentiableAt hu.differentiableAt).symm

theorem deriv_slice₂ {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) :
    deriv (fun w => u (z.1, w)) z.2 = d₂ u z :=
  (hasDerivAt_slice₂_of_differentiableAt hu.differentiableAt).deriv.trans
    (d₂_of_differentiableAt hu.differentiableAt).symm

/-! ## Calculus rules for the partial operators

Two-variable versions of the one-variable rules, obtained on slices, and the derivatives of
`z₁ - z₂` and of its conjugate. -/

section Rules

variable {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ}

/-- Complex conjugation preserves real differentiability. -/
@[fun_prop]
theorem differentiableAt_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => conj (f y)) x :=
  conjCLE.differentiableAt.comp x h

/-- Complex conjugation preserves real smoothness. -/
@[fun_prop]
theorem contDiffAt_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℂ} {x : E} (h : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => conj (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x h

theorem d₁_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₁ (fun x => u x + v x) z = d₁ u z + d₁ v z :=
  wirt_add (differentiableAt_slice₁ hu) (differentiableAt_slice₁ hv)

theorem d₁b_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₁b (fun x => u x + v x) z = d₁b u z + d₁b v z :=
  wirtBar_add (differentiableAt_slice₁ hu) (differentiableAt_slice₁ hv)

theorem d₂_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₂ (fun x => u x + v x) z = d₂ u z + d₂ v z :=
  wirt_add (differentiableAt_slice₂ hu) (differentiableAt_slice₂ hv)

theorem d₂b_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₂b (fun x => u x + v x) z = d₂b u z + d₂b v z :=
  wirtBar_add (differentiableAt_slice₂ hu) (differentiableAt_slice₂ hv)

theorem d₁_sub (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₁ (fun x => u x - v x) z = d₁ u z - d₁ v z :=
  wirt_sub (differentiableAt_slice₁ hu) (differentiableAt_slice₁ hv)

theorem d₁b_sub (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₁b (fun x => u x - v x) z = d₁b u z - d₁b v z :=
  wirtBar_sub (differentiableAt_slice₁ hu) (differentiableAt_slice₁ hv)

theorem d₂_sub (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₂ (fun x => u x - v x) z = d₂ u z - d₂ v z :=
  wirt_sub (differentiableAt_slice₂ hu) (differentiableAt_slice₂ hv)

theorem d₂b_sub (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₂b (fun x => u x - v x) z = d₂b u z - d₂b v z :=
  wirtBar_sub (differentiableAt_slice₂ hu) (differentiableAt_slice₂ hv)

theorem d₁_neg (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : d₁ (fun x => -u x) z = -d₁ u z := wirt_neg _ _

theorem d₁b_neg (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : d₁b (fun x => -u x) z = -d₁b u z :=
  wirtBar_neg _ _

theorem d₂_neg (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : d₂ (fun x => -u x) z = -d₂ u z := wirt_neg _ _

theorem d₂b_neg (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : d₂b (fun x => -u x) z = -d₂b u z :=
  wirtBar_neg _ _

theorem d₁_const (c : ℂ) (z : ℂ × ℂ) : d₁ (fun _ => c) z = 0 := wirt_const c z.1

theorem d₁b_const (c : ℂ) (z : ℂ × ℂ) : d₁b (fun _ => c) z = 0 := wirtBar_const c z.1

theorem d₂_const (c : ℂ) (z : ℂ × ℂ) : d₂ (fun _ => c) z = 0 := wirt_const c z.2

theorem d₂b_const (c : ℂ) (z : ℂ × ℂ) : d₂b (fun _ => c) z = 0 := wirtBar_const c z.2

theorem d₁_const_mul (c : ℂ) (hu : DifferentiableAt ℝ u z) :
    d₁ (fun x => c * u x) z = c * d₁ u z :=
  wirt_const_mul c (differentiableAt_slice₁ hu)

theorem d₁b_const_mul (c : ℂ) (hu : DifferentiableAt ℝ u z) :
    d₁b (fun x => c * u x) z = c * d₁b u z :=
  wirtBar_const_mul c (differentiableAt_slice₁ hu)

theorem d₂_const_mul (c : ℂ) (hu : DifferentiableAt ℝ u z) :
    d₂ (fun x => c * u x) z = c * d₂ u z :=
  wirt_const_mul c (differentiableAt_slice₂ hu)

theorem d₂b_const_mul (c : ℂ) (hu : DifferentiableAt ℝ u z) :
    d₂b (fun x => c * u x) z = c * d₂b u z :=
  wirtBar_const_mul c (differentiableAt_slice₂ hu)

/-- Leibniz rule for `∂₁`. -/
theorem d₁_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₁ (fun x => u x * v x) z = d₁ u z * v z + u z * d₁ v z :=
  wirt_mul (differentiableAt_slice₁ hu) (differentiableAt_slice₁ hv)

/-- Leibniz rule for `∂̄₁`. -/
theorem d₁b_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₁b (fun x => u x * v x) z = d₁b u z * v z + u z * d₁b v z :=
  wirtBar_mul (differentiableAt_slice₁ hu) (differentiableAt_slice₁ hv)

/-- Leibniz rule for `∂₂`. -/
theorem d₂_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₂ (fun x => u x * v x) z = d₂ u z * v z + u z * d₂ v z :=
  wirt_mul (differentiableAt_slice₂ hu) (differentiableAt_slice₂ hv)

/-- Leibniz rule for `∂̄₂`. -/
theorem d₂b_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    d₂b (fun x => u x * v x) z = d₂b u z * v z + u z * d₂b v z :=
  wirtBar_mul (differentiableAt_slice₂ hu) (differentiableAt_slice₂ hv)

theorem d₁_conj (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    d₁ (fun x => conj (u x)) z = conj (d₁b u z) := wirt_conj _ _

theorem d₁b_conj (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    d₁b (fun x => conj (u x)) z = conj (d₁ u z) := wirtBar_conj _ _

theorem d₂_conj (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    d₂ (fun x => conj (u x)) z = conj (d₂b u z) := wirt_conj _ _

theorem d₂b_conj (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    d₂b (fun x => conj (u x)) z = conj (d₂ u z) := wirtBar_conj _ _

/-- Function-level forms of the conjugation rules. -/
theorem d₁_conj_eq (u : ℂ × ℂ → ℂ) : d₁ (fun x => conj (u x)) = fun x => conj (d₁b u x) :=
  funext (d₁_conj u)

theorem d₁b_conj_eq (u : ℂ × ℂ → ℂ) : d₁b (fun x => conj (u x)) = fun x => conj (d₁ u x) :=
  funext (d₁b_conj u)

theorem d₂_conj_eq (u : ℂ × ℂ → ℂ) : d₂ (fun x => conj (u x)) = fun x => conj (d₂b u x) :=
  funext (d₂_conj u)

theorem d₂b_conj_eq (u : ℂ × ℂ → ℂ) : d₂b (fun x => conj (u x)) = fun x => conj (d₂ u x) :=
  funext (d₂b_conj u)

/-- Chain rule with a holomorphic outer function. -/
theorem d₁_comp {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F (u z)) (hu : DifferentiableAt ℝ u z) :
    d₁ (fun x => F (u x)) z = deriv F (u z) * d₁ u z :=
  wirt_comp hF (differentiableAt_slice₁ hu)

theorem d₁b_comp {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F (u z)) (hu : DifferentiableAt ℝ u z) :
    d₁b (fun x => F (u x)) z = deriv F (u z) * d₁b u z :=
  wirtBar_comp hF (differentiableAt_slice₁ hu)

theorem d₂_comp {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F (u z)) (hu : DifferentiableAt ℝ u z) :
    d₂ (fun x => F (u x)) z = deriv F (u z) * d₂ u z :=
  wirt_comp hF (differentiableAt_slice₂ hu)

theorem d₂b_comp {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F (u z)) (hu : DifferentiableAt ℝ u z) :
    d₂b (fun x => F (u x)) z = deriv F (u z) * d₂b u z :=
  wirtBar_comp hF (differentiableAt_slice₂ hu)

theorem d₁_pow (hu : DifferentiableAt ℝ u z) (n : ℕ) :
    d₁ (fun x => u x ^ n) z = n * u z ^ (n - 1) * d₁ u z := by
  rw [d₁_comp (F := fun w => w ^ n) (differentiableAt_pow n) hu, (hasDerivAt_pow n _).deriv]

theorem d₁b_pow (hu : DifferentiableAt ℝ u z) (n : ℕ) :
    d₁b (fun x => u x ^ n) z = n * u z ^ (n - 1) * d₁b u z := by
  rw [d₁b_comp (F := fun w => w ^ n) (differentiableAt_pow n) hu, (hasDerivAt_pow n _).deriv]

theorem d₂_pow (hu : DifferentiableAt ℝ u z) (n : ℕ) :
    d₂ (fun x => u x ^ n) z = n * u z ^ (n - 1) * d₂ u z := by
  rw [d₂_comp (F := fun w => w ^ n) (differentiableAt_pow n) hu, (hasDerivAt_pow n _).deriv]

theorem d₂b_pow (hu : DifferentiableAt ℝ u z) (n : ℕ) :
    d₂b (fun x => u x ^ n) z = n * u z ^ (n - 1) * d₂b u z := by
  rw [d₂b_comp (F := fun w => w ^ n) (differentiableAt_pow n) hu, (hasDerivAt_pow n _).deriv]

/-- Chain rule with a real outer function applied to a real-valued function. -/
theorem d₁_ofReal_comp {χ : ℝ → ℝ} {g : ℂ × ℂ → ℝ} (hχ : DifferentiableAt ℝ χ (g z))
    (hg : DifferentiableAt ℝ g z) :
    d₁ (fun x => (χ (g x) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * d₁ (fun x => (g x : ℂ)) z :=
  wirt_ofReal_comp hχ (differentiableAt_slice₁ hg)

theorem d₁b_ofReal_comp {χ : ℝ → ℝ} {g : ℂ × ℂ → ℝ} (hχ : DifferentiableAt ℝ χ (g z))
    (hg : DifferentiableAt ℝ g z) :
    d₁b (fun x => (χ (g x) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * d₁b (fun x => (g x : ℂ)) z :=
  wirtBar_ofReal_comp hχ (differentiableAt_slice₁ hg)

theorem d₂_ofReal_comp {χ : ℝ → ℝ} {g : ℂ × ℂ → ℝ} (hχ : DifferentiableAt ℝ χ (g z))
    (hg : DifferentiableAt ℝ g z) :
    d₂ (fun x => (χ (g x) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * d₂ (fun x => (g x : ℂ)) z :=
  wirt_ofReal_comp hχ (differentiableAt_slice₂ hg)

theorem d₂b_ofReal_comp {χ : ℝ → ℝ} {g : ℂ × ℂ → ℝ} (hχ : DifferentiableAt ℝ χ (g z))
    (hg : DifferentiableAt ℝ g z) :
    d₂b (fun x => (χ (g x) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * d₂b (fun x => (g x : ℂ)) z :=
  wirtBar_ofReal_comp hχ (differentiableAt_slice₂ hg)

/-! ### The functions `z₁ - z₂` and `z̄₁ - z̄₂` -/

theorem d₁_fst_sub_snd (z : ℂ × ℂ) : d₁ (fun x => x.1 - x.2) z = 1 := by
  have h : HasDerivAt (fun w : ℂ => w - z.2) 1 z.1 := (hasDerivAt_id _).sub_const _
  exact (wirt_of_differentiableAt h.differentiableAt).trans h.deriv

theorem d₂_fst_sub_snd (z : ℂ × ℂ) : d₂ (fun x => x.1 - x.2) z = -1 := by
  have h : HasDerivAt (fun w : ℂ => z.1 - w) (-1) z.2 := (hasDerivAt_id _).const_sub _
  exact (wirt_of_differentiableAt h.differentiableAt).trans h.deriv

theorem d₁b_fst_sub_snd (z : ℂ × ℂ) : d₁b (fun x => x.1 - x.2) z = 0 := by
  have h : HasDerivAt (fun w : ℂ => w - z.2) 1 z.1 := (hasDerivAt_id _).sub_const _
  exact wirtBar_of_differentiableAt h.differentiableAt

theorem d₂b_fst_sub_snd (z : ℂ × ℂ) : d₂b (fun x => x.1 - x.2) z = 0 := by
  have h : HasDerivAt (fun w : ℂ => z.1 - w) (-1) z.2 := (hasDerivAt_id _).const_sub _
  exact wirtBar_of_differentiableAt h.differentiableAt

theorem d₁_conj_fst_sub_snd (z : ℂ × ℂ) : d₁ (fun x => conj (x.1 - x.2)) z = 0 := by
  rw [d₁_conj, d₁b_fst_sub_snd, map_zero]

theorem d₂_conj_fst_sub_snd (z : ℂ × ℂ) : d₂ (fun x => conj (x.1 - x.2)) z = 0 := by
  rw [d₂_conj, d₂b_fst_sub_snd, map_zero]

theorem d₁b_conj_fst_sub_snd (z : ℂ × ℂ) : d₁b (fun x => conj (x.1 - x.2)) z = 1 := by
  rw [d₁b_conj, d₁_fst_sub_snd, map_one]

theorem d₂b_conj_fst_sub_snd (z : ℂ × ℂ) : d₂b (fun x => conj (x.1 - x.2)) z = -1 := by
  rw [d₂b_conj, d₂_fst_sub_snd, map_neg, map_one]

/-- `|w|²` as a complex number is `w w̄`. -/
theorem ofReal_norm_sq_eq_mul_conj (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj', ofReal_pow]

/-! ### Antiholomorphic factors -/

/-- The conjugate of a holomorphic function has vanishing holomorphic partial derivatives. -/
theorem d₁_conj_of_differentiableAt {f : ℂ × ℂ → ℂ} (hf : DifferentiableAt ℂ f z) :
    d₁ (fun x => conj (f x)) z = 0 := by
  rw [d₁_conj, d₁b_of_differentiableAt hf, map_zero]

theorem d₂_conj_of_differentiableAt {f : ℂ × ℂ → ℂ} (hf : DifferentiableAt ℂ f z) :
    d₂ (fun x => conj (f x)) z = 0 := by
  rw [d₂_conj, d₂b_of_differentiableAt hf, map_zero]

/-! ### Dilations -/

theorem d₁_comp_smul {r : ℝ} (hu : DifferentiableAt ℝ u (r • z)) :
    d₁ (fun x => u (r • x)) z = r * d₁ u (r • z) := by
  have e : (fun w => u (r • (w, z.2))) = fun w => (fun w' => u (w', (r • z).2)) ((r : ℂ) * w) := by
    funext w
    simp only [Prod.smul_mk, Prod.smul_snd, Complex.real_smul]
  have h1 : (r • z).1 = (r : ℂ) * z.1 := by simp only [Prod.smul_fst, Complex.real_smul]
  have hg : HasDerivAt (fun w : ℂ => (r : ℂ) * w) r z.1 := by
    simpa using (hasDerivAt_id z.1).const_mul (r : ℂ)
  have hs : DifferentiableAt ℝ (fun w' => u (w', (r • z).2)) ((r : ℂ) * z.1) :=
    h1 ▸ differentiableAt_slice₁ hu
  change wirt (fun w => u (r • (w, z.2))) z.1 = r * wirt (fun w => u (w, (r • z).2)) (r • z).1
  rw [e, wirt_comp_holomorphic hs hg.differentiableAt, hg.deriv, h1]
  ring

theorem d₂_comp_smul {r : ℝ} (hu : DifferentiableAt ℝ u (r • z)) :
    d₂ (fun x => u (r • x)) z = r * d₂ u (r • z) := by
  have e : (fun w => u (r • (z.1, w))) = fun w => (fun w' => u ((r • z).1, w')) ((r : ℂ) * w) := by
    funext w
    simp only [Prod.smul_mk, Prod.smul_fst, Complex.real_smul]
  have h1 : (r • z).2 = (r : ℂ) * z.2 := by simp only [Prod.smul_snd, Complex.real_smul]
  have hg : HasDerivAt (fun w : ℂ => (r : ℂ) * w) r z.2 := by
    simpa using (hasDerivAt_id z.2).const_mul (r : ℂ)
  have hs : DifferentiableAt ℝ (fun w' => u ((r • z).1, w')) ((r : ℂ) * z.2) :=
    h1 ▸ differentiableAt_slice₂ hu
  change wirt (fun w => u (r • (z.1, w))) z.2 = r * wirt (fun w => u ((r • z).1, w)) (r • z).2
  rw [e, wirt_comp_holomorphic hs hg.differentiableAt, hg.deriv, h1]
  ring

end Rules

/-! ### Regularity of iterated partial derivatives -/

namespace PW

variable {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}

theorem contDiffAt_three (o : PW) (h : ContDiffAt ℝ 4 u z) : ContDiffAt ℝ 3 (o.op u) z := by
  exact_mod_cast o.contDiffAt (n := 3) (by exact_mod_cast h)

theorem contDiffAt_two (o : PW) (h : ContDiffAt ℝ 3 u z) : ContDiffAt ℝ 2 (o.op u) z := by
  exact_mod_cast o.contDiffAt (n := 2) (by exact_mod_cast h)

theorem contDiffAt_one (o : PW) (h : ContDiffAt ℝ 2 u z) : ContDiffAt ℝ 1 (o.op u) z := by
  exact_mod_cast o.contDiffAt (n := 1) (by exact_mod_cast h)

theorem differentiableAt (o : PW) (h : ContDiffAt ℝ 2 u z) : DifferentiableAt ℝ (o.op u) z :=
  (o.contDiffAt_one h).differentiableAt (by simp)

theorem differentiableAt₂ (o o' : PW) (h : ContDiffAt ℝ 3 u z) :
    DifferentiableAt ℝ (o.op (o'.op u)) z :=
  o.differentiableAt (o'.contDiffAt_two h)

theorem differentiableAt₃ (o o' o'' : PW) (h : ContDiffAt ℝ 4 u z) :
    DifferentiableAt ℝ (o.op (o'.op (o''.op u))) z :=
  o.differentiableAt₂ o' (o''.contDiffAt_three h)

theorem congr_eventually (o : PW) {v : ℂ × ℂ → ℂ} (h : u =ᶠ[𝓝 z] v) :
    o.op u =ᶠ[𝓝 z] o.op v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using o.congr_nhds hy

/-! Adjacent transpositions in compositions of three or four partial operators. -/

theorem swap₁₂ (o₁ o₂ o₃ : PW) (h : ContDiffAt ℝ 3 u z) :
    o₁.op (o₂.op (o₃.op u)) z = o₂.op (o₁.op (o₃.op u)) z :=
  comm o₁ o₂ (o₃.contDiffAt_two h)

theorem swap₂₃ (o₁ o₂ o₃ : PW) (h : ContDiffAt ℝ 2 u z) :
    o₁.op (o₂.op (o₃.op u)) z = o₁.op (o₃.op (o₂.op u)) z :=
  o₁.congr_nhds (comm_eventually o₂ o₃ h)

theorem swap₁₂₄ (o₁ o₂ o₃ o₄ : PW) (h : ContDiffAt ℝ 4 u z) :
    o₁.op (o₂.op (o₃.op (o₄.op u))) z = o₂.op (o₁.op (o₃.op (o₄.op u))) z :=
  comm o₁ o₂ (o₃.contDiffAt_two (o₄.contDiffAt_three h))

theorem swap₂₃₄ (o₁ o₂ o₃ o₄ : PW) (h : ContDiffAt ℝ 3 u z) :
    o₁.op (o₂.op (o₃.op (o₄.op u))) z = o₁.op (o₃.op (o₂.op (o₄.op u))) z :=
  o₁.congr_nhds (comm_eventually o₂ o₃ (o₄.contDiffAt_two h))

theorem swap₃₄₄ (o₁ o₂ o₃ o₄ : PW) (h : ContDiffAt ℝ 2 u z) :
    o₁.op (o₂.op (o₃.op (o₄.op u))) z = o₁.op (o₂.op (o₄.op (o₃.op u))) z :=
  o₁.congr_nhds (o₂.congr_eventually (comm_eventually o₃ o₄ h))

end PW

end RudinDiag
```
<!-- /lean-source -->
