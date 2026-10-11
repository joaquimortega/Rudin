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
import RudinDiag.Basic.Defs

/-!
# Wirtinger calculus

Wirtinger derivatives `∂ = (∂ₓ - i ∂ᵧ)/2` and `∂̄ = (∂ₓ + i ∂ᵧ)/2` of functions `ℂ → ℂ`,
defined through the real Fréchet derivative, and their partial versions for functions of
two complex variables `ℂ × ℂ → ℂ`.  The Laplacian is Mathlib's `Δ`
(`InnerProductSpace.laplacian`).

These operators are total functions: where the function is not real-differentiable they
return junk values (Mathlib's `fderiv` is `0` there).  All calculus rules carry the
appropriate differentiability hypotheses.

Blueprint: `blueprint/modules/02-wirtinger.md`.
-/

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian

namespace RudinDiag

/-! ## One variable -/

/-- The Wirtinger derivative `∂φ = (∂ₓφ - i ∂ᵧφ)/2`. -/
def wirt (φ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ φ z 1 - I * fderiv ℝ φ z I) / 2

/-- The conjugate Wirtinger derivative `∂̄φ = (∂ₓφ + i ∂ᵧφ)/2`. -/
def wirtBar (φ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) / 2

theorem wirt_congr {φ ψ : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) : wirt φ z = wirt ψ z := by
  sorry

theorem wirtBar_congr {φ ψ : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    wirtBar φ z = wirtBar ψ z := by
  sorry

/-- For a complex-differentiable function, `∂φ = φ'`. -/
theorem wirt_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ φ z) :
    wirt φ z = deriv φ z := by
  sorry

/-- For a complex-differentiable function, `∂̄φ = 0`. -/
theorem wirtBar_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ φ z) :
    wirtBar φ z = 0 := by
  sorry

theorem wirt_conj (φ : ℂ → ℂ) (z : ℂ) :
    wirt (fun w => conj (φ w)) z = conj (wirtBar φ z) := by
  sorry

theorem wirtBar_conj (φ : ℂ → ℂ) (z : ℂ) :
    wirtBar (fun w => conj (φ w)) z = conj (wirt φ z) := by
  sorry

theorem wirt_add {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) : wirt (fun w => φ w + ψ w) z = wirt φ z + wirt ψ z := by
  sorry

theorem wirtBar_add {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirtBar (fun w => φ w + ψ w) z = wirtBar φ z + wirtBar ψ z := by
  sorry

theorem wirt_const_mul (c : ℂ) {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    wirt (fun w => c * φ w) z = c * wirt φ z := by
  sorry

theorem wirtBar_const_mul (c : ℂ) {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    wirtBar (fun w => c * φ w) z = c * wirtBar φ z := by
  sorry

/-- Leibniz rule for `∂`. -/
theorem wirt_mul {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirt (fun w => φ w * ψ w) z = wirt φ z * ψ z + φ z * wirt ψ z := by
  sorry

/-- Leibniz rule for `∂̄`. -/
theorem wirtBar_mul {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirtBar (fun w => φ w * ψ w) z = wirtBar φ z * ψ z + φ z * wirtBar ψ z := by
  sorry

/-- Chain rule with a holomorphic outer function. -/
theorem wirt_comp {F φ : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F (φ z))
    (hφ : DifferentiableAt ℝ φ z) : wirt (fun w => F (φ w)) z = deriv F (φ z) * wirt φ z := by
  sorry

/-- Chain rule with a holomorphic outer function. -/
theorem wirtBar_comp {F φ : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F (φ z))
    (hφ : DifferentiableAt ℝ φ z) :
    wirtBar (fun w => F (φ w)) z = deriv F (φ z) * wirtBar φ z := by
  sorry

/-- Chain rule with a real outer function applied to a real-valued function. -/
theorem wirt_ofReal_comp {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    wirt (fun w => (χ (g w) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * wirt (fun w => (g w : ℂ)) z := by
  sorry

theorem wirtBar_ofReal_comp {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    wirtBar (fun w => (χ (g w) : ℂ)) z =
      ((deriv χ (g z) : ℝ) : ℂ) * wirtBar (fun w => (g w : ℂ)) z := by
  sorry

/-- Chain rule with a holomorphic inner function. -/
theorem wirt_comp_holomorphic {φ g : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (g z))
    (hg : DifferentiableAt ℂ g z) : wirt (fun w => φ (g w)) z = wirt φ (g z) * deriv g z := by
  sorry

/-- Chain rule with a holomorphic inner function. -/
theorem wirtBar_comp_holomorphic {φ g : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (g z))
    (hg : DifferentiableAt ℂ g z) :
    wirtBar (fun w => φ (g w)) z = wirtBar φ (g z) * conj (deriv g z) := by
  sorry

/-- Mixed Wirtinger derivatives commute for `C²` functions. -/
theorem wirt_wirtBar_comm {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    wirt (wirtBar φ) z = wirtBar (wirt φ) z := by
  sorry

/-- `Δ = 4 ∂ ∂̄` for `C²` functions. -/
theorem laplacian_eq_four_wirt_wirtBar {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    Δ φ z = 4 * wirt (wirtBar φ) z := by
  sorry

theorem contDiffAt_wirt {n : ℕ} {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ (n + 1) φ z) :
    ContDiffAt ℝ n (wirt φ) z := by
  sorry

theorem contDiffAt_wirtBar {n : ℕ} {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ (n + 1) φ z) :
    ContDiffAt ℝ n (wirtBar φ) z := by
  sorry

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

/-! ### Germ congruence -/

theorem d₁_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : d₁ u z = d₁ v z := by
  sorry

theorem d₁b_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    d₁b u z = d₁b v z := by
  sorry

theorem d₂_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : d₂ u z = d₂ v z := by
  sorry

theorem d₂b_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    d₂b u z = d₂b v z := by
  sorry

theorem lap₁_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    lap₁ u z = lap₁ v z := by
  sorry

theorem lap₂_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    lap₂ u z = lap₂ v z := by
  sorry

theorem _root_.Filter.EventuallyEq.d₁ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₁ u =ᶠ[𝓝 z] RudinDiag.d₁ v := by
  sorry

theorem _root_.Filter.EventuallyEq.d₁b {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₁b u =ᶠ[𝓝 z] RudinDiag.d₁b v := by
  sorry

theorem _root_.Filter.EventuallyEq.d₂ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₂ u =ᶠ[𝓝 z] RudinDiag.d₂ v := by
  sorry

theorem _root_.Filter.EventuallyEq.d₂b {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₂b u =ᶠ[𝓝 z] RudinDiag.d₂b v := by
  sorry

/-! ### Swapping the variables (definitional) -/

theorem d₁_comp_swap (u : ℂ × ℂ → ℂ) : d₁ (fun x => u x.swap) = fun x => d₂ u x.swap := rfl

theorem d₂_comp_swap (u : ℂ × ℂ → ℂ) : d₂ (fun x => u x.swap) = fun x => d₁ u x.swap := rfl

theorem d₁b_comp_swap (u : ℂ × ℂ → ℂ) : d₁b (fun x => u x.swap) = fun x => d₂b u x.swap := rfl

theorem d₂b_comp_swap (u : ℂ × ℂ → ℂ) : d₂b (fun x => u x.swap) = fun x => d₁b u x.swap := rfl

/-- The partial Wirtinger derivatives in terms of the joint real derivative. -/
theorem d₁_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₁ u z = (fderiv ℝ u z (1, 0) - I * fderiv ℝ u z (I, 0)) / 2 := by
  sorry

theorem d₁b_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₁b u z = (fderiv ℝ u z (1, 0) + I * fderiv ℝ u z (I, 0)) / 2 := by
  sorry

theorem d₂_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₂ u z = (fderiv ℝ u z (0, 1) - I * fderiv ℝ u z (0, I)) / 2 := by
  sorry

theorem d₂b_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₂b u z = (fderiv ℝ u z (0, 1) + I * fderiv ℝ u z (0, I)) / 2 := by
  sorry

theorem contDiffAt_d₁ {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₁ u) z := by
  sorry

theorem contDiffAt_d₁b {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₁b u) z := by
  sorry

theorem contDiffAt_d₂ {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₂ u) z := by
  sorry

theorem contDiffAt_d₂b {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₂b u) z := by
  sorry

/-- Partial Wirtinger derivatives commute for `C²` functions (all six pairs are recorded). -/
theorem d₁_d₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₂ u) z = d₂ (d₁ u) z := by
  sorry

theorem d₁b_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁b (d₂b u) z = d₂b (d₁b u) z := by
  sorry

theorem d₁_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₂b u) z = d₂b (d₁ u) z := by
  sorry

theorem d₁b_d₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁b (d₂ u) z = d₂ (d₁b u) z := by
  sorry

theorem d₁_d₁b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₁b u) z = d₁b (d₁ u) z := by
  sorry

theorem d₂_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₂ (d₂b u) z = d₂b (d₂ u) z := by
  sorry

theorem lap₁_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    lap₁ u z = 4 * d₁ (d₁b u) z := by
  sorry

theorem lap₂_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    lap₂ u z = 4 * d₂ (d₂b u) z := by
  sorry

/-- For a holomorphic function of two variables, `∂̄ⱼ f = 0` and `∂ⱼ f` is the complex
partial derivative. -/
theorem d₁b_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₁b f z = 0 := by
  sorry

theorem d₂b_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₂b f z = 0 := by
  sorry

theorem d₁_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₁ f z = fderiv ℂ f z (1, 0) := by
  sorry

theorem d₂_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₂ f z = fderiv ℂ f z (0, 1) := by
  sorry

/-- The partial derivatives of a holomorphic function are holomorphic. -/
theorem analyticOnNhd_d₁ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (d₁ f) U := by
  sorry

theorem analyticOnNhd_d₂ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (d₂ f) U := by
  sorry

/-- Derivatives of slices of a holomorphic function. -/
theorem deriv_slice₁ {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) :
    deriv (fun w => u (w, z.2)) z.1 = d₁ u z := by
  sorry

theorem deriv_slice₂ {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) :
    deriv (fun w => u (z.1, w)) z.2 = d₂ u z := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
