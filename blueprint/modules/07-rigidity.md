# 07 — Rigidity (Lemmas 2.4 and 2.5)

**Lean modules:** `RudinDiag.OneVar`, `RudinDiag.Rigidity`.

**Source:** Lemma 2.4 (with its proof), Lemma 2.5 (with its proof), in particular the
appeal to "a nontrivial analytic function in $\mathbb D^2$ has no isolated zeros
(see e.g. [Rudin1969, §1.2.2])".

**Depends on:** `Operators` (`hq`, `analyticOnNhd_hq`, `hq_swap`, `Lop_exp_mul_log`),
`Basic.HolLog` (`exists_analytic_log`, for `rigidity_of_branches`), Mathlib (isolated zeros
and orders in one variable, identity theorem, maximum modulus).
**Used by:** `MainBidisc`, `Polydisc`.

## 1. Statements and dependencies

| Lean | Statement | Uses |
| --- | --- | --- |
| `onevar` | **Lemma 2.4**: $\varphi\psi'+\kappa\varphi'\psi\equiv0$, $\kappa>0$ $\Rightarrow$ $\varphi\psi\equiv0$ or zero-free | orders of zeros |
| `not_isolated_zero` | zeros of holomorphic $f$ on open $U\subseteq\mathbb C^2$ are not isolated | maximum modulus |
| `rigidity` | **Lemma 2.5** (analytic form): $h_qf\equiv0$, $q>1$ $\Rightarrow$ $Df\equiv0$ or $f$ zero-free | `onevar`, `hq_swap`, `not_isolated_zero` |
| `rigidity_of_branches` | **Lemma 2.5** as stated (local branches of $f^q$) | `exists_analytic_log`, `Lop_exp_mul_log`, identity theorem, `rigidity` |

## 2. Lemma 2.4 (`onevar`) — a proof by orders of vanishing

The paper's proof uses local branches of $\varphi^\kappa$, the constancy of $|\varphi|^\kappa|\psi|$ on the
complement of the discrete set $\{\varphi\psi=0\}$ and the connectedness of that complement.
The following proof avoids branches and topology.

Assume $\varphi\psi\not\equiv0$ on $\mathbb D$. Then neither $\varphi$ nor $\psi$ vanishes identically
on $\mathbb D$, hence (identity theorem, $\mathbb D$ connected) on no neighbourhood of any point.
Fix $w_0\in\mathbb D$. By `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`,
near $w_0$: $\varphi=(w-w_0)^a\varphi_1$, $\psi=(w-w_0)^b\psi_1$ with $\varphi_1(w_0)\psi_1(w_0)\ne0$.
If $a+b\ge1$ then, for $w\ne w_0$ near $w_0$,
$$0=\varphi\psi'+\kappa\varphi'\psi=(w-w_0)^{a+b-1}\Big[(b+\kappa a)\varphi_1\psi_1+(w-w_0)\big(\varphi_1\psi_1'+\kappa\varphi_1'\psi_1\big)\Big].$$
The bracket vanishes on a punctured neighbourhood, hence at $w_0$ by continuity:
$(b+\kappa a)\varphi_1(w_0)\psi_1(w_0)=0$, so $b+\kappa a=0$, impossible since $\kappa>0$ and
$a,b\ge0$ with $a+b\ge1$. Hence $a=b=0$, i.e. $\varphi(w_0)\psi(w_0)\ne0$.

(Lean: it is convenient to avoid $(w-w_0)^{b-1}$ for $b=0$; compute
$\varphi\psi'+\kappa\varphi'\psi$ for the factorized forms with `deriv_mul`, `deriv_pow`, and compare
the lowest order coefficient, e.g. by evaluating $(w-w_0)\cdot(\varphi\psi'+\kappa\varphi'\psi)/(w-w_0)^{a+b}$.)

## 3. No isolated zeros in two variables (`not_isolated_zero`)

Let $f$ be holomorphic on an open $U\subseteq\mathbb C^2$, $z^*\in U$, $f(z^*)=0$, and suppose,
for a contradiction, that $f\ne0$ on a punctured neighbourhood of $z^*$. Choose $r>0$ with
$\overline{\Delta}=\overline D(z_1^*,r)\times\overline D(z_2^*,r)\subseteq U$ and $f\ne0$ on $\overline\Delta\setminus\{z^*\}$.
On the circle $S=\{|z_2-z_2^*|=r\}$, $f(z_1^*,\cdot)$ has no zeros, so
$c=\min_S|f(z_1^*,\cdot)|>0$, and by uniform continuity there is $0<s\le r$ with $|f(z_1,z_2)|\ge c/2$
for $|z_1-z_1^*|\le s$, $z_2\in S$. For $0<|z_1-z_1^*|\le s$ the function $F=f(z_1,\cdot)$ is
holomorphic and zero-free on a neighbourhood of $\overline D(z_2^*,r)$, so the maximum modulus
principle for $1/F$ (`Complex.norm_le_of_forall_mem_frontier_norm_le`) gives
$|f(z_1,z_2^*)|\ge c/2$. Letting $z_1\to z_1^*$: $|f(z^*)|\ge c/2>0$, a contradiction.

This minimum-modulus argument replaces the citation of [Rudin1969, §1.2.2]; Mathlib has
no several-variable results of this kind.

## 4. Lemma 2.5, analytic form (`rigidity`)

Let $q>1$, $f$ holomorphic on $\mathbb D^2$ with $h_qf\equiv0$, and assume $Df\not\equiv0$.

1. Put $g=f+q\,\delta\,\partial_1f$ ($\delta=z_1-z_2$). Then $\partial_2g=\partial_2f+q(-\partial_1f+\delta\partial_1\partial_2f)$
   and
   $$f\,\partial_2g+(q-1)\,g\,\partial_2f=q\big(f(\delta\partial_1\partial_2f-\partial_1f+\partial_2f)+(q-1)\delta\partial_1f\partial_2f\big)=q\,h_qf\equiv0 .$$
   (The paper's $\partial_1(\delta f^q)=f^{q-1}g$ and $\mathcal L(f^q)=f^{q-2}(f\partial_2g+(q-1)g\partial_2f)$ explain
   where $g$ comes from; they are not needed.)
2. Fix $z_1\in\mathbb D$, $\varphi=f(z_1,\cdot)$, $\psi=g(z_1,\cdot)$. Step 1 says
   $\varphi\psi'+(q-1)\varphi'\psi\equiv0$, so by `onevar` ($\kappa=q-1>0$) $\varphi\psi\equiv0$ or zero-free.
   If $f(z_1,z_2)=0$ the first alternative holds; at $w=z_1$, $g(z_1,z_1)=f(z_1,z_1)$ gives
   $f(z_1,z_1)^2=0$. Thus **$f(z_1,z_2)=0\Rightarrow Df(z_1)=0$**.
3. By `hq_swap`, $\tilde f=f\circ\sigma$ also satisfies $h_q\tilde f\equiv0$; applying 2 to $\tilde f$ at
   $(z_2,z_1)$: **$f(z_1,z_2)=0\Rightarrow Df(z_2)=0$**.
4. $Z=\{w\in\mathbb D:Df(w)=0\}$ is discrete in $\mathbb D$ ($Df\not\equiv0$ on the connected disc;
   `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` and the identity theorem).
5. If $f(z^*)=0$ then $z_1^*,z_2^*\in Z$; take $r>0$ such that $\overline D(z_j^*,r)\subseteq\mathbb D$ meets
   $Z$ only at $z_j^*$. By 2–3, $f\ne0$ on $(\overline D(z_1^*,r)\times\overline D(z_2^*,r))\setminus\{z^*\}$:
   $z^*$ is an isolated zero, contradicting `not_isolated_zero`.

## 5. Lemma 2.5 as stated (`rigidity_of_branches`)

The hypothesis is: for every open $V\subseteq\mathbb D^2\cap\{f\ne0\}$ and every holomorphic $\ell$ on $V$
with $e^\ell=f$, $\mathcal L(e^{q\ell})=0$ on $V$. Let $z\in\mathbb D^2$ with $f(z)\ne0$ and $B\subseteq\mathbb D^2\cap\{f\ne0\}$ a
ball around $z$ (convex, open). `exists_analytic_log` gives $\ell$ on $B$; by `Lop_exp_mul_log`,
$0=\mathcal L(e^{q\ell})=q\,e^{(q-2)\ell}h_qf$ on $B$, so $h_qf=0$ on $B$. Thus $h_qf$ vanishes on the open set
$\mathbb D^2\cap\{f\ne0\}$. If this set is empty, $f\equiv0$ and $Df\equiv0$. Otherwise $h_qf$ (holomorphic on the
connected bidisc, `analyticOnNhd_hq`) vanishes on a nonempty open subset, hence identically
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`), and `rigidity` applies.

## 6. Remarks for the source

* "In $\{f\ne0\}$ … for every local branch of $f^q$": the condition is equivalent to $h_qf=0$ on
  $\{f\ne0\}$, which is a condition on a holomorphic function; this is what the proofs of
  Theorems 1.1 and 3.2 actually establish, so the branch formulation can be dropped there.
* In Step 5 the paper argues "the zero set of $f$ is discrete"; only isolatedness of each
  zero is needed.

## 7. Revisions after review (reviews/blueprint-review-07-09-rigidity-p2.md)

* `Rigidity.lean` now imports `RudinDiag.Basic.HolLog` (needed by `rigidity_of_branches`).
* Implicit helpers made explicit in `Wirtinger`: `analyticOnNhd_d₁`, `analyticOnNhd_d₂`,
  `deriv_slice₂`; `analyticOnNhd_diag₂` in `Basic.HardyBergman`.
* Lemma 2.4: the factorization `(w−w₀)(φψ' + κφ'ψ) = (w−w₀)^{a+b}[(b+κa)φ₁ψ₁ + (w−w₀)(…)]` holds for
  all `a, b ≥ 0` and avoids `b − 1`. Orders alone (`analyticOrderAt_*`) do not suffice: the
  leading coefficients must be compared.
* Sharpness: `κ > 0` and `q > 1` cannot be dropped (counterexamples in the review).

## Exact Lean declarations

<!-- lean-source: RudinDiag/OneVar.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# A one-variable rigidity statement (Lemma 2.4)

If `φ, ψ` are holomorphic in `𝔻` and `φψ' + κφ'ψ ≡ 0` with `κ > 0`, then `φψ` is either
identically zero or zero-free.

Blueprint: `blueprint/modules/07-rigidity.md`.
-/

noncomputable section

open Complex Set Filter Topology

namespace RudinDiag

/-- **Lemma 2.4.** -/
theorem onevar {κ : ℝ} (hκ : 0 < κ) {φ ψ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ unitDisc)
    (hψ : AnalyticOnNhd ℂ ψ unitDisc)
    (h : ∀ w ∈ unitDisc, φ w * deriv ψ w + κ * deriv φ w * ψ w = 0) :
    (∀ w ∈ unitDisc, φ w * ψ w = 0) ∨ ∀ w ∈ unitDisc, φ w * ψ w ≠ 0 := by
  sorry

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Rigidity.lean -->
```lean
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
```
<!-- /lean-source -->
