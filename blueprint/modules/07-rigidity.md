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
module

public import RudinDiag.Basic.Defs

/-!
# A one-variable rigidity statement (Lemma 2.4)

If `φ, ψ` are holomorphic in `𝔻` and `φψ' + κφ'ψ ≡ 0` with `κ > 0`, then `φψ` is either
identically zero or zero-free.

The proof compares orders of vanishing (no branches of `φ^κ` are needed): if near `w₀`
we write `φ = (w-w₀)^a φ₁`, `ψ = (w-w₀)^b ψ₁` with `φ₁(w₀) ψ₁(w₀) ≠ 0`, then
`(w-w₀)(φψ' + κφ'ψ) = (w-w₀)^{a+b} [(b+κa) φ₁ψ₁ + (w-w₀)(φ₁ψ₁' + κφ₁'ψ₁)]`,
so the bracket vanishes at `w₀`, which forces `a = b = 0`.

Blueprint: `blueprint/modules/07-rigidity.md`.
-/

public noncomputable section

open Complex Set Filter Topology

namespace RudinDiag

/-- `x · (n x^{n-1}) = n x^n`, also for `n = 0`. -/
private lemma mul_natCast_mul_pow_pred (x : ℂ) (n : ℕ) :
    x * ((n : ℂ) * x ^ (n - 1)) = n * x ^ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- If `φ = (w-w₀)^a g` near `w₀`, then `(w-w₀) φ' = (w-w₀)^a (a g + (w-w₀) g')` near `w₀`. -/
private lemma eventually_sub_mul_deriv {φ g : ℂ → ℂ} {w₀ : ℂ} {a : ℕ}
    (hg : AnalyticAt ℂ g w₀) (hφ : ∀ᶠ w in 𝓝 w₀, φ w = (w - w₀) ^ a * g w) :
    ∀ᶠ w in 𝓝 w₀,
      (w - w₀) * deriv φ w = (w - w₀) ^ a * (a * g w + (w - w₀) * deriv g w) := by
  have hφ' : φ =ᶠ[𝓝 w₀] fun w => (w - w₀) ^ a * g w := hφ
  filter_upwards [hφ'.eventuallyEq_nhds, hg.eventually_analyticAt] with w hw hgw
  have hd : HasDerivAt (fun w => (w - w₀) ^ a * g w)
      (a * (w - w₀) ^ (a - 1) * 1 * g w + (w - w₀) ^ a * deriv g w) w :=
    (((hasDerivAt_id w).sub_const w₀).fun_pow a).mul hgw.differentiableAt.hasDerivAt
  rw [hw.deriv_eq, hd.deriv]
  linear_combination g w * mul_natCast_mul_pow_pred (w - w₀) a

/-- The local step of Lemma 2.4: if neither `φ` nor `ψ` vanishes identically near `w₀` and
`φψ' + κφ'ψ = 0` near `w₀`, then `φ(w₀) ψ(w₀) ≠ 0`. -/
private lemma onevar_local {κ : ℝ} (hκ : 0 < κ) {φ ψ : ℂ → ℂ} {w₀ : ℂ}
    (hφ : AnalyticAt ℂ φ w₀) (hψ : AnalyticAt ℂ ψ w₀)
    (hφ0 : ¬∀ᶠ w in 𝓝 w₀, φ w = 0) (hψ0 : ¬∀ᶠ w in 𝓝 w₀, ψ w = 0)
    (h : ∀ᶠ w in 𝓝 w₀, φ w * deriv ψ w + κ * deriv φ w * ψ w = 0) :
    φ w₀ * ψ w₀ ≠ 0 := by
  obtain ⟨a, g₁, hg₁, hg₁0, hφg⟩ := hφ.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hφ0
  obtain ⟨b, g₂, hg₂, hg₂0, hψg⟩ := hψ.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hψ0
  simp only [smul_eq_mul] at hφg hψg
  -- the bracket of the factorization
  set B : ℂ → ℂ := fun w => ((b : ℂ) + κ * a) * (g₁ w * g₂ w) +
    (w - w₀) * (g₁ w * deriv g₂ w + κ * deriv g₁ w * g₂ w) with hBdef
  have hBc : ContinuousAt B w₀ := by
    have h₁ := hg₁.continuousAt
    have h₂ := hg₂.continuousAt
    have h₁' := hg₁.deriv.continuousAt
    have h₂' := hg₂.deriv.continuousAt
    fun_prop
  have hB : ∀ᶠ w in 𝓝[≠] w₀, B w = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h, hφg, hψg, eventually_sub_mul_deriv hg₁ hφg,
      eventually_sub_mul_deriv hg₂ hψg] with w hw hφw hψw h1w h2w hne
    have hD : (w - w₀) ^ (a + b) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hne)
    have key : (w - w₀) ^ (a + b) * B w = 0 := by
      simp only [hBdef]
      linear_combination (w - w₀) * hw - φ w * h2w - κ * ψ w * h1w -
        (w - w₀) ^ b * (b * g₂ w + (w - w₀) * deriv g₂ w) * hφw -
        κ * (w - w₀) ^ a * (a * g₁ w + (w - w₀) * deriv g₁ w) * hψw
    exact (mul_eq_zero.1 key).resolve_left hD
  have hB0 : B w₀ = 0 :=
    tendsto_nhds_unique (hBc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hB.mono fun _ hw => hw.symm))
  have hsum : ((b : ℝ) + κ * a : ℝ) = 0 := by
    have h' : ((b : ℂ) + κ * a) * (g₁ w₀ * g₂ w₀) = 0 := by
      simpa [hBdef] using hB0
    have h'' : (((b : ℝ) + κ * a : ℝ) : ℂ) = 0 := by
      push_cast
      exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero hg₁0 hg₂0)
    exact_mod_cast h''
  have ha : a = 0 := by
    have : (a : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    exact_mod_cast this
  have hb : b = 0 := by
    have : (b : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    exact_mod_cast this
  subst ha hb
  rw [hφg.self_of_nhds, hψg.self_of_nhds]
  simpa using mul_ne_zero hg₁0 hg₂0

/-- **Lemma 2.4.** -/
theorem onevar {κ : ℝ} (hκ : 0 < κ) {φ ψ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ unitDisc)
    (hψ : AnalyticOnNhd ℂ ψ unitDisc)
    (h : ∀ w ∈ unitDisc, φ w * deriv ψ w + κ * deriv φ w * ψ w = 0) :
    (∀ w ∈ unitDisc, φ w * ψ w = 0) ∨ ∀ w ∈ unitDisc, φ w * ψ w ≠ 0 := by
  by_cases hall : ∀ w ∈ unitDisc, φ w * ψ w = 0
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨w₁, hw₁, hne⟩ := hall
  have hpc : IsPreconnected unitDisc := (convex_ball 0 1).isPreconnected
  have hφne : ∀ w₀ ∈ unitDisc, ¬∀ᶠ w in 𝓝 w₀, φ w = 0 := fun w₀ hw₀ hev => hne <| by
    rw [hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hw₀ hev hw₁, Pi.zero_apply,
      zero_mul]
  have hψne : ∀ w₀ ∈ unitDisc, ¬∀ᶠ w in 𝓝 w₀, ψ w = 0 := fun w₀ hw₀ hev => hne <| by
    rw [hψ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hw₀ hev hw₁, Pi.zero_apply,
      mul_zero]
  intro w₀ hw₀
  refine onevar_local hκ (hφ w₀ hw₀) (hψ w₀ hw₀) (hφne w₀ hw₀) (hψne w₀ hw₀) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hw₀] with w hw using h w hw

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
module

public import RudinDiag.Operators
public import RudinDiag.OneVar
public import RudinDiag.Basic.HolLog

/-!
# Rigidity (Lemma 2.5)

If `f` is holomorphic in `𝔻²`, `q > 1`, and `𝓛(f^q) ≡ 0` on `{f ≠ 0}` for every local branch
of `f^q`, then either `Df ≡ 0` or `f` has no zeros in `𝔻²`.  The branch condition is
equivalent to the vanishing of the analytic function `h_q f` (`Operators.lean`).

The paper's appeal to "a nontrivial analytic function in `𝔻²` has no isolated zeros" is
replaced by a minimum-modulus argument (`not_isolated_zero`).

## Proof outline (analytic form)

* `g = f + q (z₁ - z₂) ∂₁f` satisfies `f ∂₂g + (q-1) g ∂₂f = q h_q f` (`slice_identity`);
* Lemma 2.4 on the slices `f(z₁, ·)`, `g(z₁, ·)` and `g(z₁, z₁) = f(z₁, z₁)` give
  `f(z₁, z₂) = 0 → f(z₁, z₁) = 0` (`diag_fst_of_zero`), and by the swap symmetry
  `f(z₁, z₂) = 0 → f(z₂, z₂) = 0` (`diag_snd_of_zero`);
* if `Df ≢ 0`, its zeros are isolated, so every zero of `f` would be isolated.

Blueprint: `blueprint/modules/07-rigidity.md`.
-/

public noncomputable section

open Complex Set Filter Topology Metric

namespace RudinDiag

/-! ### Elementary facts about the bidisc -/

private lemma mem_bidisc_iff {z : ℂ × ℂ} : z ∈ bidisc ↔ z.1 ∈ unitDisc ∧ z.2 ∈ unitDisc := by
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]

private lemma mk_mem_bidisc {a b : ℂ} (ha : a ∈ unitDisc) (hb : b ∈ unitDisc) :
    (a, b) ∈ bidisc :=
  mem_bidisc_iff.2 ⟨ha, hb⟩

private lemma swap_mem_bidisc {z : ℂ × ℂ} (hz : z ∈ bidisc) : z.swap ∈ bidisc :=
  mem_bidisc_iff.2 ⟨(mem_bidisc_iff.1 hz).2, (mem_bidisc_iff.1 hz).1⟩

/-- Slices `w ↦ u(z₁, w)` of a holomorphic function on the bidisc are holomorphic. -/
private lemma analyticOnNhd_slice₂ {u : ℂ × ℂ → ℂ} (hu : AnalyticOnNhd ℂ u bidisc) {z₁ : ℂ}
    (hz₁ : z₁ ∈ unitDisc) : AnalyticOnNhd ℂ (fun w => u (z₁, w)) unitDisc := fun w hw =>
  (hu (z₁, w) (mk_mem_bidisc hz₁ hw)).comp (analyticAt_const.prod analyticAt_id)

/-! ### No isolated zeros in two variables -/

/-- A holomorphic function of two variables has no isolated zeros. -/
theorem not_isolated_zero {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ × ℂ} (hz : z ∈ U) (h0 : f z = 0) :
    ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
  intro hne
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨R, hR, hRsub⟩ := eventually_nhds_iff_ball.1 (hne.and (hU.mem_nhds hz))
  set r := R / 2
  have hr : 0 < r := half_pos hR
  -- on the closed bidisc of radius `r` around `z`, `f` is defined and vanishes only at `z`
  have hcl : ∀ z₁ w₂, ‖z₁ - z.1‖ ≤ r → ‖w₂ - z.2‖ ≤ r →
      ((z₁, w₂) ≠ z → f (z₁, w₂) ≠ 0) ∧ (z₁, w₂) ∈ U := by
    intro z₁ w₂ h1 h2
    refine hRsub _ (closedBall_subset_ball (half_lt_self hR) ?_)
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm])
  have hcont₀ : ContinuousOn (fun w => ‖f (z.1, w)‖) (sphere z.2 r) := by
    intro w hw
    have hU' := (hcl z.1 w (by simp [hr.le]) (mem_sphere_iff_norm.1 hw).le).2
    exact (((hf _ hU').continuousAt.comp (Continuous.prodMk_right z.1).continuousAt).norm
      ).continuousWithinAt
  -- the minimum `c` of `|f(z₁*, ·)|` on the circle `|w - z₂*| = r` is positive
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere z.2 r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) hcont₀
  set c := ‖f (z.1, w₀)‖
  have hc : 0 < c := by
    refine norm_pos_iff.2 ((hcl z.1 w₀ (by simp [hr.le]) (mem_sphere_iff_norm.1 hw₀).le).1 ?_)
    intro heq
    have h2 : w₀ = z.2 := congrArg Prod.snd heq
    have := mem_sphere_iff_norm.1 hw₀
    rw [h2, sub_self, norm_zero] at this
    exact hr.ne this
  -- tube lemma: `|f| > c/2` on `{z₁} × circle` for `z₁` near `z₁*`
  have htube : ∀ᶠ z₁ in 𝓝 z.1, ∀ w ∈ sphere z.2 r, c / 2 < ‖f (z₁, w)‖ := by
    refine (isCompact_sphere z.2 r).eventually_forall_of_forall_eventually fun w hw => ?_
    have hU' := (hcl z.1 w (by simp [hr.le]) (mem_sphere_iff_norm.1 hw).le).2
    have hlt : c / 2 < ‖f (z.1, w)‖ :=
      (half_lt_self hc).trans_le (isMinOn_iff.1 hmin w hw)
    exact (hf _ hU').continuousAt.norm.eventually (lt_mem_nhds hlt)
  -- minimum modulus principle on the slices `f(z₁, ·)`, `z₁ ≠ z₁*`
  have hlow : ∀ z₁, z₁ ≠ z.1 → ‖z₁ - z.1‖ ≤ r →
      (∀ w ∈ sphere z.2 r, c / 2 < ‖f (z₁, w)‖) → c / 2 ≤ ‖f (z₁, z.2)‖ := by
    intro z₁ hne1 hle hsph
    have hnz : ∀ w ∈ closedBall z.2 r, f (z₁, w) ≠ 0 := fun w hw =>
      (hcl z₁ w hle (mem_closedBall_iff_norm.1 hw)).1 fun heq => hne1 (congrArg Prod.fst heq)
    have hdiff : DifferentiableOn ℂ (fun w => (f (z₁, w))⁻¹) (closure (ball z.2 r)) := by
      rw [closure_ball _ hr.ne']
      intro w hw
      have hU' := (hcl z₁ w hle (mem_closedBall_iff_norm.1 hw)).2
      have hd : DifferentiableAt ℂ (fun w => f (z₁, w)) w :=
        (hf _ hU').differentiableAt.comp w ((differentiableAt_const _).prodMk differentiableAt_id)
      exact (hd.inv (hnz w hw)).differentiableWithinAt
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hdiff.diffContOnCl (C := (c / 2)⁻¹) (fun w hw => by
        rw [frontier_ball _ hr.ne'] at hw
        have h1 := hsph w hw
        rw [norm_inv]
        exact (inv_le_inv₀ ((half_pos hc).trans h1) (half_pos hc)).2 h1.le)
      (subset_closure (mem_ball_self hr))
    rw [norm_inv] at hmax
    exact (inv_le_inv₀ (norm_pos_iff.2 (hnz _ (mem_closedBall_self hr.le))) (half_pos hc)).1 hmax
  -- letting `z₁ → z₁*` gives `|f(z*)| ≥ c/2 > 0`
  have hev : ∀ᶠ z₁ in 𝓝[≠] z.1, c / 2 ≤ ‖f (z₁, z.2)‖ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [htube, closedBall_mem_nhds z.1 hr] with z₁ h1 h2 hne1
    exact hlow z₁ hne1 (mem_closedBall_iff_norm.1 h2) h1
  have hcz : ContinuousAt (fun z₁ => ‖f (z₁, z.2)‖) z.1 :=
    ((hf z hz).continuousAt.comp (Continuous.prodMk_left z.2).continuousAt).norm
  have hge := ge_of_tendsto (hcz.tendsto.mono_left nhdsWithin_le_nhds) hev
  simp only [Prod.mk.eta, h0, norm_zero] at hge
  linarith

/-! ### Lemma 2.5, analytic form -/

/-- The auxiliary function `g = f + q (z₁ - z₂) ∂₁f` of Lemma 2.5. -/
private def gAux (q : ℝ) (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  f x + q * (x.1 - x.2) * d₁ f x

private lemma analyticOnNhd_gAux {q : ℝ} {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (gAux q f) bidisc := by
  intro x hx
  have hδ : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1 - x.2) x := analyticAt_fst.sub analyticAt_snd
  exact (hf x hx).add ((analyticAt_const.mul hδ).mul (analyticOnNhd_d₁ isOpen_ball hf x hx))

/-- The slice derivative of a holomorphic function, as a `HasDerivAt` statement. -/
private lemma hasDerivAt_slice₂ {u : ℂ × ℂ → ℂ} {z₁ w : ℂ} (hu : AnalyticAt ℂ u (z₁, w)) :
    HasDerivAt (fun v => u (z₁, v)) (d₂ u (z₁, w)) w := by
  have hd : DifferentiableAt ℂ (fun v => u (z₁, v)) w :=
    hu.differentiableAt.comp w ((differentiableAt_const _).prodMk differentiableAt_id)
  have := deriv_slice₂ hu
  dsimp only at this
  rw [← this]
  exact hd.hasDerivAt

/-- The identity `f ∂₂g + (q-1) g ∂₂f = q h_q f`, read on the slice `w ↦ (z₁, w)`. -/
private lemma slice_identity {q : ℝ} {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hh : ∀ z ∈ bidisc, hq q f z = 0) {z₁ w : ℂ} (hz : (z₁, w) ∈ bidisc) :
    f (z₁, w) * deriv (fun v => gAux q f (z₁, v)) w +
      ((q - 1 : ℝ) : ℂ) * deriv (fun v => f (z₁, v)) w * gAux q f (z₁, w) = 0 := by
  have hfz := hf _ hz
  have hdg : HasDerivAt (fun v => gAux q f (z₁, v))
      (d₂ f (z₁, w) + ((q : ℂ) * -1 * d₁ f (z₁, w) + q * (z₁ - w) * d₂ (d₁ f) (z₁, w))) w :=
    (hasDerivAt_slice₂ hfz).add ((((hasDerivAt_id w).const_sub z₁).const_mul (q : ℂ)).mul
      (hasDerivAt_slice₂ (analyticOnNhd_d₁ isOpen_ball hf _ hz)))
  have hcomm : d₁ (d₂ f) (z₁, w) = d₂ (d₁ f) (z₁, w) :=
    d₁_d₂_comm (hfz.contDiffAt.restrict_scalars ℝ)
  have hhz := hh _ hz
  rw [hdg.deriv, (hasDerivAt_slice₂ hfz).deriv]
  simp only [hq, Lop, gAux] at hhz ⊢
  push_cast
  linear_combination (q : ℂ) * hhz - (q : ℂ) * f (z₁, w) * (z₁ - w) * hcomm

/-- Step 2 of Lemma 2.5: `f(z₁, z₂) = 0 → f(z₁, z₁) = 0`. -/
private lemma diag_fst_of_zero {q : ℝ} (hq1 : 1 < q) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hh : ∀ z ∈ bidisc, hq q f z = 0) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) (h0 : f z = 0) : f (z.1, z.1) = 0 := by
  obtain ⟨z₁, z₂⟩ := z
  obtain ⟨hz₁, hz₂⟩ := mem_bidisc_iff.1 hz
  dsimp only at hz₁ hz₂ ⊢
  rcases onevar (sub_pos.2 hq1) (analyticOnNhd_slice₂ hf hz₁)
      (analyticOnNhd_slice₂ (analyticOnNhd_gAux hf) hz₁)
      (fun w hw => slice_identity hf hh (mk_mem_bidisc hz₁ hw)) with h | h
  · have := h z₁ hz₁
    simp only [gAux, sub_self, mul_zero, zero_mul, add_zero] at this
    exact mul_self_eq_zero.1 this
  · exact absurd (by rw [h0, zero_mul]) (h z₂ hz₂)

/-- Step 3 of Lemma 2.5 (swap symmetry): `f(z₁, z₂) = 0 → f(z₂, z₂) = 0`. -/
private lemma diag_snd_of_zero {q : ℝ} (hq1 : 1 < q) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hh : ∀ z ∈ bidisc, hq q f z = 0) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) (h0 : f z = 0) : f (z.2, z.2) = 0 := by
  have hf' : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => f x.swap) bidisc := fun x hx =>
    (hf _ (swap_mem_bidisc hx)).comp (analyticAt_snd.prod analyticAt_fst)
  have hh' : ∀ x ∈ bidisc, hq q (fun x : ℂ × ℂ => f x.swap) x = 0 := fun x hx => by
    rw [hq_swap (hf _ (swap_mem_bidisc hx)), hh _ (swap_mem_bidisc hx), neg_zero]
  exact diag_fst_of_zero hq1 hf' hh' (swap_mem_bidisc hz) (by rwa [Prod.swap_swap])

/-- **Lemma 2.5**, analytic form: `h_q f ≡ 0` on `𝔻²` forces `Df ≡ 0` or `f` zero-free. -/
theorem rigidity {q : ℝ} (hq1 : 1 < q) {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hh : ∀ z ∈ bidisc, hq q f z = 0) :
    (∀ w ∈ unitDisc, f (w, w) = 0) ∨ ∀ z ∈ bidisc, f z ≠ 0 := by
  by_cases hD : ∀ w ∈ unitDisc, f (w, w) = 0
  · exact Or.inl hD
  right
  push Not at hD
  obtain ⟨w₁, hw₁, hDw₁⟩ := hD
  have hDa : AnalyticOnNhd ℂ (fun w => f (w, w)) unitDisc := fun w hw =>
    (hf (w, w) (mk_mem_bidisc hw hw)).comp (f := fun v : ℂ => (v, v))
      (analyticAt_id.prod analyticAt_id)
  -- the zeros of `Df` are isolated
  have hdisc : ∀ w₀ ∈ unitDisc, ∀ᶠ w in 𝓝[≠] w₀, f (w, w) ≠ 0 := by
    intro w₀ hw₀
    refine (hDa w₀ hw₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => hDw₁ ?_
    exact hDa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
      hw₀ h hw₁
  -- hence every zero of `f` would be isolated
  intro z hz h0
  obtain ⟨hz₁, hz₂⟩ := mem_bidisc_iff.1 hz
  have e1 := (continuous_fst.tendsto z).eventually (eventually_nhdsWithin_iff.1 (hdisc z.1 hz₁))
  have e2 := (continuous_snd.tendsto z).eventually (eventually_nhdsWithin_iff.1 (hdisc z.2 hz₂))
  refine not_isolated_zero isOpen_ball hf hz h0 ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [e1, e2, isOpen_ball.mem_nhds hz] with w hw1 hw2 hwB hne hfw
  refine hne (Prod.ext ?_ ?_)
  · by_contra hc
    exact hw1 hc (diag_fst_of_zero hq1 hf hh hwB hfw)
  · by_contra hc
    exact hw2 hc (diag_snd_of_zero hq1 hf hh hwB hfw)

/-! ### Lemma 2.5 as stated in the paper -/

/-- The branch hypothesis forces `h_q f = 0` at every point of `𝔻² ∩ {f ≠ 0}`. -/
private lemma hq_eq_zero_of_branches {q : ℝ} (hq1 : 1 < q) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc)
    (hL : ∀ V : Set (ℂ × ℂ), IsOpen V → V ⊆ bidisc → (∀ z ∈ V, f z ≠ 0) →
      ∀ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ V → (∀ z ∈ V, exp (ℓ z) = f z) →
        ∀ z ∈ V, Lop (-1) 1 (fun x => exp (q * ℓ x)) z = 0)
    {z : ℂ × ℂ} (hz : z ∈ bidisc ∩ f ⁻¹' {0}ᶜ) : hq q f z = 0 := by
  have hS : IsOpen (bidisc ∩ f ⁻¹' {0}ᶜ) :=
    hf.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS z hz
  have hsub : ball z ε ⊆ bidisc := fun x hx => (hball hx).1
  have hne : ∀ x ∈ ball z ε, f x ≠ 0 := fun x hx => (hball hx).2
  have hfV : AnalyticOnNhd ℂ f (ball z ε) := hf.mono hsub
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_analytic_log isOpen_ball (convex_ball z ε) hfV hne
  have hL0 := hL (ball z ε) isOpen_ball hsub hne ℓ hℓ hexp z (mem_ball_self hε)
  rw [Lop_exp_mul_log isOpen_ball hfV hℓ hexp (mem_ball_self hε)] at hL0
  have hq0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  exact (mul_eq_zero.1 hL0).resolve_left (mul_ne_zero hq0 (exp_ne_zero _))

/-- **Lemma 2.5**, as stated in the paper: the hypothesis is that `𝓛(F) = 0` on every open
`V ⊆ 𝔻² ∩ {f ≠ 0}` for every local branch `F = exp(q ℓ)` of `f^q` (`exp ℓ = f` on `V`). -/
theorem rigidity_of_branches {q : ℝ} (hq1 : 1 < q) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc)
    (hL : ∀ V : Set (ℂ × ℂ), IsOpen V → V ⊆ bidisc → (∀ z ∈ V, f z ≠ 0) →
      ∀ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ V → (∀ z ∈ V, exp (ℓ z) = f z) →
        ∀ z ∈ V, Lop (-1) 1 (fun x => exp (q * ℓ x)) z = 0) :
    (∀ w ∈ unitDisc, f (w, w) = 0) ∨ ∀ z ∈ bidisc, f z ≠ 0 := by
  by_cases hex : ∃ z₀ ∈ bidisc, f z₀ ≠ 0
  · obtain ⟨z₀, hz₀, hfz₀⟩ := hex
    refine rigidity hq1 hf fun z hz => ?_
    have hS : IsOpen (bidisc ∩ f ⁻¹' {0}ᶜ) :=
      hf.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
    have hev : hq q f =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [hS.mem_nhds ⟨hz₀, hfz₀⟩] with x hx
      exact hq_eq_zero_of_branches hq1 hf hL hx
    exact (analyticOnNhd_hq isOpen_ball hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected hz₀ hev hz
  · push Not at hex
    exact Or.inl fun w hw => hex _ (mk_mem_bidisc hw hw)

end RudinDiag
```
<!-- /lean-source -->
