# 14 — Corollary 4.2, upper bound, and Corollary 4.3, boundary form

**Lean modules:** `RudinDiag.Applications.CircleConvexity` (§2),
`RudinDiag.Applications.KhinchinUpper` (§3), `RudinDiag.Applications.DouglasBoundary` (§4).

**Source:** §4.2 (Corollary 4.2, upper bound, `eq:Bpd`, monotonicity in $d$, optimality of
$\Gamma(1+p/2)$), §4.3 (Corollary 4.3 under the hypothesis $a'\in A^p$; Douglas' formula, l. 453).

**Depends on:** `Applications.Khinchin`, `Applications.Douglas`, `Basic.HardyBergman`
(`circle_mean_mono`), `Basic.Measures` (polar coordinates, `torusMeasure` splitting, rotations).

The paper quotes the results of §3 from the literature. The proofs here are self-contained. The
statements were checked numerically first (`scripts/checks/numeric_khinchin_douglas.py`).

## 1. Statements

| Lean | Statement |
| --- | --- |
| `strictConvexOn_circleMoment` | $x\mapsto\int_{\mathbb T}\lvert b+\sqrt x\,\zeta\rvert^p\,dm$ is strictly convex on $[0,\infty)$, $p>2$, $b\in\mathbb C$ |
| `khinchin_upper_bound` | Cor. 4.2, upper bound: $B_{p,d}^p<\Gamma(1+p/2)$ for $p>2$ and every $d$ |
| `khinchin_bounds` | Cor. 4.2 as printed: $d^{p/2}\Gamma(d)/\Gamma(d+p/2)<B^p_{p,d}/\Gamma(1+p/2)<1$, $d\ge2$ |
| `khinchinConstPow_eq` | `eq:Bpd`: $B^p_{p,d}=\lVert z_1+\dots+z_d\rVert^p_{H^p}/d^{p/2}$, $d\ge1$ |
| `strictMono_khinchinConstPow` | $B_{p,d}$ is strictly increasing in $d$ |
| `khinchin_inequality` | $\lVert\sum a_jz_j\rVert^p_{H^p}\le\Gamma(1+p/2)\,(\sum\lvert a_j\rvert^2)^{p/2}$ |
| `tendsto_khinchinConstPow` | $B^p_{p,d}\to\Gamma(1+p/2)$: the constant is optimal as $d\to\infty$ |
| `radialLimit`, `ae_tendsto_radialLimit` | $a(\zeta):=\lim_{r\to1^-}a(r\zeta)$, which exists for a.e. $\zeta\in\mathbb T$ if $a'\in A^p$, $p\ge1$ |
| `hardyNormPow₂_divDiff₂_eq_radialLimit` | $\lVert a[z_1,z_2]\rVert^p_{H^p(\mathbb D^2)}=\int_{\mathbb T^2}\lvert(a(\zeta_1)-a(\zeta_2))/(\zeta_1-\zeta_2)\rvert^pdm_2$ if $a'\in A^p$, $p\ge1$ |
| `douglas_radialLimit_le`, `douglas_radialLimit_eq_iff` | Cor. 4.3 in the boundary form `eq:boundary` for every $a$ with $a'\in A^p$, $p>2$ |
| `douglas_formula_radialLimit` | Douglas' formula: equality in `eq:boundary` for $p=2$ and every $a$ with $a'\in A^2$ |

## 2. Convexity of the circle moments

Fix $b\in\mathbb C$. For $\zeta=e^{i\theta}$ and $r\ge0$ put $v=b+r\zeta$, $\langle u,v\rangle=\Re(u\bar v)$, and
$$N_p(r)=\int_0^{2\pi}|v|^p\,d\theta,\qquad R_p(r)=\int_0^{2\pi}|v|^{p-2}\langle v,r\zeta\rangle\,d\theta .$$

**Lemma 2.1.** Let $r>0$ and suppose that $p>2$ or $r<|b|$. Then
$N_p'(r)=\tfrac pr\,R_p(r)$ and $R_p'(r)=p\,r\,N_{p-2}(r)$.

*Proof.* The field $\Phi(v)=|v|^{p-2}v$ is differentiable at every $v$ if $p>2$, and at $v\neq0$ for every
$p$, with $D\Phi(v)u=|v|^{p-2}u+(p-2)|v|^{p-4}\langle v,u\rangle v$ (this is $0$ at $v=0$, since
$|\Phi(v)|=|v|^{p-1}=o(|v|)$). If $r<|b|$ then $v\ne0$ for all $\theta$. The function $|v|^p$ has gradient $p\,\Phi(v)$, so
$\partial_r|v|^p=p\,\langle\Phi(v),\zeta\rangle$ and the first formula is differentiation under the integral. For the second, let
$G=\langle\Phi(v),r\zeta\rangle$ and $k=\langle\Phi(v),i\zeta\rangle$. Then
$$\partial_rG=\langle\Phi(v),\zeta\rangle+r\big(|v|^{p-2}+(p-2)|v|^{p-4}\langle v,\zeta\rangle^2\big),\qquad
\partial_\theta k=-\langle\Phi(v),\zeta\rangle+r\big(|v|^{p-2}+(p-2)|v|^{p-4}\langle v,i\zeta\rangle^2\big),$$
and $\langle v,\zeta\rangle^2+\langle v,i\zeta\rangle^2=|v|^2$ gives $\partial_rG+\partial_\theta k=p\,r\,|v|^{p-2}$. The integral of $\partial_\theta k$ over a
period is $0$. Domination: on a compact interval of radii (inside $(0,|b|)$ in the second case)
$|v|^{p-1}$ and $|v|^{p-2}$ are continuous in $(r,\theta)$, hence bounded, and
$|\partial_rG|\le|v|^{p-1}+r(1+|p-2|)|v|^{p-2}$. $\square$

**Lemma 2.2.** For $q>0$ the function $N_q$ is strictly increasing on $[0,\infty)$.

*Proof.* On $[|b|,\infty)$ this holds pointwise: $\partial_r|v|^2=2(r+\langle b,\zeta\rangle)\ge0$, i.e. for $|b|\le r<r'$
$|b+r'\zeta|^2-|b+r\zeta|^2=(r'-r)(r'+r+2\langle b,\zeta\rangle)>0$. On $[0,|b|]$: by Lemma 2.1 (case $r<|b|$)
$R_q'=q\,r\,N_{q-2}>0$ on $(0,|b|)$ and $R_q(0)=0$, so $R_q>0$ and $N_q'=\frac qrR_q>0$ there; $N_q$ is continuous on
$[0,|b|]$. $\square$

**Proposition 2.3.** For $p>2$ the function $F(x)=N_p(\sqrt x)$ is strictly convex on $[0,\infty)$.

*Proof.* Let $S(x)=R_p(\sqrt x)$. By Lemma 2.1 and the chain rule, for $x>0$,
$S'(x)=\frac p2N_{p-2}(\sqrt x)$, which is strictly increasing by Lemma 2.2. Hence $S$ (continuous on $[0,\infty)$,
$S(0)=0$) is strictly convex, so $S(x)/x$ is strictly increasing on $(0,\infty)$. Again by Lemma 2.1
$F'(x)=\frac p2\,S(x)/x$ for $x>0$, so $F'$ is strictly increasing and $F$ is strictly convex. $\square$

*In Lean:* `mom b p r` is $N_p(r)$ and `rad b p r` is $\int_0^{2\pi}|v|^{p-2}\langle v,\zeta\rangle d\theta$, so $R_p(r)$ is `r * rad b p r`.
The two formulas are `hasDerivAt_mom` ($N_p'=p\cdot$`rad`) and `hasDerivAt_mul_rad`. They hold for every real $r$ if $p>2$,
and for $|r|<|b|$ if not, so $r=0$ is included.

This is the argument by subharmonicity ($\Delta^2|w|^p\ge0$) with derivatives in one real variable only. It
needs neither $C^2$ regularity of $|w|^p$ nor area integrals, and it treats $2<p<4$ (where
$|w|^{p-4}$ is singular) like the other exponents.

## 3. Khinchin's inequality for Steinhaus variables

Write $F_b(x)=\int_{\mathbb T}|b+\sqrt x\,\zeta|^pdm$ and $W(b,a)=\int_{\mathbb T^d}|b+\sum a_j\zeta_j|^pdm_d$. By rotation
invariance $\int_{\mathbb T}|b+c\,\zeta|^pdm=F_b(|c|^2)$ for $c\in\mathbb C$, and $W(b,a)$ depends only on $b$ and the $|a_j|$.

**3.1 Equalizing two coefficients.** Let $\alpha,\beta\in\mathbb C$, $|\alpha|\ne|\beta|$ and $c=\sqrt{(|\alpha|^2+|\beta|^2)/2}$. Then
$W(b,(\alpha,\beta))<W(b,(c,c))$ for every $b$.
*Proof.* Substituting $\zeta_1\to\zeta_1\zeta_2$ (rotation invariance in $\zeta_1$) and integrating in $\zeta_2$ first,
$W(b,(\alpha,\beta))=\int_{\mathbb T}F_b(|\alpha u+\beta|^2)\,dm(u)$. Here $|\alpha u+\beta|^2=|\alpha|^2+|\beta|^2+2\Re(\alpha\bar\beta u)$, and by rotation
invariance the integral is $H(\kappa)=\int_{\mathbb T}F_b(s+\kappa\Re u)\,dm(u)$ with $s=|\alpha|^2+|\beta|^2$, $\kappa=2|\alpha||\beta|\le s$. For
$0\le\kappa<\kappa'\le s$ put $\lambda=\frac12(1+\kappa/\kappa')\in(0,1)$. Then
$s+\kappa y=\lambda(s+\kappa'y)+(1-\lambda)(s-\kappa'y)$, so by strict convexity
$F_b(s+\kappa y)\le\lambda F_b(s+\kappa'y)+(1-\lambda)F_b(s-\kappa'y)$, strictly if $y\ne0$. Integrate over $y=\Re u$ and use the
symmetry $u\to-u$: $H(\kappa)<H(\kappa')$. The coefficients $(c,c)$ give $\kappa'=s$, and $\kappa=s$ only if $|\alpha|=|\beta|$. $\square$

**3.2 The maximum (`eq:Bpd`).** $W(0,\cdot)$ is continuous on the compact unit sphere of $\mathbb C^d$, $d\ge1$, so
the supremum is attained at some $a$. If two moduli of $a$ were different, a permutation of the
coordinates puts them in the first two places, and 3.1 (integrated over the other variables)
gives a point of the sphere with a larger value. So all $|a_j|$ are equal to $d^{-1/2}$, and
$B^p_{p,d}=W(0,(d^{-1/2},\dots,d^{-1/2}))=d^{-p/2}\lVert z_1+\dots+z_d\rVert^p_{H^p}$.

**3.3 Strict monotonicity in $d$.** For $d\ge1$ let $a$ be the maximal point of the sphere of
$\mathbb C^d$. Then $(0,a)$ is a point of the sphere of $\mathbb C^{d+1}$ with $W(0,(0,a))=B^p_{p,d}$ and
moduli that are not all equal, so it is not maximal by 3.2: $B^p_{p,d}<B^p_{p,d+1}$. For $d=0$ the supremum is
empty and $B_{p,0}=0<1=B_{p,1}$.

**3.4 Gaussian comparison.** Let $\gamma$ be the standard complex Gaussian measure, with density
$\pi^{-1}e^{-|z|^2}$. Then $\int|g|^2d\gamma=1$, $\int|g|^pd\gamma=\Gamma(1+p/2)$ (Mathlib's Gamma integral on $\mathbb C$), and
$\gamma$ is invariant under rotations.
* *One variable:* $\int_{\mathbb T}|b+c\zeta|^pdm\le\int|b+cg|^pd\gamma(g)$. By rotation invariance and Tonelli the
  right side is $\int F_b(|c|^2|g|^2)\,d\gamma(g)$. If it is finite, Jensen's inequality for the convex function $F_b$
  gives the lower bound $F_b(|c|^2\int|g|^2d\gamma)=F_b(|c|^2)$.
* *Stability:* for real $\alpha,\beta\ge0$ and $\sigma=\sqrt{\alpha^2+\beta^2}$,
  $\iint f(\alpha g+\beta h)\,d\gamma\,d\gamma=\int f(\sigma g)\,d\gamma$, by the rotation $(g,h)\mapsto(\alpha g+\beta h,-\beta g+\alpha h)/\sigma$ of $\mathbb C^2$.
* *Induction on $d$:* $W(b,a)\le\int|b+\|a\|g|^pd\gamma(g)$ for every $b$. In the step $d\to d+1$ integrate first over the
  last $d$ variables with $b+a_0\zeta_0$ in place of $b$, then use Tonelli, the one-variable inequality
  with $b+\|a'\|g$ in place of $b$, and stability.

For $b=0$: $W(0,a)\le\Gamma(1+p/2)\|a\|^p$, so $B_{p,d}^p\le\Gamma(1+p/2)$ for every $d$, and by 3.3
$B_{p,d}^p<B_{p,d+1}^p\le\Gamma(1+p/2)$. This gives the strict inequality without a discussion of equality in Jensen's
inequality.

**3.5 Optimality.** By `khinchin_lower_bound` and 3.4,
$d^{p/2}\Gamma(d)\Gamma(1+p/2)/\Gamma(d+p/2)<B^p_{p,d}<\Gamma(1+p/2)$, and
$d^{s}\Gamma(d)/\Gamma(d+s)\to1$ (Euler's limit formula for $\Gamma(s)$, `Real.GammaSeq_tendsto_Gamma`).

## 4. The boundary form of Corollary 4.3

Let $p\ge1$, $a$ holomorphic in $\mathbb D$ and $a'\in A^p$, i.e. $\int_{\mathbb D}|a'|^pd\mu<\infty$. Define the radial variation
$V(\zeta)=\int_0^1|a'(t\zeta)|\,dt\in[0,\infty]$.

**4.1.** $\int_{\mathbb T}V^p\,dm<\infty$. *Proof.* By Jensen $V(\zeta)^p\le\int_0^1|a'(t\zeta)|^pdt$. For $t\le\frac12$ the integrand is bounded
($a'$ is continuous on $|w|\le\frac12$), and for $t\ge\frac12$ it is at most $2t\,|a'(t\zeta)|^p$. Integrate over $\zeta$ and use polar
coordinates $\int_{\mathbb D}g\,d\mu=\int_0^12t\int_{\mathbb T}g(t\zeta)\,dm\,dt$. $\square$

**4.2 Radial limits.** So $V(\zeta)<\infty$ for a.e. $\zeta$. For such $\zeta$, $a(r\zeta)=a(0)+\int_0^ra'(t\zeta)\zeta\,dt$ has a limit as
$r\to1^-$, called $a(\zeta)$, and $|a(r\zeta)|\le|a(0)|+V(\zeta)$ for $0\le r<1$. (Fatou's theorem is not needed.)

**4.3 A limit form of the monotonicity of means.** Let $h$ be holomorphic in $\mathbb D$, $h(\rho\zeta)\to H(\zeta)$ for a.e.
$\zeta$ as $\rho\to1^-$, and $|h(\rho\zeta)|^p\le M(\zeta)$ for $\rho$ near $1$ and a.e. $\zeta$, with $\int M\,dm<\infty$. Then for $0\le r<1$
$\int_{\mathbb T}|h(r\zeta)|^pdm\le\int_{\mathbb T}|H|^pdm$. *Proof.* `circle_mean_mono` and dominated convergence.

**4.4 First slice.** For $r\in[0,1)$ and every $\xi\in\mathbb T$, $c\in\mathbb C$,
$$\int_{\mathbb T}\Big|\frac{a(r\zeta)-c}{r\zeta-\xi}\Big|^pdm(\zeta)\le\int_{\mathbb T}\Big|\frac{a(\zeta)-c}{\zeta-\xi}\Big|^pdm(\zeta).$$
*Proof.* For $\varepsilon>0$ apply 4.3 to $h(z)=(a(z)-c)/(z-(1+\varepsilon)\xi)$. It is dominated by
$((|a(0)|+V+|c|)/\varepsilon)^p$, which is integrable by 4.1. On the boundary
$|\zeta-\xi|\le|\zeta-(1+\varepsilon)\xi|$ for $\zeta\in\mathbb T$, because
$|\zeta-(1+\varepsilon)\xi|^2-|\zeta-\xi|^2=\varepsilon\,(2+\varepsilon-2\Re\zeta\bar\xi)\ge0$. So
the inequality holds with $\xi$ replaced by $(1+\varepsilon)\xi$ on the left. Let $\varepsilon\to0$ (Fatou's lemma). $\square$

**4.5 Second slice.** For $w\in\mathbb D$ and $r\in[0,1)$,
$$\int_{\mathbb T}|a[w,r\zeta]|^pdm(\zeta)\le\int_{\mathbb T}\Big|\frac{a(w)-a(\zeta)}{w-\zeta}\Big|^pdm(\zeta).$$
*Proof.* 4.3 for $h(z)=a[w,z]$, which is holomorphic in $\mathbb D$. For $\rho>\frac{1+|w|}2$ it is dominated by
$(2(|a(w)|+|a(0)|+V)/(1-|w|))^p$. $\square$

**4.6 Theorem.** $\lVert a[z_1,z_2]\rVert^p_{H^p(\mathbb D^2)}=\int_{\mathbb T^2}|(a(\zeta_1)-a(\zeta_2))/(\zeta_1-\zeta_2)|^pdm_2$ in $[0,\infty]$.
*Proof.* ($\le$) Let $0<r<1$. By 4.5 with $w=r\zeta_1$, Tonelli and 4.4 with $\xi=\zeta_2$, $c=a(\zeta_2)$,
$$\iint|a[r\zeta_1,r\zeta_2]|^p\le\iint\Big|\frac{a(r\zeta_1)-a(\zeta_2)}{r\zeta_1-\zeta_2}\Big|^p
\le\iint\Big|\frac{a(\zeta_1)-a(\zeta_2)}{\zeta_1-\zeta_2}\Big|^p.$$
($\ge$) $a[r\zeta_1,r\zeta_2]\to(a(\zeta_1)-a(\zeta_2))/(\zeta_1-\zeta_2)$ for a.e. $(\zeta_1,\zeta_2)$ (the diagonal is a null set), and Fatou's
lemma applies. $\square$

**4.7 Corollaries.** `douglas_le` and `douglas_eq_iff` (Hardy-norm form) become Corollary 4.3 in the
boundary form for every $a$ with $a'\in A^p$, and `hardyNormPow₂_divDiff₂` becomes Douglas' formula for every $a$
with $a'\in A^2$.

This replaces the route by the $H^2(\mathbb D^2)$ boundary functions and the Poisson integral on $\mathbb T^2$. It uses no
boundary theory of Hardy spaces, and it gives equality of the two norms, not only the inequality
that Corollary 4.3 needs, for all $p\ge1$.

## 5. Remarks for the source

* The boundary values in `eq:boundary` are not defined in the paper. The hypothesis $a'\in A^p$ gives the radial
  limits for a.e. $\zeta$ by the elementary argument 4.2. The passage "Since the boundary values of $D^*a'$ are …" together
  with $D^*a'\in H^p$ (duality and M. Riesz) is replaced by 4.6.
* The upper bound of Corollary 4.2, `eq:Bpd` and the monotonicity in $d$ follow from one fact, the
  strict convexity 2.3. This is a short alternative to the references quoted in §4.2.
* The hypothesis $d\ge2$ of Corollary 4.2 is only needed for the strict lower bound.

## Exact Lean declarations

<!-- lean-source: RudinDiag/Applications/CircleConvexity.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Measures

/-!
# Convexity of the circle moments `x ↦ ∫_𝕋 |b + √x ζ|^p dm(ζ)`

For `2 < p` and `b ∈ ℂ` the function `x ↦ ∫_𝕋 |b + √x ζ|^p dm(ζ)` is strictly convex on
`[0,∞)` (`strictConvexOn_circleMoment`).  This is the only analytic input of the upper bound in
Khinchin's inequality for Steinhaus variables (`RudinDiag.Applications.KhinchinUpper`).

With `v = b + r e^{iθ}`, `N_p(r) = ∫₀^{2π} |v|^p dθ` and
`R_p(r) = r ∫₀^{2π} |v|^{p-2} ⟨v, e^{iθ}⟩ dθ`, differentiation under the integral and integration of
a `θ`-derivative over a period give `N_p' = (p/r) R_p` and `R_p' = p r N_{p-2}`.  Two applications
of the first derivative test for convexity give the result.

Blueprint: `blueprint/modules/14-khinchin-upper-douglas-boundary.md`, §2.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped Real

namespace RudinDiag

/-! ### Derivatives of powers of the norm along curves -/

/-- The derivative of `|v|^p` along a curve, for `1 < p` or `v ≠ 0`. -/
private theorem hasDerivAt_norm_rpow_curve {v : ℝ → ℂ} {v' : ℂ} {t p : ℝ}
    (hv : HasDerivAt v v' t) (h : 1 < p ∨ v t ≠ 0) :
    HasDerivAt (fun τ => ‖v τ‖ ^ p) (p * (‖v t‖ ^ (p - 2) * inner ℝ (v t) v')) t := by
  by_cases h0 : v t = 0
  · have hp : 1 < p := h.resolve_right fun h' => h' h0
    refine ((hasFDerivAt_norm_rpow (v t) hp).comp_hasDerivAt t hv).congr_deriv ?_
    simp [mul_assoc]
  · have h1 := hv.norm_sq.rpow_const (p := p / 2) (Or.inl (by positivity))
    have e : ∀ x : ℂ, (‖x‖ ^ 2) ^ (p / 2) = ‖x‖ ^ p := fun x => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
      congr 1
      push_cast
      ring
    simp only [e] at h1
    refine h1.congr_deriv ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 by push_cast; ring]
    ring

/-- The derivative of `|v|^s ⟨v, u⟩` along a curve, for `0 < s` or `v ≠ 0`. -/
private theorem hasDerivAt_norm_rpow_mul_inner {v u : ℝ → ℂ} {v' u' : ℂ} {t s : ℝ}
    (hv : HasDerivAt v v' t) (hu : HasDerivAt u u' t) (h : 0 < s ∨ v t ≠ 0) :
    HasDerivAt (fun τ => ‖v τ‖ ^ s * inner ℝ (v τ) (u τ))
      (‖v t‖ ^ s * (inner ℝ (v t) u' + inner ℝ v' (u t)) +
        s * (‖v t‖ ^ (s - 2) * inner ℝ (v t) v') * inner ℝ (v t) (u t)) t := by
  have hi : HasDerivAt (fun τ => (inner ℝ (v τ) (u τ) : ℝ))
      (inner ℝ (v t) u' + inner ℝ v' (u t)) t := hv.inner ℝ hu
  by_cases h0 : v t = 0
  · have hs : 0 < s := h.resolve_right fun h' => h' h0
    have hg : Tendsto (fun τ => ‖v τ‖ ^ s) (𝓝 t) (𝓝 0) := by
      have := (hv.continuousAt.norm.rpow_const (Or.inr hs.le) : ContinuousAt _ t).tendsto
      simpa [h0, hs.ne'] using this
    have hO := hi.isBigO_sub
    simp only [h0, inner_zero_left, sub_zero] at hO
    have ho := (Asymptotics.isLittleO_one_iff ℝ).2 hg |>.mul_isBigO hO
    simp only [h0, inner_zero_left, norm_zero, Real.zero_rpow hs.ne', zero_mul, mul_zero, add_zero]
    rw [hasDerivAt_iff_isLittleO]
    simpa [h0] using ho
  · refine ((hasDerivAt_norm_rpow_curve (p := s) hv (Or.inr h0)).mul hi).congr_deriv ?_
    ring

/-! ### The circle moments and their radial derivatives -/

/-- `N_p(r) = ∫₀^{2π} |b + r e^{iθ}|^p dθ`. -/
private def mom (b : ℂ) (p r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖b + r * circleMap 0 1 θ‖ ^ p

/-- `∫₀^{2π} |v|^{p-2} ⟨v, e^{iθ}⟩ dθ`, `v = b + r e^{iθ}`; `R_p(r)` is `r` times this. -/
private def rad (b : ℂ) (p r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) *
    inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ)

private theorem norm_circle (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp

private theorem norm_v_le (b : ℂ) (r θ : ℝ) : ‖b + r * circleMap 0 1 θ‖ ≤ ‖b‖ + |r| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circle, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem le_norm_v (b : ℂ) (r θ : ℝ) : ‖b‖ - |r| ≤ ‖b + r * circleMap 0 1 θ‖ := by
  have h := norm_sub_norm_le b (-(r * circleMap 0 1 θ))
  rwa [norm_neg, sub_neg_eq_add, norm_mul, norm_circle, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h

private theorem v_ne_zero {b : ℂ} {r : ℝ} (h : |r| < ‖b‖) (θ : ℝ) :
    b + r * circleMap 0 1 θ ≠ 0 := by
  have := le_norm_v b r θ
  exact norm_pos_iff.1 (by linarith)

private theorem continuous_v (b : ℂ) (r : ℝ) :
    Continuous fun θ : ℝ => b + r * circleMap 0 1 θ :=
  continuous_const.add (continuous_const.mul (continuous_circleMap 0 1))

private theorem abs_inner_circle_le (v : ℂ) (θ : ℝ) :
    |(inner ℝ v (circleMap 0 1 θ) : ℝ)| ≤ ‖v‖ := by
  simpa using abs_real_inner_le_norm v (circleMap 0 1 θ)

/-- A radius `δ > 0` such that `|v|^s` is bounded for radii in `(r - δ, r + δ)`, and such that the
nondegeneracy condition persists there. -/
private theorem exists_bound (b : ℂ) {s r : ℝ} (h : 0 < s ∨ |r| < ‖b‖) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ L ≥ 0, ∀ ρ ∈ ball r δ, (0 < s ∨ |ρ| < ‖b‖) ∧ |ρ| ≤ L ∧
      ∀ θ, ‖b + ρ * circleMap 0 1 θ‖ ^ s ≤ C ∧ ‖b + ρ * circleMap 0 1 θ‖ ≤ L := by
  have habs : ∀ {ρ δ : ℝ}, ρ ∈ ball r δ → |ρ| < |r| + δ := by
    intro ρ δ hρ
    rw [mem_ball, Real.dist_eq] at hρ
    have := abs_sub_abs_le_abs_sub ρ r
    linarith
  rcases lt_or_ge 0 s with hs | hs
  · refine ⟨1, one_pos, (‖b‖ + (|r| + 1)) ^ s, by positivity, ‖b‖ + (|r| + 1), by positivity,
      fun ρ hρ => ⟨Or.inl hs, ?_, fun θ => ?_⟩⟩
    · linarith [habs hρ, norm_nonneg b]
    · have hle : ‖b + ρ * circleMap 0 1 θ‖ ≤ ‖b‖ + (|r| + 1) :=
        (norm_v_le b ρ θ).trans (by linarith [habs hρ])
      exact ⟨Real.rpow_le_rpow (norm_nonneg _) hle hs.le, hle⟩
  · have hr : |r| < ‖b‖ := h.resolve_left (not_lt.2 hs)
    set δ : ℝ := (‖b‖ - |r|) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    refine ⟨δ, hδ0, δ ^ s, by positivity, ‖b‖ + ‖b‖, by positivity, fun ρ hρ => ?_⟩
    have hρ' : |ρ| < ‖b‖ - δ := by have := habs hρ; rw [hδ] at this ⊢; linarith
    refine ⟨Or.inr (by linarith), by linarith [norm_nonneg b], fun θ => ⟨?_, ?_⟩⟩
    · exact Real.rpow_le_rpow_of_nonpos hδ0 (by linarith [le_norm_v b ρ θ]) hs
    · exact (norm_v_le b ρ θ).trans (by linarith)

private theorem continuous_norm_v_rpow {b : ℂ} {s r : ℝ} (h : 0 ≤ s ∨ |r| < ‖b‖) :
    Continuous fun θ : ℝ => ‖b + r * circleMap 0 1 θ‖ ^ s := by
  refine (continuous_v b r).norm.rpow_const fun θ => ?_
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl (norm_ne_zero_iff.2 (v_ne_zero h θ))

private theorem continuous_inner_v (b : ℂ) (r : ℝ) : Continuous fun θ : ℝ =>
    (inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) :=
  (continuous_v b r).inner (continuous_circleMap 0 1)

private theorem hasDerivAt_v_radius (b : ℂ) (r θ : ℝ) :
    HasDerivAt (fun ρ : ℝ => b + ρ * circleMap 0 1 θ) (circleMap 0 1 θ) r := by
  have h := (((hasDerivAt_id r).ofReal_comp).mul_const (circleMap 0 1 θ)).const_add b
  simpa using h

/-- `N_p' = p ∫ |v|^{p-2} ⟨v, e^{iθ}⟩ dθ`. -/
private theorem hasDerivAt_mom {b : ℂ} {p r : ℝ} (h : 2 < p ∨ |r| < ‖b‖) :
    HasDerivAt (mom b p) (p * rad b p r) r := by
  have h' : 0 < p - 2 ∨ |r| < ‖b‖ := h.imp_left fun h => by linarith
  obtain ⟨δ, hδ, C, hC, L, hL, hb⟩ := exists_bound b h'
  have hcond : ∀ ρ ∈ ball r δ, 0 ≤ p ∨ |ρ| < ‖b‖ := fun ρ hρ =>
    (hb ρ hρ).1.imp_left fun h => by linarith
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (x₀ := r) (s := ball r δ)
    (F := fun (ρ : ℝ) θ => ‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ p)
    (F' := fun (ρ : ℝ) θ => p * (‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ (p - 2) *
      inner ℝ (b + (ρ : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ)))
    (bound := fun _ => |p| * (C * L)) (ball_mem_nhds r hδ)
    (by
      filter_upwards [ball_mem_nhds r hδ] with ρ hρ
      exact (continuous_norm_v_rpow (hcond ρ hρ)).aestronglyMeasurable)
    ((continuous_norm_v_rpow (hcond r (mem_ball_self hδ))).intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_norm_v_rpow (h'.imp_left le_of_lt)).mul
      (continuous_inner_v b r))).aestronglyMeasurable)
    (Eventually.of_forall fun θ _ ρ hρ => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ρ hρ => ?_)
  · refine key.2.congr_deriv ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  · obtain ⟨-, -, hθ⟩ := hb ρ hρ
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    gcongr
    · exact (hθ θ).1
    · exact (abs_inner_circle_le _ θ).trans (hθ θ).2
  · refine hasDerivAt_norm_rpow_curve (hasDerivAt_v_radius b ρ θ) ?_
    rcases (hb ρ hρ).1 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (v_ne_zero h1 θ)

/-- `⟨v, e⟩² + ⟨v, ie⟩² = |v|²` for `|e| = 1`. -/
private theorem inner_sq_add_inner_sq (v : ℂ) (θ : ℝ) :
    (inner ℝ v (circleMap 0 1 θ) : ℝ) ^ 2 + (inner ℝ v (circleMap 0 1 θ * I) : ℝ) ^ 2 =
      ‖v‖ ^ 2 := by
  have h : (circleMap 0 1 θ).re * (circleMap 0 1 θ).re +
      (circleMap 0 1 θ).im * (circleMap 0 1 θ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_circle, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.inner, mul_re, conj_re, conj_im, mul_im, I_re, I_im]
  linear_combination (v.re * v.re + v.im * v.im) * h

/-- The radial derivative of `r |v|^{p-2} ⟨v, e^{iθ}⟩`. -/
private def radDeriv (b : ℂ) (p r θ : ℝ) : ℝ :=
  ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) * inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) +
    r * (‖b + r * circleMap 0 1 θ‖ ^ (p - 2) + (p - 2) *
      (‖b + r * circleMap 0 1 θ‖ ^ (p - 2 - 2) *
        (inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) ^ 2))

/-- `|v|^{s-2} |v|² = |v|^s` for `s ≠ 0` or `v ≠ 0`. -/
private theorem norm_rpow_sub_two_mul {v : ℂ} {s : ℝ} (h : 0 < s ∨ v ≠ 0) :
    ‖v‖ ^ (s - 2) * ‖v‖ ^ 2 = ‖v‖ ^ s := by
  by_cases h0 : v = 0
  · have hs : 0 < s := h.resolve_right fun h' => h' h0
    simp [h0, hs.ne']
  · rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 h0)]
    congr 1
    push_cast
    ring

private theorem norm_rpow_mul_inner_sq_le {v : ℂ} {s : ℝ} (h : 0 < s ∨ v ≠ 0) (θ : ℝ) :
    ‖v‖ ^ (s - 2) * (inner ℝ v (circleMap 0 1 θ) : ℝ) ^ 2 ≤ ‖v‖ ^ s := by
  rw [← norm_rpow_sub_two_mul h]
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (abs_inner_circle_le v θ)).1
    (abs_le.1 (abs_inner_circle_le v θ)).2) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem measurable_radDeriv (b : ℂ) (p r : ℝ) : Measurable (radDeriv b p r) := by
  have h1 := (continuous_v b r).measurable.norm
  have h2 := (continuous_inner_v b r).measurable
  exact ((h1.pow_const _).mul h2).add (((h1.pow_const _).add
    (((h1.pow_const _).mul (h2.pow_const 2)).const_mul _)).const_mul _)

private theorem abs_radDeriv_le {b : ℂ} {p r θ C L : ℝ}
    (h : 0 < p - 2 ∨ b + r * circleMap 0 1 θ ≠ 0) (hC : 0 ≤ C)
    (h1 : ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) ≤ C) (h2 : ‖b + r * circleMap 0 1 θ‖ ≤ L)
    (h3 : |r| ≤ L) : |radDeriv b p r θ| ≤ C * L + L * (C + |p - 2| * C) := by
  have hL : 0 ≤ L := (abs_nonneg r).trans h3
  have hn : 0 ≤ ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have h4 := norm_rpow_mul_inner_sq_le h θ
  have h5 : 0 ≤ ‖b + r * circleMap 0 1 θ‖ ^ (p - 2 - 2) *
      (inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) ^ 2 := by positivity
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul h1 ((abs_inner_circle_le _ θ).trans h2) (abs_nonneg _) hC
  · rw [abs_mul]
    refine mul_le_mul h3 ((abs_add_le _ _).trans ?_) (abs_nonneg _) hL
    rw [abs_mul, abs_of_nonneg hn, abs_of_nonneg h5]
    gcongr
    exact h4.trans h1

/-- The integral of `∂_r (r |v|^{p-2} ⟨v, e^{iθ}⟩)` over a period: this function differs from
`p r |v|^{p-2}` by the `θ`-derivative of the periodic function `|v|^{p-2} ⟨v, i e^{iθ}⟩`. -/
private theorem integral_radDeriv {b : ℂ} {p r : ℝ} (h : 0 < p - 2 ∨ |r| < ‖b‖)
    (hint : IntervalIntegrable (radDeriv b p r) volume 0 (2 * π)) :
    ∫ θ in (0 : ℝ)..2 * π, radDeriv b p r θ = p * r * mom b (p - 2) r := by
  have hv : ∀ θ, 0 < p - 2 ∨ b + r * circleMap 0 1 θ ≠ 0 := fun θ =>
    h.imp_right fun h => v_ne_zero h θ
  set k : ℝ → ℝ := fun θ => ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) *
    inner ℝ (b + r * circleMap 0 1 θ) (circleMap 0 1 θ * I) with hk
  have hcont : Continuous fun θ : ℝ => ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) :=
    continuous_norm_v_rpow (h.imp_left le_of_lt)
  have hderiv : ∀ θ, HasDerivAt k
      (p * r * ‖b + r * circleMap 0 1 θ‖ ^ (p - 2) - radDeriv b p r θ) θ := by
    intro θ
    have he : HasDerivAt (circleMap 0 1) (circleMap 0 1 θ * I) θ := hasDerivAt_circleMap 0 1 θ
    have h1 : HasDerivAt (fun θ : ℝ => b + r * circleMap 0 1 θ) (r * (circleMap 0 1 θ * I)) θ :=
      (he.const_mul (r : ℂ)).const_add b
    have h2 : HasDerivAt (fun θ : ℝ => circleMap 0 1 θ * I) (-circleMap 0 1 θ) θ :=
      (he.mul_const I).congr_deriv (by rw [mul_assoc, I_mul_I, mul_neg_one])
    refine (hasDerivAt_norm_rpow_mul_inner h1 h2 (hv θ)).congr_deriv ?_
    have e1 : ∀ x y : ℂ, (inner ℝ x ((r : ℂ) * y) : ℝ) = r * inner ℝ x y := fun x y => by
      rw [← Complex.real_smul, real_inner_smul_right]
    have e2 : ∀ x y : ℂ, (inner ℝ ((r : ℂ) * x) y : ℝ) = r * inner ℝ x y := fun x y => by
      rw [← Complex.real_smul, real_inner_smul_left]
    have e3 : (inner ℝ (circleMap 0 1 θ * I) (circleMap 0 1 θ * I) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_mul, norm_circle, norm_I, one_mul, one_pow]
    have e4 := inner_sq_add_inner_sq (b + r * circleMap 0 1 θ) θ
    have e5 := norm_rpow_sub_two_mul (hv θ)
    rw [e1, e2, e3, inner_neg_right, radDeriv]
    set V := b + r * circleMap 0 1 θ
    set A : ℝ := inner ℝ V (circleMap 0 1 θ)
    set B : ℝ := inner ℝ V (circleMap 0 1 θ * I)
    linear_combination ((p - 2) * r * ‖V‖ ^ (p - 2 - 2)) * e4 + ((p - 2) * r) * e5
  have hint' : IntervalIntegrable (fun θ => p * r * ‖b + r * circleMap 0 1 θ‖ ^ (p - 2))
      volume 0 (2 * π) := (continuous_const.mul hcont).intervalIntegrable _ _
  have hper : k (2 * π) = k 0 := by
    have : circleMap 0 1 (2 * π) = circleMap 0 1 0 := by
      simpa using periodic_circleMap 0 1 0
    simp only [hk, this]
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun θ _ => hderiv θ) (hint'.sub hint)
  rw [hper, sub_self, intervalIntegral.integral_sub hint' hint,
    intervalIntegral.integral_const_mul] at hzero
  rw [mom]
  linarith

/-- `R_p' = p r N_{p-2}`. -/
private theorem hasDerivAt_mul_rad {b : ℂ} {p r : ℝ} (h : 2 < p ∨ |r| < ‖b‖) :
    HasDerivAt (fun ρ => ρ * rad b p ρ) (p * r * mom b (p - 2) r) r := by
  have h' : 0 < p - 2 ∨ |r| < ‖b‖ := h.imp_left fun h => by linarith
  obtain ⟨δ, hδ, C, hC, L, hL, hb⟩ := exists_bound b h'
  have hcond : ∀ ρ ∈ ball r δ, ∀ θ, 0 < p - 2 ∨ b + ρ * circleMap 0 1 θ ≠ 0 := fun ρ hρ θ =>
    (hb ρ hρ).1.imp_right fun h => v_ne_zero h θ
  have hcont : ∀ ρ ∈ ball r δ, Continuous fun θ : ℝ =>
      ρ * (‖b + ρ * circleMap 0 1 θ‖ ^ (p - 2) *
        inner ℝ (b + ρ * circleMap 0 1 θ) (circleMap 0 1 θ)) := fun ρ hρ =>
    continuous_const.mul ((continuous_norm_v_rpow ((hb ρ hρ).1.imp_left le_of_lt)).mul
      (continuous_inner_v b ρ))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (x₀ := r) (s := ball r δ)
    (F := fun (ρ : ℝ) θ => ρ * (‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ (p - 2) *
      inner ℝ (b + (ρ : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ)))
    (F' := fun (ρ : ℝ) θ => radDeriv b p ρ θ)
    (bound := fun _ => C * L + L * (C + |p - 2| * C)) (ball_mem_nhds r hδ)
    (by
      filter_upwards [ball_mem_nhds r hδ] with ρ hρ
      exact (hcont ρ hρ).aestronglyMeasurable)
    ((hcont r (mem_ball_self hδ)).intervalIntegrable _ _)
    (measurable_radDeriv b p r).aestronglyMeasurable
    (Eventually.of_forall fun θ _ ρ hρ => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ρ hρ => ?_)
  · have e : (fun ρ => ρ * rad b p ρ) = fun ρ : ℝ => ∫ θ in (0 : ℝ)..2 * π,
        ρ * (‖b + ρ * circleMap 0 1 θ‖ ^ (p - 2) *
          inner ℝ (b + ρ * circleMap 0 1 θ) (circleMap 0 1 θ)) := by
      funext ρ
      rw [intervalIntegral.integral_const_mul, rad]
    rw [e, ← integral_radDeriv h' key.1]
    exact key.2
  · obtain ⟨-, h3, hθ⟩ := hb ρ hρ
    exact abs_radDeriv_le (hcond ρ hρ θ) hC (hθ θ).1 (hθ θ).2 h3
  · refine ((hasDerivAt_id ρ).mul (hasDerivAt_norm_rpow_mul_inner (hasDerivAt_v_radius b ρ θ)
      (hasDerivAt_const ρ (circleMap 0 1 θ)) (hcond ρ hρ θ))).congr_deriv ?_
    have e3 : (inner ℝ (circleMap 0 1 θ) (circleMap 0 1 θ) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_circle, one_pow]
    rw [radDeriv, e3, inner_zero_right, id]
    ring

/-! ### Strict monotonicity of the moments -/

private theorem mom_pos {b : ℂ} {q r : ℝ} (h : |r| < ‖b‖) : 0 < mom b q r :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_norm_v_rpow (Or.inr h)).intervalIntegrable _ _)
    (fun θ => Real.rpow_pos_of_pos (norm_pos_iff.2 (v_ne_zero h θ)) _) (by positivity)

private theorem continuous_mom {b : ℂ} {q : ℝ} (hq : 0 ≤ q) : Continuous (mom b q) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ρ θ : ℝ => ‖b + (ρ : ℂ) * circleMap 0 1 θ‖ ^ q) ?_ 0 (2 * π)
  exact ((continuous_const.add ((continuous_ofReal.comp continuous_fst).mul
    ((continuous_circleMap 0 1).comp continuous_snd))).norm).rpow_const fun _ => Or.inr hq

/-- On `[0,|b|]` the moment increases, by the two derivative formulas. -/
private theorem strictMonoOn_mom_Icc (b : ℂ) {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (mom b q) (Icc 0 ‖b‖) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_mom hq.le).continuousOn ?_
  intro r hr
  rw [interior_Icc] at hr
  have habs : ∀ ρ ∈ Icc 0 r, |ρ| < ‖b‖ := fun ρ hρ => by
    rw [abs_of_nonneg hρ.1]; exact hρ.2.trans_lt hr.2
  rw [(hasDerivAt_mom (Or.inr (habs r (right_mem_Icc.2 hr.1.le)))).deriv]
  have hflux : StrictMonoOn (fun ρ => ρ * rad b q ρ) (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun ρ hρ =>
      (hasDerivAt_mul_rad (Or.inr (habs ρ hρ))).continuousAt.continuousWithinAt) ?_
    intro ρ hρ
    rw [interior_Icc] at hρ
    have hρ' := habs ρ (Ioo_subset_Icc_self hρ)
    rw [(hasDerivAt_mul_rad (Or.inr hρ')).deriv]
    exact mul_pos (mul_pos hq hρ.1) (mom_pos hρ')
  have h := hflux (left_mem_Icc.2 hr.1.le) (right_mem_Icc.2 hr.1.le) hr.1
  simp only [zero_mul] at h
  exact mul_pos hq (pos_of_mul_pos_right h hr.1.le)

/-- On `[|b|,∞)` the moment increases, because `|b + r e^{iθ}|` increases. -/
private theorem strictMonoOn_mom_Ici (b : ℂ) {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (mom b q) (Ici ‖b‖) := by
  intro r hr r' _ hrr'
  rw [mem_Ici] at hr
  have hlt : ∀ θ, ‖b + r * circleMap 0 1 θ‖ ^ q < ‖b + r' * circleMap 0 1 θ‖ ^ q := by
    intro θ
    refine Real.rpow_lt_rpow (norm_nonneg _) ?_ hq
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have e : ∀ ρ : ℝ, ‖b + ρ * circleMap 0 1 θ‖ ^ 2 =
        ‖b‖ ^ 2 + 2 * (ρ * inner ℝ b (circleMap 0 1 θ)) + ρ ^ 2 := by
      intro ρ
      rw [norm_add_sq_real, ← Complex.real_smul, real_inner_smul_right, norm_smul, norm_circle,
        mul_one, Real.norm_eq_abs, sq_abs]
    have hi := (abs_le.1 (abs_inner_circle_le b θ)).1
    rw [e, e]
    nlinarith [mul_nonneg (sub_nonneg.2 hrr'.le)
      (by linarith : 0 ≤ r + inner ℝ b (circleMap 0 1 θ)), mul_pos (sub_pos.2 hrr')
      (sub_pos.2 hrr')]
  have hc : ∀ ρ : ℝ, Continuous fun θ : ℝ => ‖b + ρ * circleMap 0 1 θ‖ ^ q := fun ρ =>
    continuous_norm_v_rpow (Or.inl hq.le)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    (hc r).continuousOn (hc r').continuousOn (fun θ _ => (hlt θ).le)
    ⟨0, left_mem_Icc.2 (by positivity), hlt 0⟩

/-- For `0 < q`, `r ↦ ∫₀^{2π} |b + r e^{iθ}|^q dθ` is strictly increasing on `[0,∞)`. -/
private theorem strictMonoOn_mom (b : ℂ) {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (mom b q) (Ici 0) := by
  have h := (strictMonoOn_mom_Icc b hq).union (strictMonoOn_mom_Ici b hq)
    (isGreatest_Icc (norm_nonneg b)) isLeast_Ici
  rwa [Icc_union_Ici_eq_Ici (norm_nonneg b)] at h

/-! ### Strict convexity -/

private theorem strictConvexOn_mom_sqrt {p : ℝ} (hp : 2 < p) (b : ℂ) :
    StrictConvexOn ℝ (Ici 0) fun x : ℝ => mom b p (√x) := by
  have hp0 : 0 < p := by linarith
  -- `S(x) = R_p(√x)` is strictly convex
  set S : ℝ → ℝ := fun x => √x * rad b p (√x) with hS
  have hSderiv : ∀ x, 0 < x → HasDerivAt S (p / 2 * mom b (p - 2) (√x)) x := by
    intro x hx
    have hx' : 0 < √x := Real.sqrt_pos.2 hx
    refine ((hasDerivAt_mul_rad (b := b) (r := √x) (Or.inl hp)).comp x
      (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
    field_simp
  have hScont : Continuous S :=
    (continuous_iff_continuousAt.2 fun r =>
      (hasDerivAt_mul_rad (b := b) (r := r) (Or.inl hp)).continuousAt).comp Real.continuous_sqrt
  have hSconv : StrictConvexOn ℝ (Ici 0) S := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hScont.continuousOn ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hSderiv x hx).deriv, (hSderiv y hy).deriv]
    exact mul_lt_mul_of_pos_left (strictMonoOn_mom b (by linarith) (Real.sqrt_nonneg x)
      (Real.sqrt_nonneg y) (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)) (by positivity)
  -- the derivative of the moment is `(p/2) S(x)/x`
  have hderiv : ∀ x, 0 < x → HasDerivAt (fun x : ℝ => mom b p (√x)) (p / 2 * (S x / x)) x := by
    intro x hx
    have hx' : 0 < √x := Real.sqrt_pos.2 hx
    refine ((hasDerivAt_mom (b := b) (r := √x) (Or.inl hp)).comp x
      (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
    have hxx : x = √x * √x := (Real.mul_self_sqrt hx.le).symm
    simp only [hS]
    rw [div_eq_mul_inv (√x * _) x, hxx, Real.sqrt_mul_self hx'.le]
    field_simp
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    ((continuous_mom hp0.le).comp Real.continuous_sqrt).continuousOn ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
  have h := hSconv.secant_strict_mono (a := 0) (x := x) (y := y) self_mem_Ici hx.le hy.le
    hx.ne' hy.ne' hxy
  have hS0 : S 0 = 0 := by simp [hS]
  rw [hS0, sub_zero, sub_zero, sub_zero, sub_zero] at h
  exact mul_lt_mul_of_pos_left h (by positivity)

private theorem circleMoment_eq {p : ℝ} (hp : 0 ≤ p) (b : ℂ) (r : ℝ) :
    ∫ ζ, ‖b + (r : ℂ) * ζ‖ ^ p ∂circleMeasure = (2 * π)⁻¹ * mom b p r := by
  have hc : Continuous fun ζ : ℂ => ‖b + (r : ℂ) * ζ‖ ^ p :=
    (by fun_prop : Continuous fun ζ : ℂ => ‖b + (r : ℂ) * ζ‖).rpow_const fun _ => Or.inr hp
  rw [integral_circleMeasure hc.aestronglyMeasurable, Real.circleAverage_def, smul_eq_mul]
  rfl

/-- **Strict convexity of the circle moments.** For `2 < p` and `b ∈ ℂ` the function
`x ↦ ∫_𝕋 |b + √x ζ|^p dm(ζ)` is strictly convex on `[0,∞)`. -/
theorem strictConvexOn_circleMoment {p : ℝ} (hp : 2 < p) (b : ℂ) :
    StrictConvexOn ℝ (Ici 0) fun x : ℝ => ∫ ζ, ‖b + (√x : ℂ) * ζ‖ ^ p ∂circleMeasure := by
  simp only [circleMoment_eq (by linarith : 0 ≤ p) b]
  have h := strictConvexOn_mom_sqrt hp b
  have hπ : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  refine ⟨h.1, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have h2 := mul_lt_mul_of_pos_left (h.2 hx hy hxy hs ht hst) hπ
  simp only [smul_eq_mul] at h2 ⊢
  linarith

/-- The circle moments are continuous in `x` (with `√x = 0` for `x < 0`). -/
theorem continuous_circleMoment {p : ℝ} (hp : 0 ≤ p) (b : ℂ) :
    Continuous fun x : ℝ => ∫ ζ, ‖b + (√x : ℂ) * ζ‖ ^ p ∂circleMeasure := by
  simp only [circleMoment_eq hp b]
  exact continuous_const.mul ((continuous_mom hp).comp Real.continuous_sqrt)

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/KhinchinUpper.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Applications.CircleConvexity
public import RudinDiag.Applications.Khinchin

/-!
# Corollary 4.2: the upper bound in Khinchin's inequality for Steinhaus variables

For `2 < p` and every `d`: `B_{p,d}^p < Γ(1+p/2)` (`khinchin_upper_bound`), and with the lower bound
of `RudinDiag.Applications.Khinchin` this is Corollary 4.2 as printed (`khinchin_bounds`).  The
paper quotes the upper bound; here it is proved from the strict convexity of the circle moments
(`strictConvexOn_circleMoment`), together with the other facts quoted in §4.2:

* `(eq:Bpd)`: the supremum is attained at equal coefficients (`khinchinConstPow_eq`);
* `B_{p,d}` is strictly increasing in `d` (`strictMono_khinchinConstPow`);
* the inequality `‖∑ aⱼ zⱼ‖_{H^p}^p ≤ Γ(1+p/2) (∑ |aⱼ|²)^{p/2}` (`khinchin_inequality`), whose
  constant is optimal as `d → ∞` (`tendsto_khinchinConstPow`).

The proof: (1) equalizing the moduli of two coefficients increases the `p`-th moment, by strict
convexity; (2) replacing the Steinhaus variables one by one by standard complex Gaussians does
not decrease it, by Jensen's inequality.

Blueprint: `blueprint/modules/14-khinchin-upper-douglas-boundary.md`, §3.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal Real

namespace RudinDiag

/-! ### Circle moments -/

/-- `F_b(x) = ∫_𝕋 |b + √x ζ|^p dm(ζ)`. -/
private def circMoment (p : ℝ) (b : ℂ) (x : ℝ) : ℝ :=
  ∫ ζ, ‖b + (√x : ℂ) * ζ‖ ^ p ∂circleMeasure

private theorem circMoment_nonneg (p : ℝ) (b : ℂ) (x : ℝ) : 0 ≤ circMoment p b x :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

private theorem lintegral_circleMeasure_mul {f : ℂ → ℝ≥0∞} (hf : Measurable f) {u : ℂ}
    (hu : ‖u‖ = 1) : ∫⁻ ζ, f (u * ζ) ∂circleMeasure = ∫⁻ ζ, f ζ ∂circleMeasure := by
  conv_rhs => rw [← circleMeasure_map_mul hu]
  rw [lintegral_map hf (measurable_const_mul u)]

private theorem exists_eq_norm_mul (c : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ c = (‖c‖ : ℂ) * u :=
  ⟨exp (arg c * I), Complex.norm_exp_ofReal_mul_I _, (Complex.norm_mul_exp_arg_mul_I c).symm⟩

private theorem integrable_circleMeasure_of_continuous {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable f circleMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
  exact hC ζ (mem_closedBall_zero_iff.2 hζ.le)

/-- `∫_𝕋 |b + c ζ|^p dm(ζ) = F_b(|c|²)`. -/
private theorem lintegral_circle_eq_circMoment {p : ℝ} (hp : 0 ≤ p) (b c : ℂ) :
    ∫⁻ ζ, ‖b + c * ζ‖ₑ ^ p ∂circleMeasure = ENNReal.ofReal (circMoment p b (‖c‖ ^ 2)) := by
  obtain ⟨u, hu, hcu⟩ := exists_eq_norm_mul c
  have hmeas : Measurable fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖ₑ ^ p :=
    (by fun_prop : Measurable fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖ₑ).pow_const p
  have hcont : Continuous fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖ ^ p :=
    (by fun_prop : Continuous fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖).rpow_const fun _ => Or.inr hp
  calc ∫⁻ ζ, ‖b + c * ζ‖ₑ ^ p ∂circleMeasure
      = ∫⁻ ζ, ‖b + (‖c‖ : ℂ) * (u * ζ)‖ₑ ^ p ∂circleMeasure := by
        refine lintegral_congr fun ζ => ?_
        rw [← mul_assoc, ← hcu]
    _ = ∫⁻ ζ, ‖b + (‖c‖ : ℂ) * ζ‖ₑ ^ p ∂circleMeasure := lintegral_circleMeasure_mul hmeas hu
    _ = ENNReal.ofReal (circMoment p b (‖c‖ ^ 2)) := by
        rw [circMoment, Real.sqrt_sq (norm_nonneg c), ofReal_integral_eq_lintegral_ofReal
          (integrable_circleMeasure_of_continuous hcont)
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun ζ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-! ### Equalizing two coefficients -/

/-- `κ ↦ ∫_𝕋 F_b(s + κ Re u) dm(u)` is strictly increasing on `[0,s]`. -/
private theorem integral_circMoment_lt {p : ℝ} (hp : 2 < p) (b : ℂ) {s κ κ' : ℝ} (hκ : 0 ≤ κ)
    (hκκ' : κ < κ') (hκ's : κ' ≤ s) :
    ∫ u, circMoment p b (s + κ * u.re) ∂circleMeasure <
      ∫ u, circMoment p b (s + κ' * u.re) ∂circleMeasure := by
  have hF : Continuous (circMoment p b) := continuous_circleMoment (by linarith) b
  have hconv : StrictConvexOn ℝ (Ici 0) (circMoment p b) := strictConvexOn_circleMoment hp b
  have hκ'0 : 0 < κ' := hκ.trans_lt hκκ'
  have hint : ∀ t : ℝ, Integrable (fun u : ℂ => circMoment p b (s + t * u.re)) circleMeasure :=
    fun t => integrable_circleMeasure_of_continuous
      (hF.comp (continuous_const.add (continuous_const.mul continuous_re)))
  have hcm : Continuous fun u : ℂ => circMoment p b (s - κ' * u.re) :=
    hF.comp (continuous_const.sub (continuous_const.mul continuous_re))
  -- symmetry `u ↦ -u`
  have hsymm : ∫ u, circMoment p b (s - κ' * u.re) ∂circleMeasure =
      ∫ u, circMoment p b (s + κ' * u.re) ∂circleMeasure := by
    conv_lhs => rw [← circleMeasure_map_mul (c := -1) (by simp)]
    rw [integral_map (measurable_const_mul _).aemeasurable hcm.aestronglyMeasurable]
    simp
  set l : ℝ := (1 + κ / κ') / 2 with hl
  have hq1 : κ / κ' < 1 := (div_lt_one hκ'0).2 hκκ'
  have hq0 : 0 ≤ κ / κ' := div_nonneg hκ hκ'0.le
  have hl0 : 0 < l := by rw [hl]; linarith
  have hl1 : 0 < 1 - l := by rw [hl]; linarith
  have hκeq : κ = (2 * l - 1) * κ' := by rw [hl]; field_simp; ring
  set D : ℂ → ℝ := fun u => l * circMoment p b (s + κ' * u.re) +
    (1 - l) * circMoment p b (s - κ' * u.re) - circMoment p b (s + κ * u.re) with hD
  have hDcont : Continuous D := by
    have h1 : ∀ t : ℝ, Continuous fun u : ℂ => circMoment p b (s + t * u.re) := fun t =>
      hF.comp (continuous_const.add (continuous_const.mul continuous_re))
    exact ((continuous_const.mul (h1 κ')).add (continuous_const.mul hcm)).sub (h1 κ)
  have hcomb : ∀ y : ℝ, l * (s + κ' * y) + (1 - l) * (s - κ' * y) = s + κ * y := fun y => by
    rw [hκeq]; ring
  have hmem : ∀ y : ℝ, |y| ≤ 1 → s + κ' * y ∈ Ici (0 : ℝ) ∧ s - κ' * y ∈ Ici (0 : ℝ) := by
    intro y hy
    have h := abs_le.1 hy
    constructor <;> rw [mem_Ici] <;> nlinarith
  have hDnonneg : ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ D u := by
    intro u hu
    have h := hmem u.re ((abs_re_le_norm u).trans hu.le)
    have h2 := hconv.convexOn.2 h.1 h.2 hl0.le hl1.le (by ring)
    simp only [smul_eq_mul, hcomb] at h2
    simp only [hD]
    linarith
  have hD1 : 0 < D 1 := by
    have h := hmem 1 (by simp)
    have hne : s + κ' * 1 ≠ s - κ' * 1 := by intro h; linarith
    have h2 := hconv.2 h.1 h.2 hne hl0 hl1 (by ring)
    simp only [smul_eq_mul, hcomb] at h2
    simp only [hD, one_re]
    linarith
  have hDint : Integrable D circleMeasure := integrable_circleMeasure_of_continuous hDcont
  have hpos : 0 < ∫ u, D u ∂circleMeasure := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_circleMeasure_norm_eq_one.mono fun u hu => hDnonneg u hu) hDint]
    exact circleMeasure_pos_of_isOpen hDcont.isOpen_support ⟨1, hD1.ne', norm_one⟩
  have hint' : Integrable (fun u : ℂ => circMoment p b (s - κ' * u.re)) circleMeasure :=
    integrable_circleMeasure_of_continuous hcm
  have hsum : Integrable (fun u : ℂ => l * circMoment p b (s + κ' * u.re) +
      (1 - l) * circMoment p b (s - κ' * u.re)) circleMeasure :=
    ((hint κ').const_mul l).add (hint'.const_mul _)
  have hsplit : ∫ u, D u ∂circleMeasure =
      l * ∫ u, circMoment p b (s + κ' * u.re) ∂circleMeasure +
        (1 - l) * ∫ u, circMoment p b (s - κ' * u.re) ∂circleMeasure -
          ∫ u, circMoment p b (s + κ * u.re) ∂circleMeasure := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint κ').const_mul l) (hint'.const_mul _), ← integral_sub hsum (hint κ)]
  rw [hsplit, hsymm] at hpos
  linarith

/-- `∫∫ |b + α w + β ζ|^p dm(w) dm(ζ)`. -/
private def twoMoment (p : ℝ) (α β b : ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ∫⁻ w, ‖b + α * w + β * ζ‖ₑ ^ p ∂circleMeasure ∂circleMeasure

private theorem normSq_add_eq {α β e u : ℂ} (he : α * (starRingEnd ℂ) β = (‖α‖ * ‖β‖ : ℝ) * e)
    (hu : ‖u‖ = 1) :
    ‖α * u + β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * (e * u).re := by
  have h1 : (α * u * (starRingEnd ℂ) β).re = ‖α‖ * ‖β‖ * (e * u).re := by
    rw [mul_right_comm, he, mul_assoc, re_ofReal_mul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, h1, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, hu, mul_one]
  ring

/-- `∫∫ |b + α w + β ζ|^p = ∫_𝕋 F_b(|α|² + |β|² + 2|α||β| Re u) dm(u)`. -/
private theorem twoMoment_eq {p : ℝ} (hp : 0 ≤ p) (α β b : ℂ) :
    twoMoment p α β b = ENNReal.ofReal
      (∫ u, circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * u.re) ∂circleMeasure) := by
  have hF : Continuous (circMoment p b) := continuous_circleMoment hp b
  obtain ⟨e, he, heq⟩ := exists_eq_norm_mul (α * (starRingEnd ℂ) β)
  have heq' : α * (starRingEnd ℂ) β = (‖α‖ * ‖β‖ : ℝ) * e := by
    rw [norm_mul, Complex.norm_conj] at heq
    exact heq
  have hm : Measurable fun x : ℂ × ℂ => ‖b + (α * x.2 + β) * x.1‖ₑ ^ p :=
    (by fun_prop : Measurable fun x : ℂ × ℂ => ‖b + (α * x.2 + β) * x.1‖ₑ).pow_const p
  calc twoMoment p α β b
      = ∫⁻ ζ, ∫⁻ u, ‖b + (α * u + β) * ζ‖ₑ ^ p ∂circleMeasure ∂circleMeasure := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
        have hm' : Measurable fun w : ℂ => ‖b + α * w + β * ζ‖ₑ ^ p :=
          (by fun_prop : Measurable fun w : ℂ => ‖b + α * w + β * ζ‖ₑ).pow_const p
        rw [← lintegral_circleMeasure_mul hm' hζ]
        refine lintegral_congr fun u => ?_
        rw [show b + α * (ζ * u) + β * ζ = b + (α * u + β) * ζ by ring]
    _ = ∫⁻ u, ∫⁻ ζ, ‖b + (α * u + β) * ζ‖ₑ ^ p ∂circleMeasure ∂circleMeasure :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ u, ENNReal.ofReal
          (circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * (e * u).re)) ∂circleMeasure := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with u hu
        rw [lintegral_circle_eq_circMoment hp, normSq_add_eq heq' hu]
    _ = ∫⁻ u, ENNReal.ofReal
          (circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * u.re)) ∂circleMeasure :=
        lintegral_circleMeasure_mul (f := fun u => ENNReal.ofReal
          (circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * u.re)))
          (hF.measurable.comp (by fun_prop)).ennreal_ofReal he
    _ = _ := (ofReal_integral_eq_lintegral_ofReal (integrable_circleMeasure_of_continuous
          (hF.comp (by fun_prop))) (Eventually.of_forall fun _ => circMoment_nonneg _ _ _)).symm

/-- **Equalizing two coefficients** strictly increases the moment. -/
private theorem twoMoment_lt {p : ℝ} (hp : 2 < p) {α β c : ℂ} (hne : ‖α‖ ≠ ‖β‖)
    (hc : 2 * ‖c‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2) (b : ℂ) : twoMoment p α β b < twoMoment p c c b := by
  have hp0 : 0 ≤ p := by linarith
  have hlt : 2 * ‖α‖ * ‖β‖ < ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne)]
  have h := integral_circMoment_lt hp b (by positivity) hlt le_rfl
  rw [twoMoment_eq hp0, twoMoment_eq hp0, show ‖c‖ ^ 2 + ‖c‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 by linarith,
    show 2 * ‖c‖ * ‖c‖ = ‖α‖ ^ 2 + ‖β‖ ^ 2 by linarith]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (integral_nonneg fun _ => circMoment_nonneg _ _ _)).2 h

/-! ### Moments on the torus -/

/-- `W(b,a) = ∫_{𝕋^d} |b + ∑ aⱼ ζⱼ|^p dm_d`. -/
private def torusMoment (d : ℕ) (p : ℝ) (b : ℂ) (a : Fin d → ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ‖b + ∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d

private theorem measurable_torusIntegrand {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin d → ℂ) :
    Measurable fun ζ : Fin d → ℂ => ‖b + ∑ j, a j * ζ j‖ₑ ^ p :=
  (by fun_prop : Measurable fun ζ : Fin d → ℂ => ‖b + ∑ j, a j * ζ j‖ₑ).pow_const p

/-- Integration over the first variable. -/
private theorem torusMoment_succ {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin (d + 1) → ℂ) :
    torusMoment (d + 1) p b a = ∫⁻ ζ, ∫⁻ w,
      ‖b + a 0 * w + ∑ j, a (Fin.succ j) * ζ j‖ₑ ^ p ∂circleMeasure ∂torusMeasure d := by
  rw [torusMoment, lintegral_torusMeasure_succ (measurable_torusIntegrand p b a).aemeasurable]
  refine lintegral_congr fun ζ => lintegral_congr fun w => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, add_assoc]

private theorem measurable_succIntegrand {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin (d + 1) → ℂ) :
    Measurable fun x : (Fin d → ℂ) × ℂ =>
      ‖b + a 0 * x.2 + ∑ j, a (Fin.succ j) * x.1 j‖ₑ ^ p :=
  (by fun_prop : Measurable fun x : (Fin d → ℂ) × ℂ =>
    ‖b + a 0 * x.2 + ∑ j, a (Fin.succ j) * x.1 j‖ₑ).pow_const p

/-- Integration over the first two variables. -/
private theorem torusMoment_succ_succ {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin (d + 2) → ℂ) :
    torusMoment (d + 2) p b a =
      ∫⁻ ζ, twoMoment p (a 0) (a 1) (b + ∑ j : Fin d, a j.succ.succ * ζ j) ∂torusMeasure d := by
  rw [torusMoment_succ, lintegral_torusMeasure_succ
    (measurable_succIntegrand p b a).lintegral_prod_right.aemeasurable]
  refine lintegral_congr fun ζ => lintegral_congr fun v => lintegral_congr fun w => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
  congr 2
  ring_nf

private theorem measurable_twoMoment (p : ℝ) (α β : ℂ) : Measurable (twoMoment p α β) := by
  have h : Measurable fun x : (ℂ × ℂ) × ℂ => ‖x.1.1 + α * x.2 + β * x.1.2‖ₑ ^ p :=
    (by fun_prop : Measurable fun x : (ℂ × ℂ) × ℂ =>
      ‖x.1.1 + α * x.2 + β * x.1.2‖ₑ).pow_const p
  exact h.lintegral_prod_right.lintegral_prod_right

private theorem torusMoment_lt_top {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (b : ℂ) (a : Fin d → ℂ) :
    torusMoment d p b a < ⊤ := by
  have hae : ∀ᵐ ζ ∂torusMeasure d,
      ‖b + ∑ j, a j * ζ j‖ₑ ^ p ≤ ENNReal.ofReal (‖b‖ + ∑ j, ‖a j‖) ^ p := by
    filter_upwards [ae_torusMeasure_norm_eq_one d] with ζ hζ
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans ?_)
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, hζ j, mul_one]
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top

/-- `W(0,·)` is the `p`-th power of the Hardy norm of a linear form. -/
private theorem hardyNormPow_eq_torusMoment {d : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) = torusMoment d p 0 a := by
  rw [hardyNormPow_linear hp, torusMoment]
  simp only [zero_add]

/-- `W(0,·)` is continuous. -/
private theorem continuous_torusMoment (d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (torusMoment d p 0) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun _ => ENNReal.ofReal (∑ j, (‖a j‖ + 1)) ^ p)
    (Eventually.of_forall fun a' => measurable_torusIntegrand p 0 a') ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds a one_pos] with a' ha'
    filter_upwards [ae_torusMeasure_norm_eq_one d] with ζ hζ
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm, zero_add]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul, hζ j, mul_one]
    have h1 : ‖a' j - a j‖ < 1 := by
      rw [mem_ball, dist_eq_norm] at ha'
      exact (norm_le_pi_norm (a' - a) j).trans_lt ha'
    have h2 := norm_sub_norm_le (a' j) (a j)
    linarith
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  · refine Eventually.of_forall fun ζ => ?_
    have hc : Continuous fun a' : Fin d → ℂ => ‖0 + ∑ j, a' j * ζ j‖ₑ ^ p :=
      ENNReal.continuous_rpow_const.comp (by fun_prop)
    exact hc.tendsto a

/-- `W(0,·)` is invariant under permutations of the coefficients. -/
private theorem torusMoment_comp_perm {d : ℕ} (p : ℝ) (a : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    torusMoment d p 0 (a ∘ σ) = torusMoment d p 0 a := by
  rw [torusMoment, ← (measurePreserving_torusMeasure_perm d σ).lintegral_comp
    (measurable_torusIntegrand p 0 (a ∘ σ))]
  refine lintegral_congr fun ζ => ?_
  have h : ∑ j, (a ∘ σ) j * (ζ ∘ σ) j = ∑ j, a j * ζ j :=
    Equiv.sum_comp σ fun j => a j * ζ j
  rw [h]

/-- `W(0,a)` depends only on the moduli `|aⱼ|`. -/
private theorem torusMoment_norm {d : ℕ} (p : ℝ) (a : Fin d → ℂ) :
    torusMoment d p 0 (fun j => (‖a j‖ : ℂ)) = torusMoment d p 0 a := by
  choose u hu hau using fun j => exists_eq_norm_mul (a j)
  have hmp : MeasurePreserving (fun ζ : Fin d → ℂ => fun j => u j * ζ j)
      (torusMeasure d) (torusMeasure d) :=
    measurePreserving_pi _ _ fun j => ⟨measurable_const_mul (u j), circleMeasure_map_mul (hu j)⟩
  rw [torusMoment, ← hmp.lintegral_comp (measurable_torusIntegrand p 0 _)]
  refine lintegral_congr fun ζ => ?_
  have h : ∑ j, (‖a j‖ : ℂ) * (u j * ζ j) = ∑ j, a j * ζ j :=
    Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← hau j]
  rw [h]

/-! ### The maximum over the unit sphere -/

private theorem torusMoment_le_khinchinConstPow {d : ℕ} {p : ℝ} (hp : 0 < p) {a : Fin d → ℂ}
    (ha : ∑ j, ‖a j‖ ^ 2 = 1) : torusMoment d p 0 a ≤ khinchinConstPow p d := by
  rw [← hardyNormPow_eq_torusMoment hp]
  exact le_iSup₂ (f := fun (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1) =>
    hardyNormPow d p fun z => ∑ j, a j * z j) a ha

/-- A point of the sphere with `|a₀| ≠ |a₁|` is not maximal. -/
private theorem torusMoment_lt_of_norm_ne {d : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin (d + 2) → ℂ}
    (ha : ∑ j, ‖a j‖ ^ 2 = 1) (hne : ‖a 0‖ ≠ ‖a 1‖) :
    torusMoment (d + 2) p 0 a < khinchinConstPow p (d + 2) := by
  have hp0 : 0 < p := by linarith
  set c : ℂ := (√((‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) / 2) : ℂ) with hc
  have hcn : 2 * ‖c‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    ring
  set a' : Fin (d + 2) → ℂ := Fin.cons c (Fin.cons c fun j : Fin d => a j.succ.succ) with ha'
  have h0 : a' 0 = c := rfl
  have h1 : a' 1 = c := rfl
  have h2 : ∀ j : Fin d, a' j.succ.succ = a j.succ.succ := fun j => rfl
  have hsum : ∑ j, ‖a' j‖ ^ 2 = 1 := by
    rw [← ha, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := d + 1),
      Fin.sum_univ_succ (n := d)]
    simp only [Fin.succ_zero_eq_one, h0, h1, h2]
    linarith
  refine lt_of_lt_of_le ?_ (torusMoment_le_khinchinConstPow hp0 hsum)
  have hfin := (torusMoment_lt_top hp0.le 0 a).ne
  rw [torusMoment_succ_succ] at hfin ⊢
  rw [torusMoment_succ_succ p 0 a', h0, h1]
  simp only [h2]
  exact lintegral_strict_mono (IsProbabilityMeasure.ne_zero _)
    ((measurable_twoMoment p c c).comp (by fun_prop)).aemeasurable hfin
    (Eventually.of_forall fun ζ => twoMoment_lt hp hne hcn _)

/-- A point of the sphere whose coefficients do not all have the same modulus is not maximal. -/
private theorem torusMoment_lt_of_exists_norm_ne {d : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin d → ℂ}
    (ha : ∑ j, ‖a j‖ ^ 2 = 1) {i j : Fin d} (hne : ‖a i‖ ≠ ‖a j‖) :
    torusMoment d p 0 a < khinchinConstPow p d := by
  have hij : i ≠ j := fun h => hne (by rw [h])
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := by
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    exact ⟨d - 2, by omega⟩
  -- a permutation with `0 ↦ i`, `1 ↦ j`
  set τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i with hτ
  set σ : Equiv.Perm (Fin (n + 2)) := (Equiv.swap 1 (τ j)).trans τ with hσ
  have hτj : τ j ≠ 0 := fun h => hij (by
    have h' := congrArg τ h
    rw [hτ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
    exact h'.symm)
  have hσ0 : σ 0 = i := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) hτj.symm, hτ,
      Equiv.swap_apply_left]
  have hσ1 : σ 1 = j := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, hτ, Equiv.swap_apply_self]
  have hsum : ∑ k, ‖(a ∘ σ) k‖ ^ 2 = 1 := by
    rw [← ha]
    exact Equiv.sum_comp σ fun k => ‖a k‖ ^ 2
  rw [← torusMoment_comp_perm p a σ]
  exact torusMoment_lt_of_norm_ne hp hsum (by simpa [hσ0, hσ1] using hne)

/-- The supremum defining `B_{p,d}^p` is attained. -/
private theorem exists_torusMoment_eq {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ a : Fin d → ℂ, ∑ j, ‖a j‖ ^ 2 = 1 ∧ torusMoment d p 0 a = khinchinConstPow p d := by
  set S : Set (Fin d → ℂ) := {a | ∑ j, ‖a j‖ ^ 2 = 1} with hS
  have hclosed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hcompact : IsCompact S := by
    refine (isCompact_closedBall (0 : Fin d → ℂ) 1).of_isClosed_subset hclosed fun a ha => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : ‖a j‖ ^ 2 ≤ 1 := by
      rw [← (ha : ∑ j, ‖a j‖ ^ 2 = 1)]
      exact Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
  have hne : S.Nonempty := by
    have h : ∑ j, ‖(Pi.single ⟨0, hd⟩ 1 : Fin d → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    exact ⟨_, h⟩
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isMaxOn hne (continuous_torusMoment d hp.le).continuousOn
  refine ⟨a, ha, le_antisymm (torusMoment_le_khinchinConstPow hp ha) (iSup₂_le fun a' ha' => ?_)⟩
  rw [hardyNormPow_eq_torusMoment hp]
  exact hmax ha'

/-- **`(eq:Bpd)`**: the best constant is attained at equal coefficients,
`B_{p,d}^p = ‖z₁ + ⋯ + z_d‖^p_{H^p} / d^{p/2}`. -/
theorem khinchinConstPow_eq {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 1 ≤ d) :
    khinchinConstPow p d =
      hardyNormPow d p (fun z => ∑ j, z j) / ENNReal.ofReal ((d : ℝ) ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨a, ha, hmax⟩ := exists_torusMoment_eq hd hp0
  have heq : ∀ i j, ‖a i‖ = ‖a j‖ := by
    intro i j
    by_contra hne
    exact (torusMoment_lt_of_exists_norm_ne hp ha hne).ne hmax
  have hnorm : ∀ i, ‖a i‖ = (d : ℝ) ^ (-(1 / 2) : ℝ) := by
    intro i
    have h1 : (d : ℝ) * ‖a i‖ ^ 2 = 1 := by
      rw [← ha, Finset.sum_congr rfl fun j _ => by rw [heq j i], Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((d : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = ‖a i‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
        show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      exact inv_eq_of_mul_eq_one_right h1
    exact ((sq_eq_sq₀ (Real.rpow_nonneg hd0.le _) (norm_nonneg _)).1 h2).symm
  set c : ℝ := (d : ℝ) ^ (-(1 / 2) : ℝ) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hd0.le _
  have hcp : c ^ p = ((d : ℝ) ^ (p / 2))⁻¹ := by
    rw [hc, ← Real.rpow_mul hd0.le, ← Real.rpow_neg hd0.le]
    congr 1
    ring
  rw [← hmax, ← torusMoment_norm, ← hardyNormPow_eq_torusMoment hp0]
  have hfun : (fun z : Fin d → ℂ => ∑ j, (‖a j‖ : ℂ) * z j) = fun z => (c : ℂ) * ∑ j, z j := by
    funext z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hnorm j]
  rw [hfun, hardyNormPow_smul hp0.le, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc0,
    ENNReal.ofReal_rpow_of_nonneg hc0 hp0.le, hcp,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hd0 _), ENNReal.div_eq_inv_mul]

/-- `B_{p,d}^p < B_{p,d+1}^p`. -/
private theorem khinchinConstPow_lt_succ {p : ℝ} (hp : 2 < p) (d : ℕ) :
    khinchinConstPow p d < khinchinConstPow p (d + 1) := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : khinchinConstPow p 0 = 0 := by simp [khinchinConstPow]
    have h1 : torusMoment 1 p 0 (fun _ => 1) = 1 := by
      have hae : ∀ᵐ ζ ∂torusMeasure 1, ‖(0 : ℂ) + ∑ j, 1 * ζ j‖ₑ ^ p = 1 := by
        filter_upwards [ae_torusMeasure_norm_eq_one 1] with ζ hζ
        rw [← ofReal_norm]
        simp [hζ]
      rw [torusMoment, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    rw [h0]
    refine lt_of_lt_of_le (by rw [h1]; exact one_pos)
      (torusMoment_le_khinchinConstPow hp0 (a := fun _ : Fin 1 => 1) (by simp))
  · obtain ⟨a, ha, hmax⟩ := exists_torusMoment_eq hd hp0
    set a' : Fin (d + 1) → ℂ := Fin.cons 0 a with ha'
    have hsum : ∑ j, ‖a' j‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_succ, ← ha]
      simp [ha']
    have hval : torusMoment (d + 1) p 0 a' = torusMoment d p 0 a := by
      rw [torusMoment_succ, torusMoment]
      refine lintegral_congr fun ζ => ?_
      simp [ha', lintegral_const]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      simp [h] at ha
    rw [← hmax, ← hval]
    exact torusMoment_lt_of_exists_norm_ne hp hsum (i := 0) (j := i.succ)
      (by simpa [ha', eq_comm] using hi)

/-- **`B_{p,d}` is strictly increasing in `d`** (§4.2). -/
theorem strictMono_khinchinConstPow {p : ℝ} (hp : 2 < p) : StrictMono (khinchinConstPow p) :=
  strictMono_nat_of_lt_succ (khinchinConstPow_lt_succ hp)

/-! ### The standard complex Gaussian measure -/

/-- The density `π⁻¹ e^{-|z|²}`. -/
private def gaussDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (π⁻¹ * Real.exp (-‖z‖ ^ 2))

/-- The standard complex Gaussian measure `γ`. -/
private def gaussC : Measure ℂ := volume.withDensity gaussDensity

private theorem measurable_gaussDensity : Measurable gaussDensity := by
  unfold gaussDensity
  fun_prop

private theorem lintegral_gaussC {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂gaussC = ∫⁻ z, gaussDensity z * f z :=
  lintegral_withDensity_eq_lintegral_mul _ measurable_gaussDensity hf

/-- `𝔼|G|^q = Γ(1+q/2)`. -/
private theorem lintegral_enorm_rpow_gaussC {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ z, ‖z‖ₑ ^ q ∂gaussC = ENNReal.ofReal (Real.Gamma (1 + q / 2)) := by
  have hint := Complex.integral_rpow_mul_exp_neg_rpow one_le_two (q := q) (by linarith)
  have hval : (2 * π / 2) * Real.Gamma ((q + 2) / 2) = π * Real.Gamma (1 + q / 2) := by
    rw [show (q + 2) / 2 = 1 + q / 2 by ring]
    ring
  rw [hval] at hint
  have hΓ : 0 < Real.Gamma (1 + q / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hi : Integrable fun z : ℂ => ‖z‖ ^ q * Real.exp (-‖z‖ ^ (2 : ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [hint]; positivity)
  rw [lintegral_gaussC (measurable_eNorm.pow_const q)]
  calc ∫⁻ z, gaussDensity z * ‖z‖ₑ ^ q
      = ∫⁻ z : ℂ, ENNReal.ofReal (π⁻¹ * (‖z‖ ^ q * Real.exp (-‖z‖ ^ (2 : ℝ)))) := by
        refine lintegral_congr fun z => ?_
        rw [gaussDensity, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
        congr 1
        ring
    _ = ENNReal.ofReal (∫ z : ℂ, π⁻¹ * (‖z‖ ^ q * Real.exp (-‖z‖ ^ (2 : ℝ)))) :=
        (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (Eventually.of_forall fun z => by positivity)).symm
    _ = ENNReal.ofReal (Real.Gamma (1 + q / 2)) := by
        rw [integral_const_mul, hint, inv_mul_cancel_left₀ Real.pi_ne_zero]

private instance isProbabilityMeasure_gaussC : IsProbabilityMeasure gaussC := by
  constructor
  have h := lintegral_enorm_rpow_gaussC le_rfl
  simpa using h

/-- Rotation invariance of `γ`. -/
private theorem lintegral_gaussC_mul {f : ℂ → ℝ≥0∞} (hf : Measurable f) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫⁻ z, f (u * z) ∂gaussC = ∫⁻ z, f z ∂gaussC := by
  have hmp : MeasurePreserving (fun z : ℂ => u * z) volume volume := by
    have h := (rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩).measurePreserving
    have e : ⇑(rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩) = fun z : ℂ => u * z :=
      funext fun z => rotation_apply _ z
    rwa [e] at h
  have hfu : Measurable fun z => f (u * z) := hf.comp (measurable_const_mul u)
  have hg : Measurable fun z => gaussDensity z * f z := measurable_gaussDensity.mul hf
  rw [lintegral_gaussC hfu, lintegral_gaussC hf, ← hmp.lintegral_comp hg]
  refine lintegral_congr fun z => ?_
  simp [gaussDensity, hu]

/-- Jensen: a Steinhaus variable may be replaced by a Gaussian,
`∫_𝕋 |b + c ζ|^p dm(ζ) ≤ ∫ |b + |c| g|^p dγ(g)`. -/
private theorem lintegral_circle_le_gauss {p : ℝ} (hp : 2 < p) (b c : ℂ) :
    ∫⁻ ζ, ‖b + c * ζ‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC := by
  have hp0 : 0 ≤ p := by linarith
  have hF : Continuous (circMoment p b) := continuous_circleMoment hp0 b
  have hm : Measurable fun g : ℂ => ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p :=
    (by fun_prop : Measurable fun g : ℂ => ‖b + (‖c‖ : ℂ) * g‖ₑ).pow_const p
  have hm2 : Measurable fun x : ℂ × ℂ => ‖b + (‖c‖ : ℂ) * (x.1 * x.2)‖ₑ ^ p :=
    (by fun_prop : Measurable fun x : ℂ × ℂ => ‖b + (‖c‖ : ℂ) * (x.1 * x.2)‖ₑ).pow_const p
  -- the right side is `∫ F_b(|c|² |g|²) dγ(g)`
  have hR : ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC =
      ∫⁻ g, ENNReal.ofReal (circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) ∂gaussC := by
    calc ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC
        = ∫⁻ ζ, ∫⁻ g, ‖b + (‖c‖ : ℂ) * (ζ * g)‖ₑ ^ p ∂gaussC ∂circleMeasure := by
          have hae : ∀ᵐ ζ ∂circleMeasure, ∫⁻ g, ‖b + (‖c‖ : ℂ) * (ζ * g)‖ₑ ^ p ∂gaussC =
              ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC := by
            filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
            exact lintegral_gaussC_mul hm hζ
          rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ g, ∫⁻ ζ, ‖b + (‖c‖ : ℂ) * (ζ * g)‖ₑ ^ p ∂circleMeasure ∂gaussC :=
          lintegral_lintegral_swap hm2.aemeasurable
      _ = ∫⁻ g, ENNReal.ofReal (circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) ∂gaussC := by
          refine lintegral_congr fun g => ?_
          have e : ‖c‖ ^ 2 * ‖g‖ ^ 2 = ‖(‖c‖ : ℂ) * g‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, norm_norm, mul_pow]
          rw [e, ← lintegral_circle_eq_circMoment hp0]
          refine lintegral_congr fun ζ => ?_
          rw [mul_assoc, mul_comm ζ g]
  rw [lintegral_circle_eq_circMoment hp0, hR]
  rcases eq_or_ne (∫⁻ g, ENNReal.ofReal (circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) ∂gaussC) ⊤ with
    htop | htop
  · rw [htop]
    exact le_top
  have hc1 : Continuous fun g : ℂ => circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2) :=
    hF.comp (by fun_prop)
  have hint : Integrable (fun g : ℂ => circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) gaussC := by
    refine ⟨hc1.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => circMoment_nonneg _ _ _)]
    exact lt_top_iff_ne_top.2 htop
  -- `𝔼|G|² = 1`
  have h2 : ∫⁻ g, ENNReal.ofReal (‖g‖ ^ 2) ∂gaussC = 1 := by
    have h := lintegral_enorm_rpow_gaussC (q := 2) (by norm_num)
    rw [show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.Gamma_two, ENNReal.ofReal_one] at h
    rw [← h]
    refine lintegral_congr fun g => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hint2 : Integrable (fun g : ℂ => ‖g‖ ^ 2) gaussC := by
    refine ⟨(by fun_prop : Continuous fun g : ℂ => ‖g‖ ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), h2]
    exact ENNReal.one_lt_top
  have hE : ∫ g, ‖c‖ ^ 2 * ‖g‖ ^ 2 ∂gaussC = ‖c‖ ^ 2 := by
    rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) hint2.aestronglyMeasurable, h2,
      ENNReal.toReal_one, mul_one]
  have hJ := (strictConvexOn_circleMoment hp b).convexOn.map_integral_le (μ := gaussC)
    (f := fun g : ℂ => ‖c‖ ^ 2 * ‖g‖ ^ 2) hF.continuousOn isClosed_Ici
    (Eventually.of_forall fun g => mem_Ici.2 (by positivity)) (hint2.const_mul _) hint
  rw [hE] at hJ
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => circMoment_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal hJ

/-- Stability of `γ` for `A² + B² = 1`, `B > 0`. -/
private theorem lintegral_gaussC_stable_aux {f : ℂ → ℝ≥0∞} (hf : Measurable f) {A B : ℝ}
    (hB : 0 < B) (hAB : A ^ 2 + B ^ 2 = 1) :
    ∫⁻ z, ∫⁻ w, f (A * z + B * w) ∂gaussC ∂gaussC = ∫⁻ u, f u ∂gaussC := by
  have hBi : 0 < B⁻¹ := inv_pos.2 hB
  have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB.ne'
  have hρ := measurable_gaussDensity
  set K : ℝ≥0∞ := ENNReal.ofReal (B ^ 2)⁻¹ with hK
  -- the inner integral after the substitution `u = A z + B w`
  have h1 : ∀ z : ℂ, ∫⁻ w, f (A * z + B * w) ∂gaussC =
      K * ∫⁻ u, gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u := by
    intro z
    have hfz : Measurable fun w : ℂ => f (A * z + B * w) := hf.comp (by fun_prop)
    rw [lintegral_gaussC hfz]
    have e1 := lintegral_comp_ofReal_mul
      (F := fun v : ℂ => gaussDensity ((B⁻¹ : ℝ) * v) * f (A * z + v)) hB
    have e2 := lintegral_add_left_eq_self (μ := volume)
      (fun u : ℂ => gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) ((A : ℂ) * z)
    simp only [Complex.ofReal_inv, inv_mul_cancel_left₀ hBC, add_sub_cancel_left] at e1 e2 ⊢
    rw [e1, e2]
  -- completing the square
  have h2 : ∀ z u : ℂ, gaussDensity z * gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) =
      gaussDensity u * gaussDensity ((B⁻¹ : ℝ) * (z - A * u)) := by
    intro z u
    simp only [gaussDensity]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    have e : ∀ x y : ℂ, π⁻¹ * Real.exp (-‖x‖ ^ 2) * (π⁻¹ * Real.exp (-‖y‖ ^ 2)) =
        π⁻¹ * π⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
      intro x y
      rw [neg_add, Real.exp_add]
      ring
    rw [e, e]
    congr 3
    have e2 : ∀ x y : ℂ, ‖((B⁻¹ : ℝ) : ℂ) * (x - A * y)‖ ^ 2 =
        (B ^ 2)⁻¹ * ((x.re - A * y.re) ^ 2 + (x.im - A * y.im) ^ 2) := by
      intro x y
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hBi.le, inv_pow,
        ← Complex.normSq_eq_norm_sq (x - A * y), Complex.normSq_apply]
      simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
      ring
    rw [e2, e2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    field_simp
    linear_combination (z.re ^ 2 + z.im ^ 2 - u.re ^ 2 - u.im ^ 2) * hAB
  -- the remaining Gaussian integral
  have h3 : ∀ u : ℂ, K * ∫⁻ z, gaussDensity ((B⁻¹ : ℝ) * (z - A * u)) = 1 := by
    intro u
    rw [lintegral_sub_right_eq_self (fun z : ℂ => gaussDensity ((B⁻¹ : ℝ) * z)),
      lintegral_comp_ofReal_mul hBi]
    have h4 : ∫⁻ z, gaussDensity z = 1 := by
      have h := lintegral_gaussC (f := fun _ => 1) measurable_const
      simpa using h.symm
    rw [h4, mul_one, hK, ← ENNReal.ofReal_mul (by positivity), inv_pow, inv_inv,
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hK' : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmz : Measurable fun x : ℂ × ℂ => gaussDensity ((B⁻¹ : ℝ) * (x.2 - A * x.1)) :=
    hρ.comp (by fun_prop)
  calc ∫⁻ z, ∫⁻ w, f (A * z + B * w) ∂gaussC ∂gaussC
      = ∫⁻ z, (K * ∫⁻ u, gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) ∂gaussC := by
        simp only [h1]
    _ = K * ∫⁻ z, ∫⁻ u, gaussDensity z * (gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) := by
        have hin : Measurable fun z : ℂ =>
            ∫⁻ u, gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u :=
          (hmz.mul (hf.comp measurable_snd)).lintegral_prod_right
        rw [lintegral_const_mul' _ _ hK', lintegral_gaussC hin]
        congr 1
        refine lintegral_congr fun z => ?_
        exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = K * ∫⁻ u, ∫⁻ z, gaussDensity z * (gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) := by
        rw [lintegral_lintegral_swap ((hρ.comp measurable_fst).mul
          (hmz.mul (hf.comp measurable_snd))).aemeasurable]
    _ = ∫⁻ u, gaussDensity u * f u * (K * ∫⁻ z, gaussDensity ((B⁻¹ : ℝ) * (z - A * u))) := by
        rw [← lintegral_const_mul' _ _ hK']
        refine lintegral_congr fun u => ?_
        have hin : Measurable fun z : ℂ => gaussDensity ((B⁻¹ : ℝ) * (z - A * u)) :=
          hρ.comp (by fun_prop)
        rw [mul_left_comm, ← lintegral_const_mul _ hin]
        congr 1
        refine lintegral_congr fun z => ?_
        rw [← mul_assoc, h2]
        ring
    _ = ∫⁻ u, f u ∂gaussC := by
        simp only [h3, mul_one]
        exact (lintegral_gaussC hf).symm

/-- **Stability**: `α G + β G'` has the law of `√(α²+β²) G`. -/
private theorem lintegral_gaussC_stable {f : ℂ → ℝ≥0∞} (hf : Measurable f) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫⁻ z, ∫⁻ w, f (α * z + β * w) ∂gaussC ∂gaussC =
      ∫⁻ u, f ((√(α ^ 2 + β ^ 2) : ℝ) * u) ∂gaussC := by
  rcases eq_or_lt_of_le hβ with rfl | hβ'
  · simp [Real.sqrt_sq hα]
  set s : ℝ := √(α ^ 2 + β ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  rw [← lintegral_gaussC_stable_aux (f := fun u => f (s * u)) (A := α / s) (B := β / s)
    (hf.comp (measurable_const_mul _)) (by positivity)
    (by rw [div_pow, div_pow, ← add_div, ← hs2]; exact div_self (by positivity))]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  congr 1
  push_cast
  field_simp

/-! ### Khinchin's inequality -/

/-- Replacing all Steinhaus variables by Gaussians:
`∫_{𝕋^d} |b + ∑ aⱼ ζⱼ|^p dm_d ≤ ∫ |b + ‖a‖₂ g|^p dγ(g)`. -/
private theorem torusMoment_le_gauss {p : ℝ} (hp : 2 < p) :
    ∀ (d : ℕ) (b : ℂ) (a : Fin d → ℂ), torusMoment d p b a ≤
      ∫⁻ g, ‖b + (√(∑ j, ‖a j‖ ^ 2) : ℝ) * g‖ₑ ^ p ∂gaussC := by
  intro d
  induction d with
  | zero =>
    intro b a
    simp [torusMoment]
  | succ d ih =>
    intro b a
    set t : ℝ := √(∑ j : Fin d, ‖a j.succ‖ ^ 2) with ht
    have ht2 : t ^ 2 = ∑ j : Fin d, ‖a j.succ‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hm : ∀ s : ℝ, Measurable fun g : ℂ => ‖b + (s : ℂ) * g‖ₑ ^ p := fun s =>
      (by fun_prop : Measurable fun g : ℂ => ‖b + (s : ℂ) * g‖ₑ).pow_const p
    have hm1 : Measurable fun x : ℂ × ℂ => ‖b + a 0 * x.1 + (t : ℂ) * x.2‖ₑ ^ p :=
      (by fun_prop : Measurable fun x : ℂ × ℂ =>
        ‖b + a 0 * x.1 + (t : ℂ) * x.2‖ₑ).pow_const p
    have hm2 : Measurable fun g : ℂ => ‖b + g‖ₑ ^ p :=
      (by fun_prop : Measurable fun g : ℂ => ‖b + g‖ₑ).pow_const p
    calc torusMoment (d + 1) p b a
        = ∫⁻ w, torusMoment d p (b + a 0 * w) (fun j => a j.succ) ∂circleMeasure := by
          rw [torusMoment_succ]
          exact lintegral_lintegral_swap (measurable_succIntegrand p b a).aemeasurable
      _ ≤ ∫⁻ w, ∫⁻ g, ‖b + a 0 * w + (t : ℂ) * g‖ₑ ^ p ∂gaussC ∂circleMeasure :=
          lintegral_mono fun w => ih _ _
      _ = ∫⁻ g, ∫⁻ w, ‖b + a 0 * w + (t : ℂ) * g‖ₑ ^ p ∂circleMeasure ∂gaussC :=
          lintegral_lintegral_swap hm1.aemeasurable
      _ ≤ ∫⁻ g, ∫⁻ h, ‖b + (t * g + ‖a 0‖ * h)‖ₑ ^ p ∂gaussC ∂gaussC := by
          refine lintegral_mono fun g => ?_
          have h := lintegral_circle_le_gauss hp (b + (t : ℂ) * g) (a 0)
          simp only [add_right_comm b _ ((t : ℂ) * g), ← add_assoc]
          exact h
      _ = ∫⁻ g, ‖b + (√(t ^ 2 + ‖a 0‖ ^ 2) : ℝ) * g‖ₑ ^ p ∂gaussC :=
          lintegral_gaussC_stable hm2 (Real.sqrt_nonneg _) (norm_nonneg _)
      _ = ∫⁻ g, ‖b + (√(∑ j, ‖a j‖ ^ 2) : ℝ) * g‖ₑ ^ p ∂gaussC := by
          rw [Fin.sum_univ_succ, ht2, add_comm (∑ j : Fin d, ‖a j.succ‖ ^ 2)]

/-- **Khinchin's inequality for Steinhaus variables** (Baernstein–Culverhouse, König–Kwapień):
for `2 < p`, `‖∑ aⱼ zⱼ‖^p_{H^p(𝔻^d)} ≤ Γ(1+p/2) (∑ |aⱼ|²)^{p/2}`. -/
theorem khinchin_inequality {p : ℝ} (hp : 2 < p) {d : ℕ} (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) ≤
      ENNReal.ofReal (Real.Gamma (1 + p / 2) * (∑ j, ‖a j‖ ^ 2) ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hS : 0 ≤ ∑ j, ‖a j‖ ^ 2 := by positivity
  rw [hardyNormPow_eq_torusMoment hp0]
  refine (torusMoment_le_gauss hp d 0 a).trans_eq ?_
  simp only [zero_add, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
    lintegral_enorm_rpow_gaussC hp0.le, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0.le, mul_comm,
    ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by linarith)).le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hS, show 1 / 2 * p = p / 2 by ring]

/-- **Corollary 4.2** (upper bound): `B_{p,d}^p < Γ(1+p/2)` for `2 < p` and every `d`. -/
theorem khinchin_upper_bound {p : ℝ} (hp : 2 < p) (d : ℕ) :
    khinchinConstPow p d < ENNReal.ofReal (Real.Gamma (1 + p / 2)) := by
  refine (khinchinConstPow_lt_succ hp d).trans_le (iSup₂_le fun a ha => ?_)
  have h := khinchin_inequality hp a
  rwa [ha, Real.one_rpow, mul_one] at h

/-- **Corollary 4.2**, as in the paper: for `2 < p` and `d ≥ 2`,
`d^{p/2} Γ(d)/Γ(d+p/2) < B_{p,d}^p/Γ(1+p/2) < 1`. -/
theorem khinchin_bounds {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d / Real.Gamma (d + p / 2)) <
        khinchinConstPow p d / ENNReal.ofReal (Real.Gamma (1 + p / 2)) ∧
      khinchinConstPow p d / ENNReal.ofReal (Real.Gamma (1 + p / 2)) < 1 := by
  have hΓ : 0 < Real.Gamma (1 + p / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ' : ENNReal.ofReal (Real.Gamma (1 + p / 2)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hΓ
  constructor
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl hΓ') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul' hΓ.le]
    convert khinchin_lower_bound hp hd using 2
    ring
  · rw [ENNReal.div_lt_iff (Or.inl hΓ') (Or.inl ENNReal.ofReal_ne_top), one_mul]
    exact khinchin_upper_bound hp d

/-! ### Optimality of the constant -/

/-- `n^s Γ(n+1)/Γ(n+1+s) → 1`. -/
private theorem tendsto_rpow_mul_Gamma_div {s : ℝ} (hs : 0 < s) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ s * Real.Gamma d / Real.Gamma (d + s)) atTop (𝓝 1) := by
  have hΓ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hprod : ∀ n : ℕ, ∏ j ∈ Finset.range n, (s + j) = Real.Gamma (n + s) / Real.Gamma s := by
    intro n
    induction n with
    | zero => simp [hΓ]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, show ((n + 1 : ℕ) : ℝ) + s = (n + s) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
      ring
  have h1 := (Real.GammaSeq_tendsto_Gamma s).div_const (Real.Gamma s)
  rw [div_self hΓ] at h1
  have h2 : Tendsto (fun d : ℕ => 1 + s / (d : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat s).const_add 1
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hds : 0 < (d : ℝ) + s := by positivity
  have hG : Real.Gamma (d + s) ≠ 0 := (Real.Gamma_pos_of_pos hds).ne'
  have hfact : (d.factorial : ℝ) = d * Real.Gamma d := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hd0.ne']
  rw [Real.GammaSeq, hprod, hfact, show ((d + 1 : ℕ) : ℝ) + s = (d + s) + 1 by push_cast; ring,
    Real.Gamma_add_one hds.ne']
  field_simp

/-- **The constant `Γ(1+p/2)` is optimal as `d → ∞`** (§4.2): `B_{p,d}^p → Γ(1+p/2)`. -/
theorem tendsto_khinchinConstPow {p : ℝ} (hp : 2 < p) :
    Tendsto (khinchinConstPow p) atTop (𝓝 (ENNReal.ofReal (Real.Gamma (1 + p / 2)))) := by
  have h1 := (tendsto_rpow_mul_Gamma_div (s := p / 2) (by linarith)).mul_const
    (Real.Gamma (1 + p / 2))
  rw [one_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ENNReal.tendsto_ofReal h1)
    tendsto_const_nhds ?_ (Eventually.of_forall fun d => (khinchin_upper_bound hp d).le)
  filter_upwards [eventually_ge_atTop 2] with d hd
  refine le_of_eq_of_le ?_ (khinchin_lower_bound hp hd).le
  congr 1
  ring

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/DouglasBoundary.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Applications.Douglas

/-!
# Corollary 4.3 in the boundary form, for every `a` with `a' ∈ A^p`

Let `a` be holomorphic in `𝔻` with `a' ∈ A^p(𝔻)`, `1 ≤ p`.  Then the radial limit
`a(ζ) = lim_{r → 1⁻} a(rζ)` (`radialLimit a ζ`) exists for almost every `ζ ∈ 𝕋`, because the
radial variation `V(ζ) = ∫₀¹ |a'(tζ)| dt` is in `L^p(𝕋)`, and
`‖a[z₁,z₂]‖^p_{H^p(𝔻²)} = ∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`.
With the Hardy-norm forms of `RudinDiag.Applications.Douglas` this gives Corollary 4.3 exactly
as in the paper (`2 < p`), and Douglas' formula (`p = 2`) for every `a` with `a' ∈ A²`.

The proof uses only monotonicity of circle means in one variable, applied to the two slices of
`a[z₁,z₂]`, with dominated convergence, Tonelli and Fatou's lemma.

Blueprint: `blueprint/modules/14-khinchin-upper-douglas-boundary.md`, §4.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The boundary value `a(ζ) = lim_{r → 1⁻} a(rζ)` (a junk value if the limit does not exist;
see `ae_tendsto_radialLimit`). -/
def radialLimit (a : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) fun r : ℝ => a (r * ζ)

/-! ### The radial variation -/

/-- The radial variation `V(ζ) = ∫₀¹ |a'(tζ)| dt`. -/
private def radialVariation (a : ℂ → ℂ) (ζ : ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ

private theorem measurable_enorm_deriv_mul (a : ℂ → ℂ) :
    Measurable fun x : ℂ × ℝ => ‖deriv a (x.2 * x.1)‖ₑ :=
  ((measurable_deriv a).comp
    ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_fst)).eNorm

private theorem measurable_radialVariation (a : ℂ → ℂ) : Measurable (radialVariation a) :=
  (measurable_enorm_deriv_mul a).lintegral_prod_right

private theorem ofReal_mul_mem_unitDisc' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : (r : ℂ) * ζ ∈ unitDisc := by
  rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact hr1

/-- Jensen: `V(ζ)^p ≤ ∫₀¹ |a'(tζ)|^p dt`. -/
private theorem radialVariation_rpow_le {p : ℝ} (hp : 1 ≤ p) (a : ℂ → ℂ) (ζ : ℂ) :
    radialVariation a ζ ^ p ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hm : AEStronglyMeasurable (fun t : ℝ => deriv a (t * ζ))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((measurable_deriv a).comp
      (Complex.measurable_ofReal.mul_const ζ)).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_of_exponent_le
    (f := fun t : ℝ => deriv a (t * ζ)) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
  rw [eLpNorm_one_eq_lintegral_eNorm hm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0)
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le] at h
  calc radialVariation a ζ ^ p
      ≤ ((∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- The radial variation is in `L^p(𝕋)`. -/
private theorem lintegral_radialVariation_lt_top {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∫⁻ ζ, radialVariation a ζ ^ p ∂circleMeasure < ⊤ := by
  have hp0 : 0 < p := by linarith
  -- `a'` is bounded on the disc of radius `1/2`
  have hcont : ContinuousOn (deriv a) (closedBall 0 (1 / 2)) :=
    ha.deriv.continuousOn.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hcont
  have hmeas : Measurable fun x : ℂ × ℝ => ‖deriv a (x.2 * x.1)‖ₑ ^ p :=
    (measurable_enorm_deriv_mul a).pow_const p
  have hg : Measurable fun w : ℂ => ‖deriv a w‖ₑ ^ p := (measurable_deriv a).eNorm.pow_const p
  set J : ℝ → ℝ≥0∞ := fun t => ∫⁻ ζ, ‖deriv a (t * ζ)‖ₑ ^ p ∂circleMeasure with hJ
  have hJle : ∀ t ∈ Ioo (0 : ℝ) 1, J t ≤ ENNReal.ofReal K ^ p + ENNReal.ofReal (2 * t) * J t := by
    intro t ht
    rcases le_total t (1 / 2) with h | h
    · refine le_add_right ?_
      have hae : ∀ᵐ ζ ∂circleMeasure, ‖deriv a (t * ζ)‖ₑ ^ p ≤ ENNReal.ofReal K ^ p := by
        filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (hK _ ?_)
        rw [mem_closedBall_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact h
      refine (lintegral_mono_ae hae).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    · refine le_add_left ?_
      calc J t = 1 * J t := (one_mul _).symm
        _ ≤ ENNReal.ofReal (2 * t) * J t := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ ζ, radialVariation a ζ ^ p ∂circleMeasure
      ≤ ∫⁻ ζ, (∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv a (t * ζ)‖ₑ ^ p) ∂circleMeasure :=
        lintegral_mono fun ζ => radialVariation_rpow_le hp a ζ
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, J t :=
        lintegral_lintegral_swap (f := fun (ζ : ℂ) (t : ℝ) => ‖deriv a (t * ζ)‖ₑ ^ p)
          hmeas.aemeasurable
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal K ^ p + ENNReal.ofReal (2 * t) * J t) :=
        setLIntegral_mono' measurableSet_Ioo hJle
    _ = ENNReal.ofReal K ^ p + ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure := by
        rw [lintegral_add_left measurable_const, lintegral_diskMeasure_polar hg]
        simp [hJ]
    _ < ⊤ := ENNReal.add_lt_top.2
        ⟨ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top, hfin⟩

/-- `(C + V)^p K` is integrable. -/
private theorem lintegral_add_radialVariation_ne_top {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤)
    {C K : ℝ≥0∞} (hC : C ≠ ⊤) (hK : K ≠ ⊤) :
    ∫⁻ ζ, ((C + radialVariation a ζ) * K) ^ p ∂circleMeasure ≠ ⊤ := by
  have hp0 : 0 ≤ p := by linarith
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  have hle : ∀ ζ, ((C + radialVariation a ζ) * K) ^ p ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (C ^ p + radialVariation a ζ ^ p) * K ^ p := by
    intro ζ
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    gcongr
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 hK),
    lintegral_const_mul' _ _ h2, lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg hp0 hC, (lintegral_radialVariation_lt_top hp ha hfin).ne⟩))
    (ENNReal.rpow_ne_top_of_nonneg hp0 hK)

/-! ### Radial limits -/

/-- `a(rζ) = a(0) + ∫₀^r a'(tζ) ζ dt`. -/
private theorem eq_add_integral_deriv {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    a (r * ζ) = a 0 + ∫ t in (0 : ℝ)..r, deriv a (t * ζ) * ζ := by
  have hmem : ∀ t ∈ uIcc 0 r, (t : ℂ) * ζ ∈ unitDisc := by
    intro t ht
    rw [uIcc_of_le hr0] at ht
    exact ofReal_mul_mem_unitDisc' ht.1 (ht.2.trans_lt hr1) hζ
  have hd : ∀ t ∈ uIcc 0 r, HasDerivAt (fun t : ℝ => a (t * ζ)) (deriv a (t * ζ) * ζ) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const ζ
    exact (ha _ (hmem t ht)).differentiableAt.hasDerivAt.comp t h1
  have hc : ContinuousOn (fun t : ℝ => deriv a (t * ζ) * ζ) (uIcc 0 r) :=
    (ha.deriv.continuousOn.comp (by fun_prop) hmem).mul continuousOn_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

/-- If `V(ζ) < ∞`, then `|a(rζ)| ≤ |a(0)| + V(ζ)` for `0 ≤ r < 1`. -/
private theorem enorm_le_add_radialVariation {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖a (r * ζ)‖ₑ ≤ ‖a 0‖ₑ + radialVariation a ζ := by
  rw [eq_add_integral_deriv ha hζ hr0 hr1]
  refine (eNorm_add_le _ _).trans ?_
  gcongr
  rw [intervalIntegral.integral_of_le hr0]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hζ' : ‖ζ‖ₑ = 1 := by rw [← ofReal_norm, hζ, ENNReal.ofReal_one]
  simp only [eNorm_mul, hζ', mul_one]
  exact lintegral_mono_set (Ioc_subset_Ioo_right hr1)

/-- If `V(ζ) < ∞`, then `a(rζ)` has a limit as `r → 1⁻`. -/
private theorem tendsto_radialLimit_of_ne_top {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hV : radialVariation a ζ ≠ ⊤) :
    Tendsto (fun r : ℝ => a (r * ζ)) (𝓝[<] 1) (𝓝 (radialLimit a ζ)) := by
  have hζ' : ‖ζ‖ₑ = 1 := by rw [← ofReal_norm, hζ, ENNReal.ofReal_one]
  have hmeas : Measurable fun t : ℝ => deriv a (t * ζ) * ζ :=
    ((measurable_deriv a).comp (Complex.measurable_ofReal.mul_const ζ)).mul_const ζ
  have hint : IntegrableOn (fun t : ℝ => deriv a (t * ζ) * ζ) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_mul, hζ', mul_one]
    exact lt_top_iff_ne_top.2 hV
  have hcont := (intervalIntegral.continuousOn_primitive_interval hint) 1 right_mem_uIcc
  refine tendsto_nhds_limUnder ⟨a 0 + ∫ t in (0 : ℝ)..1, deriv a (t * ζ) * ζ, ?_⟩
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[uIcc 0 1] 1 := by
    rw [uIcc_of_le zero_le_one, ← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((tendsto_const_nhds (x := a 0)).add (hcont.tendsto.mono_left hle)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (eq_add_integral_deriv ha hζ hr.1.le hr.2).symm

/-- If `a' ∈ A^p(𝔻)`, `1 ≤ p`, then `a` has a radial limit `a(ζ)` at almost every `ζ ∈ 𝕋`. -/
theorem ae_tendsto_radialLimit {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∀ᵐ ζ ∂circleMeasure,
      Tendsto (fun r : ℝ => a (r * ζ)) (𝓝[<] 1) (𝓝 (radialLimit a ζ)) := by
  have hp0 : 0 < p := by linarith
  filter_upwards [ae_circleMeasure_norm_eq_one,
    ae_lt_top ((measurable_radialVariation a).pow_const p)
      (lintegral_radialVariation_lt_top hp ha hfin).ne] with ζ hζ hV
  exact tendsto_radialLimit_of_ne_top ha hζ fun h => by
    rw [h, ENNReal.top_rpow_of_pos hp0] at hV
    exact lt_irrefl _ hV

/-- The dilation `ζ ↦ a(rζ)` is a.e. measurable. -/
private theorem aemeasurable_dilation {a : ℂ → ℂ} (ha : ContinuousOn a unitDisc) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : AEMeasurable (fun ζ : ℂ => a (r * ζ)) circleMeasure := by
  refine ⟨fun ζ => unitDisc.indicator a (r * ζ),
    (measurable_indicator_unitDisc ha).comp (measurable_const_mul _), ?_⟩
  filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
  rw [indicator_of_mem (ofReal_mul_mem_unitDisc' hr0 hr1 hζ)]

private theorem aemeasurable_radialLimit {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    AEMeasurable (radialLimit a) circleMeasure := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hlim' : Tendsto u atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hu n).2⟩
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => aemeasurable_dilation ha.continuousOn (hu n).1.le (hu n).2) ?_
  filter_upwards [ae_tendsto_radialLimit hp ha hfin] with ζ hζ
  exact hζ.comp hlim'

/-! ### Slices -/

private theorem tendsto_ofReal_mul_nhdsLT (ζ : ℂ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
  have h : Tendsto (fun ρ : ℝ => (ρ : ℂ) * ζ) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * ζ)) :=
    (Complex.continuous_ofReal.mul continuous_const).tendsto 1
  rw [Complex.ofReal_one, one_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Limit form of the monotonicity of circle means. -/
private theorem lintegral_mean_le_boundary {h H : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h unitDisc)
    {p : ℝ} (hp : 1 ≤ p) {M : ℂ → ℝ≥0∞} (hM : ∫⁻ ζ, M ζ ∂circleMeasure ≠ ⊤)
    (hbound : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ∀ᵐ ζ ∂circleMeasure, ‖h (ρ * ζ)‖ₑ ^ p ≤ M ζ)
    (hlim : ∀ᵐ ζ ∂circleMeasure, Tendsto (fun ρ : ℝ => h (ρ * ζ)) (𝓝[<] 1) (𝓝 (H ζ)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖h (r * ζ)‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ ζ, ‖H ζ‖ₑ ^ p ∂circleMeasure := by
  have ht : Tendsto (fun ρ : ℝ => ∫⁻ ζ, ‖h (ρ * ζ)‖ₑ ^ p ∂circleMeasure) (𝓝[<] 1)
      (𝓝 (∫⁻ ζ, ‖H ζ‖ₑ ^ p ∂circleMeasure)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' M ?_ hbound hM ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      exact (aemeasurable_dilation hh.continuousOn hρ.1.le hρ.2).eNorm.pow_const p
    · filter_upwards [hlim] with ζ hζ
      exact (ENNReal.continuous_rpow_const.tendsto _).comp hζ.eNorm
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ
  exact circle_mean_mono hh hp hr0 hρ.1.le hρ.2

/-- `|x / y| ≤ K |x|` if `K⁻¹ ≤ |y|`. -/
private theorem enorm_div_le_mul {x y : ℂ} {δ : ℝ} (hδ : 0 < δ) (hy : δ ≤ ‖y‖) {X : ℝ≥0∞}
    (hx : ‖x‖ₑ ≤ X) : ‖x / y‖ₑ ≤ X * ENNReal.ofReal δ⁻¹ := by
  rw [div_eq_mul_inv, eNorm_mul]
  gcongr
  rw [← ofReal_norm, norm_inv]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ hy)

/-- `|ζ - ξ| ≤ |ζ - (1+ε) ξ|` on the unit circle. -/
private theorem norm_sub_le_norm_sub_mul {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) {ε : ℝ}
    (hε : 0 ≤ ε) : ‖ζ - ξ‖ ≤ ‖ζ - ((1 + ε : ℝ) : ℂ) * ξ‖ := by
  have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  have h2 : ξ.re * ξ.re + ξ.im * ξ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hξ, one_pow]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
  have h3 : ζ.re * ξ.re + ζ.im * ξ.im ≤ 1 := by
    nlinarith [sq_nonneg (ζ.re - ξ.re), sq_nonneg (ζ.im - ξ.im)]
  nlinarith [mul_nonneg hε (sub_nonneg.2 h3), mul_nonneg hε hε]

section Slices

variable {p : ℝ} {a : ℂ → ℂ}

/-- First slice, with the pole moved off the closed disc. -/
private theorem lintegral_slice_fst_aux (hp : 1 ≤ p) (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (c : ℂ) {ε : ℝ}
    (hε : 0 < ε) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖(a (r * ζ) - c) / (r * ζ - ((1 + ε : ℝ) : ℂ) * ξ)‖ₑ ^ p ∂circleMeasure ≤
      ∫⁻ ζ, ‖(radialLimit a ζ - c) / (ζ - ξ)‖ₑ ^ p ∂circleMeasure := by
  have hp0 : 0 ≤ p := by linarith
  set l : ℂ := ((1 + ε : ℝ) : ℂ) * ξ with hl
  have hln : ‖l‖ = 1 + ε := by
    rw [hl, norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hdist : ∀ z : ℂ, ‖z‖ ≤ 1 → ε ≤ ‖z - l‖ := by
    intro z hz
    have := norm_sub_norm_le l z
    rw [norm_sub_rev, hln] at this
    linarith
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → z - l ≠ 0 := fun z hz h => by
    have := hdist z hz
    rw [h, norm_zero] at this
    linarith
  have hh : AnalyticOnNhd ℂ (fun z => (a z - c) / (z - l)) unitDisc := fun z hz =>
    ((ha z hz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (hne z (mem_ball_zero_iff.1 hz).le)
  have hM := lintegral_add_radialVariation_ne_top hp ha hfin
    (C := ‖a 0‖ₑ + ‖c‖ₑ) (K := ENNReal.ofReal ε⁻¹)
    (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, eNorm_ne_top⟩) ENNReal.ofReal_ne_top
  refine (lintegral_mean_le_boundary (H := fun ζ => (radialLimit a ζ - c) / (ζ - l)) hh hp hM
    ?_ ?_ hr0 hr1).trans ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    refine ENNReal.rpow_le_rpow (enorm_div_le_mul hε (hdist _
      (mem_ball_zero_iff.1 (ofReal_mul_mem_unitDisc' hρ.1.le hρ.2 hζ)).le) ?_) hp0
    calc ‖a (ρ * ζ) - c‖ₑ ≤ ‖a (ρ * ζ)‖ₑ + ‖c‖ₑ := eNorm_sub_le
      _ ≤ ‖a 0‖ₑ + radialVariation a ζ + ‖c‖ₑ := by
          gcongr
          exact enorm_le_add_radialVariation ha hζ hρ.1.le hρ.2
      _ = ‖a 0‖ₑ + ‖c‖ₑ + radialVariation a ζ := by ring
  · filter_upwards [ae_circleMeasure_norm_eq_one, ae_tendsto_radialLimit hp ha hfin] with ζ hζ hlim
    have hρ := tendsto_ofReal_mul_nhdsLT ζ
    exact (hlim.sub_const c).div (hρ.sub_const l) (hne ζ hζ.le)
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_circleMeasure_norm_eq_one,
      (compl_mem_ae_iff.2 (measure_singleton ξ) : ∀ᵐ ζ ∂circleMeasure, ζ ∉ ({ξ} : Set ℂ))]
      with ζ hζ hζξ
    have hpos : 0 < ‖ζ - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hζξ h)
    refine ENNReal.rpow_le_rpow ?_ hp0
    rw [← ofReal_norm, ← ofReal_norm, norm_div, norm_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (norm_nonneg _) hpos
      (norm_sub_le_norm_sub_mul hζ hξ hε.le))

/-- First slice: `∫ |(a(rζ)-c)/(rζ-ξ)|^p dm(ζ) ≤ ∫ |(a(ζ)-c)/(ζ-ξ)|^p dm(ζ)` for `ξ ∈ 𝕋`. -/
private theorem lintegral_slice_fst_le (hp : 1 ≤ p) (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (c : ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖(a (r * ζ) - c) / (r * ζ - ξ)‖ₑ ^ p ∂circleMeasure ≤
      ∫⁻ ζ, ‖(radialLimit a ζ - c) / (ζ - ξ)‖ₑ ^ p ∂circleMeasure := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → ℂ → ℝ≥0∞ := fun n ζ =>
    ‖(a (r * ζ) - c) / (r * ζ - ((1 + ε n : ℝ) : ℂ) * ξ)‖ₑ ^ p with hF
  have hmeas : ∀ n, AEMeasurable (F n) circleMeasure := fun n =>
    (((aemeasurable_dilation ha.continuousOn hr0 hr1).sub_const c).div
      ((measurable_const_mul _).sub_const _).aemeasurable).eNorm.pow_const p
  have hlim : ∀ᵐ ζ ∂circleMeasure, ‖(a (r * ζ) - c) / (r * ζ - ξ)‖ₑ ^ p =
      liminf (fun n => F n ζ) atTop := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    have hne : (r : ℂ) * ζ - ξ ≠ 0 := by
      intro h
      have h1 := mem_ball_zero_iff.1 (ofReal_mul_mem_unitDisc' hr0 hr1 hζ)
      rw [sub_eq_zero.1 h, hξ] at h1
      exact lt_irrefl _ h1
    have h1 : Tendsto (fun n => (r : ℂ) * ζ - ((1 + ε n : ℝ) : ℂ) * ξ) atTop
        (𝓝 ((r : ℂ) * ζ - ξ)) := by
      have h2 := ((Complex.continuous_ofReal.tendsto _).comp (hεlim.const_add 1)).mul_const ξ
      rw [add_zero, Complex.ofReal_one, one_mul] at h2
      exact h2.const_sub _
    exact (((ENNReal.continuous_rpow_const.tendsto _).comp
      ((tendsto_const_nhds.div h1 hne).eNorm)).liminf_eq).symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' hmeas).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
  exact lintegral_slice_fst_aux hp ha hfin hξ c (hε n) hr0 hr1

/-- Off the diagonal, `a[w,v]` is the difference quotient. -/
private theorem divDiff₂_mk_of_ne (a : ℂ → ℂ) {w v : ℂ} (h : w ≠ v) :
    divDiff₂ a (w, v) = (a w - a v) / (w - v) := by
  rw [eq_div_iff (sub_ne_zero.2 h), mul_comm]
  exact sub_mul_divDiff₂ a (w, v)

/-- Second slice: `∫ |a[w,rζ]|^p dm(ζ) ≤ ∫ |(a(w)-a(ζ))/(w-ζ)|^p dm(ζ)` for `w ∈ 𝔻`. -/
private theorem lintegral_slice_snd_le (hp : 1 ≤ p) (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) {w : ℂ} (hw : w ∈ unitDisc)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ, ‖divDiff₂ a (w, r * ζ)‖ₑ ^ p ∂circleMeasure ≤
      ∫⁻ ζ, ‖(a w - radialLimit a ζ) / (w - ζ)‖ₑ ^ p ∂circleMeasure := by
  have hp0 : 0 ≤ p := by linarith
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hh : AnalyticOnNhd ℂ (fun z => divDiff₂ a (w, z)) unitDisc := by
    intro z hz
    have hmem : (w, z) ∈ bidisc := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hw1 (mem_ball_zero_iff.1 hz)
    exact AnalyticAt.fun_comp (f := fun z : ℂ => (w, z)) (analyticOnNhd_divDiff₂ ha _ hmem)
      (analyticAt_const.prod analyticAt_id)
  set δ : ℝ := (1 - ‖w‖) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hdist : ∀ ρ : ℝ, (1 + ‖w‖) / 2 < ρ → ∀ ζ : ℂ, ‖ζ‖ = 1 → δ ≤ ‖w - ρ * ζ‖ := by
    intro ρ hρ ζ hζ
    have h := norm_sub_norm_le ((ρ : ℂ) * ζ) w
    have hρ0 : 0 ≤ ρ := by linarith [norm_nonneg w]
    rw [norm_sub_rev, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0] at h
    rw [hδdef]
    linarith
  have hne : ∀ ρ : ℝ, (1 + ‖w‖) / 2 < ρ → ∀ ζ : ℂ, ‖ζ‖ = 1 → w ≠ ρ * ζ := by
    intro ρ hρ ζ hζ h
    have := hdist ρ hρ ζ hζ
    rw [← h, sub_self, norm_zero] at this
    linarith
  have hM := lintegral_add_radialVariation_ne_top hp ha hfin
    (C := ‖a w‖ₑ + ‖a 0‖ₑ) (K := ENNReal.ofReal δ⁻¹)
    (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, eNorm_ne_top⟩) ENNReal.ofReal_ne_top
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo ((1 + ‖w‖) / 2) 1 :=
    Ioo_mem_nhdsLT (by linarith)
  refine lintegral_mean_le_boundary hh hp hM ?_ ?_ hr0 hr1
  · filter_upwards [hev] with ρ hρ
    have hρ0 : 0 ≤ ρ := by linarith [norm_nonneg w, hρ.1]
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    rw [divDiff₂_mk_of_ne a (hne ρ hρ.1 ζ hζ)]
    refine ENNReal.rpow_le_rpow (enorm_div_le_mul hδ (hdist ρ hρ.1 ζ hζ) ?_) hp0
    calc ‖a w - a (ρ * ζ)‖ₑ ≤ ‖a w‖ₑ + ‖a (ρ * ζ)‖ₑ := eNorm_sub_le
      _ ≤ ‖a w‖ₑ + (‖a 0‖ₑ + radialVariation a ζ) := by
          gcongr
          exact enorm_le_add_radialVariation ha hζ hρ0 hρ.2
      _ = ‖a w‖ₑ + ‖a 0‖ₑ + radialVariation a ζ := by ring
  · filter_upwards [ae_circleMeasure_norm_eq_one, ae_tendsto_radialLimit hp ha hfin] with ζ hζ hlim
    have hρ := tendsto_ofReal_mul_nhdsLT ζ
    have hwζ : w - ζ ≠ 0 := sub_ne_zero.2 fun h => by rw [h, hζ] at hw1; exact lt_irrefl _ hw1
    refine ((hlim.const_sub (a w)).div (hρ.const_sub w) hwζ).congr' ?_
    filter_upwards [hev] with ρ hρ
    exact (divDiff₂_mk_of_ne a (hne ρ hρ.1 ζ hζ)).symm

end Slices

/-! ### The Hardy norm of `a[z₁,z₂]` is a boundary integral -/

private theorem real_smul_prod (r : ℝ) (z : ℂ × ℂ) :
    r • z = ((r : ℂ) * z.1, (r : ℂ) * z.2) := by
  ext <;> simp

/-- The dilation `z ↦ |a[rz]|^p` is a.e. measurable on the torus. -/
private theorem aemeasurable_divDiff₂_smul {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) (p : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AEMeasurable (fun z : ℂ × ℂ => ‖divDiff₂ a (r • z)‖ₑ ^ p) torusMeasure₂ := by
  refine aemeasurable_torusMeasure₂_of_continuousOn (U := (fun z : ℂ × ℂ => r • z) ⁻¹' bidisc)
    (isOpen_ball.preimage (continuous_const_smul r)) (fun z h1 h2 => ?_) ?_
  · rw [mem_preimage, mem_ball_zero_iff, norm_smul, Prod.norm_def, h1, h2, max_self, mul_one,
      Real.norm_of_nonneg hr0]
    exact hr1
  · exact ENNReal.continuous_rpow_const.comp_continuousOn
      (((analyticOnNhd_divDiff₂ ha).continuousOn.comp (continuous_const_smul r).continuousOn
        fun z hz => hz).eNorm)

/-- The boundary difference quotient is a.e. measurable. -/
private theorem aemeasurable_boundary_quotient {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    AEMeasurable (fun ζ : ℂ × ℂ =>
      ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p) torusMeasure₂ := by
  have hR := aemeasurable_radialLimit hp ha hfin
  have h1 : AEMeasurable (fun ζ : ℂ × ℂ => radialLimit a ζ.1) torusMeasure₂ :=
    hR.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun ζ : ℂ × ℂ => radialLimit a ζ.2) torusMeasure₂ :=
    hR.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ((h1.sub h2).div (measurable_fst.sub measurable_snd).aemeasurable).eNorm.pow_const p

/-- The mixed quotient `(a(rζ₁)-a(ζ₂))/(rζ₁-ζ₂)` is a.e. measurable. -/
private theorem aemeasurable_mixed_quotient {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AEMeasurable (fun ζ : ℂ × ℂ =>
      ‖(a (r * ζ.1) - radialLimit a ζ.2) / (r * ζ.1 - ζ.2)‖ₑ ^ p) torusMeasure₂ := by
  have h1 : AEMeasurable (fun ζ : ℂ × ℂ => a (r * ζ.1)) torusMeasure₂ :=
    (aemeasurable_dilation ha.continuousOn hr0 hr1).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun ζ : ℂ × ℂ => radialLimit a ζ.2) torusMeasure₂ :=
    (aemeasurable_radialLimit hp ha hfin).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have h3 : Measurable fun ζ : ℂ × ℂ => (r : ℂ) * ζ.1 - ζ.2 :=
    (measurable_fst.const_mul (r : ℂ)).sub measurable_snd
  exact ((h1.sub h2).div h3.aemeasurable).eNorm.pow_const p

/-- Every torus mean of `|a[z₁,z₂]|^p` is at most the boundary integral. -/
private theorem lintegral_divDiff₂_smul_le {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ z, ‖divDiff₂ a (r • z)‖ₑ ^ p ∂torusMeasure₂ ≤
      ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  have h1 : ∫⁻ z, ‖divDiff₂ a (r • z)‖ₑ ^ p ∂torusMeasure₂ =
      ∫⁻ x, ∫⁻ y, ‖divDiff₂ a (r * x, r * y)‖ₑ ^ p ∂circleMeasure ∂circleMeasure := by
    have h := aemeasurable_divDiff₂_smul ha p hr0 hr1
    simp only [real_smul_prod] at h ⊢
    exact lintegral_prod _ h
  have h2 : ∫⁻ x, ∫⁻ y, ‖(a (r * x) - radialLimit a y) / (r * x - y)‖ₑ ^ p
        ∂circleMeasure ∂circleMeasure =
      ∫⁻ y, ∫⁻ x, ‖(a (r * x) - radialLimit a y) / (r * x - y)‖ₑ ^ p
        ∂circleMeasure ∂circleMeasure :=
    lintegral_lintegral_swap (aemeasurable_mixed_quotient hp ha hfin hr0 hr1)
  rw [h1, lintegral_torusMeasure₂ (aemeasurable_boundary_quotient hp ha hfin)]
  refine le_trans (lintegral_mono_ae ?_) (h2.trans_le (lintegral_mono_ae ?_))
  · filter_upwards [ae_circleMeasure_norm_eq_one] with x hx
    exact lintegral_slice_snd_le hp ha hfin (ofReal_mul_mem_unitDisc' hr0 hr1 hx) hr0 hr1
  · filter_upwards [ae_circleMeasure_norm_eq_one] with y hy
    exact lintegral_slice_fst_le hp ha hfin hy _ hr0 hr1

/-- Radial limits of `a[z₁,z₂]` at almost every point of the torus. -/
private theorem ae_tendsto_divDiff₂_smul {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∀ᵐ ζ ∂torusMeasure₂, Tendsto (fun r : ℝ => divDiff₂ a (r • ζ)) (𝓝[<] 1)
      (𝓝 ((radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2))) := by
  have hae := ae_tendsto_radialLimit hp ha hfin
  have hae₁ : ∀ᵐ ζ ∂torusMeasure₂,
      Tendsto (fun r : ℝ => a (r * ζ.1)) (𝓝[<] 1) (𝓝 (radialLimit a ζ.1)) :=
    (Measure.quasiMeasurePreserving_fst (μ := circleMeasure) (ν := circleMeasure)).ae hae
  have hae₂ : ∀ᵐ ζ ∂torusMeasure₂,
      Tendsto (fun r : ℝ => a (r * ζ.2)) (𝓝[<] 1) (𝓝 (radialLimit a ζ.2)) :=
    (Measure.quasiMeasurePreserving_snd (μ := circleMeasure) (ν := circleMeasure)).ae hae
  filter_upwards [hae₁, hae₂, ae_torusMeasure₂_ne] with ζ h1 h2 hne
  have hden := (tendsto_ofReal_mul_nhdsLT ζ.1).sub (tendsto_ofReal_mul_nhdsLT ζ.2)
  refine ((h1.sub h2).div hden (sub_ne_zero.2 hne)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hrne : (r : ℂ) * ζ.1 ≠ r * ζ.2 := fun h =>
    hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h)
  rw [real_smul_prod]
  exact (divDiff₂_mk_of_ne a hrne).symm

/-- **The Hardy norm of a divided difference as a boundary integral.** If `a' ∈ A^p(𝔻)`,
`1 ≤ p`, then `‖a[z₁,z₂]‖^p_{H^p(𝔻²)} = ∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂` in `[0,∞]`,
where `a(ζ)` is the radial limit. -/
theorem hardyNormPow₂_divDiff₂_eq_radialLimit {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    hardyNormPow₂ p (divDiff₂ a) =
      ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  refine le_antisymm (iSup₂_le fun r hr =>
    lintegral_divDiff₂_smul_le hp ha hfin hr.1.le hr.2) ?_
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hlim' : Tendsto u atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hu n).2⟩
  have hFatou : ∀ᵐ ζ ∂torusMeasure₂,
      ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p =
        liminf (fun n => ‖divDiff₂ a (u n • ζ)‖ₑ ^ p) atTop := by
    filter_upwards [ae_tendsto_divDiff₂_smul hp ha hfin] with ζ hζ
    exact (((ENNReal.continuous_rpow_const.tendsto _).comp
      (hζ.comp hlim').eNorm).liminf_eq).symm
  rw [lintegral_congr_ae hFatou]
  refine (lintegral_liminf_le' fun n =>
    aemeasurable_divDiff₂_smul ha p (hu n).1.le (hu n).2).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
  exact lintegral_le_hardyNormPow₂ (divDiff₂ a) (hu n)

/-! ### Corollary 4.3 and Douglas' formula -/

/-- **Corollary 4.3**, inequality `(eq:boundary)`: if `2 < p` and `a' ∈ A^p(𝔻)`, then
`∫_𝔻 |a'|^p dμ ≤ ∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`, where `a(ζ)` is the radial limit, which
exists for a.e. `ζ ∈ 𝕋` (`ae_tendsto_radialLimit`). -/
theorem douglas_radialLimit_le {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure ≤
      ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  have h := douglas_le hp.le ha
  rwa [bergmanNormPow, weightedDiskMeasure_two,
    hardyNormPow₂_divDiff₂_eq_radialLimit (by linarith) ha hfin] at h

/-- **Corollary 4.3**, equality in `(eq:boundary)`: if `2 < p` and `a' ∈ A^p(𝔻)`, equality holds
if and only if `a` is affine. -/
theorem douglas_radialLimit_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure < ⊤) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure =
        ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  have h := douglas_eq_iff hp ha (by rwa [bergmanNormPow, weightedDiskMeasure_two])
  rwa [bergmanNormPow, weightedDiskMeasure_two,
    hardyNormPow₂_divDiff₂_eq_radialLimit (by linarith) ha hfin] at h

/-- **Douglas' formula** for every `a` with `a' ∈ A²(𝔻)` (paper, l. 453):
`∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|² dm₂ = ∫_𝔻 |a'|² dμ`. -/
theorem douglas_formula_radialLimit {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure < ⊤) :
    ∫⁻ ζ, ‖(radialLimit a ζ.1 - radialLimit a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ (2 : ℝ) ∂torusMeasure₂ =
      ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure := by
  have h := hardyNormPow₂_divDiff₂ ha
  rwa [hardyNormPow₂_divDiff₂_eq_radialLimit one_le_two ha hfin, bergmanNormPow,
    weightedDiskMeasure_two] at h

end RudinDiag
```
<!-- /lean-source -->
