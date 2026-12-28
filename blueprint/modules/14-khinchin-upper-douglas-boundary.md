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
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/KhinchinUpper.lean -->
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/DouglasBoundary.lean -->
<!-- /lean-source -->
