# 01 — Foundations: measures, Hardy and Bergman norms, logarithms, area

**Lean modules:** `RudinDiag.Basic.Defs`, `RudinDiag.Basic.Measures`,
`RudinDiag.Basic.HardyBergman`, `RudinDiag.Basic.HolLog`, `RudinDiag.Basic.Area`.

**Source:** §1 (definitions of $m$, $m_2$, $H^p(\mathbb D^2)$, $A^p(\mathbb D)$, $D$, $\mu$),
§3 (definitions of $m_d$, $\mu_d$, $A^p_d$, $D_d$, divided differences `eq:dd`,
moment formula `eq:binom`), §4.3 (`eq:adjoint`), and the facts used without proof in the
paper: integral means and dilations, Fatou's lemma, $\|f\|_{H^p}=0\Rightarrow f\equiv 0$,
existence of $f^{p/2}$ for zero-free $f$, area of $a(\mathbb D)$.

**Depends on:** Mathlib only.
**Used by:** every other module.

## 1. Conventions

* Points of $\mathbb C^2$ are pairs `ℂ × ℂ`; points of $\mathbb C^d$ are `Fin d → ℂ`. Both carry
  the sup norm, so `ball 0 1` *is* the open polydisc $\mathbb D^d$ and `ball 0 R` ($R>1$)
  is the polydisc of radius $R$. A function is "holomorphic on a neighbourhood of the closed
  bidisc" iff it is `AnalyticOnNhd ℂ f (ball 0 R)` for some $R>1$ (compactness of the closed
  polydisc: any open neighbourhood contains such a ball).
* Norms enter only through their $p$-th powers, valued in `ℝ≥0∞`:
  $$\texttt{hardyNormPow₂ p f}=\sup_{0<r<1}\int_{\mathbb T^2}|f(rz)|^p\,dm_2,\qquad
  \texttt{bergmanNormPow k p g}=\int_{\mathbb D}|g|^p\,d\mu_k .$$
  This avoids all finiteness side conditions; $f\in H^p$ is `hardyNormPow₂ p f < ⊤`.
  Since $x\mapsto x^{1/p}$ is an order isomorphism of $[0,\infty]$, inequalities and equalities
  between norms are equivalent to the same statements for $p$-th powers.
* Measures are measures on `ℂ` (or on the product spaces) supported on $\mathbb T$ or
  $\mathbb D$:
  * `circleMeasure` $m=(2\pi)^{-1}\,(\theta\mapsto e^{i\theta})_*\,\mathrm{Leb}|_{(0,2\pi]}$;
  * `diskMeasure` $\mu=\pi^{-1}\,\mathrm{Leb}|_{\mathbb D}$;
  * `weightedDiskMeasure k` $\mu_k=(k-1)(1-|w|^2)^{k-2}\mu$ (for $k\ge2$; $\mu_2=\mu$);
  * `chainMeasure k` $\nu_1=m$, $\nu_k=\mu_k$ ($k\ge2$) — the measure carried by the block of
    already-merged variables in the restriction chain of §3 (see module 12);
  * `torusMeasure d` $m_d=m^{\otimes d}$ (`Measure.pi`), `torusMeasure₂` $m_2=m\otimes m$.
* `poisson w ζ` $=P(w,\zeta)=(1-|w|^2)/|\zeta-w|^2$ and `greenFn z₁ z₂`
  $=G(z_1,z_2)=\log|(z_1-z_2)/(1-z_1\bar z_2)|$ (with Lean's `Real.log 0 = 0` on the
  diagonal, a null set).
* Divided differences: `divDiff₂ a z = dslope a z.2 z.1`, i.e.
  $(a(z_1)-a(z_2))/(z_1-z_2)$ off the diagonal and $a'(z_1)$ on it; `divDiff a z` is the
  contour integral `eq:dd` with radius $\rho=(1+\|z\|_\infty)/2\in(\|z\|_\infty,1)$.
* `diagAdjoint g z` $=D^*g(z)=\int_0^1 g((1-t)z_1+tz_2)\,dt$.

## 2. Statements and dependencies

| Lean | Content | Uses |
| --- | --- | --- |
| `isProbabilityMeasure_*` | $m,\mu,\mu_k,\nu_k,m_d,m_2$ are probability measures | polar formula, moments |
| `weightedDiskMeasure_two` | $\mu_2=\mu$ | — |
| `ae_circleMeasure_norm_eq_one`, `ae_weightedDiskMeasure_mem` | supports | — |
| `integral_circleMeasure`, `lintegral_circleMeasure` | $\int f\,dm$ as a circle average | — |
| `circleMeasure_map_mul` | rotation invariance of $m$ | periodicity |
| `lintegral_diskMeasure_polar` | $\int f\,d\mu=\int_0^1 2r\int_{\mathbb T}f(r\zeta)\,dm\,dr$ | Mathlib polar coordinates |
| `lintegral_weightedDiskMeasure` | density formula | — |
| `lintegral_torusMeasure_succ`, `lintegral_torusMeasure₂` | $m_{n+1}=m\otimes m_n$ along `Fin.cons` | `measurePreserving_piFinSuccAbove` |
| `integral_norm_rpow_weightedDiskMeasure` | **eq:binom** | polar formula, Beta integral |
| `integral_norm_pow_weightedDiskMeasure` | $\int|w|^{2n}d\mu_d=1/\binom{n+d-1}{n}$ | eq:binom |
| `lintegral_dilation_le` | $\int|g(rw)|^pd\mu_k\le r^{-2}\|g\|^p_{A^p_k}$ | polar formula / scaling |
| `bergmanNormPow_le_liminf` | Fatou for dilations | `lintegral_liminf_le'` |
| `tendsto_bergman_dilation` | $\int|g(rw)|^pd\mu_k\to\|g\|^p_{A^p_k}$ | the two previous |
| `norm_rpow_le_poisson` | Poisson majorization, $p\ge1$ | Mathlib Poisson formula, Jensen/Hölder |
| `circle_mean_mono`, `torus_mean_mono`, `torus₂_mean_mono` | monotone integral means, $p\ge1$ | Poisson majorization, Tonelli |
| `hardyNormPow₂_eq_lintegral`, `hardyNormPow_eq_lintegral` | $H^p$ norm = boundary integral for $f$ holomorphic near the closed polydisc | monotone means, Fatou |
| `eqOn_zero_of_hardyNormPow₂_eq_zero` (and $d$-version) | $\|f\|_{H^p}=0\Rightarrow f\equiv0$ | Poisson majorization |
| `hardyNormPow_fin_two` | `ℂ × ℂ` versus `Fin 2 → ℂ` | `measurePreserving_finTwoArrow` |
| `exists_analytic_log` | holomorphic logarithm on convex open sets | `Complex.exists_continuousOn_eqOn_exp_comp` |
| `volume_image_eq` | $\operatorname{area}(a(\mathbb D))=\pi\|a'\|^2_{A^2}$ for univalent $a$ | change of variables |
| `deriv_ne_zero_of_injOn` | univalent $\Rightarrow a'\ne0$ | local normal form, open mapping |
| `divDiff₂_ne_zero_of_injOn`, `injOn_of_divDiff₂_ne_zero` | $a$ univalent $\iff a[z_1,z_2]\ne0$ on $\mathbb D^2$ | previous |

## 3. Proofs

### 3.1 Probability measures and supports

*$m$.* `circleMeasure` is $(2\pi)^{-1}$ times the push-forward of Lebesgue measure on
$(0,2\pi]$, of total mass $2\pi$. Its support: $|e^{i\theta}|=1$ for every $\theta$.

*$\mu$.* `Complex.volume_ball 0 1 = ofReal 1 ^ 2 * NNReal.pi = π`, hence
$\mu(\mathbb C)=\pi^{-1}\pi=1$.

*$\mu_k$, $k\ge2$.* By the polar formula (§3.3),
$\mu_k(\mathbb C)=\int_0^1 2r\,(k-1)(1-r^2)^{k-2}\,dr=\big[-(1-r^2)^{k-1}\big]_0^1=1.$
For $k=2$ the density is `ofReal ((2-1)*(1-|w|²)^0) = 1`, so `withDensity` returns $\mu$.

*$\nu_k$*: case split on $k=1$. *$m_d$, $m_2$*: products of probability measures
(`Measure.pi` over the empty type is a Dirac mass).

### 3.2 Circle integrals

`integral_circleMeasure`: `integral_smul_measure`, then `integral_map` (the map
`circleMap 0 1` is continuous, hence measurable; the hypothesis `AEStronglyMeasurable f m`
is what `integral_map` needs), then `setIntegral` over `Ioc 0 (2π)` equals the interval
integral `∫ θ in 0..2π`, and the result is `Real.circleAverage f 0 1` by `circleAverage_def`.
The `lintegral` version is identical with `lintegral_map`.

*Rotation invariance.* For $|c|=1$ write $c=e^{i\alpha}$. Then
$c\,e^{i\theta}=e^{i(\theta+\alpha)}$, and for measurable $F\ge0$,
$\int_0^{2\pi}F(e^{i(\theta+\alpha)})\,d\theta=\int_0^{2\pi}F(e^{i\theta})\,d\theta$ by
$2\pi$-periodicity (`Function.Periodic.intervalIntegral_add_eq`). Two measures with equal
lintegrals of all indicators of measurable sets coincide (`Measure.ext`).

### 3.3 Polar coordinates for $\mu$

`Complex.lintegral_comp_polarCoord_symm` gives
$\int_{\mathbb C}F\,d\mathrm{Leb}=\int_0^\infty\int_{-\pi}^{\pi}F(re^{i\theta})\,r\,d\theta\,dr$.
Apply it to $F=f\cdot\mathbf 1_{\mathbb D}$ and divide by $\pi$:
$$\int f\,d\mu=\int_0^1\frac{r}{\pi}\int_{-\pi}^{\pi}f(re^{i\theta})\,d\theta\,dr
=\int_0^1 2r\Big(\frac1{2\pi}\int_0^{2\pi}f(re^{i\theta})\,d\theta\Big)dr,$$
using periodicity to move from $(-\pi,\pi)$ to $(0,2\pi]$; the inner average is
$\int f(r\zeta)\,dm(\zeta)$ by §3.2.

### 3.4 The moment formula `eq:binom`

For $d\ge2$ and $s>-1$, by §3.3 (the integrand is radial),
$$\int_{\mathbb D}|w|^{2s}d\mu_d=\int_0^1 2r\cdot r^{2s}(d-1)(1-r^2)^{d-2}\,dr
\overset{t=r^2}{=}(d-1)\int_0^1 t^{s}(1-t)^{d-2}\,dt=(d-1)\,B(s+1,d-1)$$
$$=(d-1)\frac{\Gamma(s+1)\Gamma(d-1)}{\Gamma(s+d)}=\frac{\Gamma(d)\Gamma(1+s)}{\Gamma(d+s)}.$$
Lean: substitute with `intervalIntegral.integral_comp_mul_deriv` (or `integral_comp_rpow`),
identify with `Complex.betaIntegral` and use `Complex.betaIntegral_eq_Gamma_mul_div`, then
take real parts (`Complex.Gamma_ofReal`). For $s=n\in\mathbb N$:
$\Gamma(d)\Gamma(n+1)/\Gamma(d+n)=(d-1)!\,n!/(n+d-1)!=1/\binom{n+d-1}{n}$
(`Real.Gamma_nat_eq_factorial`, `Nat.choose_eq_factorial_div_factorial`).

### 3.5 Splitting the torus

`measurePreserving_piFinSuccAbove (fun _ => circleMeasure) 0` identifies $m_{n+1}$ with
$m\otimes m_n$ via $z\mapsto(z_0,z\circ\mathrm{succ})$, whose inverse is
`Fin.cons` ($=$ `Fin.insertNth 0`). Then Tonelli (`lintegral_prod`, needs measurability)
and `lintegral_prod_symm` put the $m$-integral inside. For `torusMeasure₂` this is just
`lintegral_prod`.

### 3.6 Dilations of Bergman integrals (`lintegral_dilation_le`)

Let $k\ge2$, $0<r\le1$. Write $W_k(w)=(k-1)(1-|w|^2)^{k-2}$. The substitution $v=rw$
(Lebesgue measure scales by $r^{2}$: `Measure.lintegral_comp_smul`/`addHaar_smul`) gives
$$\int_{\mathbb D}|g(rw)|^pW_k(w)\,d\mu(w)=\frac1{r^2}\int_{|v|<r}|g(v)|^pW_k(v/r)\,d\mu(v).$$
For $|v|<r\le1$ we have $0\le1-|v|^2/r^2\le1-|v|^2$, hence $W_k(v/r)\le W_k(v)$ (the
exponent $k-2\ge0$), and the right side is at most $r^{-2}\int_{\mathbb D}|g|^pW_k\,d\mu$.
No measurability of $g$ is needed: the change of variables for a linear equivalence holds
for arbitrary functions (`MeasurableEquiv.lintegral_map_equiv`), and the comparison of
weights is pointwise.

### 3.7 Fatou for dilations

For $w\in\mathbb D$ and $r\to1^-$, $rw\to w$ inside $\mathbb D$, so continuity of $g$ on
$\mathbb D$ gives $|g(rw)|^p\to|g(w)|^p$; hence the liminf of the integrands is $|g|^p$
$\mu_k$-a.e. (support in $\mathbb D$). `lintegral_liminf_le'` along the countably generated
filter `𝓝[<] 1` (integrands are a.e.-measurable: continuous on a full-measure open set)
gives `bergmanNormPow_le_liminf`. Combining with §3.6,
$\limsup_{r\to1}\int|g(rw)|^p\,d\mu_k\le\lim r^{-2}\|g\|^p=\|g\|^p\le\liminf$, which is
`tendsto_bergman_dilation` (also valid when $\|g\|=\infty$).

### 3.8 Poisson majorization and monotone means

Let $g$ be holomorphic on $|w|<R$, $0<t<R$, $p\ge1$, $|w|<t$. The function
$g_t(v)=g(tv)$ is holomorphic on a neighbourhood of the closed unit disc, so Mathlib's
Poisson formula (`DiffContOnCl.circleAverage_poissonKernel_smul`, with $c=0$, $R=1$) gives
$g_t(w')=\int_{\mathbb T}P(w',\zeta)g_t(\zeta)\,dm(\zeta)$ for $w'=w/t\in\mathbb D$. (Mathlib's
`poissonKernel 0 w' ζ` equals $(|\zeta|^2-|w'|^2)/|\zeta-w'|^2=P(w',\zeta)$ on $\mathbb T$.)
Since $P(w',\cdot)>0$ and $\int P(w',\zeta)\,dm(\zeta)=1$ (the formula with $g\equiv1$),
Hölder's inequality with exponents $p,p'$ for the probability measure $P\,dm$ gives
$$|g(w)|^p\le\Big(\int P|g_t|\,dm\Big)^p\le\int P(w/t,\zeta)|g(t\zeta)|^p\,dm(\zeta).$$

*Monotonicity.* For $0\le s\le t<R$ integrate this at $w=s\xi$ over $\xi\in\mathbb T$ and use
Tonelli together with $\int_{\mathbb T}P(\rho\xi,\zeta)\,dm(\xi)=1$ for $|\zeta|=1$, $\rho<1$
(by the symmetry $|\zeta-\rho\xi|=|\xi-\rho\zeta|$ for $|\xi|=|\zeta|=1$, this is the total
mass of $P(\rho\zeta,\cdot)$):
$$\int|g(s\xi)|^pdm(\xi)\le\int|g(t\zeta)|^p\Big(\int P(s\xi/t,\zeta)\,dm(\xi)\Big)dm(\zeta)
=\int|g(t\zeta)|^p\,dm(\zeta).$$
For several variables, induct on $d$ using §3.5: freeze all variables but one and apply the
one-variable statement to each slice (slices of holomorphic functions on the sup-norm ball
are holomorphic on the one-variable disc of the same radius). This proves
`torus_mean_mono` with independent radii $s_j\le t_j$, and `torus₂_mean_mono`.

### 3.9 Hardy norm of functions holomorphic near the closed polydisc

If $f$ is holomorphic on $\|z\|_\infty<R$, $R>1$, and $p\ge1$, then
$r\mapsto\int|f(rz)|^pdm_d$ is nondecreasing on $[0,1]$ (§3.8 with $t_j=1<R$), so
$\sup_{r<1}\le\int|f|^pdm_d$; conversely Fatou and continuity give
$\int|f|^pdm_d\le\liminf_{r\to1}\int|f(rz)|^pdm_d\le\sup_{r<1}$.

### 3.10 Vanishing Hardy norm

If $\|f\|_{H^p(\mathbb D^2)}=0$ with $p>0$, then for every $r\in(0,1)$,
$\int|f(r\zeta)|^p\,dm_2=0$, so $f(r\zeta)=0$ for $m_2$-a.e. $\zeta$, hence also
$\int|f(r\zeta)|\,dm_2=0$. For $|z_1|,|z_2|<r$ apply the Poisson majorization (with $p=1$)
in each variable: $|f(z)|\le\iint P(z_1/r,\zeta_1)P(z_2/r,\zeta_2)|f(r\zeta)|\,dm_2=0$.
Since $r<1$ is arbitrary, $f\equiv0$ on $\mathbb D^2$. The polydisc version is identical
(induction on $d$).

### 3.11 Holomorphic logarithms (`exists_analytic_log`)

Let $U\subseteq E$ be open and convex, $f$ holomorphic and zero-free on $U$ ($U=\emptyset$ is
trivial). Two routes:

1. *Topological.* A nonempty convex set is contractible (`Convex.contractibleSpace`), hence
   simply connected; `Complex.exists_continuousOn_eqOn_exp_comp` gives a continuous
   $\ell$ on $U$ with $e^{\ell}=f$.
2. *Explicit.* Fix $z_0\in U$, choose $\ell_0$ with $e^{\ell_0}=f(z_0)$ and set
   $\ell(z)=\ell_0+\int_0^1\frac{Df(z_0+t(z-z_0))(z-z_0)}{f(z_0+t(z-z_0))}\,dt$.
   $\ell$ is continuous (parametric integral of a continuous integrand on a compact
   interval). For fixed $z$, $\gamma(t)=z_0+t(z-z_0)$ and
   $\Lambda(t)=\ell_0+\int_0^t(f\circ\gamma)'/(f\circ\gamma)$ satisfy
   $\frac d{dt}\big(f(\gamma(t))e^{-\Lambda(t)}\big)=0$, so $f(z)=e^{\Lambda(1)}=e^{\ell(z)}$.

*Continuity implies analyticity.* Let $z_1\in U$. On a ball $B\ni z_1$ with
$|f/f(z_1)-1|<1$, $\psi=\ell(z_1)+\log(f/f(z_1))$ (principal branch, analytic on the slit
plane) is analytic and $e^\psi=f$. Then $\ell-\psi$ is continuous with values in
$2\pi i\mathbb Z$ on the connected ball $B$, and vanishes at $z_1$; hence $\ell=\psi$ on $B$.

### 3.12 Area of univalent images (`volume_image_eq`)

`lintegral_abs_det_fderiv_eq_addHaar_image` with $s=\mathbb D$ (measurable), $f=a$
(injective on $\mathbb D$), $f'(w)=$ `fderiv ℝ a w`. For holomorphic $a$,
`fderiv ℝ a w = (deriv a w) • 1` (`HasDerivAt.complexToReal_fderiv`), the multiplication by
$c=a'(w)$, whose real determinant is $|c|^2$ (matrix $\begin{pmatrix}\Re c&-\Im c\\ \Im c&\Re c\end{pmatrix}$;
in Lean `LinearMap.det_restrictScalars` and `Algebra.norm_complex_apply`, cf. `det_smulFDeriv`
in `UpperHalfPlane/Manifold.lean`). Thus
$\operatorname{area}(a(\mathbb D))=\int_{\mathbb D}|a'|^2\,dA=\pi\int|a'|^2d\mu=\pi\|a'\|^2_{A^2}.$

### 3.13 Univalence and zeros of $a'$ (`deriv_ne_zero_of_injOn`)

Suppose $a$ is holomorphic and injective on an open $U$, $w_0\in U$ and $a'(w_0)=0$.
Injectivity excludes local constancy, so
`AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` gives
$a(w)-a(w_0)=(w-w_0)^mg(w)$ near $w_0$ with $g(w_0)\ne0$, and $m\ge2$ because $a'(w_0)=0$.
Near $w_0$, $g=h^m$ with $h$ holomorphic, $h(w_0)\ne0$ (take
$h=c\exp(\frac1m\log(g/g(w_0)))$ with $c^m=g(w_0)$). Put $k(w)=(w-w_0)h(w)$; then
$a-a(w_0)=k^m$, $k(w_0)=0$, $k'(w_0)=h(w_0)\neq0$. By the open mapping theorem
(`AnalyticAt.eventually_constant_or_nhds_le_map_nhds`), $k$ maps every neighbourhood of
$w_0$ onto a neighbourhood of $0$; pick $\varepsilon>0$ so small that $\varepsilon$ and
$\varepsilon e^{2\pi i/m}$ are values $k(v_1)$, $k(v_2)$ with $v_1,v_2\in U$. Then
$v_1\ne v_2$ (different $k$-values) but $a(v_1)=a(w_0)+\varepsilon^m=a(v_2)$, a
contradiction.

Consequently, for $a$ univalent on $\mathbb D$: off the diagonal
$a[z_1,z_2]=(a(z_1)-a(z_2))/(z_1-z_2)\ne0$, and on it $a[w,w]=a'(w)\ne0$. Conversely, if
$a(z_1)=a(z_2)$ with $z_1\ne z_2$ then $a[z_1,z_2]=0$.

## 4. Formalization notes

* The paper's "$f\in H^p$, $0<r<1$, let $r\to1^-$" arguments never need the monotonicity of
  integral means for the *inequalities*: the bound for $f_r$ plus Fatou (§3.7) suffices,
  because `hardyNormPow₂` is a supremum. Monotonicity (§3.8) is used only to identify the
  Hardy norm with a boundary integral (§3.9) and in the equality case of Theorem 3.2.
* `lintegral_dilation_le` replaces subharmonicity of $|g|^p$ in all places where the paper
  writes "let $r\to1^-$" on the Bergman side.

## 5. Revisions after review (reviews/blueprint-review-01-basic.md)

No statement was false. Infrastructure changes adopted:
* **Instances:** `isFiniteMeasure_weightedDiskMeasure`, `isFiniteMeasure_chainMeasure` (finite for
  every `k`; the zero measure for `k ≤ 1`) — needed by every Tonelli/Fubini step downstream.
* **Measurability:** `lintegral_circleMeasure`, `lintegral_torusMeasure_succ`, `lintegral_torusMeasure₂`
  now take `AEMeasurable` hypotheses (proved); new support and a.e.-measurability lemmas
  (`ae_diskMeasure_mem`, `ae_torusMeasure_norm_eq_one` (proved), `ae_torusMeasure₂_norm_eq_one`,
  `ae_torusMeasure₂_ne`, `aemeasurable_*_of_continuousOn`), positivity on open sets
  (`circleMeasure_pos_of_isOpen`, `torusMeasure_pos_of_isOpen`, `diskMeasure_prod_pos_of_isOpen`),
  permutation invariance `measurePreserving_torusMeasure_perm` (proved).
* **Fatou in `r`:** `lintegral_liminf_le'` needs measurability for *every* `r`; apply it to
  `(unitDisc.indicator g)(r w)` (`measurable_indicator_unitDisc`, proved), which agrees a.e. with
  `g(rw)` for `r ∈ (0,1)`, or use a sequence `r_n ↑ 1`.
* **eq:binom:** prove the `ℝ≥0∞` version `lintegral_enorm_rpow_weightedDiskMeasure` first, with
  `lintegral_image_eq_lintegral_abs_deriv_mul` for `t = r²` (valid for arbitrary integrands, also
  `-1 < s < 0` where `t^s` is singular), the Beta integral, then `integral_eq_lintegral_of_nonneg_ae`;
  `s = 0` gives the probability of `μ_d`. (`intervalIntegral.integral_comp_mul_deriv` needs a continuous
  integrand and fails for `s < 0`; `integral_comp_rpow` does not exist.)
* **Periodicity for lintegrals:** `setLIntegral_Ioc_circleMap` (proved, via `AddCircle.lintegral_preimage`)
  replaces the Bochner-only `Function.Periodic.intervalIntegral_add_eq`.
* **Scaling:** `lintegral_comp_ofReal_mul` (proved; `Measure.map_addHaar_smul`, `lintegral_map_equiv`).
* **Norm congruence and homogeneity:** `hardyNormPow₂_congr`, `hardyNormPow_congr`, `bergmanNormPow_congr`,
  `hardyNormPow_smul`; diagonal analyticity `analyticOnNhd_diag₂`, `analyticOnNhd_diag`.
* `norm_rpow_le_poisson` is now stated with `‖·‖ₑ ^ p` (equivalent).
* `‖f‖_{H^p(𝔻^d)} = 0 ⇒ f ≡ 0` for `d ≥ 1`: use `torus_mean_mono` with `p = 1` and independent radii,
  continuity and `torusMeasure_pos_of_isOpen` (no `d`-fold Poisson majorization needed).
* Logarithm: route 1 (`Convex.contractibleSpace` ⇒ simply connected ⇒
  `Complex.exists_continuousOn_eqOn_exp_comp`) works; analyticity of a continuous log is local
  (`‖ℓ−ψ‖ < 2π` near `z₁` forces `ℓ = ψ`).
* Univalence ⇒ `a' ≠ 0`: the points `v₁, v₂` must lie in the neighbourhood where `a − a(w₀) = k^m`;
  `HasStrictDerivAt.map_nhds_eq` may replace the open mapping theorem.

## Exact Lean declarations

<!-- lean-source: RudinDiag/Basic/Defs.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import Mathlib

/-!
# Basic definitions

Measures, spaces and operators used throughout the formalization of
*Contractivity of Rudin's diagonal restriction operator for `H^p` of the polydisc*
(`paper/rudinfinal.tex`).

All norms are encoded by their `p`-th powers as values in `ℝ≥0∞`, so that the
statements make sense without a priori finiteness assumptions.

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace RudinDiag

/-! ## Domains -/

/-- The open unit disc `𝔻 ⊆ ℂ`. -/
abbrev unitDisc : Set ℂ := ball (0 : ℂ) 1

/-- The open unit bidisc `𝔻² ⊆ ℂ × ℂ` (the product carries the sup norm). -/
abbrev bidisc : Set (ℂ × ℂ) := ball (0 : ℂ × ℂ) 1

/-- The open unit polydisc `𝔻^d ⊆ ℂ^d` (the sup-norm unit ball of `Fin d → ℂ`). -/
abbrev polydisc (d : ℕ) : Set (Fin d → ℂ) := ball (0 : Fin d → ℂ) 1

/-! ## Measures -/

/-- The normalized Lebesgue measure `m` on the unit circle `𝕋`, as a measure on `ℂ`. -/
def circleMeasure : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Ioc (0 : ℝ) (2 * π))).map (circleMap 0 1)

/-- The normalized area measure `μ` on the unit disc, as a measure on `ℂ`. -/
def diskMeasure : Measure ℂ :=
  (ENNReal.ofReal π)⁻¹ • volume.restrict unitDisc

/-- The weight `(k-1)(1-|w|²)^(k-2)` of the probability measure `μ_k` (for `k ≥ 2`). -/
def diskWeight (k : ℕ) (w : ℂ) : ℝ :=
  ((k : ℝ) - 1) * (1 - ‖w‖ ^ 2) ^ (k - 2)

/-- The probability measure `dμ_k(w) = (k-1)(1-|w|²)^(k-2) dμ(w)` on `𝔻`, `k ≥ 2`.
For `k = 2` this is `μ`. -/
def weightedDiskMeasure (k : ℕ) : Measure ℂ :=
  diskMeasure.withDensity fun w => ENNReal.ofReal (diskWeight k w)

/-- The measures `ν_k` of the restriction chain: `ν_1 = m` (circle) and `ν_k = μ_k` for
`k ≥ 2`. -/
def chainMeasure (k : ℕ) : Measure ℂ :=
  if k = 1 then circleMeasure else weightedDiskMeasure k

/-- The product measure `m_d = m × ⋯ × m` on the torus `𝕋^d ⊆ ℂ^d`. -/
def torusMeasure (d : ℕ) : Measure (Fin d → ℂ) :=
  Measure.pi fun _ => circleMeasure

/-- The product measure `m₂ = m × m` on `𝕋² ⊆ ℂ × ℂ`. -/
def torusMeasure₂ : Measure (ℂ × ℂ) :=
  circleMeasure.prod circleMeasure

/-! ## Hardy and Bergman spaces (via `p`-th powers of norms) -/

/-- `‖f‖^p_{H^p(𝔻²)} = sup_{0<r<1} ∫_{𝕋²} |f(r z)|^p dm₂(z)`. -/
def hardyNormPow₂ (p : ℝ) (f : ℂ × ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure₂

/-- `‖f‖^p_{H^p(𝔻^d)} = sup_{0<r<1} ∫_{𝕋^d} |f(r z)|^p dm_d(z)`. -/
def hardyNormPow (d : ℕ) (p : ℝ) (f : (Fin d → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure d

/-- `‖g‖^p_{A^p_k(𝔻)} = ∫_𝔻 |g|^p dμ_k`; for `k = 2` this is the Bergman space `A^p(𝔻)`. -/
def bergmanNormPow (k : ℕ) (p : ℝ) (g : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ‖g w‖ₑ ^ p ∂weightedDiskMeasure k

/-! ## Diagonal restriction and divided differences -/

/-- Rudin's diagonal restriction `Df(w) = f(w,w)`. -/
def diag₂ (f : ℂ × ℂ → ℂ) (w : ℂ) : ℂ := f (w, w)

/-- The diagonal restriction `D_d f(w) = f(w,…,w)`. -/
def diag {d : ℕ} (f : (Fin d → ℂ) → ℂ) (w : ℂ) : ℂ := f fun _ => w

/-- The first divided difference `a[z₁,z₂] = (a(z₁)-a(z₂))/(z₁-z₂)`, extended by
`a'(z₁)` on the diagonal. -/
def divDiff₂ (a : ℂ → ℂ) (z : ℂ × ℂ) : ℂ := dslope a z.2 z.1

/-- The divided difference of order `d-1` (`eq:dd`):
`a[z₁,…,z_d] = (2πi)⁻¹ ∮_{|w|=ρ} a(w) / ∏ⱼ (w - zⱼ) dw` with `ρ = (1+‖z‖_∞)/2`. -/
def divDiff {d : ℕ} (a : ℂ → ℂ) (z : Fin d → ℂ) : ℂ :=
  (2 * π * I)⁻¹ • ∮ w in C(0, (1 + ‖z‖) / 2), a w / ∏ j, (w - z j)

/-- The operator `D* g(z) = ∫₀¹ g((1-t)z₁ + t z₂) dt` (`eq:adjoint`). -/
def diagAdjoint (g : ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, g ((1 - t) * z.1 + t * z.2)

/-! ## Kernels -/

/-- The Poisson kernel `P(w,ζ) = (1-|w|²)/|ζ-w|²`. -/
def poisson (w ζ : ℂ) : ℝ := (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2

/-- The Green function of the disc `G(z₁,z₂) = log |(z₁-z₂)/(1-z₁ z̄₂)|`. -/
def greenFn (z₁ z₂ : ℂ) : ℝ := Real.log ‖(z₁ - z₂) / (1 - z₁ * conj z₂)‖

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Basic/Measures.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Basic properties of the measures `m`, `μ`, `μ_k`, `ν_k`, `m_d`

Probability, support, the link with Mathlib's `Real.circleAverage`, polar coordinates for
`μ`, rotation invariance of `m`, the splitting `m_{n+1} = m × m_n`, and the moment formula
`(eq:binom)`.

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real

namespace RudinDiag

instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  sorry

instance isProbabilityMeasure_diskMeasure : IsProbabilityMeasure diskMeasure := by
  sorry

theorem isProbabilityMeasure_weightedDiskMeasure {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (weightedDiskMeasure k) := by
  sorry

theorem isProbabilityMeasure_chainMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (chainMeasure k) := by
  sorry

instance isFiniteMeasure_weightedDiskMeasure (k : ℕ) :
    IsFiniteMeasure (weightedDiskMeasure k) := by
  refine isFiniteMeasure_withDensity ?_
  have hae : ∀ᵐ w ∂diskMeasure, ENNReal.ofReal (diskWeight k w) ≤ ENNReal.ofReal k := by
    have : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc := by
      rw [diskMeasure]
      exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)
    filter_upwards [this] with w hw
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖w‖ < 1 := by simpa using hw
    have h0 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 : (1 - ‖w‖ ^ 2) ^ (k - 2) ≤ 1 := pow_le_one₀ h0 (by nlinarith [norm_nonneg w])
    have h3 : 0 ≤ (1 - ‖w‖ ^ 2) ^ (k - 2) := pow_nonneg h0 _
    unfold diskWeight
    rcases Nat.lt_or_ge k 1 with hk | hk
    · interval_cases k; simp
    · have : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      nlinarith
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hae)
  simp

instance isFiniteMeasure_chainMeasure (k : ℕ) : IsFiniteMeasure (chainMeasure k) := by
  unfold chainMeasure; split_ifs <;> infer_instance

instance isProbabilityMeasure_torusMeasure (d : ℕ) : IsProbabilityMeasure (torusMeasure d) := by
  sorry

instance isProbabilityMeasure_torusMeasure₂ : IsProbabilityMeasure torusMeasure₂ := by
  sorry

theorem weightedDiskMeasure_two : weightedDiskMeasure 2 = diskMeasure := by
  sorry

theorem chainMeasure_one : chainMeasure 1 = circleMeasure := by
  simp [chainMeasure]

theorem chainMeasure_of_two_le {k : ℕ} (hk : 2 ≤ k) : chainMeasure k = weightedDiskMeasure k := by
  rw [chainMeasure, if_neg (by omega)]

/-- `m` is concentrated on the unit circle. -/
theorem ae_circleMeasure_norm_eq_one : ∀ᵐ ζ ∂circleMeasure, ‖ζ‖ = 1 := by
  sorry

/-- `μ_k` is concentrated on the open unit disc. -/
theorem ae_weightedDiskMeasure_mem {k : ℕ} : ∀ᵐ w ∂weightedDiskMeasure k, w ∈ unitDisc := by
  sorry

theorem ae_diskMeasure_mem : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc := by
  sorry

/-- `m_d` is concentrated on the torus `𝕋^d`. -/
theorem ae_torusMeasure_norm_eq_one (d : ℕ) : ∀ᵐ z ∂torusMeasure d, ∀ j, ‖z j‖ = 1 := by
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => circleMeasure) (i := j))
    ae_circleMeasure_norm_eq_one

theorem ae_torusMeasure₂_norm_eq_one : ∀ᵐ z ∂torusMeasure₂, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 := by
  sorry

/-- The diagonal of `𝕋²` is `m₂`-null (`m` has no atoms). -/
theorem ae_torusMeasure₂_ne : ∀ᵐ z ∂torusMeasure₂, z.1 ≠ z.2 := by
  sorry

/-- A function continuous on an open neighbourhood of the torus is `m_d`-a.e. measurable. -/
theorem aemeasurable_torusMeasure_of_continuousOn {d : ℕ} {F : (Fin d → ℂ) → ℝ≥0∞}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hT : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) → z ∈ U)
    (hF : ContinuousOn F U) : AEMeasurable F (torusMeasure d) := by
  have h := hF.aemeasurable (μ := torusMeasure d) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    ((ae_torusMeasure_norm_eq_one d).mono fun z hz => hT z hz)] at h

theorem aemeasurable_torusMeasure₂_of_continuousOn {F : ℂ × ℂ → ℝ≥0∞} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hT : ∀ z : ℂ × ℂ, ‖z.1‖ = 1 → ‖z.2‖ = 1 → z ∈ U) (hF : ContinuousOn F U) :
    AEMeasurable F torusMeasure₂ := by
  sorry

theorem aemeasurable_circleMeasure_of_continuousOn {F : ℂ → ℝ≥0∞} {U : Set ℂ} (hU : IsOpen U)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U) (hF : ContinuousOn F U) : AEMeasurable F circleMeasure := by
  sorry

theorem aemeasurable_weightedDiskMeasure_of_continuousOn {k : ℕ} {F : ℂ → ℝ≥0∞}
    (hF : ContinuousOn F unitDisc) : AEMeasurable F (weightedDiskMeasure k) := by
  sorry

/-- `m` charges every nonempty relatively open arc: positivity on open sets meeting `𝕋`. -/
theorem circleMeasure_pos_of_isOpen {U : Set ℂ} (hU : IsOpen U) (hne : ∃ z ∈ U, ‖z‖ = 1) :
    0 < circleMeasure U := by
  sorry

/-- `m_d` charges every open set meeting `𝕋^d`. -/
theorem torusMeasure_pos_of_isOpen {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hne : ∃ z ∈ U, ∀ j, ‖z j‖ = 1) : 0 < torusMeasure d U := by
  sorry

/-- `μ ⊗ μ` charges every nonempty open subset of the bidisc. -/
theorem diskMeasure_prod_pos_of_isOpen {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hsub : U ⊆ bidisc)
    (hne : U.Nonempty) : 0 < (diskMeasure.prod diskMeasure) U := by
  sorry

/-- Base-point independence of the circle parametrization. -/
theorem setLIntegral_Ioc_circleMap (F : ℂ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ θ in Ioc t (t + 2 * π), F (circleMap 0 1 θ) =
      ∫⁻ θ in Ioc 0 (2 * π), F (circleMap 0 1 θ) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun θ => F (circleMap 0 1 θ)) (2 * π) :=
    fun θ => by simp [periodic_circleMap 0 1 θ]
  have h1 := AddCircle.lintegral_preimage (2 * π) t hper.lift
  have h2 := AddCircle.lintegral_preimage (2 * π) 0 hper.lift
  simp only [zero_add] at h2
  simp only [Function.Periodic.lift_coe] at h1 h2
  rw [h1, h2]

/-- Scaling of Lebesgue measure on `ℂ`. -/
theorem lintegral_comp_ofReal_mul {F : ℂ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    ∫⁻ w, F ((r : ℂ) * w) = ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ v, F v := by
  have h := Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne'
  rw [Complex.finrank_real_complex] at h
  have := lintegral_map_equiv F (MeasurableEquiv.smul₀ r hr.ne' : ℂ ≃ᵐ ℂ) (μ := volume)
  have e : (⇑(MeasurableEquiv.smul₀ r hr.ne' : ℂ ≃ᵐ ℂ)) = fun x : ℂ => r • x := by
    funext x; simp
  rw [e, h, lintegral_smul_measure] at this
  simp only [Complex.real_smul] at this
  rw [← this, abs_of_pos (by positivity), smul_eq_mul]

/-- Integrals against `m` are Mathlib circle averages. -/
theorem integral_circleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → E} (hf : AEStronglyMeasurable f circleMeasure) :
    ∫ ζ, f ζ ∂circleMeasure = Real.circleAverage f 0 1 := by
  sorry

theorem lintegral_circleMeasure {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f circleMeasure) :
    ∫⁻ ζ, f ζ ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), f (circleMap 0 1 θ) := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  rw [lintegral_smul_measure, lintegral_map' ((aemeasurable_smul_measure_iff hc).1 hf)
    (continuous_circleMap 0 1).aemeasurable, smul_eq_mul]

/-- Rotation invariance of `m`. -/
theorem circleMeasure_map_mul {c : ℂ} (hc : ‖c‖ = 1) :
    circleMeasure.map (fun ζ => c * ζ) = circleMeasure := by
  sorry

/-- Polar coordinates for `μ`: `∫_𝔻 f dμ = ∫₀¹ 2r ∫_𝕋 f(rζ) dm(ζ) dr`. -/
theorem lintegral_diskMeasure_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂diskMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ∫⁻ ζ, f (r * ζ) ∂circleMeasure := by
  sorry

theorem lintegral_weightedDiskMeasure {k : ℕ} (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f w ∂weightedDiskMeasure k =
      ∫⁻ w, ENNReal.ofReal (diskWeight k w) * f w ∂diskMeasure := by
  sorry

/-- The splitting `m_{n+1} ≅ m × m_n` along `Fin.cons`. -/
theorem lintegral_torusMeasure_succ {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℝ≥0∞}
    (hf : AEMeasurable f (torusMeasure (n + 1))) :
    ∫⁻ z, f z ∂torusMeasure (n + 1) =
      ∫⁻ ζ, ∫⁻ w, f (Fin.cons w ζ) ∂circleMeasure ∂torusMeasure n := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => circleMeasure) 0
  have e' := e.symm
  unfold torusMeasure at hf ⊢
  rw [← e'.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hf' : AEMeasurable (fun x => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm x))
      (circleMeasure.prod (Measure.pi fun _ : Fin n => circleMeasure)) :=
    hf.comp_quasiMeasurePreserving e'.quasiMeasurePreserving
  rw [lintegral_prod_symm _ hf']
  congr 1; ext ζ; congr 1; ext w
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl

theorem lintegral_torusMeasure₂ {f : ℂ × ℂ → ℝ≥0∞} (hf : AEMeasurable f torusMeasure₂) :
    ∫⁻ z, f z ∂torusMeasure₂ = ∫⁻ ζ, ∫⁻ w, f (w, ζ) ∂circleMeasure ∂circleMeasure :=
  lintegral_prod_symm _ hf

/-- Permutations of the coordinates preserve `m_d`. -/
theorem measurePreserving_torusMeasure_perm (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun z : Fin d → ℂ => z ∘ σ) (torusMeasure d) (torusMeasure d) := by
  have h := measurePreserving_arrowCongr' (fun _ : Fin d => circleMeasure)
    (fun _ : Fin d => circleMeasure) σ.symm (MeasurableEquiv.refl ℂ)
    (fun _ => MeasurePreserving.id _)
  unfold torusMeasure
  convert h using 1
  ext z i
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

/-- `(eq:binom)` in `ℝ≥0∞` form; the case `s = 0` gives that `μ_d` is a probability measure. -/
theorem lintegral_enorm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫⁻ w, ‖w‖ₑ ^ (2 * s) ∂weightedDiskMeasure d =
      ENNReal.ofReal (Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s)) := by
  sorry

/-- **(eq:binom)**: `∫_𝔻 |w|^{2s} dμ_d = Γ(d)Γ(1+s)/Γ(d+s)` for `s > -1`, `d ≥ 2`. -/
theorem integral_norm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫ w, ‖w‖ ^ (2 * s) ∂weightedDiskMeasure d =
      Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s) := by
  sorry

/-- The case `s = n` of `(eq:binom)`: `∫_𝔻 |w|^{2n} dμ_d = 1 / binom(n+d-1, n)`. -/
theorem integral_norm_pow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫ w, ‖w‖ ^ (2 * n) ∂weightedDiskMeasure d = 1 / ((n + d - 1).choose n : ℝ) := by
  sorry

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Basic/HardyBergman.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Measures

/-!
# Hardy and Bergman norms: dilations, Fatou, Poisson majorization

* `lintegral_dilation_le` — `∫|g(rw)|^p dμ_k ≤ r⁻² ∫|g|^p dμ_k` (no subharmonicity needed);
* `tendsto_bergman_dilation` — `∫|g(rw)|^p dμ_k → ‖g‖^p_{A^p_k}` as `r → 1⁻` (Fatou + the
  previous bound);
* `torus_mean_mono` — integral means `∫_{𝕋^d} |f(s∘ζ)|^p dm_d` are nondecreasing in each
  radius, for `p ≥ 1` (Poisson majorization via Mathlib's Poisson formula and Jensen);
* `hardyNormPow₂_eq_lintegral` — for `f` holomorphic near the closed bidisc the Hardy norm is
  the boundary integral;
* `eqOn_zero_of_hardyNormPow₂_eq_zero` — `‖f‖_{H^p} = 0 ⇒ f ≡ 0`.

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real

namespace RudinDiag

theorem lintegral_le_hardyNormPow₂ {p : ℝ} (f : ℂ × ℂ → ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure₂ ≤ hardyNormPow₂ p f :=
  le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) => ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure₂) r hr

theorem lintegral_le_hardyNormPow {d : ℕ} {p : ℝ} (f : (Fin d → ℂ) → ℂ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure d ≤ hardyNormPow d p f :=
  le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) => ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure d) r hr

/-- The norms only see values in the (poly)disc. -/
theorem hardyNormPow₂_congr {p : ℝ} {f g : ℂ × ℂ → ℂ} (h : Set.EqOn f g bidisc) :
    hardyNormPow₂ p f = hardyNormPow₂ p g := by
  sorry

theorem hardyNormPow_congr {d : ℕ} {p : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (h : Set.EqOn f g (polydisc d)) : hardyNormPow d p f = hardyNormPow d p g := by
  sorry

theorem bergmanNormPow_congr {k : ℕ} {p : ℝ} {g₁ g₂ : ℂ → ℂ} (h : Set.EqOn g₁ g₂ unitDisc) :
    bergmanNormPow k p g₁ = bergmanNormPow k p g₂ := by
  sorry

/-- Homogeneity of the Hardy norm. -/
theorem hardyNormPow_smul {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (c : ℂ) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => c * f z) = ‖c‖ₑ ^ p * hardyNormPow d p f := by
  sorry

/-- The diagonal restriction of a holomorphic function is holomorphic. -/
theorem analyticOnNhd_diag₂ {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (diag₂ f) unitDisc := by
  sorry

theorem analyticOnNhd_diag {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    AnalyticOnNhd ℂ (diag f) unitDisc := by
  sorry

/-- A measurable extension used for Fatou's lemma in `r`. -/
theorem measurable_indicator_unitDisc {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) :
    Measurable (unitDisc.indicator g) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const measurableSet_ball

/-- Dilation bound for the weighted Bergman integrals. -/
theorem lintegral_dilation_le {k : ℕ} (hk : 2 ≤ k) (g : ℂ → ℂ) {p r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k ≤
      (ENNReal.ofReal (r ^ 2))⁻¹ * bergmanNormPow k p g := by
  sorry

/-- Fatou's lemma for dilations of a function continuous on the disc. -/
theorem bergmanNormPow_le_liminf {k : ℕ} {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) {p : ℝ}
    (hp : 0 < p) :
    bergmanNormPow k p g ≤
      liminf (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1) := by
  sorry

theorem tendsto_bergman_dilation {k : ℕ} (hk : 2 ≤ k) {g : ℂ → ℂ}
    (hg : ContinuousOn g unitDisc) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1)
      (𝓝 (bergmanNormPow k p g)) := by
  sorry

/-- Poisson majorization on a disc: for `g` holomorphic near the closed disc of radius `t`
and `p ≥ 1`, `|g(w)|^p ≤ ∫_𝕋 P(w/t, ζ) |g(tζ)|^p dm(ζ)` for `|w| < t`. -/
theorem norm_rpow_le_poisson {g : ℂ → ℂ} {t R : ℝ} (ht : 0 < t) (htR : t < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {w : ℂ} (hw : ‖w‖ < t) :
    ‖g w‖ₑ ^ p ≤
      ∫⁻ ζ, ENNReal.ofReal (poisson (w / t) ζ) * ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  sorry

/-- Integral means over the circle are nondecreasing in the radius (`p ≥ 1`). -/
theorem circle_mean_mono {g : ℂ → ℂ} {R : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < R) :
    ∫⁻ ζ, ‖g (s * ζ)‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ ζ, ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  sorry

/-- Torus means are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus_mean_mono {d : ℕ} {f : (Fin d → ℂ) → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {s t : Fin d → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hst : ∀ j, s j ≤ t j) (ht : ∀ j, t j < R) :
    ∫⁻ ζ, ‖f (fun j => (s j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d ≤
      ∫⁻ ζ, ‖f (fun j => (t j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d := by
  sorry

/-- Torus means on `𝕋²` are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus₂_mean_mono {f : ℂ × ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (ht₁ : t₁ < R) (ht₂ : t₂ < R) :
    ∫⁻ z, ‖f ((s₁ : ℂ) * z.1, (s₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ ≤
      ∫⁻ z, ‖f ((t₁ : ℂ) * z.1, (t₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

/-- For `f` holomorphic near the closed bidisc, `‖f‖^p_{H^p} = ∫_{𝕋²} |f|^p dm₂` (`p ≥ 1`). -/
theorem hardyNormPow₂_eq_lintegral {f : ℂ × ℂ → ℂ} (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R))
    {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow₂ p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

theorem hardyNormPow_eq_lintegral {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow d p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure d := by
  sorry

/-- `‖f‖_{H^p(𝔻²)} = 0` forces `f ≡ 0` on the bidisc. -/
theorem eqOn_zero_of_hardyNormPow₂_eq_zero {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    {p : ℝ} (hp : 0 < p) (h : hardyNormPow₂ p f = 0) : Set.EqOn f 0 bidisc := by
  sorry

theorem eqOn_zero_of_hardyNormPow_eq_zero {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : ℝ} (hp : 0 < p) (h : hardyNormPow d p f = 0) :
    Set.EqOn f 0 (polydisc d) := by
  sorry

/-- Transport between `ℂ × ℂ` and `Fin 2 → ℂ`. -/
theorem hardyNormPow_fin_two (p : ℝ) (f : ℂ × ℂ → ℂ) :
    hardyNormPow 2 p (fun z => f (z 0, z 1)) = hardyNormPow₂ p f := by
  sorry

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Basic/HolLog.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Holomorphic logarithms on convex domains

A nonvanishing holomorphic function on a convex open subset of a complex normed space has a
holomorphic logarithm.  Mathlib provides a *continuous* logarithm on simply connected sets
(`Complex.exists_continuousOn_eqOn_exp_comp`); a continuous logarithm of a holomorphic
function is automatically holomorphic, because locally it differs from `log ∘ (f / f(z₀))`
by a constant in `2πiℤ`.  This is used to define `f^{p/2}` for zero-free extremals.

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open Complex Set Filter Topology

namespace RudinDiag

theorem exists_analytic_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (h0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ ℓ : E → ℂ, AnalyticOnNhd ℂ ℓ U ∧ ∀ z ∈ U, exp (ℓ z) = f z := by
  sorry

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Basic/Area.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Area of the image of a univalent function

For `a` holomorphic and injective on `𝔻`, `area(a(𝔻)) = ∫_𝔻 |a'|² dA = π ‖a'‖²_{A²(𝔻)}`.
In particular `a(𝔻)` has finite area if and only if `a' ∈ A²(𝔻)`.  We also show that the
divided difference of a univalent function has no zeros (so that `(a[z₁,z₂])^{2/p}` has an
analytic branch).

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal Real

namespace RudinDiag

/-- The area formula for univalent holomorphic maps of the disc. -/
theorem volume_image_eq {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) :
    volume (a '' unitDisc) = ENNReal.ofReal π * bergmanNormPow 2 2 (deriv a) := by
  sorry

/-- The derivative of a univalent holomorphic function does not vanish. -/
theorem deriv_ne_zero_of_injOn {a : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (ha : AnalyticOnNhd ℂ a U) (hinj : InjOn a U) {w : ℂ} (hw : w ∈ U) : deriv a w ≠ 0 := by
  sorry

/-- The divided difference of a univalent function has no zeros in the bidisc. -/
theorem divDiff₂_ne_zero_of_injOn {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) {z : ℂ × ℂ} (hz : z ∈ bidisc) : divDiff₂ a z ≠ 0 := by
  sorry

/-- Conversely, if the divided difference has no zeros, then `a` is univalent. -/
theorem injOn_of_divDiff₂_ne_zero {a : ℂ → ℂ} (h : ∀ z ∈ bidisc, divDiff₂ a z ≠ 0) :
    InjOn a unitDisc := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
