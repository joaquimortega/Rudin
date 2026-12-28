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
module

public import Mathlib

/-!
# Basic definitions

Measures, spaces and operators used throughout the formalization of
*Contractivity of Rudin's diagonal restriction operator for `H^p` of the polydisc*
(`paper/rudinfinal.tex`).

All norms are encoded by their `p`-th powers as values in `ℝ≥0∞`, so that the
statements make sense without a priori finiteness assumptions.

Blueprint: `blueprint/modules/01-basic.md`.
-/

@[expose] public noncomputable section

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
module

public import RudinDiag.Basic.Defs

/-!
# Basic properties of the measures `m`, `μ`, `μ_k`, `ν_k`, `m_d`

Probability, support, the link with Mathlib's `Real.circleAverage`, polar coordinates for
`μ`, rotation invariance of `m`, the splitting `m_{n+1} = m × m_n`, and the moment formula
`(eq:binom)`.

Blueprint: `blueprint/modules/01-basic.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real

namespace RudinDiag

instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  constructor
  rw [circleMeasure, smul_apply, Measure.map_apply (continuous_circleMap 0 1).measurable
    MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

instance isProbabilityMeasure_diskMeasure : IsProbabilityMeasure diskMeasure := by
  constructor
  rw [diskMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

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
  unfold torusMeasure; infer_instance

instance isProbabilityMeasure_torusMeasure₂ : IsProbabilityMeasure torusMeasure₂ := by
  unfold torusMeasure₂; infer_instance

theorem weightedDiskMeasure_two : weightedDiskMeasure 2 = diskMeasure := by
  have : (fun w => ENNReal.ofReal (diskWeight 2 w)) = 1 := by
    funext w; norm_num [diskWeight]
  rw [weightedDiskMeasure, this, withDensity_one]

theorem chainMeasure_one : chainMeasure 1 = circleMeasure := by
  simp [chainMeasure]

theorem chainMeasure_of_two_le {k : ℕ} (hk : 2 ≤ k) : chainMeasure k = weightedDiskMeasure k := by
  rw [chainMeasure, ite_eq_right (by omega)]

/-- `m` is concentrated on the unit circle. -/
theorem ae_circleMeasure_norm_eq_one : ∀ᵐ ζ ∂circleMeasure, ‖ζ‖ = 1 := by
  rw [circleMeasure]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (continuous_circleMap 0 1).aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Eventually.of_forall fun θ => by simp

/-- `m` has no atoms. -/
instance nullSingletonClass_circleMeasure : NullSingletonClass circleMeasure := by
  constructor
  intro x
  rw [circleMeasure, smul_apply, Measure.map_apply (continuous_circleMap 0 1).measurable
    (measurableSet_singleton x), Measure.restrict_apply' measurableSet_Ioc, smul_eq_mul]
  have : (circleMap 0 1 ⁻¹' {x} ∩ Ioc 0 (2 * π)).Subsingleton := by
    intro a ha b hb
    have hinj := injOn_circleMap_of_abs_sub_le (c := 0) one_ne_zero
      (a := 0) (b := 2 * π) (by simp [abs_of_pos Real.pi_pos])
    have hle : (0 : ℝ) ≤ 2 * π := by positivity
    refine hinj ?_ ?_ (ha.1.trans hb.1.symm)
    · rw [Set.uIoc_of_le hle]; exact ha.2
    · rw [Set.uIoc_of_le hle]; exact hb.2
  simp [this.measure_zero]

/-- `μ_k` is concentrated on the open unit disc. -/
theorem ae_weightedDiskMeasure_mem {k : ℕ} : ∀ᵐ w ∂weightedDiskMeasure k, w ∈ unitDisc := by
  rw [weightedDiskMeasure]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [diskMeasure]
  exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)

theorem ae_diskMeasure_mem : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc := by
  rw [diskMeasure]
  exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)

/-- `m_d` is concentrated on the torus `𝕋^d`. -/
theorem ae_torusMeasure_norm_eq_one (d : ℕ) : ∀ᵐ z ∂torusMeasure d, ∀ j, ‖z j‖ = 1 := by
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => circleMeasure) (i := j))
    ae_circleMeasure_norm_eq_one

theorem ae_torusMeasure₂_norm_eq_one : ∀ᵐ z ∂torusMeasure₂, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := circleMeasure)
    (ν := circleMeasure)).ae ae_circleMeasure_norm_eq_one
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := circleMeasure)
    (ν := circleMeasure)).ae ae_circleMeasure_norm_eq_one
  exact h1.and h2

/-- The diagonal of `𝕋²` is `m₂`-null (`m` has no atoms). -/
theorem ae_torusMeasure₂_ne : ∀ᵐ z ∂torusMeasure₂, z.1 ≠ z.2 := by
  have hs : MeasurableSet {z : ℂ × ℂ | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [torusMeasure₂, Measure.measure_prod_null hs]
  refine Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {z : ℂ × ℂ | z.1 = z.2} = {x} := by
    ext y; simp [eq_comm]
  simp [this]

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
  have h := hF.aemeasurable (μ := torusMeasure₂) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_torusMeasure₂_norm_eq_one.mono fun z hz => hT z hz.1 hz.2)] at h

theorem aemeasurable_circleMeasure_of_continuousOn {F : ℂ → ℝ≥0∞} {U : Set ℂ} (hU : IsOpen U)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U) (hF : ContinuousOn F U) : AEMeasurable F circleMeasure := by
  have h := hF.aemeasurable (μ := circleMeasure) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_circleMeasure_norm_eq_one.mono fun z hz => hT z hz)] at h

theorem aemeasurable_weightedDiskMeasure_of_continuousOn {k : ℕ} {F : ℂ → ℝ≥0∞}
    (hF : ContinuousOn F unitDisc) : AEMeasurable F (weightedDiskMeasure k) := by
  have h := hF.aemeasurable (μ := weightedDiskMeasure k) isOpen_ball.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ae_weightedDiskMeasure_mem] at h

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
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  have hf' := hf.mono_ac (Measure.absolutelyContinuous_smul hc)
  rw [integral_smul_measure, integral_map (continuous_circleMap 0 1).aemeasurable hf',
    Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]

theorem lintegral_circleMeasure {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f circleMeasure) :
    ∫⁻ ζ, f ζ ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), f (circleMap 0 1 θ) := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  rw [lintegral_smul_measure, lintegral_map' ((aemeasurable_smul_measure_iff hc).1 hf)
    (continuous_circleMap 0 1).aemeasurable, smul_eq_mul]

/-- `m` charges every nonempty relatively open arc: positivity on open sets meeting `𝕋`. -/
theorem circleMeasure_pos_of_isOpen {U : Set ℂ} (hU : IsOpen U) (hne : ∃ z ∈ U, ‖z‖ = 1) :
    0 < circleMeasure U := by
  obtain ⟨z, hzU, hz⟩ := hne
  set α := arg z
  have hzα : circleMap 0 1 α = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    simpa [circleMap] using this
  have hmeas : Measurable (U.indicator (1 : ℂ → ℝ≥0∞)) :=
    measurable_one.indicator hU.measurableSet
  rw [← lintegral_indicator_one hU.measurableSet, lintegral_circleMeasure hmeas.aemeasurable,
    ← setLIntegral_Ioc_circleMap _ (α - π)]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ne_of_gt ?_)
  set V := circleMap 0 1 ⁻¹' U ∩ Ioo (α - π) (α + π)
  have hpre : MeasurableSet (circleMap 0 1 ⁻¹' U) :=
    (hU.preimage (continuous_circleMap 0 1)).measurableSet
  have hV : IsOpen V := (hU.preimage (continuous_circleMap 0 1)).inter isOpen_Ioo
  have hαV : α ∈ V := ⟨by simpa [hzα] using hzU, by constructor <;> linarith [Real.pi_pos]⟩
  have hsub : V ⊆ circleMap 0 1 ⁻¹' U ∩ Ioc (α - π) (α - π + 2 * π) := by
    rintro θ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by linarith⟩
  calc 0 < volume V := hV.measure_pos volume ⟨α, hαV⟩
    _ ≤ volume (circleMap 0 1 ⁻¹' U ∩ Ioc (α - π) (α - π + 2 * π)) := measure_mono hsub
    _ = ∫⁻ θ in Ioc (α - π) (α - π + 2 * π), U.indicator 1 (circleMap 0 1 θ) := by
      have : (fun θ => U.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ)) =
          (circleMap 0 1 ⁻¹' U).indicator 1 := by
        funext θ; exact (Set.indicator_comp_right (circleMap 0 1) (x := θ)).symm
      rw [this, lintegral_indicator_one hpre, Measure.restrict_apply hpre]

/-- `m_d` charges every open set meeting `𝕋^d`. -/
theorem torusMeasure_pos_of_isOpen {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hne : ∃ z ∈ U, ∀ j, ‖z j‖ = 1) : 0 < torusMeasure d U := by
  obtain ⟨z, hzU, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hzU
  have hpi : (Set.univ.pi fun j => ball (z j) ε) ⊆ U := by
    rw [← ball_pi z hε]; exact hball
  refine lt_of_lt_of_le ?_ (measure_mono hpi)
  rw [torusMeasure, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  exact (circleMeasure_pos_of_isOpen isOpen_ball ⟨z j, mem_ball_self hε, hz j⟩).ne'

/-- `μ ⊗ μ` charges every nonempty open subset of the bidisc. -/
theorem diskMeasure_prod_pos_of_isOpen {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hsub : U ⊆ bidisc)
    (hne : U.Nonempty) : 0 < (diskMeasure.prod diskMeasure) U := by
  obtain ⟨⟨z₁, z₂⟩, hzU⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hzU
  have hz := hsub hzU
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  rw [← ball_prod_same] at hball
  refine lt_of_lt_of_le ?_ (measure_mono hball)
  rw [Measure.prod_prod]
  have key : ∀ w ∈ unitDisc, 0 < diskMeasure (ball w ε) := by
    intro w hw
    rw [diskMeasure, smul_apply, Measure.restrict_apply measurableSet_ball, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ne_of_gt ?_)
    exact (isOpen_ball.inter isOpen_ball).measure_pos volume ⟨w, mem_ball_self hε, hw⟩
  exact ENNReal.mul_pos (key z₁ (mem_ball_zero_iff.2 hz.1)).ne'
    (key z₂ (mem_ball_zero_iff.2 hz.2)).ne'

/-- Rotation invariance of `m`. -/
theorem circleMeasure_map_mul {c : ℂ} (hc : ‖c‖ = 1) :
    circleMeasure.map (fun ζ => c * ζ) = circleMeasure := by
  set α := arg c
  have hcα : c = circleMap 0 1 α := by
    have := Complex.norm_mul_exp_arg_mul_I c
    rw [hc] at this
    simpa [circleMap] using this.symm
  have hmul : Measurable fun ζ : ℂ => c * ζ := measurable_const_mul c
  ext s hs
  rw [Measure.map_apply hmul hs, ← lintegral_indicator_one (hmul hs), ← lintegral_indicator_one hs,
    lintegral_circleMeasure ((measurable_one.indicator (hmul hs)).aemeasurable),
    lintegral_circleMeasure ((measurable_one.indicator hs).aemeasurable)]
  congr 1
  have h1 : ∀ θ, ((fun ζ => c * ζ) ⁻¹' s).indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ) =
      s.indicator 1 (circleMap 0 1 (θ + α)) := by
    intro θ
    have : c * circleMap 0 1 θ = circleMap 0 1 (θ + α) := by
      rw [hcα]
      simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [← this]
    exact Set.indicator_comp_right (fun ζ => c * ζ) (g := (1 : ℂ → ℝ≥0∞)) (x := circleMap 0 1 θ)
  have h2 : ∫⁻ θ in Ioc 0 (2 * π), s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 (θ + α)) =
      ∫⁻ θ in Ioc α (α + 2 * π), s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ) := by
    have := (measurePreserving_add_right volume α).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight α) (fun θ => s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 1 θ))
      (Ioc α (α + 2 * π))
    rw [Set.preimage_add_const_Ioc] at this
    simpa using this
  simp_rw [h1]
  rw [h2, setLIntegral_Ioc_circleMap]

/-- Mathlib's inverse polar coordinates in terms of `circleMap`. -/
private theorem polarCoord_symm_eq_mul_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 * circleMap 0 1 p.2 := by
  simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Polar coordinates for `μ`: `∫_𝔻 f dμ = ∫₀¹ 2r ∫_𝕋 f(rζ) dm(ζ) dr`. -/
theorem lintegral_diskMeasure_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂diskMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ∫⁻ ζ, f (r * ζ) ∂circleMeasure := by
  set H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 • unitDisc.indicator f
    (Complex.polarCoord.symm p)
  have hsymm : ⇑Complex.polarCoord.symm = fun p : ℝ × ℝ => (p.1 : ℂ) * circleMap 0 1 p.2 :=
    funext polarCoord_symm_eq_mul_circleMap
  have hH : Measurable H := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    refine (hf.indicator measurableSet_ball).comp ?_
    rw [hsymm]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * circleMap 0 1 p.2).measurable
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (hx.2.trans_le hx')
  have hnorm : ∀ p : ℝ × ℝ, ‖Complex.polarCoord.symm p‖ = |p.1| := fun p => by
    rw [polarCoord_symm_eq_mul_circleMap]; simp
  have hzero : ∫⁻ x in Ici (1 : ℝ), ∫⁻ y in Ioo (-π) π, H (x, y) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_).trans lintegral_zero
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    have : Complex.polarCoord.symm (x, y) ∉ unitDisc := by
      rw [mem_ball_zero_iff, hnorm, not_lt]
      exact hx.trans (le_abs_self x)
    simp only [H]
    rw [Set.indicator_of_notMem this, smul_zero]
  have hc : (ENNReal.ofReal π)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp [Real.pi_pos])
  rw [diskMeasure, lintegral_smul_measure, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable,
    ← Set.Ioo_union_Ici_eq_Ioi zero_lt_one, lintegral_union measurableSet_Ici hdisj, hzero,
    add_zero, smul_eq_mul, ← lintegral_const_mul' _ _ hc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hmeas : Measurable fun ζ : ℂ => f (r * ζ) := hf.comp (measurable_const_mul _)
  have h1 : ∫⁻ y in Ioo (-π) π, H (r, y) =
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have : Complex.polarCoord.symm (r, y) ∈ unitDisc := by
      rw [mem_ball_zero_iff, hnorm, abs_of_pos hr.1]; exact hr.2
    simp only [H]
    rw [Set.indicator_of_mem this, polarCoord_symm_eq_mul_circleMap, smul_eq_mul]
  have h2 : ∫⁻ ζ, f (r * ζ) ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ) := by
    have hcirc := setLIntegral_Ioc_circleMap (fun z => f (r * z)) (-π)
    rw [show -π + 2 * π = π by ring] at hcirc
    rw [lintegral_circleMeasure hmeas.aemeasurable, ← hcirc, setLIntegral_congr Ioo_ae_eq_Ioc]
  rw [h1, h2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.ofReal_ne_top)]
  have h22 : ENNReal.ofReal 2 * (ENNReal.ofReal 2)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ))
      = (ENNReal.ofReal 2 * (ENNReal.ofReal 2)⁻¹) * ((ENNReal.ofReal π)⁻¹ *
          (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ))) := by
        rw [h22, one_mul]
    _ = _ := by ring


theorem lintegral_weightedDiskMeasure {k : ℕ} (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f w ∂weightedDiskMeasure k =
      ∫⁻ w, ENNReal.ofReal (diskWeight k w) * f w ∂diskMeasure := by
  have hmeas : Measurable fun w => ENNReal.ofReal (diskWeight k w) :=
    ENNReal.measurable_ofReal.comp (by unfold diskWeight; fun_prop)
  rw [weightedDiskMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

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
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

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

/-- The Beta integral `∫₀¹ t^s (1-t)^n dt = Γ(s+1)Γ(n+1)/Γ(s+n+2)` in `ℝ≥0∞` form. -/
private theorem lintegral_beta {s : ℝ} (hs : -1 < s) (n : ℕ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ s * (1 - t) ^ n) =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (n + 1) / Real.Gamma (s + n + 2)) := by
  have hα : 0 < s + 1 := by linarith
  have hβ : (0 : ℝ) < n + 1 := by positivity
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  rw [ProbabilityTheory.lintegral_betaPDF] at h
  have hB := ProbabilityTheory.beta_pos hα hβ
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1) *
      t ^ (s + 1 - 1) * (1 - t) ^ ((n : ℝ) + 1 - 1)) =
      ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)) *
        ENNReal.ofReal (t ^ s * (1 - t) ^ n) := by
    intro t ht
    rw [← ENNReal.ofReal_mul (by positivity), add_sub_cancel_right, add_sub_cancel_right,
      Real.rpow_natCast, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top] at h
  have hB' : ProbabilityTheory.beta (s + 1) (n + 1) =
      Real.Gamma (s + 1) * Real.Gamma (n + 1) / Real.Gamma (s + n + 2) := by
    rw [ProbabilityTheory.beta]; congr 2; ring
  have hc0 : ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)) ≠ 0 := by simp [hB]
  rw [← hB']
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ s * (1 - t) ^ n)
      = (ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)))⁻¹ *
          (ENNReal.ofReal (1 / ProbabilityTheory.beta (s + 1) (n + 1)) *
            ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ s * (1 - t) ^ n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h, mul_one, one_div, ENNReal.ofReal_inv_of_pos hB, inv_inv]

/-- `(eq:binom)` in `ℝ≥0∞` form; the case `s = 0` gives that `μ_d` is a probability measure. -/
theorem lintegral_enorm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫⁻ w, ‖w‖ₑ ^ (2 * s) ∂weightedDiskMeasure d =
      ENNReal.ofReal (Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s)) := by
  have hd1 : (1 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((d - 1) * (t ^ s * (1 - t) ^ (d - 2)))
  have hmeasF : Measurable fun w : ℂ => ENNReal.ofReal (diskWeight d w) * ‖w‖ₑ ^ (2 * s) :=
    (ENNReal.measurable_ofReal.comp (by unfold diskWeight; fun_prop)).mul
      (measurable_eNorm.pow_const _)
  rw [lintegral_weightedDiskMeasure, lintegral_diskMeasure_polar hmeasF]
  have h1 : ∀ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ∫⁻ ζ, ENNReal.ofReal
      (diskWeight d (r * ζ)) * ‖(r : ℂ) * ζ‖ₑ ^ (2 * s) ∂circleMeasure =
        ENNReal.ofReal |2 * r| * g (r ^ 2) := by
    intro r hr
    have hae : ∀ᵐ ζ ∂circleMeasure, ENNReal.ofReal (diskWeight d (r * ζ)) *
        ‖(r : ℂ) * ζ‖ₑ ^ (2 * s) = g (r ^ 2) := by
      filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
      have hn : ‖(r : ℂ) * ζ‖ = r := by
        rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have hw : 0 ≤ diskWeight d (r * ζ) := by
        rw [diskWeight, hn]
        have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        positivity
      rw [← ofReal_norm, hn, ENNReal.ofReal_rpow_of_pos hr.1, ← ENNReal.ofReal_mul hw,
        diskWeight, hn]
      simp only [g]
      congr 1
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]
      push_cast
      ring
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one,
      abs_of_pos (by linarith [hr.1] : (0 : ℝ) < 2 * r)]
  rw [setLIntegral_congr_fun measurableSet_Ioo h1]
  have himg : (fun r : ℝ => r ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨pow_pos hr.1 2, by nlinarith [hr.1, hr.2]⟩
    · intro ht
      refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.2 ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩
      rw [Real.sqrt_lt' one_pos]; simpa using ht.2
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioo 0 1) := fun a ha b hb h =>
    (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 h
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ => by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  rw [← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj g, himg]
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, g t = ENNReal.ofReal (d - 1) *
      ENNReal.ofReal (t ^ s * (1 - t) ^ (d - 2)) := fun t _ =>
    ENNReal.ofReal_mul (by linarith)
  rw [setLIntegral_congr_fun measurableSet_Ioo hg, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_beta hs, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  have hcast : ((d - 2 : ℕ) : ℝ) = d - 2 := by
    rw [Nat.cast_sub hd]; norm_num
  rw [hcast, show (d : ℝ) - 2 + 1 = d - 1 by ring, show s + (d - 2) + 2 = d + s by ring,
    show 1 + s = s + 1 by ring]
  have hG : Real.Gamma d = (d - 1) * Real.Gamma (d - 1) := by
    rw [← Real.Gamma_add_one (by linarith)]; ring_nf
  rw [hG]
  ring

theorem isProbabilityMeasure_weightedDiskMeasure {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (weightedDiskMeasure k) := by
  constructor
  have h := lintegral_enorm_rpow_weightedDiskMeasure hk (s := 0) (by norm_num)
  simp only [mul_zero, ENNReal.rpow_zero, lintegral_one, add_zero] at h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [h, Real.Gamma_one, mul_one, div_self (Real.Gamma_pos_of_pos hk0).ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_chainMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (chainMeasure k) := by
  rcases eq_or_lt_of_le hk with h | h
  · subst h; rw [chainMeasure_one]; infer_instance
  · rw [chainMeasure_of_two_le h]; exact isProbabilityMeasure_weightedDiskMeasure h

/-- **(eq:binom)**: `∫_𝔻 |w|^{2s} dμ_d = Γ(d)Γ(1+s)/Γ(d+s)` for `s > -1`, `d ≥ 2`. -/
theorem integral_norm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫ w, ‖w‖ ^ (2 * s) ∂weightedDiskMeasure d =
      Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpos : 0 ≤ Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s) :=
    (div_pos (mul_pos (Real.Gamma_pos_of_pos hd0) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))).le
  have hdisk : ∀ᵐ w ∂diskMeasure, w ≠ 0 := by
    rw [diskMeasure]
    exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_of_ae (Measure.ae_ne volume 0))
  have hae0 : ∀ᵐ w ∂weightedDiskMeasure d, w ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le hdisk
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => by positivity)
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable]
  have : ∫⁻ w, ENNReal.ofReal (‖w‖ ^ (2 * s)) ∂weightedDiskMeasure d =
      ∫⁻ w, ‖w‖ₑ ^ (2 * s) ∂weightedDiskMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae0] with w hw
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hw)]
  rw [this, lintegral_enorm_rpow_weightedDiskMeasure hd hs, ENNReal.toReal_ofReal hpos]

/-- The case `s = n` of `(eq:binom)`: `∫_𝔻 |w|^{2n} dμ_d = 1 / binom(n+d-1, n)`. -/
theorem integral_norm_pow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫ w, ‖w‖ ^ (2 * n) ∂weightedDiskMeasure d = 1 / ((n + d - 1).choose n : ℝ) := by
  have h := integral_norm_rpow_weightedDiskMeasure hd (s := n)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc : (fun w : ℂ => ‖w‖ ^ (2 * (n : ℝ))) = fun w => ‖w‖ ^ (2 * n) := by
    funext w
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  rw [hc] at h
  rw [h]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have e1 : Real.Gamma ((k + 1 : ℕ) : ℝ) = k.factorial := by
    rw [Nat.cast_succ]; exact Real.Gamma_nat_eq_factorial k
  have e2 : Real.Gamma (1 + n) = n.factorial := by
    rw [add_comm]; exact Real.Gamma_nat_eq_factorial n
  have e3 : Real.Gamma ((k + 1 : ℕ) + n) = (n + k).factorial := by
    rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
  have e4 : n + (k + 1) - 1 = n + k := by omega
  have e5 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
  rw [Nat.add_sub_cancel_left] at e5
  rw [e1, e2, e3, e4, ← e5]
  push_cast
  have : ((n + k).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n k)).ne'
  field_simp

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
module

public import RudinDiag.Basic.Measures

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

public noncomputable section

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
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [ae_torusMeasure₂_norm_eq_one] with z hz
  have hmem : r • z ∈ bidisc := by
    rw [mem_ball_zero_iff, norm_smul, Prod.norm_def, hz.1, hz.2, max_self, mul_one,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [h hmem]

theorem hardyNormPow_congr {d : ℕ} {p : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (h : Set.EqOn f g (polydisc d)) : hardyNormPow d p f = hardyNormPow d p g := by
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [ae_torusMeasure_norm_eq_one d] with z hz
  have hz1 : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hz j).le
  have hmem : r • z ∈ polydisc d := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
    calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz1 hr.1.le
      _ < 1 := by rw [mul_one]; exact hr.2
  rw [h hmem]

theorem bergmanNormPow_congr {k : ℕ} {p : ℝ} {g₁ g₂ : ℂ → ℂ} (h : Set.EqOn g₁ g₂ unitDisc) :
    bergmanNormPow k p g₁ = bergmanNormPow k p g₂ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_weightedDiskMeasure_mem] with w hw
  rw [h hw]

/-- Homogeneity of the Hardy norm. -/
theorem hardyNormPow_smul {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (c : ℂ) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => c * f z) = ‖c‖ₑ ^ p * hardyNormPow d p f := by
  have hne : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top
  simp_rw [hardyNormPow, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp,
    lintegral_const_mul' _ _ hne, ENNReal.mul_iSup]

/-- The diagonal restriction of a holomorphic function is holomorphic. -/
theorem analyticOnNhd_diag₂ {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (diag₂ f) unitDisc := by
  intro w hw
  have hmem : (w, w) ∈ bidisc := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [Prod.norm_def, max_self]; exact hw
  exact (hf _ hmem).comp (f := fun x : ℂ => (x, x)) (analyticAt_id.prod analyticAt_id)

theorem analyticOnNhd_diag {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    AnalyticOnNhd ℂ (diag f) unitDisc := by
  intro w hw
  have hmem : (fun _ : Fin d => w) ∈ polydisc d := by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (pi_norm_const_le w).trans_lt hw
  exact (hf _ hmem).comp (f := fun x : ℂ => fun _ : Fin d => x)
    (AnalyticAt.pi fun _ => analyticAt_id)

/-- A measurable extension used for Fatou's lemma in `r`. -/
theorem measurable_indicator_unitDisc {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) :
    Measurable (unitDisc.indicator g) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const measurableSet_ball

/-- The weight `W_k(v/r) ≤ W_k(v)` for `|v| < r ≤ 1`. -/
private theorem diskWeight_inv_mul_le {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {v : ℂ} (hv : ‖v‖ < r) : diskWeight k ((r : ℂ)⁻¹ * v) ≤ diskWeight k v := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn : ‖(r : ℂ)⁻¹ * v‖ = ‖v‖ / r := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, inv_mul_eq_div]
  have h1 : ‖v‖ / r < 1 := (div_lt_one hr0).2 hv
  have h2 : ‖v‖ ≤ ‖v‖ / r := le_div_self (norm_nonneg v) hr0 hr1
  have h0 : 0 ≤ ‖v‖ / r := div_nonneg (norm_nonneg v) hr0.le
  unfold diskWeight
  rw [hn]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hk1
  · nlinarith
  · nlinarith [norm_nonneg v]

/-- Dilation bound for the weighted Bergman integrals. -/
theorem lintegral_dilation_le {k : ℕ} (hk : 2 ≤ k) (g : ℂ → ℂ) {p r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k ≤
      (ENNReal.ofReal (r ^ 2))⁻¹ * bergmanNormPow k p g := by
  set F : ℂ → ℝ≥0∞ := fun v => ‖g v‖ₑ ^ p
  set W : ℂ → ℝ≥0∞ := fun v => ENNReal.ofReal (diskWeight k v)
  set H : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r).indicator fun v => W ((r : ℂ)⁻¹ * v) * F v
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hH : ∀ w, H ((r : ℂ) * w) = unitDisc.indicator (fun w => W w * F ((r : ℂ) * w)) w := by
    intro w
    have hiff : (r : ℂ) * w ∈ ball (0 : ℂ) r ↔ w ∈ unitDisc := by
      simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      constructor
      · intro h; nlinarith [norm_nonneg w]
      · intro h; nlinarith [norm_nonneg w]
    simp only [H]
    by_cases hw : w ∈ unitDisc
    · rw [Set.indicator_of_mem (hiff.2 hw), Set.indicator_of_mem hw, ← mul_assoc,
        inv_mul_cancel₀ hr', one_mul]
    · rw [Set.indicator_of_notMem (mt hiff.1 hw), Set.indicator_of_notMem hw]
  have hle : ∀ v, H v ≤ unitDisc.indicator (fun v => W v * F v) v := by
    intro v
    simp only [H]
    by_cases hv : v ∈ ball (0 : ℂ) r
    · have hv1 : v ∈ unitDisc := ball_subset_ball hr1 hv
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv1]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact diskWeight_inv_mul_le hk hr0 hr1 (mem_ball_zero_iff.1 hv)
    · rw [Set.indicator_of_notMem hv]; exact bot_le
  calc ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k
      = (ENNReal.ofReal π)⁻¹ * ∫⁻ w, H ((r : ℂ) * w) := by
        rw [lintegral_weightedDiskMeasure, diskMeasure, lintegral_smul_measure, smul_eq_mul,
          ← lintegral_indicator measurableSet_ball]
        simp_rw [hH]
        rfl
    _ = (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ v, H v) := by
        rw [lintegral_comp_ofReal_mul hr0]
    _ ≤ (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (r ^ 2)⁻¹ *
          ∫⁻ v, unitDisc.indicator (fun v => W v * F v) v) := by
        gcongr with v
        exact hle v
    _ = (ENNReal.ofReal (r ^ 2))⁻¹ * bergmanNormPow k p g := by
        rw [bergmanNormPow, lintegral_weightedDiskMeasure, diskMeasure, lintegral_smul_measure,
          smul_eq_mul, lintegral_indicator measurableSet_ball,
          ENNReal.ofReal_inv_of_pos (by positivity)]
        ring

private theorem ofReal_mul_mem_unitDisc {r : ℝ} (hr : |r| ≤ 1) {w : ℂ} (hw : w ∈ unitDisc) :
    (r : ℂ) * w ∈ unitDisc := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |r| * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg w)
    _ < 1 := by rw [one_mul]; exact hw

private theorem eventually_mem_Ioo_nhdsLT_one : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT zero_lt_one

private theorem abs_le_one_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : |r| ≤ 1 := by
  rw [abs_of_pos hr.1]; exact hr.2.le

/-- Fatou's lemma for dilations of a function continuous on the disc. -/
theorem bergmanNormPow_le_liminf {k : ℕ} {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) {p : ℝ}
    (_hp : 0 < p) :
    bergmanNormPow k p g ≤
      liminf (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1) := by
  set G := unitDisc.indicator g
  have hG : Measurable G := measurable_indicator_unitDisc hg
  have hmeas : ∀ r : ℝ, AEMeasurable (fun w => ‖G (r * w)‖ₑ ^ p) (weightedDiskMeasure k) :=
    fun r => ((hG.comp (measurable_const_mul _)).eNorm.pow_const p).aemeasurable
  have hev := eventually_mem_Ioo_nhdsLT_one
  have hlim : ∀ᵐ w ∂weightedDiskMeasure k,
      liminf (fun r : ℝ => ‖G (r * w)‖ₑ ^ p) (𝓝[<] 1) = ‖g w‖ₑ ^ p := by
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    refine Tendsto.liminf_eq ?_
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) * w) (𝓝[<] 1) (𝓝 w) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_ofReal.mul continuous_const).tendsto' 1 w (by simp))
    have h2 : Tendsto (fun r : ℝ => g (r * w)) (𝓝[<] 1) (𝓝 (g w)) :=
      (hg.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp h1
    have h3 : (fun r : ℝ => ‖G (r * w)‖ₑ ^ p) =ᶠ[𝓝[<] 1] fun r => ‖g (r * w)‖ₑ ^ p := by
      filter_upwards [hev] with r hr
      simp only [G]
      rw [Set.indicator_of_mem (ofReal_mul_mem_unitDisc (abs_le_one_of_mem_Ioo hr) hw)]
    exact Tendsto.congr' h3.symm
      ((ENNReal.continuous_rpow_const.tendsto _).comp (continuous_eNorm.tendsto _ |>.comp h2))
  have hint : (fun r : ℝ => ∫⁻ w, ‖G (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) =ᶠ[𝓝[<] 1]
      fun r => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k := by
    filter_upwards [hev] with r hr
    refine lintegral_congr_ae ?_
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    simp only [G]
    rw [Set.indicator_of_mem (ofReal_mul_mem_unitDisc (abs_le_one_of_mem_Ioo hr) hw)]
  calc bergmanNormPow k p g
      = ∫⁻ w, liminf (fun r : ℝ => ‖G (r * w)‖ₑ ^ p) (𝓝[<] 1) ∂weightedDiskMeasure k :=
        (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun r : ℝ => ∫⁻ w, ‖G (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1) :=
        lintegral_liminf_le' hmeas
    _ = _ := Filter.liminf_congr hint

theorem tendsto_bergman_dilation {k : ℕ} (hk : 2 ≤ k) {g : ℂ → ℂ}
    (hg : ContinuousOn g unitDisc) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1)
      (𝓝 (bergmanNormPow k p g)) := by
  set N := bergmanNormPow k p g
  have hup : Tendsto (fun r : ℝ => (ENNReal.ofReal (r ^ 2))⁻¹ * N) (𝓝[<] 1) (𝓝 N) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2)) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto' 1 1 (by simp))
    have h2 := tendsto_inv_iff.2 h1
    rw [inv_one] at h2
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inl one_ne_zero)
  refine tendsto_of_le_liminf_of_limsup_le (bergmanNormPow_le_liminf hg hp) ?_
  calc limsup (fun r : ℝ => ∫⁻ w, ‖g (r * w)‖ₑ ^ p ∂weightedDiskMeasure k) (𝓝[<] 1)
      ≤ limsup (fun r : ℝ => (ENNReal.ofReal (r ^ 2))⁻¹ * N) (𝓝[<] 1) := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_mem_Ioo_nhdsLT_one] with r hr
        exact lintegral_dilation_le hk g hr.1 hr.2.le
    _ = N := hup.limsup_eq

/-! ### The Poisson kernel -/

/-- A function continuous on an open neighbourhood of `𝕋` is `m`-a.e. strongly measurable. -/
private theorem aestronglyMeasurable_circleMeasure_of_continuousOn {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {F : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U) (hF : ContinuousOn F U) :
    AEStronglyMeasurable F circleMeasure := by
  have h := hF.aestronglyMeasurable (μ := circleMeasure) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_circleMeasure_norm_eq_one.mono fun z hz => hT z hz)] at h

/-- Mathlib's Poisson kernel centred at `0` agrees with `poisson` on the unit circle. -/
private theorem poissonKernel_zero_eq_poisson {w ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    poissonKernel 0 w ζ = poisson w ζ := by
  simp [poissonKernel_def, poisson, hζ]

private theorem poisson_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (ζ : ℂ) : 0 ≤ poisson w ζ := by
  unfold poisson
  have : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  positivity

private theorem measurable_poisson : Measurable fun p : ℂ × ℂ => poisson p.1 p.2 := by
  unfold poisson
  fun_prop

private theorem measurable_poisson_right (w : ℂ) : Measurable (poisson w) := by
  unfold poisson
  fun_prop

private theorem continuousOn_poissonKernel_zero (w : ℂ) :
    ContinuousOn (poissonKernel 0 w) {ζ | ‖w‖ < ‖ζ‖} := by
  intro ζ hζ
  have hne : ζ - 0 - (w - 0) ≠ 0 := by
    intro h
    simp only [sub_zero, sub_eq_zero] at h
    rw [h] at hζ
    exact lt_irrefl ‖w‖ hζ
  have hnum : ContinuousAt (fun z : ℂ => ‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) ζ := by fun_prop
  have hden : ContinuousAt (fun z : ℂ => ‖z - 0 - (w - 0)‖ ^ 2) ζ := by fun_prop
  have h : poissonKernel 0 w =
      fun z => (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖z - 0 - (w - 0)‖ ^ 2 :=
    funext (poissonKernel_def 0 w)
  rw [h]
  exact (hnum.div hden (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).continuousWithinAt

/-- The Poisson kernel has total mass one. -/
private theorem integral_poisson_circleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ ζ, poisson w ζ ∂circleMeasure = 1 := by
  have h := (differentiableOn_const (c := (1 : ℂ)) (s := closure (ball (0 : ℂ) 1))).diffContOnCl
    |>.circleAverage_poissonKernel_smul (c := 0) (mem_ball_zero_iff.2 hw)
  have hmeas : AEStronglyMeasurable (poissonKernel 0 w • fun _ : ℂ => (1 : ℂ)) circleMeasure := by
    refine aestronglyMeasurable_circleMeasure_of_continuousOn (U := {ζ | ‖w‖ < ‖ζ‖})
      (isOpen_lt continuous_const continuous_norm) (fun z hz => by simpa [hz] using hw) ?_
    exact (continuousOn_poissonKernel_zero w).smul continuousOn_const
  rw [← integral_circleMeasure hmeas] at h
  simp only [Pi.smul_apply', real_smul, mul_one] at h
  rw [integral_complex_ofReal] at h
  have h' : ∫ ζ, poissonKernel 0 w ζ ∂circleMeasure = 1 := by exact_mod_cast h
  rw [← h']
  refine integral_congr_ae ?_
  filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
  exact (poissonKernel_zero_eq_poisson hζ).symm

private theorem lintegral_poisson_circleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    ∫⁻ ζ, ENNReal.ofReal (poisson w ζ) ∂circleMeasure = 1 := by
  have hint : Integrable (fun ζ => poisson w ζ) circleMeasure :=
    Integrable.of_integral_ne_zero (by rw [integral_poisson_circleMeasure hw]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ζ => poisson_nonneg hw.le ζ), integral_poisson_circleMeasure hw,
    ENNReal.ofReal_one]

/-- Poisson majorization on a disc: for `g` holomorphic near the closed disc of radius `t`
and `p ≥ 1`, `|g(w)|^p ≤ ∫_𝕋 P(w/t, ζ) |g(tζ)|^p dm(ζ)` for `|w| < t`. -/
theorem norm_rpow_le_poisson {g : ℂ → ℂ} {t R : ℝ} (ht : 0 < t) (htR : t < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {w : ℂ} (hw : ‖w‖ < t) :
    ‖g w‖ₑ ^ p ≤
      ∫⁻ ζ, ENNReal.ofReal (poisson (w / t) ζ) * ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  set w' := w / t with hw'def
  set G : ℂ → ℂ := fun v => g (t * v) with hGdef
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hw' : ‖w'‖ < 1 := by
    rw [hw'def, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (div_lt_one ht).2 hw
  have hRt : 1 < R / t := (one_lt_div ht).2 htR
  have hmaps : MapsTo (fun v : ℂ => (t : ℂ) * v) (ball 0 (R / t)) (ball 0 R) := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    calc t * ‖v‖ < t * (R / t) := mul_lt_mul_of_pos_left hv ht
      _ = R := by field_simp
  have hGd : DifferentiableOn ℂ G (ball 0 (R / t)) :=
    hg.differentiableOn.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmaps
  have hdiff : DiffContOnCl ℂ G (ball 0 1) := by
    refine (hGd.mono ?_).diffContOnCl
    rw [closure_ball 0 one_ne_zero]
    exact closedBall_subset_ball hRt
  have hP := hdiff.circleAverage_poissonKernel_smul (mem_ball_zero_iff.2 hw')
  have hGw : G w' = g w := by
    simp only [hGdef, hw'def]
    rw [mul_div_cancel₀ _ ht']
  set U : Set ℂ := {ζ | ‖w'‖ < ‖ζ‖} ∩ ball 0 (R / t)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hT : ∀ z : ℂ, ‖z‖ = 1 → z ∈ U := fun z hz =>
    ⟨by simpa [hz] using hw', by rw [mem_ball_zero_iff, hz]; exact hRt⟩
  have hGcont : ContinuousOn G U := hGd.continuousOn.mono inter_subset_right
  have hmeasP : AEStronglyMeasurable (poissonKernel 0 w' • G) circleMeasure :=
    aestronglyMeasurable_circleMeasure_of_continuousOn hU hT
      (((continuousOn_poissonKernel_zero w').mono inter_subset_left).smul hGcont)
  rw [← integral_circleMeasure hmeasP, hGw] at hP
  set ρ : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal (poisson w' ζ)
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_poisson_right w')
  have hρfin : ∀ᵐ ζ ∂circleMeasure, ρ ζ < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  set ν := circleMeasure.withDensity ρ
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_poisson_circleMeasure hw'⟩
  have hGν : AEStronglyMeasurable G ν :=
    (aestronglyMeasurable_circleMeasure_of_continuousOn hU hT hGcont).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have h1 : ‖g w‖ₑ ≤ ∫⁻ ζ, ‖G ζ‖ₑ ∂ν := by
    rw [← hP, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ hρfin]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
    rw [Pi.smul_apply', eNorm_smul, poissonKernel_zero_eq_poisson hζ,
      Real.eNorm_of_nonneg (poisson_nonneg hw'.le ζ)]
    rfl
  have hp0 : p ≠ 0 := by positivity
  have h2 : ∫⁻ ζ, ‖G ζ‖ₑ ∂ν ≤ (∫⁻ ζ, ‖G ζ‖ₑ ^ p ∂ν) ^ p⁻¹ := by
    have := eLpNorm_le_eLpNorm_of_exponent_le (f := G) (μ := ν) (p := 1) (q := ENNReal.ofReal p)
      (by simpa using hp)
    rwa [eLpNorm_one_eq_lintegral_eNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simp; linarith) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith),
      one_div] at this
  calc ‖g w‖ₑ ^ p ≤ ((∫⁻ ζ, ‖G ζ‖ₑ ^ p ∂ν) ^ p⁻¹) ^ p :=
        ENNReal.rpow_le_rpow (h1.trans h2) (by linarith)
    _ = ∫⁻ ζ, ‖G ζ‖ₑ ^ p ∂ν := ENNReal.rpow_inv_rpow hp0 _
    _ = _ := lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ hρfin _

/-! ### Monotonicity of circle means -/

/-- Symmetry of the Poisson kernel on `𝕋 × 𝕋`. -/
private theorem poisson_ofReal_mul_comm {ξ ζ : ℂ} (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) (ρ : ℝ) :
    poisson (ρ * ξ) ζ = poisson (ρ * ζ) ξ := by
  unfold poisson
  have h1 : ‖(ρ : ℂ) * ξ‖ = ‖(ρ : ℂ) * ζ‖ := by simp [hξ, hζ]
  have hξ' : ξ.re * ξ.re + ξ.im * ξ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hξ, one_pow]
  have hζ' : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  have h2 : ‖ζ - ρ * ξ‖ ^ 2 = ‖ξ - ρ * ζ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_zero]
    linear_combination (1 - ρ ^ 2) * (hζ' - hξ')
  rw [h1, h2]

/-- `∫_𝕋 P(ρξ, ζ) dm(ξ) = 1` for `ζ ∈ 𝕋`, `0 ≤ ρ < 1`. -/
private theorem lintegral_poisson_dilation_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : ∫⁻ ξ, ENNReal.ofReal (poisson (ρ * ξ) ζ) ∂circleMeasure = 1 := by
  have : ∀ᵐ ξ ∂circleMeasure,
      ENNReal.ofReal (poisson (ρ * ξ) ζ) = ENNReal.ofReal (poisson (ρ * ζ) ξ) := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    rw [poisson_ofReal_mul_comm hξ hζ]
  rw [lintegral_congr_ae this]
  exact lintegral_poisson_circleMeasure (by simp [hζ, abs_of_nonneg hρ0, hρ1])

private theorem continuousOn_comp_ofReal_mul {E : Type*} [TopologicalSpace E] {g : ℂ → E} {R t : ℝ}
    (ht : 0 ≤ t) (hg : ContinuousOn g (ball 0 R)) :
    ContinuousOn (fun ζ : ℂ => g (t * ζ)) {ζ : ℂ | t * ‖ζ‖ < R} := by
  refine hg.comp (continuousOn_const.mul continuousOn_id) fun ζ hζ => ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact hζ

private theorem isOpen_setOf_mul_norm_lt (t R : ℝ) : IsOpen {ζ : ℂ | t * ‖ζ‖ < R} :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

private theorem aemeasurable_circle_dilation {g : ℂ → ℂ} {R t : ℝ} (ht : 0 ≤ t) (htR : t < R)
    (hg : ContinuousOn g (ball 0 R)) (p : ℝ) :
    AEMeasurable (fun ζ : ℂ => ‖g (t * ζ)‖ₑ ^ p) circleMeasure :=
  aemeasurable_circleMeasure_of_continuousOn (isOpen_setOf_mul_norm_lt t R)
    (fun z hz => by simpa [hz] using htR)
    (ENNReal.continuous_rpow_const.comp_continuousOn
      (continuousOn_comp_ofReal_mul ht hg).eNorm)

/-- Integral means over the circle are nondecreasing in the radius (`p ≥ 1`). -/
theorem circle_mean_mono {g : ℂ → ℂ} {R : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < R) :
    ∫⁻ ζ, ‖g (s * ζ)‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ ζ, ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
  rcases eq_or_lt_of_le hst with rfl | hst'
  · exact le_rfl
  have ht0 : 0 < t := hs.trans_lt hst'
  have hGm := aemeasurable_circle_dilation ht0.le ht hg.continuousOn p
  set K : ℂ → ℂ → ℝ≥0∞ := fun ξ ζ =>
    ENNReal.ofReal (poisson (s * ξ / t) ζ) * ‖g (t * ζ)‖ₑ ^ p
  have hK : AEMeasurable (Function.uncurry K) (circleMeasure.prod circleMeasure) := by
    have h1 : Measurable fun x : ℂ × ℂ => ENNReal.ofReal (poisson (s * x.1 / t) x.2) := by
      unfold poisson; fun_prop
    exact h1.aemeasurable.mul (hGm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  calc ∫⁻ ξ, ‖g (s * ξ)‖ₑ ^ p ∂circleMeasure
      ≤ ∫⁻ ξ, ∫⁻ ζ, K ξ ζ ∂circleMeasure ∂circleMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
        refine norm_rpow_le_poisson ht0 ht hg hp ?_
        rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
        exact hst'
    _ = ∫⁻ ζ, ∫⁻ ξ, K ξ ζ ∂circleMeasure ∂circleMeasure := lintegral_lintegral_swap hK
    _ = ∫⁻ ζ, ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
        have hmeas : Measurable fun ξ : ℂ => ENNReal.ofReal (poisson (s * ξ / t) ζ) := by
          unfold poisson; fun_prop
        have e : ∀ ξ : ℂ, (s : ℂ) * ξ / t = ((s / t : ℝ) : ℂ) * ξ := by
          intro ξ; push_cast; ring
        have h1 : ∫⁻ ξ, ENNReal.ofReal (poisson (s * ξ / t) ζ) ∂circleMeasure = 1 := by
          simp_rw [e]
          exact lintegral_poisson_dilation_eq_one hζ (div_nonneg hs ht0.le)
            ((div_lt_one ht0).2 hst')
        simp only [K]
        rw [lintegral_mul_const _ hmeas, h1, one_mul]

/-! ### Monotonicity of torus means -/

/-- A function continuous on an open set of full measure is a.e.-measurable. -/
private theorem aemeasurable_of_continuousOn_of_ae {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {F : X → ℝ≥0∞} {U : Set X}
    (hU : IsOpen U) (hae : ∀ᵐ x ∂μ, x ∈ U) (hF : ContinuousOn F U) : AEMeasurable F μ := by
  have h := hF.aemeasurable (μ := μ) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h

private theorem norm_finCons_lt {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} {b : Fin n → ℂ} (ha : ‖a‖ < R)
    (hb : ‖b‖ < R) : ‖(Fin.cons a b : Fin (n + 1) → ℂ)‖ < R := by
  refine (pi_norm_lt_iff hR).2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using ha
  · simpa using (norm_le_pi_norm b i).trans_lt hb

private theorem analyticAt_finCons_left {n : ℕ} (b : Fin n → ℂ) (v : ℂ) :
    AnalyticAt ℂ (fun v : ℂ => (Fin.cons v b : Fin (n + 1) → ℂ)) v := by
  refine AnalyticAt.pi (f := fun j (v : ℂ) => (Fin.cons v b : Fin (n + 1) → ℂ) j) fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact analyticAt_id
  · simp only [Fin.cons_succ]; exact analyticAt_const

private theorem analyticAt_finCons_right {n : ℕ} (a : ℂ) (b : Fin n → ℂ) :
    AnalyticAt ℂ (fun b : Fin n → ℂ => (Fin.cons a b : Fin (n + 1) → ℂ)) b := by
  refine AnalyticAt.pi (f := fun j (b : Fin n → ℂ) => (Fin.cons a b : Fin (n + 1) → ℂ) j)
    fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact analyticAt_const
  · simp only [Fin.cons_succ]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt b

private theorem norm_ofReal_mul_lt_of_torus {d : ℕ} {R : ℝ} (hR : 0 < R) {s : Fin d → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hsR : ∀ j, s j < R) {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ‖fun j => (s j : ℂ) * z j‖ < R := by
  refine (pi_norm_lt_iff hR).2 fun j => ?_
  rw [norm_mul, hz j, mul_one, Complex.norm_real, Real.norm_of_nonneg (hs j)]
  exact hsR j

private theorem aemeasurable_torus_dilation {d : ℕ} {f : (Fin d → ℂ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (ball 0 R)) {s : Fin d → ℝ} (hs : ∀ j, 0 ≤ s j) (hsR : ∀ j, s j < R)
    (p : ℝ) : AEMeasurable (fun z => ‖f (fun j => (s j : ℂ) * z j)‖ₑ ^ p) (torusMeasure d) := by
  have hc : Continuous fun z : Fin d → ℂ => fun j => (s j : ℂ) * z j := by fun_prop
  have hF : ContinuousOn (fun z : Fin d → ℂ => ‖f (fun j => (s j : ℂ) * z j)‖ₑ ^ p)
      ((fun z : Fin d → ℂ => fun j => (s j : ℂ) * z j) ⁻¹' ball 0 R) :=
    ENNReal.continuous_rpow_const.comp_continuousOn
      (hf.comp hc.continuousOn fun z hz => hz).eNorm
  exact aemeasurable_torusMeasure_of_continuousOn
    ((isOpen_ball (x := (0 : Fin d → ℂ)) (ε := R)).preimage hc)
    (fun z hz => mem_ball_zero_iff.2 (norm_ofReal_mul_lt_of_torus hR hs hsR hz)) hF

private theorem ofReal_mul_finCons {n : ℕ} (s : Fin (n + 1) → ℝ) (w : ℂ) (ζ : Fin n → ℂ) :
    (fun j => (s j : ℂ) * (Fin.cons w ζ : Fin (n + 1) → ℂ) j) =
      Fin.cons ((s 0 : ℂ) * w) (fun j => (s j.succ : ℂ) * ζ j) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- Torus means are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus_mean_mono {d : ℕ} {f : (Fin d → ℂ) → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) {s t : Fin d → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hst : ∀ j, s j ≤ t j) (ht : ∀ j, t j < R) :
    ∫⁻ ζ, ‖f (fun j => (s j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d ≤
      ∫⁻ ζ, ‖f (fun j => (t j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure d := by
  induction d with
  | zero =>
    have : ∀ ζ : Fin 0 → ℂ, (fun j => (s j : ℂ) * ζ j) = fun j => (t j : ℂ) * ζ j :=
      fun ζ => funext fun j => j.elim0
    simp only [this, le_refl]
  | succ n ih =>
    have hR : 0 < R := (hs 0).trans_lt ((hst 0).trans_lt (ht 0))
    have htn : ∀ j, 0 ≤ t j := fun j => (hs j).trans (hst j)
    set s' : Fin n → ℝ := fun j => s j.succ
    set t' : Fin n → ℝ := fun j => t j.succ
    -- the integrand after splitting off the first variable
    set F : ℝ → (Fin n → ℝ) → (Fin n → ℂ) → ℂ → ℝ≥0∞ := fun a b ζ w =>
      ‖f (Fin.cons ((a : ℂ) * w) (fun j => (b j : ℂ) * ζ j))‖ₑ ^ p
    have hsplit : ∀ u : Fin (n + 1) → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j < R) →
        ∫⁻ ζ, ‖f (fun j => (u j : ℂ) * ζ j)‖ₑ ^ p ∂torusMeasure (n + 1) =
          ∫⁻ ζ, ∫⁻ w, F (u 0) (fun j => u j.succ) ζ w ∂circleMeasure ∂torusMeasure n := by
      intro u hu huR
      rw [lintegral_torusMeasure_succ
        (aemeasurable_torus_dilation hR hf.continuousOn hu huR p)]
      simp only [F, ofReal_mul_finCons]
    -- joint measurability on `𝕋^n × 𝕋`
    have hjoint : ∀ (a : ℝ) (b : Fin n → ℝ), 0 ≤ a → a < R → (∀ j, 0 ≤ b j) → (∀ j, b j < R) →
        AEMeasurable (Function.uncurry (F a b)) ((torusMeasure n).prod circleMeasure) := by
      intro a b ha haR hb hbR
      have hc : Continuous fun x : (Fin n → ℂ) × ℂ =>
          (Fin.cons ((a : ℂ) * x.2) (fun j => (b j : ℂ) * x.1 j) : Fin (n + 1) → ℂ) := by
        refine continuous_pi fun j => ?_
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero]; fun_prop
        · simp only [Fin.cons_succ]; fun_prop
      refine aemeasurable_of_continuousOn_of_ae ((isOpen_ball (x := 0) (ε := R)).preimage hc)
        ?_ (ENNReal.continuous_rpow_const.comp_continuousOn
          (hf.continuousOn.comp hc.continuousOn fun x hx => hx).eNorm)
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := torusMeasure n)
        (ν := circleMeasure)).ae (ae_torusMeasure_norm_eq_one n)
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := torusMeasure n)
        (ν := circleMeasure)).ae ae_circleMeasure_norm_eq_one
      filter_upwards [h1, h2] with x hx1 hx2
      refine mem_ball_zero_iff.2 (norm_finCons_lt hR ?_ (norm_ofReal_mul_lt_of_torus hR hb hbR hx1))
      rw [norm_mul, hx2, mul_one, Complex.norm_real, Real.norm_of_nonneg ha]
      exact haR
    rw [hsplit s hs fun j => (hst j).trans_lt (ht j), hsplit t htn ht]
    calc ∫⁻ ζ, ∫⁻ w, F (s 0) s' ζ w ∂circleMeasure ∂torusMeasure n
        ≤ ∫⁻ ζ, ∫⁻ w, F (t 0) s' ζ w ∂circleMeasure ∂torusMeasure n := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_torusMeasure_norm_eq_one n] with ζ hζ
          have hb : ‖fun j => (s' j : ℂ) * ζ j‖ < R :=
            norm_ofReal_mul_lt_of_torus hR (fun j => hs _) (fun j => (hst _).trans_lt (ht _)) hζ
          have hg : AnalyticOnNhd ℂ (fun v => f (Fin.cons v (fun j => (s' j : ℂ) * ζ j)))
              (ball 0 R) := fun v hv =>
            (hf _ (mem_ball_zero_iff.2 (norm_finCons_lt hR (mem_ball_zero_iff.1 hv) hb))).comp
              (f := fun v : ℂ => (Fin.cons v (fun j => (s' j : ℂ) * ζ j) : Fin (n + 1) → ℂ))
              (analyticAt_finCons_left _ v)
          exact circle_mean_mono hg hp (hs 0) (hst 0) (ht 0)
      _ = ∫⁻ w, ∫⁻ ζ, F (t 0) s' ζ w ∂torusMeasure n ∂circleMeasure :=
          lintegral_lintegral_swap (hjoint _ _ (htn 0) (ht 0) (fun j => hs _)
            (fun j => (hst _).trans_lt (ht _)))
      _ ≤ ∫⁻ w, ∫⁻ ζ, F (t 0) t' ζ w ∂torusMeasure n ∂circleMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_circleMeasure_norm_eq_one] with w hw
          have ha : ‖(t 0 : ℂ) * w‖ < R := by
            rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (htn 0)]
            exact ht 0
          have hg : AnalyticOnNhd ℂ (fun z : Fin n → ℂ => f (Fin.cons ((t 0 : ℂ) * w) z))
              (ball 0 R) := fun z hz =>
            (hf _ (mem_ball_zero_iff.2 (norm_finCons_lt hR ha (mem_ball_zero_iff.1 hz)))).comp
              (analyticAt_finCons_right _ z)
          exact ih hg (fun j => hs _) (fun j => hst _) (fun j => ht _)
      _ = ∫⁻ ζ, ∫⁻ w, F (t 0) t' ζ w ∂circleMeasure ∂torusMeasure n :=
          (lintegral_lintegral_swap (hjoint _ _ (htn 0) (ht 0) (fun j => htn _)
            (fun j => ht _))).symm

/-- Transport between `ℂ × ℂ` and `Fin 2 → ℂ`. -/
theorem hardyNormPow_fin_two (p : ℝ) (f : ℂ × ℂ → ℂ) :
    hardyNormPow 2 p (fun z => f (z 0, z 1)) = hardyNormPow₂ p f := by
  unfold hardyNormPow hardyNormPow₂ torusMeasure torusMeasure₂
  congr! 3 with r hr
  have := (measurePreserving_finTwoArrow circleMeasure).lintegral_comp_emb
    (MeasurableEquiv.finTwoArrow).measurableEmbedding (fun z => ‖f (r • z)‖ₑ ^ p)
  rw [← this]
  rfl

/-- Transport of integrals between `𝕋²` in `ℂ × ℂ` and in `Fin 2 → ℂ`. -/
private theorem lintegral_torusMeasure₂_eq (H : ℂ × ℂ → ℝ≥0∞) :
    ∫⁻ z, H z ∂torusMeasure₂ = ∫⁻ z, H (z 0, z 1) ∂torusMeasure 2 := by
  unfold torusMeasure torusMeasure₂
  rw [← (measurePreserving_finTwoArrow circleMeasure).lintegral_comp_emb
    (MeasurableEquiv.finTwoArrow).measurableEmbedding H]
  rfl

private theorem analyticOnNhd_comp_finTwo {f : ℂ × ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) :
    AnalyticOnNhd ℂ (fun z : Fin 2 → ℂ => f (z 0, z 1)) (ball 0 R) := by
  intro z hz
  have hmem : (z 0, z 1) ∈ ball (0 : ℂ × ℂ) R := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [Prod.norm_def]
    exact max_lt ((norm_le_pi_norm z 0).trans_lt hz) ((norm_le_pi_norm z 1).trans_lt hz)
  exact (hf _ hmem).comp (f := fun z : Fin 2 → ℂ => (z 0, z 1))
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt z).prod
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt z))

/-- Torus means on `𝕋²` are nondecreasing in each radius separately (`p ≥ 1`). -/
theorem torus₂_mean_mono {f : ℂ × ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ}
    (hp : 1 ≤ p) {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (ht₁ : t₁ < R) (ht₂ : t₂ < R) :
    ∫⁻ z, ‖f ((s₁ : ℂ) * z.1, (s₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ ≤
      ∫⁻ z, ‖f ((t₁ : ℂ) * z.1, (t₂ : ℂ) * z.2)‖ₑ ^ p ∂torusMeasure₂ := by
  have key := torus_mean_mono (analyticOnNhd_comp_finTwo hf) hp (s := ![s₁, s₂])
    (t := ![t₁, t₂]) (by simp [Fin.forall_fin_two, hs₁, hs₂]) (by simp [Fin.forall_fin_two, h₁, h₂])
    (by simp [Fin.forall_fin_two, ht₁, ht₂])
  rw [lintegral_torusMeasure₂_eq, lintegral_torusMeasure₂_eq]
  simpa using key

/-! ### Hardy norms of functions holomorphic near the closed polydisc -/

private theorem smul_eq_ofReal_mul_pi {d : ℕ} (r : ℝ) (z : Fin d → ℂ) :
    r • z = fun j => ((fun _ : Fin d => r) j : ℂ) * z j := by
  funext j
  simp [Complex.real_smul]

theorem hardyNormPow_eq_lintegral {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R)) {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow d p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure d := by
  obtain ⟨R, hR1, hf⟩ := hf
  have hR : 0 < R := zero_lt_one.trans hR1
  have hone : ∀ z : Fin d → ℂ, z = fun j => ((fun _ : Fin d => (1 : ℝ)) j : ℂ) * z j := by
    intro z; funext j; simp
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    have := torus_mean_mono hf hp (s := fun _ => r) (t := fun _ => 1) (fun _ => hr.1.le)
      (fun _ => hr.2.le) (fun _ => hR1)
    simp_rw [smul_eq_ofReal_mul_pi r]
    calc _ ≤ _ := this
      _ = _ := by simp_rw [← hone]
  · set r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1 := by
      intro n
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨?_, ?_⟩
      · simp only [r, sub_pos]
        rw [div_lt_one h2]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · simp only [r, sub_lt_self_iff]
        positivity
    have hrlim : Tendsto r atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
          (fun n => by simp; ring)
      simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have hmeas : ∀ n, AEMeasurable (fun z => ‖f (r n • z)‖ₑ ^ p) (torusMeasure d) := by
      intro n
      simp_rw [smul_eq_ofReal_mul_pi (r n)]
      exact aemeasurable_torus_dilation hR hf.continuousOn (fun _ => (hr n).1.le)
        (fun _ => (hr n).2.trans hR1) p
    have hlim : ∀ᵐ z ∂torusMeasure d,
        liminf (fun n => ‖f (r n • z)‖ₑ ^ p) atTop = ‖f z‖ₑ ^ p := by
      filter_upwards [ae_torusMeasure_norm_eq_one d] with z hz
      refine Tendsto.liminf_eq ?_
      have hz1 : z ∈ ball (0 : Fin d → ℂ) R := mem_ball_zero_iff.2
        (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hz j).le).trans_lt hR1)
      have h1 : Tendsto (fun n => r n • z) atTop (𝓝 z) := by
        simpa using hrlim.smul_const z
      exact (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto _).comp
        ((hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hz1)).tendsto.comp h1))
    calc ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure d
        = ∫⁻ z, liminf (fun n => ‖f (r n • z)‖ₑ ^ p) atTop ∂torusMeasure d :=
          (lintegral_congr_ae hlim).symm
      _ ≤ liminf (fun n => ∫⁻ z, ‖f (r n • z)‖ₑ ^ p ∂torusMeasure d) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ hardyNormPow d p f :=
          liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
            lintegral_le_hardyNormPow f (hr n))

/-- For `f` holomorphic near the closed bidisc, `‖f‖^p_{H^p} = ∫_{𝕋²} |f|^p dm₂` (`p ≥ 1`). -/
theorem hardyNormPow₂_eq_lintegral {f : ℂ × ℂ → ℂ} (hf : ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R))
    {p : ℝ} (hp : 1 ≤ p) :
    hardyNormPow₂ p f = ∫⁻ z, ‖f z‖ₑ ^ p ∂torusMeasure₂ := by
  obtain ⟨R, hR1, hf⟩ := hf
  rw [← hardyNormPow_fin_two, hardyNormPow_eq_lintegral ⟨R, hR1, analyticOnNhd_comp_finTwo hf⟩ hp,
    lintegral_torusMeasure₂_eq]

/-! ### Vanishing Hardy norm -/

theorem eqOn_zero_of_hardyNormPow_eq_zero {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {p : ℝ} (hp : 0 < p) (h : hardyNormPow d p f = 0) :
    Set.EqOn f 0 (polydisc d) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨r, hzr, hr1⟩ := exists_between hz1
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have h0 : ∫⁻ ζ, ‖f (r • ζ)‖ₑ ^ p ∂torusMeasure d = 0 :=
    le_antisymm (h ▸ lintegral_le_hardyNormPow f hr) bot_le
  simp_rw [smul_eq_ofReal_mul_pi r] at h0
  rw [lintegral_eq_zero_iff' (aemeasurable_torus_dilation one_pos hf.continuousOn
    (fun _ => hr0.le) (fun _ => hr1) p)] at h0
  have h1 : ∫⁻ ζ, ‖f (fun j => ((fun _ : Fin d => r) j : ℂ) * ζ j)‖ₑ ^ (1 : ℝ)
      ∂torusMeasure d = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with ζ hζ
    have : f (fun j => ((fun _ : Fin d => r) j : ℂ) * ζ j) = 0 := by
      simpa [ENNReal.rpow_eq_zero_iff, hp, not_lt.2 hp.le] using hζ
    simp [this]
  set s : Fin d → ℝ := fun j => ‖z j‖
  have hs : ∀ j, s j ≤ r := fun j => (norm_le_pi_norm z j).trans hzr.le
  have hs0 : ∫⁻ ζ, ‖f (fun j => (s j : ℂ) * ζ j)‖ₑ ^ (1 : ℝ) ∂torusMeasure d = 0 :=
    le_antisymm ((torus_mean_mono hf le_rfl (s := s) (t := fun _ => r)
      (fun j => norm_nonneg _) hs (fun _ => hr1)).trans h1.le) bot_le
  rw [lintegral_eq_zero_iff' (aemeasurable_torus_dilation one_pos hf.continuousOn
    (fun j => norm_nonneg _) (fun j => (hs j).trans_lt hr1) 1)] at hs0
  set ζ₀ : Fin d → ℂ := fun j => if z j = 0 then 1 else z j / ‖z j‖
  have hζ₀ : ∀ j, ‖ζ₀ j‖ = 1 := by
    intro j
    by_cases hj : z j = 0
    · simp [ζ₀, hj]
    · simp [ζ₀, hj]
  have hzζ : (fun j => (s j : ℂ) * ζ₀ j) = z := by
    funext j
    by_cases hj : z j = 0
    · simp [s, ζ₀, hj]
    · have : (‖z j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hj
      simp only [s, ζ₀, hj, ite_false]
      field_simp
  by_contra hne
  have hc : Continuous fun ζ : Fin d → ℂ => fun j => (s j : ℂ) * ζ j := by fun_prop
  set V : Set (Fin d → ℂ) := (fun ζ : Fin d → ℂ => fun j => (s j : ℂ) * ζ j) ⁻¹'
    (polydisc d ∩ f ⁻¹' {0}ᶜ)
  have hVopen : IsOpen V :=
    (hf.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton).preimage hc
  have hpos : 0 < torusMeasure d V :=
    torusMeasure_pos_of_isOpen hVopen ⟨ζ₀, by simp only [V, mem_preimage, hzζ]; exact ⟨hz, hne⟩,
      hζ₀⟩
  have hnull : torusMeasure d V = 0 := by
    refine measure_mono_null (fun ζ hζ => ?_) (ae_iff.1 hs0)
    simp only [V, mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff] at hζ
    intro hF
    apply hζ.2
    simpa using hF
  exact absurd hnull hpos.ne'

/-- `‖f‖_{H^p(𝔻²)} = 0` forces `f ≡ 0` on the bidisc. -/
theorem eqOn_zero_of_hardyNormPow₂_eq_zero {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    {p : ℝ} (hp : 0 < p) (h : hardyNormPow₂ p f = 0) : Set.EqOn f 0 bidisc := by
  have := eqOn_zero_of_hardyNormPow_eq_zero (analyticOnNhd_comp_finTwo hf) hp
    (by rw [hardyNormPow_fin_two]; exact h)
  intro z hz
  have hz' : ![z.1, z.2] ∈ polydisc 2 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [Prod.norm_def, max_lt_iff] at hz
    refine (pi_norm_lt_iff one_pos).2 fun j => ?_
    fin_cases j
    · simpa using hz.1
    · simpa using hz.2
  simpa using this hz'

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
module

public import RudinDiag.Basic.Defs

/-!
# Holomorphic logarithms on convex domains

A nonvanishing holomorphic function on a convex open subset of a complex normed space has a
holomorphic logarithm.  Mathlib provides a *continuous* logarithm on simply connected sets
(`Complex.exists_continuousOn_eqOn_exp_comp`); a continuous logarithm of a holomorphic
function is automatically holomorphic, because locally it differs from `log ∘ (f / f(z₀))`
by a constant in `2πiℤ`.  This is used to define `f^{p/2}` for zero-free extremals.

Blueprint: `blueprint/modules/01-basic.md`.
-/

public noncomputable section

open Complex Set Filter Topology
open scoped Real

namespace RudinDiag

/-- A continuous logarithm of a function analytic and nonzero at `z₁` is analytic at `z₁`:
near `z₁` it differs from `ℓ(z₁) + log (f / f(z₁))` by a continuous function with values in
`2πiℤ` that vanishes at `z₁`. -/
private theorem analyticAt_of_continuousAt_exp_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f ℓ : E → ℂ} {z₁ : E} (hf : AnalyticAt ℂ f z₁) (hℓ : ContinuousAt ℓ z₁)
    (he : ∀ᶠ z in 𝓝 z₁, exp (ℓ z) = f z) (h0 : f z₁ ≠ 0) : AnalyticAt ℂ ℓ z₁ := by
  set ψ : E → ℂ := fun z => ℓ z₁ + log (f z / f z₁)
  have hψ : AnalyticAt ℂ ψ z₁ := by
    refine analyticAt_const.add ((hf.div analyticAt_const h0).clog ?_)
    simp [h0, Complex.one_mem_slitPlane]
  have hcont : ContinuousAt (fun z => ℓ z - ψ z) z₁ := hℓ.sub hψ.continuousAt
  have h00 : ℓ z₁ - ψ z₁ = 0 := by simp [ψ, h0]
  have hsmall : ∀ᶠ z in 𝓝 z₁, ‖ℓ z - ψ z‖ < 2 * π := by
    have h2 : ‖ℓ z₁ - ψ z₁‖ < 2 * π := by simp [h00, Real.pi_pos]
    exact hcont.norm.eventually (eventually_lt_nhds h2)
  have hfne : ∀ᶠ z in 𝓝 z₁, f z ≠ 0 := hf.continuousAt.eventually_ne h0
  refine hψ.congr ?_
  filter_upwards [hsmall, he, hfne] with z hz hez hfz
  have hez₁ : exp (ℓ z₁) = f z₁ := he.self_of_nhds
  have h1 : exp (ℓ z - ψ z) = 1 := by
    rw [Complex.exp_sub, hez]
    simp only [ψ, Complex.exp_add, Complex.exp_log (div_ne_zero hfz h0), hez₁]
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have hn0 : n = 0 := by
    by_contra hn0
    have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have : 2 * π ≤ ‖ℓ z - ψ z‖ := by
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      nlinarith [Real.pi_pos]
    linarith
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
  exact hn.symm

theorem exists_analytic_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (h0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ ℓ : E → ℂ, AnalyticOnNhd ℂ ℓ U ∧ ∀ z ∈ U, exp (ℓ z) = f z := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun z hz => hz.elim, fun z hz => hz.elim⟩
  have : ContractibleSpace U := hc.contractibleSpace hne
  have hsc : IsSimplyConnected U := SimplyConnectedSpace.ofContractible U
  obtain ⟨ℓ, hℓc, hℓe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU hf.continuousOn
    (fun ⟨z, hz, hfz⟩ => h0 z hz hfz)
  refine ⟨ℓ, fun z hz => ?_, fun z hz => hℓe hz⟩
  have he : ∀ᶠ y in 𝓝 z, exp (ℓ y) = f y :=
    Filter.mem_of_superset (hU.mem_nhds hz) fun y hy => hℓe hy
  exact analyticAt_of_continuousAt_exp_eq (hf z hz) (hℓc.continuousAt (hU.mem_nhds hz)) he
    (h0 z hz)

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
module

public import RudinDiag.Basic.Defs

/-!
# Area of the image of a univalent function

For `a` holomorphic and injective on `𝔻`, `area(a(𝔻)) = ∫_𝔻 |a'|² dA = π ‖a'‖²_{A²(𝔻)}`.
In particular `a(𝔻)` has finite area if and only if `a' ∈ A²(𝔻)`.  We also show that the
divided difference of a univalent function has no zeros (so that `(a[z₁,z₂])^{2/p}` has an
analytic branch).

Blueprint: `blueprint/modules/01-basic.md`.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal Real

namespace RudinDiag

/-- The real determinant of multiplication by `c` on `ℂ = ℝ²` is `|c|²`. -/
private theorem det_smul_one (c : ℂ) :
    ((c • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).det = Complex.normSq c := by
  have : ((c • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).toLinearMap = Algebra.lmul ℝ ℂ c := by
    ext x; simp
  rw [ContinuousLinearMap.det, this, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- The area formula for univalent holomorphic maps of the disc. -/
theorem volume_image_eq {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) :
    volume (a '' unitDisc) = ENNReal.ofReal π * bergmanNormPow 2 2 (deriv a) := by
  have hf' : ∀ x ∈ unitDisc, HasFDerivWithinAt a (deriv a x • (1 : ℂ →L[ℝ] ℂ)) unitDisc x :=
    fun x hx => ((ha x hx).differentiableAt.hasDerivAt.complexToReal_fderiv).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball hf' hinj]
  have hw2 : weightedDiskMeasure 2 = diskMeasure := by
    have : (fun w => ENNReal.ofReal (diskWeight 2 w)) = 1 := by
      funext w; norm_num [diskWeight]
    rw [weightedDiskMeasure, this, withDensity_one]
  rw [bergmanNormPow, hw2, diskMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, one_mul]
  refine setLIntegral_congr_fun measurableSet_ball fun x _ => ?_
  rw [det_smul_one, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
  norm_num

/-- An analytic function with a nonvanishing value has a local analytic `m`-th root. -/
private theorem exists_analyticAt_pow_eq {G : ℂ → ℂ} {w₀ : ℂ} (hG : AnalyticAt ℂ G w₀)
    (h0 : G w₀ ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h w₀ ∧ h w₀ ≠ 0 ∧ ∀ᶠ w in 𝓝 w₀, G w = h w ^ m := by
  set c : ℂ := G w₀ ^ ((m : ℂ)⁻¹)
  refine ⟨fun w => c * (G w / G w₀) ^ ((m : ℂ)⁻¹), ?_, ?_, ?_⟩
  · refine analyticAt_const.mul ((hG.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp [h0, Complex.one_mem_slitPlane]
  · simp only [div_self h0, one_cpow, mul_one, c]
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => h0 h.1
  · refine Eventually.of_forall fun w => ?_
    rw [mul_pow, cpow_nat_inv_pow _ hm, cpow_nat_inv_pow _ hm]
    field_simp

/-- The derivative of a univalent holomorphic function does not vanish. -/
theorem deriv_ne_zero_of_injOn {a : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (ha : AnalyticOnNhd ℂ a U) (hinj : InjOn a U) {w : ℂ} (hw : w ∈ U) : deriv a w ≠ 0 := by
  intro hd
  have haw := ha w hw
  -- `a - a w` is not eventually zero near `w`
  have hnz : ¬∀ᶠ z in 𝓝 w, a z - a w = 0 := by
    intro hev
    have : ∀ᶠ z in 𝓝[≠] w, (a z - a w = 0 ∧ z ∈ U) ∧ z ≠ w :=
      ((hev.and (hU.mem_nhds hw)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨z, ⟨hz0, hzU⟩, hzne⟩ := this.exists
    exact hzne (hinj hzU hw (sub_eq_zero.1 hz0))
  obtain ⟨m, G, hG, hG0, hGeq⟩ :=
    (haw.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnz
  simp only [Pi.sub_apply, smul_eq_mul] at hGeq
  -- the order of the zero is at least two
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · exfalso
      interval_cases m
      · have := hGeq.self_of_nhds
        simp only [sub_self, pow_zero, one_mul] at this
        exact hG0 this.symm
      · have hda : HasDerivAt (fun z => a w + (z - w) * G z) (G w) w := by
          have := (((hasDerivAt_id w).sub_const w).fun_mul
            hG.differentiableAt.hasDerivAt).const_add (a w)
          exact this.congr_deriv (by simp)
        have hev : (fun z => a w + (z - w) * G z) =ᶠ[𝓝 w] a := by
          filter_upwards [hGeq] with z hz
          linear_combination -hz
        have := hda.deriv
        rw [hev.deriv_eq] at this
        exact hG0 (this ▸ hd)
    · exact hm
  have hm0 : m ≠ 0 := by omega
  obtain ⟨h, hh, hh0, hheq⟩ := exists_analyticAt_pow_eq hG hG0 hm0
  set k : ℂ → ℂ := fun z => (z - w) * h z
  have hk : HasStrictDerivAt k (h w) w := by
    have hka : AnalyticAt ℂ k w := (analyticAt_id.sub analyticAt_const).mul hh
    have hkd : HasDerivAt k (h w) w := by
      have := ((hasDerivAt_id w).sub_const w).fun_mul hh.differentiableAt.hasDerivAt
      exact this.congr_deriv (by simp)
    have := hka.hasStrictDerivAt
    rwa [hkd.deriv] at this
  have hkw : k w = 0 := by simp [k]
  have hloc : ∀ᶠ z in 𝓝 w, a z = a w + k z ^ m ∧ z ∈ U := by
    filter_upwards [hGeq, hheq, hU.mem_nhds hw] with z hz1 hz2 hzU
    refine ⟨?_, hzU⟩
    simp only [k]
    rw [mul_pow, ← hz2, ← hz1]; ring
  have himg : k '' {z | a z = a w + k z ^ m ∧ z ∈ U} ∈ 𝓝 (0 : ℂ) := by
    rw [← hkw, ← hk.map_nhds_eq hh0]
    exact image_mem_map hloc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
  set ζ : ℂ := exp (2 * π * I / m)
  have hζ := Complex.isPrimitiveRoot_exp m hm0
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm0
  set x₁ : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hx₁ : x₁ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx₂ : x₁ * ζ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hζn, mul_one]
    exact mem_ball_zero_iff.1 hx₁
  obtain ⟨v₁, ⟨hv₁a, hv₁U⟩, hv₁k⟩ := hball hx₁
  obtain ⟨v₂, ⟨hv₂a, hv₂U⟩, hv₂k⟩ := hball hx₂
  have heq : a v₁ = a v₂ := by
    rw [hv₁a, hv₂a, hv₁k, hv₂k, mul_pow, hζ.pow_eq_one, mul_one]
  have hv : v₁ = v₂ := hinj hv₁U hv₂U heq
  have hx₁0 : x₁ ≠ 0 := by
    simp only [x₁, ne_eq, ofReal_eq_zero]; positivity
  apply hζ1
  have : x₁ = x₁ * ζ := by rw [← hv₂k, ← hv, hv₁k]
  exact (mul_eq_left₀ hx₁0).1 this.symm

/-- The divided difference of a univalent function has no zeros in the bidisc. -/
theorem divDiff₂_ne_zero_of_injOn {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) {z : ℂ × ℂ} (hz : z ∈ bidisc) : divDiff₂ a z ≠ 0 := by
  obtain ⟨z₁, z₂⟩ := z
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  have h₁ : z₁ ∈ unitDisc := mem_ball_zero_iff.2 hz.1
  have h₂ : z₂ ∈ unitDisc := mem_ball_zero_iff.2 hz.2
  by_cases he : z₁ = z₂
  · subst he
    rw [divDiff₂, dslope_same]
    exact deriv_ne_zero_of_injOn isOpen_ball ha hinj h₁
  · rw [divDiff₂, dslope_of_ne _ he, slope_def_module]
    refine smul_ne_zero (inv_ne_zero (sub_ne_zero.2 he)) (sub_ne_zero.2 fun h => he ?_)
    exact hinj h₁ h₂ h

/-- Conversely, if the divided difference has no zeros, then `a` is univalent. -/
theorem injOn_of_divDiff₂_ne_zero {a : ℂ → ℂ} (h : ∀ z ∈ bidisc, divDiff₂ a z ≠ 0) :
    InjOn a unitDisc := by
  intro z₁ h₁ z₂ h₂ he
  by_contra hne
  refine h (z₁, z₂) ?_ ?_
  · simp only [mem_ball_zero_iff] at h₁ h₂ ⊢
    rw [Prod.norm_def]
    exact max_lt h₁ h₂
  · simp [divDiff₂, dslope_of_ne _ hne, slope_def_module, he]

end RudinDiag
```
<!-- /lean-source -->
