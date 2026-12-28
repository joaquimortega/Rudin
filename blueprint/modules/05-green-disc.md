# 05 — Green's formulas on the disc (Lemma 2.1, Lemma 3.3)

**Lean module:** `RudinDiag.GreenDisc`.

**Source:** Lemma 2.1 (a) and (b) with the proof of (b); Lemma 3.3 and its proof
("Green's second identity applied to $P(w,\zeta)^{k-1}$ and $|w-\zeta|^{2k-2}\varphi(w)$ …
the boundary terms vanish for $k\ge3$ and a direct computation gives
$|w-\zeta|^{2k-2}\Delta(P^{k-1})\,d\mu=4(k-1)\,d\mu_{k-1}$").

**Depends on:** `Basic.Defs`, `Basic.Measures` (polar coordinates, circle integrals), Mathlib
(Poisson formula `DiffContOnCl.circleAverage_poissonKernel_smul`, polar coordinates,
dominated convergence). The Wirtinger identities used for explicit Laplacians are those of
module 02 (`laplacian_eq_four_wirt_wirtBar`); the implementer may import `Wirtinger`.
**Used by:** `GreenBidisc`, `Defect` (via `greenFn_*`), `MainBidisc`, `Polydisc`.

## 1. Statements and dependencies

| Lean | Statement | Uses |
| --- | --- | --- |
| `poisson_pos`, `integral_poisson` | $P(w,\zeta)>0$, $\int P(w,\cdot)\,dm=1$ | Mathlib Poisson formula with $f\equiv1$ |
| `greenFn_symm`, `greenFn_nonpos`, `greenFn_neg` | $G$ symmetric, $\le0$ on $\mathbb D^2$, $<0$ off the diagonal | $1-|\tau|^2=\frac{(1-|z_1|^2)(1-|z_2|^2)}{|1-z_1\bar z_2|^2}$ |
| `integrable_greenFn`, `integrable_greenFn_prod` | $G(w,\cdot)\in L^1(\mu)$, $G\in L^1(\mu\otimes\mu)$ | local integrability of $\log|v|$ in the plane; Tonelli + next line |
| `integral_greenFn` | $\int G(w,v)\,d\mu(v)=(|w|^2-1)/2$ | **2.1(a)** with $\varphi=|v|^2$ |
| `green_representation` | **Lemma 2.1(a)** | §2, §3 |
| `green_boundary` | **Lemma 2.1(b)** | §2, §4 |
| `green_boundary_weighted` | **Lemma 3.3** | §2, §4 |
| `green_boundary_chain` | uniform version, $k\ge2$, measure $\nu_{k-1}$ | the two previous |

## 2. The basic tool: Green's second identity on centred discs

**Lemma G (to be proved as a helper).** Let $0<\rho$ and let $A,B:\mathbb C\to\mathbb C$ be
$C^2$ on a neighbourhood of $\{|v|\le\rho\}$. Write $\partial_rF(\rho e^{i\theta})=DF(\rho e^{i\theta})(e^{i\theta})$.
Then
$$\int_{|v|<\rho}(A\,\Delta B-B\,\Delta A)\,d\mathrm{Leb}=\rho\int_{-\pi}^{\pi}\big(A\,\partial_rB-B\,\partial_rA\big)(\rho e^{i\theta})\,d\theta .$$

*Proof.* For $F\in\{A,B\}$ put $\Phi_F(r,\theta)=F(re^{i\theta})$, $e=e^{i\theta}$, $z=re^{i\theta}$,
$D^2F(z)(a,b)$ the symmetric second derivative. Then
$\partial_r\Phi=DF(z)e$, $\partial_r^2\Phi=D^2F(z)(e,e)$, $\partial_\theta\Phi=DF(z)(iz)=r\,DF(z)(ie)$ and
$\partial_\theta^2\Phi=D^2F(z)(iz,iz)+DF(z)(i\cdot iz)=r^2D^2F(z)(ie,ie)-r\,DF(z)e$. Hence, for $r>0$,
$$\partial_r(r\,\partial_r\Phi)+\tfrac1r\partial_\theta^2\Phi=r\big(D^2F(z)(e,e)+D^2F(z)(ie,ie)\big)=r\,\Delta F(z),$$
because $\{e,ie\}$ is an orthonormal basis of $\mathbb C\cong\mathbb R^2$ and the Laplacian does not
depend on the orthonormal basis (`laplacian_eq_iteratedFDeriv_orthonormalBasis`). Expanding,
$$r(A\Delta B-B\Delta A)(z)=\partial_r\big(r(\Phi_A\partial_r\Phi_B-\Phi_B\partial_r\Phi_A)\big)
+\tfrac1r\partial_\theta\big(\Phi_A\partial_\theta\Phi_B-\Phi_B\partial_\theta\Phi_A\big)$$
(the products $r\,\partial_r\Phi_A\partial_r\Phi_B$ and $\partial_\theta\Phi_A\partial_\theta\Phi_B$ cancel).
By `Complex.integral_comp_polarCoord_symm` the left side of Lemma G is
$\int_0^\rho\int_{-\pi}^{\pi}r(A\Delta B-B\Delta A)(re^{i\theta})\,d\theta\,dr$. The second term is
bounded on $(0,\rho)\times(-\pi,\pi)$ ($\partial_\theta\Phi=O(r)$, $\partial^2_\theta\Phi=O(r)$), its
$\theta$-integral vanishes for every $r>0$ by $2\pi$-periodicity and the fundamental theorem
of calculus. The first term has $r$-integral $\rho(\Phi_A\partial_r\Phi_B-\Phi_B\partial_r\Phi_A)(\rho,\theta)$
(FTC on $[0,\rho]$; $r\mapsto\Phi(r,\theta)$ is $C^2$ on a neighbourhood of $[0,\rho]$, the value at
$r=0$ is killed by the factor $r$). Fubini applies to each of the two bounded/continuous
terms separately. (Alternatively: the divergence theorem on the rectangle
$[0,\rho]\times[-\pi,\pi]$, `integral2_divergence_prod_of_hasFDerivAt`.)

## 3. Lemma 2.1(a): the Green representation formula

Fix $w\in\mathbb D$ and $\varphi$ of class $C^2$ on $|v|<R$, $R>1$. For $0<\eta\le1$ let
$$K_\eta(v)=\tfrac12\log(|v-w|^2+\eta)-\log|1-\bar wv| .$$

1. *Regularity.* $K_\eta$ is $C^\infty$ on $|v|<R':=\min(R,1/|w|)$ ($R'=R$ if $w=0$):
   the first term is smooth everywhere because $\eta>0$, and
   $\log|1-\bar wv|=\Re\log(1-\bar wv)$ with $|\bar wv|<1$.
2. *Laplacian.* $\log|1-\bar wv|$ is harmonic; with $t=v-w$,
   $\Delta\tfrac12\log(t\bar t+\eta)=4\partial\bar\partial\tfrac12\log(t\bar t+\eta)=2\partial\frac{t}{t\bar t+\eta}=\frac{2\eta}{(|t|^2+\eta)^2}$.
3. *Boundary values.* For $|\zeta|=1$, $|1-\bar w\zeta|=|\zeta-w|$, hence
   $0\le K_\eta(\zeta)=\tfrac12\log\big(1+\eta/|\zeta-w|^2\big)\le\eta/(2(1-|w|)^2)$.
4. *Normal derivative.* For $|\zeta|=1$,
   $\partial_rK_\eta(\zeta)=\dfrac{1-\Re(w\bar\zeta)}{|\zeta-w|^2+\eta}+\dfrac{\Re(\bar w\zeta)-|w|^2}{|\zeta-w|^2}$,
   which converges uniformly in $\zeta$ to $\dfrac{1-|w|^2}{|\zeta-w|^2}=P(w,\zeta)$ as $\eta\to0$.
5. Lemma G with $\rho=1$, $A=K_\eta$, $B=\varphi$:
   $$\int_{\mathbb D}K_\eta\Delta\varphi\,d\mathrm{Leb}-\int_{\mathbb D}\varphi\,\frac{2\eta}{(|v-w|^2+\eta)^2}\,d\mathrm{Leb}
   =\int_{-\pi}^{\pi}\big(K_\eta\partial_r\varphi-\varphi\,\partial_rK_\eta\big)(e^{i\theta})\,d\theta .$$
6. *Limits as $\eta\to0^+$.*
   * $K_\eta(v)\to G(w,v)$ for $v\ne w$, and for $\eta\le1$ and $v\in\mathbb D$,
     $|K_\eta(v)|\le|\log|v-w||+\log 5+|\log(1-|w|)|$, an integrable bound
     (`integrable_greenFn`); dominated convergence gives $\int_{\mathbb D}G(w,\cdot)\Delta\varphi\,d\mathrm{Leb}$.
   * **Approximate identity.** For $\psi$ continuous on $\overline{\mathbb D}$,
     $\int_{\mathbb D}\psi(v)\frac{2\eta}{(|v-w|^2+\eta)^2}d\mathrm{Leb}(v)\to2\pi\psi(w)$:
     substitute $v=w+\sqrt\eta\,t$ (`Measure.integral_comp_smul`, translation invariance) to get
     $\int_{\mathbb C}\mathbf 1_{\mathbb D}(w+\sqrt\eta t)\psi(w+\sqrt\eta t)\frac{2}{(1+|t|^2)^2}d\mathrm{Leb}(t)$;
     dominated convergence (bound $\|\psi\|_\infty\,2(1+|t|^2)^{-2}$, integrable on $\mathbb C$) and
     $\int_{\mathbb C}2(1+|t|^2)^{-2}\,d\mathrm{Leb}=2\pi\int_0^\infty\frac{2r}{(1+r^2)^2}dr=2\pi$ (polar
     coordinates, `integral_Ioi_of_hasDerivAt_of_tendsto`).
   * By 3 and 4 the boundary integrand converges uniformly to $-\varphi(e^{i\theta})P(w,e^{i\theta})$.
7. Therefore $\int_{\mathbb D}G\Delta\varphi\,d\mathrm{Leb}-2\pi\varphi(w)=-2\pi\int_{\mathbb T}\varphi P(w,\cdot)\,dm$,
   and dividing by $2\pi$ ($d\mu=\pi^{-1}d\mathrm{Leb}$):
   $\varphi(w)=\int_{\mathbb T}\varphi P(w,\cdot)\,dm+\frac12\int_{\mathbb D}G(w,\cdot)\Delta\varphi\,d\mu$.

The kernel facts: `integral_poisson` is the Poisson formula for $f\equiv1$;
`integrable_greenFn` follows from $G(w,v)=\log|v-w|-\log|1-\bar wv|$ (second term bounded on
$\overline{\mathbb D}$) and the local integrability of $\log|t|$ in the plane (polar coordinates:
$\int_0^2 r|\log r|\,dr<\infty$); `integral_greenFn` is 2.1(a) for $\varphi(v)=|v|^2$
($\Delta\varphi=4$): $|w|^2=1+2\int G(w,\cdot)\,d\mu$. Since $G\le0$,
$\iint|G|\,d\mu\,d\mu=\int\frac{1-|w|^2}2d\mu<\infty$, giving `integrable_greenFn_prod`
(Tonelli; $G$ is measurable).

## 4. Lemma 2.1(b) and Lemma 3.3

Fix $|\zeta|=1$, $k\ge2$, $\varphi$ of class $C^2$ on $|v|<R$, $R>1$. Put
$V(v)=|v-\zeta|^{2k-2}\varphi(v)$ and $A(v)=P(v,\zeta)^{k-1}$; $A$ is $C^\infty$ on $\mathbb C\setminus\{\zeta\}$,
so Lemma G applies on $|v|<\rho$ for every $\rho<1$:
$$\int_{|v|<\rho}(A\Delta V-V\Delta A)\,d\mathrm{Leb}=\rho\int_{-\pi}^{\pi}(A\partial_rV-V\partial_rA)(\rho e^{i\theta})\,d\theta. \tag{$*$}$$

**Facts.**
* (F1) $P(\cdot,\zeta)=\Re H$, $H(v)=\frac{\zeta+v}{\zeta-v}$, $H'(v)=\frac{2\zeta}{(\zeta-v)^2}$; so $P$ is harmonic off
  $\zeta$, $\partial P=H'/2$, $\bar\partial P=\overline{H'}/2$ and
  $\Delta(P^{k-1})=4\partial\bar\partial P^{k-1}=(k-1)(k-2)P^{k-3}|H'|^2=\frac{4(k-1)(k-2)P^{k-3}}{|v-\zeta|^4}$.
  Hence $V\Delta A=4(k-1)(k-2)(1-|v|^2)^{k-3}\varphi=4(k-1)\,w_{k-1}(v)\varphi(v)$ for $k\ge3$, where
  $w_{k-1}=(k-2)(1-|v|^2)^{k-3}$ is the density of $\mu_{k-1}$ (`diskWeight (k-1)`), and
  $\Delta A=0$ for $k=2$. *(This is the paper's "direct computation"; checked in
  `scripts/checks/symbolic_identities.py`.)*
* (F2) Bounds on $\mathbb D$, with $C$ depending on the $C^2$ norm of $\varphi$ on $\overline{\mathbb D}$:
  $1-|v|^2\le2|v-\zeta|$, so $P\le2/|v-\zeta|$; $|V|\le C|v-\zeta|^{2k-2}$, $|DV|\le C|v-\zeta|^{2k-3}$ and,
  from $\Delta V=4\partial\bar\partial\big((v-\zeta)^{k-1}(\bar v-\bar\zeta)^{k-1}\varphi\big)$,
  $|\Delta V|\le C|v-\zeta|^{2k-4}$. On $|v|=\rho$: $|v-\zeta|\ge1-\rho$ and
  $\partial_rP=-\frac{2}{|v-\zeta|^2}\big(\rho+P\,(\rho-\Re(e^{-i\theta}\zeta))\big)$ with
  $|\rho-\Re(e^{-i\theta}\zeta)|\le|v-\zeta|$, $P|v-\zeta|\le2$, so $|\partial_rP|\le6/|v-\zeta|^2$.
* (F3) *Interior limit.* $|A\Delta V|\le C'|v-\zeta|^{k-3}$ (integrable on $\mathbb D$ for $k\ge2$: for
  $k=2$ it is $C'/|v-\zeta|$, locally integrable in the plane) and $|V\Delta A|\le C'$; dominated
  convergence lets $\rho\to1$ on the left of $(*)$.

**Case $k\ge3$ (Lemma 3.3).** On $|v|=\rho$:
$|A\partial_rV|\le\frac{(1-\rho^2)^{k-1}}{|v-\zeta|^{2k-2}}C|v-\zeta|^{2k-3}\le\frac{C(1-\rho^2)^{k-1}}{1-\rho}\le2C(1-\rho^2)^{k-2}$
and $|V\partial_rA|=(k-1)P^{k-2}|V||\partial_rP|\le6(k-1)C(1-\rho^2)^{k-2}$. Both tend to $0$ uniformly
(here $k\ge3$ is used), so
$\int_{\mathbb D}P^{k-1}\Delta V\,d\mathrm{Leb}=\int_{\mathbb D}V\Delta A\,d\mathrm{Leb}=4(k-1)\int_{\mathbb D}w_{k-1}\varphi\,d\mathrm{Leb}$;
divide by $\pi$.

**Case $k=2$ (Lemma 2.1(b)).** Now $\Delta A=0$ and, by the formula for $\partial_rP$,
$V\partial_rP=-2\varphi\big(\rho+P(\rho-\Re(e^{-i\theta}\zeta))\big)$. The right side of $(*)$ equals
$$2\rho^2\int_{-\pi}^{\pi}\varphi(\rho e^{i\theta})\,d\theta+\rho\int_{-\pi}^{\pi}P(\rho e^{i\theta},\zeta)\,g_\rho(\theta)\,d\theta,
\qquad g_\rho=\partial_rV+2\varphi\,(\rho-\Re(e^{-i\theta}\zeta)).$$
The first term tends to $2\int\varphi(e^{i\theta})d\theta=4\pi\int\varphi\,dm$. For the second,
$|g_\rho|\le C|v-\zeta|$ (both summands vanish to first order at $\zeta$), and by Cauchy–Schwarz,
using $P|v-\zeta|^2=1-\rho^2$ and $\int_{-\pi}^{\pi}P(\rho e^{i\theta},\zeta)\,d\theta=2\pi$
(symmetry $|\zeta-\rho e^{i\theta}|=|e^{i\theta}-\rho\zeta|$ and `integral_poisson`),
$$\int P\,|v-\zeta|\,d\theta\le\Big(\int P\,d\theta\Big)^{1/2}\Big(\int P|v-\zeta|^2d\theta\Big)^{1/2}=2\pi\sqrt{1-\rho^2}\to0 .$$
Hence $\int_{\mathbb D}P\,\Delta V\,d\mathrm{Leb}=4\pi\int\varphi\,dm$, i.e. 2.1(b).

This replaces the paper's excision of $\{|w-\zeta|<\varepsilon\}$ (a non-smooth domain, for which
Green's identity is not available in Mathlib) by Green's identity on the smooth discs
$|v|<\rho$ and explicit estimates; the "standard estimates" of the paper become (F2) and
the Cauchy–Schwarz bound above.

## 5. Formalization notes

* All integrals are Bochner integrals of $\mathbb C$-valued functions; real kernels are
  coerced. Integrability of every integrand must be established (non-integrable functions
  have integral $0$ in Lean); the bounds (F2), (F3) provide it.
* The hypothesis "$C^2$ on a neighbourhood of the closed disc" is `∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)`.
* For Lemma 2.1(a) it is convenient to work in Lebesgue measure and convert with
  `diskMeasure = (ofReal π)⁻¹ • volume.restrict unitDisc`.

## 6. Revisions after review (reviews/blueprint-review-05-06-green.md)

No statement was false; all constants and the measure placement were confirmed in exact arithmetic
(review, Appendix A; now `scripts/checks/exact_green.py`, `exact_bidisc.py`). Adopted:
* **Order:** `integral_greenFn` and `integrable_greenFn_prod` moved after `green_representation`
  (statements unchanged). A direct proof is also possible: polar coordinates,
  `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` (mean of `log|v-w|` on `|v| = r` is
  `log max(r,|w|)`) and the mean-value property for `log|1-w̄v|`, giving `2∫₀¹ r log max(r,|w|) dr`.
* **Proved now:** `poisson_pos`, `greenFn_symm`, `greenFn_neg`, `greenFn_nonpos`,
  `normSq_one_sub_mul_conj_sub`, `integral_ball_eq_polar`.
* **Helper statements:** `integral_ball_green_second` (Lemma G, over `0..2π`, radial derivative as
  `fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ)`), `circleAverage_poisson_left`,
  `integrable_poisson_left`, `integral_poisson_left`, `tendsto_integral_mollifier` (mollifier
  parametrized by `c → ∞`, `η = c⁻²`), `laplacian_norm_sub_pow_mul` (one-variable `W_k`; with it
  `|P^{k-1}ΔV| ≤ C P(·,ζ)` for all `k ≥ 2`, so no local integrability of `|v-ζ|⁻¹` is needed).
* Lemma G: write the angular term as `∂_θ g` with `g = Φ_A DB(z)(ie) − Φ_B DA(z)(ie)` (no `1/r`), and
  use `D²F(e,e) + D²F(ie,ie) = F_xx + F_yy` by bilinearity (no symmetry needed).
* Approximate identity: Mathlib's `tendsto_integral_comp_smul_smul_of_integrable'` (PeakFunction).
* `∫ P(ρe^{iθ},ζ) dθ = 2π`: mean-value property for the harmonic `P(·,ζ) = Re((ζ+v)/(ζ−v))`.
* Cauchy–Schwarz in the `k = 2` boundary estimate may be replaced by AM–GM.
* `integral_poisson`: use the real harmonic version `HarmonicContOnCl.circleAverage_poissonKernel_smul`.

## Exact Lean declarations

<!-- lean-source: RudinDiag/GreenDisc.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Measures
public import RudinDiag.Wirtinger
public import RudinDiag.WP2.LemmaG
public import RudinDiag.WP2.Mollifier
public import RudinDiag.WP2.Kernels
public import RudinDiag.WP2.Radial
public import RudinDiag.WP2.Boundary

/-!
# Green's formulas on the unit disc (Lemmas 2.1 and 3.3)

* `green_representation` — Lemma 2.1(a), the Green representation formula
  `φ(w) = ∫_𝕋 φ P(w,·) dm + ½ ∫_𝔻 G(w,·) Δφ dμ`;
* `green_boundary` — Lemma 2.1(b), the local Douglas formula
  `∫_𝕋 φ dm = ¼ ∫_𝔻 P(w,ζ) Δ(|w-ζ|² φ(w)) dμ(w)`;
* `green_boundary_weighted` — Lemma 3.3, its weighted analogue for `k ≥ 3`;
* `green_boundary_chain` — the uniform statement for `k ≥ 2` with `ν_{k-1}`.

The proofs (blueprint) use Green's second identity on centred discs `|w| < ρ`, proved in
polar coordinates, together with explicit limits `ρ → 1⁻` and a mollification of the
logarithmic singularity.

Blueprint: `blueprint/modules/05-green-disc.md`.  The analytic tools (Lemma G, the approximate
identity, circle means of the kernels, radial derivatives and boundary estimates) live in the
helper files `RudinDiag/WP2/*.lean`; this file adds the measure-theoretic glue (polar
coordinates for `μ`, the link between `m` and circle averages) and the Wirtinger computations of
the Laplacians involved.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian ENNReal Real

namespace RudinDiag

/-! ## Measure-theoretic glue -/

namespace WP2

theorem aestronglyMeasurable_circleMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℂ → E} (hf : ContinuousOn f (sphere 0 1)) :
    AEStronglyMeasurable f circleMeasure := by
  have h := hf.aestronglyMeasurable (μ := circleMeasure) isClosed_sphere.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_circleMeasure_norm_eq_one.mono fun z hz => by simpa using hz)] at h

theorem aestronglyMeasurable_diskMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℂ → E} (hf : ContinuousOn f unitDisc) :
    AEStronglyMeasurable f diskMeasure :=
  (hf.aestronglyMeasurable measurableSet_ball).smul_measure _

theorem integral_diskMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ v, f v ∂diskMeasure = π⁻¹ • ∫ v in unitDisc, f v := by
  rw [diskMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]

theorem integrable_diskMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} :
    Integrable f diskMeasure ↔ IntegrableOn f unitDisc := by
  rw [diskMeasure, integrable_smul_measure (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne'), IntegrableOn]

theorem circleAverage_neg' (g : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage (fun v => -g v) 0 r = -Real.circleAverage g 0 r := by
  simp [Real.circleAverage_def, intervalIntegral.integral_neg]

/-- Polar coordinates for `μ`, for nonnegative functions given by their circle means. -/
theorem lintegral_diskMeasure_ofReal {g : ℂ → ℝ} (hg : Measurable g)
    (hpos : ∀ v : ℂ, ‖v‖ < 1 → 0 ≤ g v)
    (hci : ∀ r ∈ Ioo (0 : ℝ) 1, CircleIntegrable g 0 r) :
    ∫⁻ v, ENNReal.ofReal (g v) ∂diskMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * Real.circleAverage g 0 r) := by
  have hm0 : Measurable fun v => ENNReal.ofReal (g v) := ENNReal.measurable_ofReal.comp hg
  rw [lintegral_diskMeasure_polar hm0]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
  have hm : Measurable fun ζ : ℂ => ENNReal.ofReal (g ((r : ℂ) * ζ)) :=
    ENNReal.measurable_ofReal.comp (hg.comp (measurable_const_mul _))
  rw [lintegral_circleMeasure hm.aemeasurable]
  have hint : IntegrableOn (fun θ => g (circleMap 0 r θ)) (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 (hci r hr)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * π))] fun θ => g (circleMap 0 r θ) :=
    Eventually.of_forall fun θ => hpos _ (by
      rw [norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2)
  have e1 : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (g ((r : ℂ) * circleMap 0 1 θ)) =
      ENNReal.ofReal (∫ θ in Ioc (0 : ℝ) (2 * π), g (circleMap 0 r θ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    simp only [← circleMap_zero_eq_mul]
  have e2 : ∫ θ in Ioc (0 : ℝ) (2 * π), g (circleMap 0 r θ) =
      2 * π * Real.circleAverage g 0 r := by
    rw [Real.circleAverage_def, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul]
    field_simp
  rw [e1, e2, ENNReal.ofReal_mul Real.two_pi_pos.le, ← mul_assoc (ENNReal.ofReal (2 * π))⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ENNReal.ofReal_mul (by linarith [hr.1])]

theorem measurable_poisson_left (ζ : ℂ) : Measurable fun w => poisson w ζ := by
  unfold poisson
  fun_prop

theorem measurable_poisson_right (w : ℂ) : Measurable fun ζ => poisson w ζ := by
  unfold poisson
  fun_prop

theorem measurable_greenFn_right (w : ℂ) : Measurable fun v => greenFn w v := by
  unfold greenFn
  fun_prop

theorem poisson_nonneg_of_norm_le {w ζ : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ poisson w ζ := by
  unfold poisson
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [norm_nonneg w]

theorem integral_Ioo_two_mul : ∫ r in Ioo (0 : ℝ) 1, 2 * r = 1 := by
  rw [setIntegral_Ioo_eq_intervalIntegral zero_le_one, intervalIntegral.integral_const_mul,
    integral_id]
  norm_num

end WP2

/-! ## The kernels -/

theorem poisson_pos {w ζ : ℂ} (hw : w ∈ unitDisc) (hζ : ‖ζ‖ = 1) : 0 < poisson w ζ := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hne : ζ - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hζ; linarith
  unfold poisson
  apply div_pos
  · nlinarith [norm_nonneg w]
  · positivity

theorem integral_poisson {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ ζ, poisson w ζ ∂circleMeasure = 1 := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  rw [integral_circleMeasure (WP2.measurable_poisson_right w).aestronglyMeasurable]
  exact WP2.circleAverage_poisson_right hw'

theorem greenFn_symm (z₁ z₂ : ℂ) : greenFn z₁ z₂ = greenFn z₂ z₁ := by
  unfold greenFn
  congr 1
  rw [norm_div, norm_div, norm_sub_rev z₁ z₂]
  congr 1
  rw [← Complex.norm_conj (1 - z₁ * conj z₂)]
  simp [map_sub, mul_comm]

/-- `|1 - z₁ z̄₂|² - |z₁ - z₂|² = (1 - |z₁|²)(1 - |z₂|²)`. -/
theorem normSq_one_sub_mul_conj_sub (z₁ z₂ : ℂ) :
    ‖1 - z₁ * conj z₂‖ ^ 2 - ‖z₁ - z₂‖ ^ 2 = (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem greenFn_neg {z₁ z₂ : ℂ} (h₁ : z₁ ∈ unitDisc) (h₂ : z₂ ∈ unitDisc) (h : z₁ ≠ z₂) :
    greenFn z₁ z₂ < 0 := by
  have n₁ : ‖z₁‖ < 1 := by simpa using h₁
  have n₂ : ‖z₂‖ < 1 := by simpa using h₂
  have hpos : 0 < (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg z₁, norm_nonneg z₂]
  have key := normSq_one_sub_mul_conj_sub z₁ z₂
  have hd : 0 < ‖z₁ - z₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hlt : ‖z₁ - z₂‖ < ‖1 - z₁ * conj z₂‖ := by
    nlinarith [norm_nonneg (1 - z₁ * conj z₂)]
  unfold greenFn
  rw [norm_div]
  apply Real.log_neg (div_pos hd (hd.trans hlt))
  rw [div_lt_one (hd.trans hlt)]
  exact hlt

theorem greenFn_nonpos {z₁ z₂ : ℂ} (h₁ : z₁ ∈ unitDisc) (h₂ : z₂ ∈ unitDisc) :
    greenFn z₁ z₂ ≤ 0 := by
  rcases eq_or_ne z₁ z₂ with rfl | h
  · simp [greenFn]
  · exact (greenFn_neg h₁ h₂ h).le

theorem WP2.circleIntegrable_greenFn (w : ℂ) (r : ℝ) :
    CircleIntegrable (fun v => greenFn w v) 0 r := by
  have e : (fun v => greenFn w v) = fun v => Real.log ‖(v - w) / (1 - v * conj w)‖ :=
    funext fun v => by rw [greenFn_symm]; rfl
  rw [e]
  exact MeromorphicOn.circleIntegrable_log_norm (fun z _ => by fun_prop)

/-- `P(·,ζ)` has circle means `1` on circles `|v| = ρ < 1` (mean-value property). -/
theorem circleAverage_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.circleAverage (fun v => poisson v ζ) 0 ρ = 1 :=
  WP2.circleAverage_poisson_left' hζ hρ

theorem WP2.lintegral_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫⁻ w, ENNReal.ofReal (poisson w ζ) ∂diskMeasure = 1 := by
  rw [WP2.lintegral_diskMeasure_ofReal (WP2.measurable_poisson_left ζ)
    (fun v hv => WP2.poisson_nonneg_of_norm_le hv.le)]
  · rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun r => ENNReal.ofReal (2 * r))
      (fun r hr => by
        rw [circleAverage_poisson_left hζ (by rw [abs_of_pos hr.1]; exact hr.2), mul_one]),
      ← ofReal_integral_eq_lintegral_ofReal, WP2.integral_Ioo_two_mul, ENNReal.ofReal_one]
    · exact ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg zero_le_two hr.1.le
  · intro r hr
    refine ContinuousOn.circleIntegrable' ((WP2.continuous_poisson_left_on ζ).mono ?_)
    intro v hv h
    rw [mem_sphere, dist_zero_right, abs_of_pos hr.1, h, hζ] at hv
    exact hr.2.ne' hv

theorem WP2.ae_poisson_nonneg (ζ : ℂ) : 0 ≤ᵐ[diskMeasure] fun w => poisson w ζ :=
  ae_diskMeasure_mem.mono fun v hv =>
    WP2.poisson_nonneg_of_norm_le (by simpa using (mem_ball_zero_iff.1 hv).le)

theorem integrable_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Integrable (fun w => poisson w ζ) diskMeasure := by
  refine ⟨(WP2.measurable_poisson_left ζ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (WP2.ae_poisson_nonneg ζ), WP2.lintegral_poisson_left hζ]
  exact ENNReal.one_lt_top

theorem integral_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, poisson w ζ ∂diskMeasure = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (WP2.ae_poisson_nonneg ζ)
    (WP2.measurable_poisson_left ζ).aestronglyMeasurable, WP2.lintegral_poisson_left hζ,
    ENNReal.toReal_one]

theorem WP2.lintegral_neg_greenFn {w : ℂ} (hw : ‖w‖ < 1) :
    ∫⁻ v, ENNReal.ofReal (-greenFn w v) ∂diskMeasure = ENNReal.ofReal ((1 - ‖w‖ ^ 2) / 2) := by
  have hw' : w ∈ unitDisc := by simpa using hw
  rw [WP2.lintegral_diskMeasure_ofReal (g := fun v => -greenFn w v)
    (WP2.measurable_greenFn_right w).neg
    (fun v hv => neg_nonneg.2 (greenFn_nonpos hw' (by simpa using hv)))
    (fun r _ => (WP2.circleIntegrable_greenFn w r).neg)]
  have hint : IntegrableOn (fun r : ℝ => -(2 * r * Real.log (max r ‖w‖))) (Ioo 0 1) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (WP2.intervalIntegrable_two_mul_log_max (norm_nonneg w) hw.le)).neg).mono_set
      Ioo_subset_Ioc_self
  rw [setLIntegral_congr_fun measurableSet_Ioo
      (g := fun r => ENNReal.ofReal (-(2 * r * Real.log (max r ‖w‖))))
      (fun r hr => by
        rw [WP2.circleAverage_neg', WP2.circleAverage_greenFn hw hr.1 hr.2.le, mul_neg]),
    ← ofReal_integral_eq_lintegral_ofReal hint, integral_neg,
    setIntegral_Ioo_eq_intervalIntegral zero_le_one,
    WP2.integral_two_mul_log_max (norm_nonneg w) hw.le]
  · ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1 : Real.log (max r ‖w‖) ≤ 0 :=
      Real.log_nonpos (le_max_of_le_left hr.1.le) (max_le hr.2.le hw.le)
    rw [Pi.zero_apply]
    nlinarith [hr.1]

theorem integrable_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    Integrable (fun v => greenFn w v) diskMeasure := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hnn : 0 ≤ᵐ[diskMeasure] fun v => -greenFn w v :=
    ae_diskMeasure_mem.mono fun v hv => neg_nonneg.2 (greenFn_nonpos hw hv)
  have h : Integrable (fun v => -greenFn w v) diskMeasure := by
    refine ⟨(WP2.measurable_greenFn_right w).neg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, WP2.lintegral_neg_greenFn hw']
    exact ENNReal.ofReal_lt_top
  simpa using h.neg

/-! ## Tools -/

/-- Polar coordinates on a centred disc. -/
theorem integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {ρ : ℝ} :
    ∫ v in ball (0 : ℂ) ρ, f v =
      ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2) :=
  WP2.integral_ball_eq_polar' f

/-- **Lemma G**: Green's second identity on the centred disc `|v| < ρ`. -/
theorem integral_ball_green_second {A B : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hA : ContDiffOn ℝ 2 A (ball 0 ρ')) (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) :
    ∫ v in ball (0 : ℂ) ρ, (A v * Δ B v - B v * Δ A v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) :=
  WP2.integral_ball_green_second' hρ hρρ' hA hB

/-- The approximate identity `2η/(|v-w|²+η)²`, with `η = c⁻²`, `c → ∞`. -/
theorem tendsto_integral_mollifier {ψ : ℂ → ℂ} {w : ℂ} (hw : w ∈ unitDisc)
    (hψ : ContinuousOn ψ (closedBall 0 1)) :
    Tendsto (fun c : ℝ => ∫ v in unitDisc,
        ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * ψ v)
      atTop (𝓝 (2 * π * ψ w)) :=
  WP2.tendsto_integral_mollifier' hw hψ

/-! ### Wirtinger computations of Laplacians -/

namespace WP2

theorem differentiableAt_sub_const' (c z : ℂ) : DifferentiableAt ℝ (fun x : ℂ => x - c) z :=
  differentiableAt_id.sub_const c

theorem differentiableAt_conj_sub_const (c z : ℂ) :
    DifferentiableAt ℝ (fun x : ℂ => conj (x - c)) z :=
  (differentiableAt_id.sub_const c).star

theorem wirt_sub_const' (c z : ℂ) : wirt (fun x => x - c) z = 1 := by
  have h : DifferentiableAt ℂ (fun x : ℂ => x - c) z := differentiableAt_id.sub_const c
  rw [wirt_of_differentiableAt h]
  simp

theorem wirtBar_sub_const' (c z : ℂ) : wirtBar (fun x => x - c) z = 0 :=
  wirtBar_of_differentiableAt (differentiableAt_id.sub_const c : DifferentiableAt ℂ _ z)

theorem wirt_conj_sub_const (c z : ℂ) : wirt (fun x => conj (x - c)) z = 0 := by
  rw [wirt_conj, wirtBar_sub_const', map_zero]

theorem wirtBar_conj_sub_const (c z : ℂ) : wirtBar (fun x => conj (x - c)) z = 1 := by
  rw [wirtBar_conj, wirt_sub_const', map_one]

/-- `N(x) = |x - c|²` as a complex polynomial in `x, x̄`. -/
def normSqSub (c x : ℂ) : ℂ := (x - c) * conj (x - c)

theorem normSqSub_eq (c x : ℂ) : normSqSub c x = ((‖x - c‖ ^ 2 : ℝ) : ℂ) := by
  rw [normSqSub, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem differentiableAt_normSqSub (c z : ℂ) : DifferentiableAt ℝ (normSqSub c) z :=
  (differentiableAt_sub_const' c z).mul (differentiableAt_conj_sub_const c z)

theorem contDiff_normSqSub (c : ℂ) : ContDiff ℝ 2 (normSqSub c) := by
  have h1 : ContDiff ℝ 2 (fun x : ℂ => x - c) := contDiff_id.sub contDiff_const
  exact h1.mul (Complex.conjCLE.contDiff.comp h1)

theorem wirt_normSqSub (c z : ℂ) : wirt (normSqSub c) z = conj (z - c) := by
  change wirt (fun x => (x - c) * conj (x - c)) z = _
  rw [wirt_mul (differentiableAt_sub_const' c z) (differentiableAt_conj_sub_const c z),
    wirt_sub_const', wirt_conj_sub_const]
  ring

theorem wirtBar_normSqSub (c z : ℂ) : wirtBar (normSqSub c) z = z - c := by
  change wirtBar (fun x => (x - c) * conj (x - c)) z = _
  rw [wirtBar_mul (differentiableAt_sub_const' c z) (differentiableAt_conj_sub_const c z),
    wirtBar_sub_const', wirtBar_conj_sub_const]
  ring

theorem wirt_normSqSub_pow (c z : ℂ) (n : ℕ) :
    wirt (fun x => normSqSub c x ^ n) z = n * normSqSub c z ^ (n - 1) * conj (z - c) := by
  have := wirt_comp (F := fun y : ℂ => y ^ n) (differentiableAt_pow n)
    (differentiableAt_normSqSub c z)
  rw [deriv_pow_field, wirt_normSqSub] at this
  exact this

theorem wirtBar_normSqSub_pow (c z : ℂ) (n : ℕ) :
    wirtBar (fun x => normSqSub c x ^ n) z = n * normSqSub c z ^ (n - 1) * (z - c) := by
  have := wirtBar_comp (F := fun y : ℂ => y ^ n) (differentiableAt_pow n)
    (differentiableAt_normSqSub c z)
  rw [deriv_pow_field, wirtBar_normSqSub] at this
  exact this

theorem wirt_wirtBar_normSqSub_pow (c z : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    wirt (fun x => (m : ℂ) * normSqSub c x ^ (m - 1) * (x - c)) z =
      (m : ℂ) ^ 2 * normSqSub c z ^ (m - 1) := by
  have hd0 : DifferentiableAt ℝ (fun x => normSqSub c x ^ (m - 1)) z :=
    (differentiableAt_normSqSub c z).pow _
  have hd1 : DifferentiableAt ℝ (fun x => (m : ℂ) * normSqSub c x ^ (m - 1)) z :=
    hd0.const_mul _
  rw [wirt_mul hd1 (differentiableAt_sub_const' c z), wirt_const_mul _ hd0,
    wirt_normSqSub_pow, wirt_sub_const']
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases n with _ | n
  · simp
  · have h : conj (z - c) * (z - c) = normSqSub c z := by rw [normSqSub]; ring
    simp only [Nat.add_sub_cancel]
    rw [show n + 1 = n + 1 from rfl, pow_succ (normSqSub c z) n, ← h]
    push_cast
    ring

theorem contDiffAt_two_wirtBar_one {φ : ℂ → ℂ} {v : ℂ} (hφ : ContDiffAt ℝ 2 φ v) :
    ContDiffAt ℝ 1 (wirtBar φ) v :=
  contDiffAt_wirtBar (n := 1) (by exact_mod_cast hφ)

theorem contDiffAt_two_wirt_one {φ : ℂ → ℂ} {v : ℂ} (hφ : ContDiffAt ℝ 2 φ v) :
    ContDiffAt ℝ 1 (wirt φ) v :=
  contDiffAt_wirt (n := 1) (by exact_mod_cast hφ)

/-- `Δ(|v-ζ|^{2k-2} φ) = |v-ζ|^{2k-4} W̃_k φ` (one-variable `W_k`), valid at every point. -/
theorem laplacian_norm_sub_pow_mul' {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ} {ζ v : ℂ}
    (hφ : ContDiffAt ℝ 2 φ v) :
    Δ (fun x => ((‖x - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ x) v =
      ((‖v - ζ‖ ^ (2 * k - 4) : ℝ) : ℂ) *
        (4 * (((k : ℂ) - 1) ^ 2 * φ v +
          ((k : ℂ) - 1) * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
          ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hF : (fun x => ((‖x - ζ‖ ^ (2 * (m + 1) - 2) : ℝ) : ℂ) * φ x) =
      fun x => normSqSub ζ x ^ m * φ x := by
    funext x
    rw [show 2 * (m + 1) - 2 = 2 * m by omega, pow_mul, ofReal_pow, normSqSub_eq]
  have hN : ContDiff ℝ 2 (fun x => normSqSub ζ x ^ m) := (contDiff_normSqSub ζ).pow m
  rw [hF, laplacian_eq_four_wirt_wirtBar (hN.contDiffAt.mul hφ)]
  have hev : ∀ᶠ x in 𝓝 v, DifferentiableAt ℝ φ x :=
    (hφ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have h1 : wirtBar (fun x => normSqSub ζ x ^ m * φ x) =ᶠ[𝓝 v]
      fun x => ((m : ℂ) * normSqSub ζ x ^ (m - 1) * (x - ζ)) * φ x +
        normSqSub ζ x ^ m * wirtBar φ x := by
    filter_upwards [hev] with x hx
    have hdN : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ m) x :=
      (differentiableAt_normSqSub ζ x).pow m
    rw [wirtBar_mul hdN hx, wirtBar_normSqSub_pow]
  have hdφ : DifferentiableAt ℝ φ v := hφ.differentiableAt (by simp)
  have hdφ' : DifferentiableAt ℝ (wirtBar φ) v :=
    (contDiffAt_two_wirtBar_one hφ).differentiableAt (by simp)
  have hd0 : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ (m - 1)) v :=
    (differentiableAt_normSqSub ζ v).pow _
  have hd2 : DifferentiableAt ℝ (fun x => (m : ℂ) * normSqSub ζ x ^ (m - 1) * (x - ζ)) v :=
    (hd0.const_mul _).mul (differentiableAt_sub_const' ζ v)
  have hd3 : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ m) v :=
    (differentiableAt_normSqSub ζ v).pow _
  have hp1 : DifferentiableAt ℝ
      (fun x => (m : ℂ) * normSqSub ζ x ^ (m - 1) * (x - ζ) * φ x) v := hd2.mul hdφ
  have hp2 : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ m * wirtBar φ x) v := hd3.mul hdφ'
  rw [wirt_congr h1, wirt_add hp1 hp2, wirt_mul hd2 hdφ, wirt_mul hd3 hdφ',
    wirt_wirtBar_normSqSub_pow ζ v hm, wirt_normSqSub_pow]
  rw [show 2 * (m + 1) - 4 = 2 * (m - 1) by omega, pow_mul, ofReal_pow, ← normSqSub_eq]
  have hpow : normSqSub ζ v ^ m = normSqSub ζ v ^ (m - 1) * normSqSub ζ v := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hpow]
  push_cast
  ring

/-! ### `Δ (P^m)` -/

/-- The Herglotz kernel `H(u) = (ζ+u)/(ζ-u)` and its derivative. -/
theorem hasDerivAt_herglotz {ζ u : ℂ} (hu : u ≠ ζ) :
    HasDerivAt (fun x => (ζ + x) / (ζ - x)) (2 * ζ / (ζ - u) ^ 2) u := by
  have hne : ζ - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  refine (((hasDerivAt_id u).const_add ζ).div ((hasDerivAt_id u).const_sub ζ) hne).congr_deriv ?_
  simp only [id]
  congr 1
  ring

theorem poisson_ofReal_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (u : ℂ) :
    ((poisson u ζ : ℝ) : ℂ) = (2 : ℂ)⁻¹ * ((ζ + u) / (ζ - u) + conj ((ζ + u) / (ζ - u))) := by
  rw [poisson_eq_re hζ, Complex.re_eq_add_conj]
  ring

theorem wirtBar_poisson {ζ u : ℂ} (hζ : ‖ζ‖ = 1) (hu : u ≠ ζ) :
    wirtBar (fun x => ((poisson x ζ : ℝ) : ℂ)) u = (2 : ℂ)⁻¹ * conj (2 * ζ / (ζ - u) ^ 2) := by
  have hH := hasDerivAt_herglotz (ζ := ζ) hu
  have hdH : DifferentiableAt ℂ (fun x => (ζ + x) / (ζ - x)) u := hH.differentiableAt
  have hdHr : DifferentiableAt ℝ (fun x => (ζ + x) / (ζ - x)) u := hdH.restrictScalars ℝ
  have hdHc : DifferentiableAt ℝ (fun x => conj ((ζ + x) / (ζ - x))) u := hdHr.star
  have e : (fun x => ((poisson x ζ : ℝ) : ℂ)) =
      fun x => (2 : ℂ)⁻¹ * ((ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) :=
    funext (poisson_ofReal_eq hζ)
  have hsum : DifferentiableAt ℝ
      (fun x => (ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) u := hdHr.add hdHc
  rw [e, wirtBar_const_mul _ hsum, wirtBar_add hdHr hdHc,
    wirtBar_of_differentiableAt hdH, wirtBar_conj, wirt_of_differentiableAt hdH, hH.deriv,
    zero_add]

theorem wirt_poisson {ζ u : ℂ} (hζ : ‖ζ‖ = 1) (hu : u ≠ ζ) :
    wirt (fun x => ((poisson x ζ : ℝ) : ℂ)) u = (2 : ℂ)⁻¹ * (2 * ζ / (ζ - u) ^ 2) := by
  have hH := hasDerivAt_herglotz (ζ := ζ) hu
  have hdH : DifferentiableAt ℂ (fun x => (ζ + x) / (ζ - x)) u := hH.differentiableAt
  have hdHr : DifferentiableAt ℝ (fun x => (ζ + x) / (ζ - x)) u := hdH.restrictScalars ℝ
  have hdHc : DifferentiableAt ℝ (fun x => conj ((ζ + x) / (ζ - x))) u := hdHr.star
  have e : (fun x => ((poisson x ζ : ℝ) : ℂ)) =
      fun x => (2 : ℂ)⁻¹ * ((ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) :=
    funext (poisson_ofReal_eq hζ)
  have hsum : DifferentiableAt ℝ
      (fun x => (ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) u := hdHr.add hdHc
  rw [e, wirt_const_mul _ hsum, wirt_add hdHr hdHc, wirt_conj, wirtBar_of_differentiableAt hdH,
    wirt_of_differentiableAt hdH, hH.deriv, map_zero, add_zero]

/-- `Δ(P(·,ζ)^m) = m(m-1) P^{m-2} |H'|²` off `ζ`. -/
theorem laplacian_poisson_pow {ζ v : ℂ} (hζ : ‖ζ‖ = 1) (hv : v ≠ ζ) {m : ℕ} (hm : 1 ≤ m) :
    Δ (fun x => ((poisson x ζ ^ m : ℝ) : ℂ)) v =
      (m : ℂ) * ((m : ℂ) - 1) * ((poisson v ζ : ℝ) : ℂ) ^ (m - 2) *
        ((4 / ‖ζ - v‖ ^ 4 : ℝ) : ℂ) := by
  set Pc : ℂ → ℂ := fun x => ((poisson x ζ : ℝ) : ℂ) with hPc
  have e : (fun x => ((poisson x ζ ^ m : ℝ) : ℂ)) = fun x => Pc x ^ m := by
    funext x; simp [hPc]
  have hPcd : ∀ {u : ℂ}, u ≠ ζ → ContDiffAt ℝ 2 Pc u := fun hu =>
    contDiffAt_ofReal_comp (contDiffAt_poisson_left hu)
  rw [e, laplacian_eq_four_wirt_wirtBar ((hPcd hv).pow m)]
  have hopen : ∀ᶠ u in 𝓝 v, u ≠ ζ := isOpen_ne.mem_nhds hv
  set H' : ℂ → ℂ := fun u => 2 * ζ / (ζ - u) ^ 2 with hH'
  have h1 : wirtBar (fun x => Pc x ^ m) =ᶠ[𝓝 v]
      fun u => ((m : ℂ) * Pc u ^ (m - 1)) * ((2 : ℂ)⁻¹ * conj (H' u)) := by
    filter_upwards [hopen] with u hu
    have := wirtBar_comp (F := fun y : ℂ => y ^ m) (differentiableAt_pow m)
      ((hPcd hu).differentiableAt (by simp))
    rw [deriv_pow_field, wirtBar_poisson hζ hu] at this
    exact this
  have hdP : DifferentiableAt ℝ Pc v := (hPcd hv).differentiableAt (by simp)
  have hdP1 : DifferentiableAt ℝ (fun u => Pc u ^ (m - 1)) v := hdP.pow _
  have hH'd : DifferentiableAt ℂ H' v := by
    have hne : (ζ - v) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hv))
    have hden : DifferentiableAt ℂ (fun u : ℂ => (ζ - u) ^ 2) v := by fun_prop
    exact (differentiableAt_const (2 * ζ)).div hden hne
  have hH'c : DifferentiableAt ℝ (fun u => conj (H' u)) v := (hH'd.restrictScalars ℝ).star
  rw [wirt_congr h1, wirt_mul ((hdP1.const_mul _)) (hH'c.const_mul _),
    wirt_const_mul _ hdP1, wirt_const_mul _ hH'c, wirt_conj, wirtBar_of_differentiableAt hH'd]
  have := wirt_comp (F := fun y : ℂ => y ^ (m - 1)) (differentiableAt_pow (m - 1)) hdP
  rw [deriv_pow_field, wirt_poisson hζ hv] at this
  rw [this]
  have hnorm : H' v * conj (H' v) = ((4 / ‖ζ - v‖ ^ 4 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hH']
    simp only [norm_div, norm_mul, norm_pow, hζ, Complex.norm_ofNat]
    push_cast
    ring
  rw [← hnorm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, show n + 1 + 1 - 2 = n by omega, map_zero, mul_zero, add_zero]
    push_cast
    ring

/-! ### `Δ K_η` -/

theorem ofReal_molKernel (w : ℂ) {η : ℝ} (hη : 0 < η) (x : ℂ) :
    ((molKernel w η x : ℝ) : ℂ) = (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η) -
      ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ) := by
  have hpos : 0 ≤ ‖x - w‖ ^ 2 + η := by positivity
  rw [molKernel, ofReal_sub, ofReal_mul, Complex.ofReal_log hpos, normSqSub_eq]
  push_cast
  ring

theorem slitPlane_normSqSub_add (w x : ℂ) {η : ℝ} (hη : 0 < η) :
    normSqSub w x + η ∈ slitPlane := by
  rw [normSqSub_eq, ← ofReal_add]
  exact Complex.ofReal_mem_slitPlane.2 (by positivity)

theorem wirtBar_log_normSqSub_add (w u : ℂ) {η : ℝ} (hη : 0 < η) :
    wirtBar (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) u =
      (2 : ℂ)⁻¹ * ((normSqSub w u + η)⁻¹ * (u - w)) := by
  have hN : DifferentiableAt ℝ (fun x => normSqSub w x + η) u :=
    (differentiableAt_normSqSub w u).add_const _
  have hlog : DifferentiableAt ℂ Complex.log (normSqSub w u + η) :=
    (Complex.hasDerivAt_log (slitPlane_normSqSub_add w u hη)).differentiableAt
  have hlogR : DifferentiableAt ℝ Complex.log (normSqSub w u + η) := hlog.restrictScalars ℝ
  have hcomp : DifferentiableAt ℝ (fun x => Complex.log (normSqSub w x + η)) u := by
    have := hlogR.comp u hN
    exact this
  rw [wirtBar_const_mul _ hcomp, wirtBar_comp (φ := fun x => normSqSub w x + η) hlog hN,
    (Complex.hasDerivAt_log (slitPlane_normSqSub_add w u hη)).deriv,
    wirtBar_add (differentiableAt_normSqSub w u) (differentiableAt_const _),
    wirtBar_normSqSub, wirtBar_of_differentiableAt (differentiableAt_const _), add_zero]

theorem laplacian_log_normSqSub_add (w v : ℂ) {η : ℝ} (hη : 0 < η) :
    Δ (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) v =
      ((2 * η / (‖v - w‖ ^ 2 + η) ^ 2 : ℝ) : ℂ) := by
  have hreal : (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) =
      fun x => ((2⁻¹ * Real.log (‖x - w‖ ^ 2 + η) : ℝ) : ℂ) := by
    funext x
    have hpos : 0 ≤ ‖x - w‖ ^ 2 + η := by positivity
    rw [ofReal_mul, Complex.ofReal_log hpos, normSqSub_eq]
    push_cast
    ring
  have hcd : ContDiffAt ℝ 2 (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) v := by
    rw [hreal]
    refine contDiffAt_ofReal_comp (contDiffAt_const.mul (ContDiffAt.log ?_ (by positivity)))
    exact ((contDiff_norm_sq ℝ).contDiffAt.comp v (contDiffAt_id.sub contDiffAt_const)).add
      contDiffAt_const
  rw [laplacian_eq_four_wirt_wirtBar hcd]
  have e : wirtBar (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) =
      fun u => (2 : ℂ)⁻¹ * ((normSqSub w u + η)⁻¹ * (u - w)) :=
    funext fun u => wirtBar_log_normSqSub_add w u hη
  have hne : normSqSub w v + η ≠ 0 := slitPlane_ne_zero (slitPlane_normSqSub_add w v hη)
  have hN : DifferentiableAt ℝ (fun x => normSqSub w x + η) v :=
    (differentiableAt_normSqSub w v).add_const _
  have hinv : DifferentiableAt ℝ (fun x => (normSqSub w x + η)⁻¹) v := by
    have := (differentiableAt_inv (𝕜 := ℝ) hne).comp v hN
    exact this
  have hprod : DifferentiableAt ℝ (fun x => (normSqSub w x + η)⁻¹ * (x - w)) v :=
    hinv.mul (differentiableAt_sub_const' w v)
  rw [e, wirt_const_mul _ hprod, wirt_mul hinv (differentiableAt_sub_const' w v),
    wirt_sub_const', wirt_comp (F := fun y : ℂ => y⁻¹) (φ := fun x => normSqSub w x + η)
      (differentiableAt_inv (𝕜 := ℂ) hne) hN,
    deriv_inv,
    wirt_add (differentiableAt_normSqSub w v) (differentiableAt_const _), wirt_normSqSub,
    wirt_of_differentiableAt (differentiableAt_const _), deriv_const, add_zero]
  have hc : conj (v - w) * (v - w) = normSqSub w v := by rw [normSqSub, mul_comm]
  rw [mul_assoc _ (conj (v - w)), hc]
  rw [normSqSub_eq] at hne ⊢
  push_cast at hne ⊢
  field_simp
  ring

/-- `Δ K_η = 2η/(|v-w|²+η)²` where `K_η` is smooth. -/
theorem laplacian_molKernel {w v : ℂ} {η : ℝ} (hη : 0 < η) (hv : 1 - conj w * v ≠ 0) :
    Δ (fun x => ((molKernel w η x : ℝ) : ℂ)) v = ((2 * η / (‖v - w‖ ^ 2 + η) ^ 2 : ℝ) : ℂ) := by
  have e : (fun x => ((molKernel w η x : ℝ) : ℂ)) =
      (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) -
        fun x => ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ) :=
    funext fun x => ofReal_molKernel w hη x
  have hH := (harmonicAt_log_norm_one_sub hv).comp_CLM ofRealCLM
  have h2 : ContDiffAt ℝ 2 (fun x => ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ)) v := hH.1
  have h1 : ContDiffAt ℝ 2 (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) v := by
    have : (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) =
        fun x => ((molKernel w η x : ℝ) : ℂ) + ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ) := by
      funext x
      rw [ofReal_molKernel w hη x]
      ring
    rw [this]
    exact (contDiffAt_ofReal_comp (contDiffAt_molKernel hη hv)).add h2
  rw [e, ContDiffAt.laplacian_sub h1 h2, laplacian_log_normSqSub_add w v hη]
  have h0 : Δ (fun x => ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ)) v = 0 := hH.2.eq_of_nhds
  rw [h0, sub_zero]

end WP2

/-- `Δ(|v-ζ|^{2k-2} φ) = |v-ζ|^{2k-4} W̃_k φ` (one-variable `W_k`), valid at every point. -/
theorem laplacian_norm_sub_pow_mul {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ} {ζ v : ℂ}
    (hφ : ContDiffAt ℝ 2 φ v) :
    Δ (fun x => ((‖x - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ x) v =
      ((‖v - ζ‖ ^ (2 * k - 4) : ℝ) : ℂ) *
        (4 * (((k : ℂ) - 1) ^ 2 * φ v +
          ((k : ℂ) - 1) * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
          ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)) :=
  WP2.laplacian_norm_sub_pow_mul' hk hφ

/-! ## Green's formulas -/

namespace WP2

/-! ### The mollified Green identity and its limit -/

theorem exists_radius {w : ℂ} (hw : ‖w‖ < 1) {R : ℝ} (hR : 1 < R) :
    ∃ ρ', 1 < ρ' ∧ ρ' ≤ R ∧ ρ' * ‖w‖ < 1 := by
  refine ⟨min R (2 / (1 + ‖w‖)), lt_min hR ?_, min_le_left _ _, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · calc min R (2 / (1 + ‖w‖)) * ‖w‖ ≤ 2 / (1 + ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)
      _ < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
          linarith

theorem one_sub_conj_mul_ne_zero_of_lt {w v : ℂ} {ρ' : ℝ} (hρ'w : ρ' * ‖w‖ < 1)
    (hv : ‖v‖ < ρ') : 1 - conj w * v ≠ 0 := by
  intro h
  have : ‖conj w * v‖ = 1 := by
    rw [sub_eq_zero] at h
    rw [← h, norm_one]
  rw [norm_mul, Complex.norm_conj] at this
  nlinarith [norm_nonneg w, norm_nonneg v]

theorem contDiffOn_molA {w : ℂ} {ρ' : ℝ} (hρ'w : ρ' * ‖w‖ < 1) {c : ℝ} (hc : c ≠ 0) :
    ContDiffOn ℝ 2 (fun v => ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ)) (ball 0 ρ') := fun v hv =>
  (contDiffAt_ofReal_comp (contDiffAt_molKernel (by positivity)
    (one_sub_conj_mul_ne_zero_of_lt hρ'w (by simpa using hv)))).contDiffWithinAt

theorem integrableOn_unitDisc_of_continuousOn {f : ℂ → ℂ} {ρ' : ℝ} (h1 : 1 < ρ')
    (hf : ContinuousOn f (ball 0 ρ')) : IntegrableOn f unitDisc :=
  ((hf.mono (closedBall_subset_ball h1)).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

/-- Lemma G for `K_η` and `φ` on the unit disc. -/
theorem green_repr_identity {φ : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) {ρ' : ℝ} (h1 : 1 < ρ')
    (hρ'w : ρ' * ‖w‖ < 1) (hφ : ContDiffOn ℝ 2 φ (ball 0 ρ')) {c : ℝ} (hc : c ≠ 0) :
    (∫ v in unitDisc, ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ) * Δ φ v) -
        ∫ v in unitDisc, ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * φ v =
      ∫ θ in (0 : ℝ)..2 * π, (((molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ) : ℝ) : ℂ) *
          fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) -
        φ (circleMap 0 1 θ) * (molRay w (c ^ 2)⁻¹ θ : ℂ)) := by
  have hη : 0 < (c ^ 2)⁻¹ := by positivity
  have hA := contDiffOn_molA hρ'w hc
  have hG := integral_ball_green_second' one_pos h1 hA hφ
  have hmem : ∀ θ : ℝ, circleMap 0 1 θ ∈ ball (0 : ℂ) ρ' := fun θ => by
    simpa using h1
  have hrad : ∀ θ : ℝ, fderiv ℝ (fun v => ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ))
      (circleMap 0 1 θ) (circleMap 0 1 θ) = (molRay w (c ^ 2)⁻¹ θ : ℂ) := fun θ =>
    fderiv_radial_eq ((hA.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hmem θ))) ((hasDerivAt_molKernel_ray hw hη.le θ).ofReal_comp)
  simp only [hrad, ofReal_one, one_mul] at hG
  rw [← hG, ← integral_sub]
  · refine setIntegral_congr_fun measurableSet_ball (fun v hv => ?_)
    have hv' : ‖v‖ < ρ' := by
      have : ‖v‖ < 1 := by simpa using hv
      linarith
    rw [laplacian_molKernel hη (one_sub_conj_mul_ne_zero_of_lt hρ'w hv'), mul_comm (φ v)]
  · exact integrableOn_unitDisc_of_continuousOn h1
      (hA.continuousOn.mul (continuousOn_laplacian_of_contDiffOn_ball hφ))
  · refine integrableOn_unitDisc_of_continuousOn h1 (ContinuousOn.mul ?_ hφ.continuousOn)
    refine (continuous_ofReal.comp (Continuous.div continuous_const (by fun_prop)
      (fun v => by positivity))).continuousOn

theorem eventually_inv_sq_le_one : ∀ᶠ c : ℝ in atTop, 0 < (c ^ 2)⁻¹ ∧ (c ^ 2)⁻¹ ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1] with c hc
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hc)⟩

theorem ae_ne_restrict (w : ℂ) (s : Set ℂ) : ∀ᵐ v ∂(volume.restrict s), v ≠ w :=
  ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton w))

/-- The interior term: `∫_𝔻 K_η Δφ → ∫_𝔻 G(w,·) Δφ` (dominated convergence). -/
theorem tendsto_green_repr_interior {φ : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) {ρ' : ℝ} (h1 : 1 < ρ')
    (hρ'w : ρ' * ‖w‖ < 1) (hφ : ContDiffOn ℝ 2 φ (ball 0 ρ')) :
    Tendsto (fun c : ℝ => ∫ v in unitDisc, ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ) * Δ φ v) atTop
      (𝓝 (∫ v in unitDisc, (greenFn w v : ℂ) * Δ φ v)) := by
  have hΔ := continuousOn_laplacian_of_contDiffOn_ball hφ
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hΔ.mono (closedBall_subset_ball h1))
  set Cm := |2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖)|
  have : IsFiniteMeasure (volume.restrict unitDisc) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hGi : Integrable (fun v => greenFn w v) (volume.restrict unitDisc) :=
    integrable_diskMeasure_iff.1 (integrable_greenFn (by simpa using hw))
  refine tendsto_integral_filter_of_dominated_convergence (fun v => (|greenFn w v| + Cm) * C₂)
    ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with c hc
    exact (((contDiffOn_molA hρ'w hc).continuousOn.mul hΔ).mono
      (ball_subset_ball h1.le)).aestronglyMeasurable measurableSet_ball
  · filter_upwards [eventually_inv_sq_le_one] with c hc
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_restrict w unitDisc] with v hv hvw
    have hv' : ‖v‖ < 1 := by simpa using hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_molKernel_le hw hv' hvw hc.1 hc.2)
      (hC₂ v (ball_subset_closedBall hv)) (norm_nonneg _) (by positivity)
  · exact (hGi.abs.add (integrable_const Cm)).mul_const C₂
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_restrict w unitDisc] with v hv hvw
    have hv' : ‖v‖ < 1 := by simpa using hv
    exact (((continuous_ofReal.tendsto _).comp
      (tendsto_molKernel hvw (one_sub_conj_mul_ne_zero hw hv'.le))).mul_const (Δ φ v))

theorem continuous_molRay {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) :
    Continuous fun θ => molRay w η θ := by
  have hpos : ∀ θ : ℝ, 0 < ‖circleMap 0 1 θ - w‖ := fun θ => by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    linarith
  unfold molRay
  have hnum₁ : Continuous fun θ => 1 - (w * conj (circleMap 0 1 θ)).re := by fun_prop
  have hden₁ : Continuous fun θ => ‖circleMap 0 1 θ - w‖ ^ 2 + η := by fun_prop
  have hnum₂ : Continuous fun θ => ‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re := by fun_prop
  have hden₂ : Continuous fun θ => ‖circleMap 0 1 θ - w‖ ^ 2 := by fun_prop
  refine Continuous.sub (hnum₁.div hden₁ fun θ => ?_) (hnum₂.div hden₂ fun θ => ?_)
  · exact (add_pos_of_pos_of_nonneg (pow_pos (hpos θ) 2) hη).ne'
  · exact (pow_pos (hpos θ) 2).ne'


/-- The boundary term converges to `-∫ P(w,·) φ`. -/
theorem tendsto_green_repr_boundary {φ : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) {ρ' : ℝ} (h1 : 1 < ρ')
    (hρ'w : ρ' * ‖w‖ < 1) (hφ : ContDiffOn ℝ 2 φ (ball 0 ρ')) :
    Tendsto (fun c : ℝ => ∫ θ in (0 : ℝ)..2 * π,
        (((molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ) : ℝ) : ℂ) *
          fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) -
        φ (circleMap 0 1 θ) * (molRay w (c ^ 2)⁻¹ θ : ℂ))) atTop
      (𝓝 (∫ θ in (0 : ℝ)..2 * π,
        -((poisson w (circleMap 0 1 θ) : ℂ) * φ (circleMap 0 1 θ)))) := by
  have hmem : ∀ θ : ℝ, circleMap 0 1 θ ∈ ball (0 : ℂ) ρ' := fun θ => by
    simpa using h1
  have hφc : Continuous fun θ => φ (circleMap 0 1 θ) :=
    hφ.continuousOn.comp_continuous (continuous_circleMap 0 1) hmem
  have hDc : Continuous fun θ => fderiv ℝ φ (circleMap 0 1 θ) :=
    (hφ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous
      (continuous_circleMap 0 1) hmem
  have hDc' : Continuous fun θ => fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) :=
    hDc.clm_apply (continuous_circleMap 0 1)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφc.continuousOn (s := Icc 0 (2 * π)))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hDc.continuousOn (s := Icc 0 (2 * π)))
  set MK := 2⁻¹ * (|Real.log ((1 - ‖w‖) ^ 2)| + |Real.log 5|) +
    (|Real.log (1 - ‖w‖)| + |Real.log 2|)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => MK * C₁ + C₀ * (4 / (1 - ‖w‖) ^ 2)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_ne_atTop 0] with c hc
    have hA : Continuous fun θ => ((molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ) : ℝ) : ℂ) :=
      (contDiffOn_molA hρ'w hc).continuousOn.comp_continuous (continuous_circleMap 0 1) hmem
    have hR : Continuous fun θ => (molRay w (c ^ 2)⁻¹ θ : ℂ) :=
      continuous_ofReal.comp (continuous_molRay hw (by positivity))
    exact ((hA.mul hDc').sub (hφc.mul hR)).aestronglyMeasurable
  · filter_upwards [eventually_inv_sq_le_one] with c hc
    refine Eventually.of_forall fun θ hθ => ?_
    have hθ' : θ ∈ Icc 0 (2 * π) := by
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact ⟨hθ.1.le, hθ.2⟩
    have hD : ‖fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ)‖ ≤ C₁ := by
      refine ((fderiv ℝ φ (circleMap 0 1 θ)).le_opNorm _).trans ?_
      rw [norm_circleMap_one, mul_one]
      exact hC₁ θ hθ'
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_molKernel_circle_le hw hc.1.le hc.2 θ) hD (norm_nonneg _)
        (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hC₀ θ hθ') (abs_molRay_le hw hc.1.le θ) (abs_nonneg _)
        ((norm_nonneg _).trans (hC₀ θ hθ'))
  · refine Eventually.of_forall fun θ _ => ?_
    have h1' := ((continuous_ofReal.tendsto _).comp (tendsto_molKernel_circle hw θ)).mul_const
      (fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ))
    have h2' := ((continuous_ofReal.tendsto _).comp (tendsto_molRay hw θ)).const_mul
      (φ (circleMap 0 1 θ))
    have := h1'.sub h2'
    simp only [ofReal_zero, zero_mul, zero_sub] at this
    rwa [mul_comm] at this

end WP2

/-- **Lemma 2.1(a)** (Green representation formula). -/
theorem green_representation {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {w : ℂ} (hw : w ∈ unitDisc) :
    φ w = ∫ ζ, (poisson w ζ : ℂ) * φ ζ ∂circleMeasure +
      (1 / 2 : ℂ) * ∫ v, (greenFn w v : ℂ) * Δ φ v ∂diskMeasure := by
  obtain ⟨R, hR, hφR⟩ := hφ
  have hw' : ‖w‖ < 1 := by simpa using hw
  obtain ⟨ρ', h1, hρ'R, hρ'w⟩ := WP2.exists_radius hw' hR
  have hφ' : ContDiffOn ℝ 2 φ (ball 0 ρ') := hφR.mono (ball_subset_ball hρ'R)
  have hψ : ContinuousOn φ (closedBall 0 1) := hφ'.continuousOn.mono (closedBall_subset_ball h1)
  have hlim := (WP2.tendsto_green_repr_interior hw' h1 hρ'w hφ').sub
    (tendsto_integral_mollifier hw hψ)
  have heq := (eventually_ne_atTop (0 : ℝ)).mono fun c hc =>
    WP2.green_repr_identity (φ := φ) hw' h1 hρ'w hφ' hc
  have key := tendsto_nhds_unique (hlim.congr' heq)
    (WP2.tendsto_green_repr_boundary hw' h1 hρ'w hφ')
  rw [intervalIntegral.integral_neg] at key
  have hP0 : ContinuousOn (fun ζ => poisson w ζ) (sphere 0 1) := by
    unfold poisson
    have hden : Continuous fun ζ : ℂ => ‖ζ - w‖ ^ 2 := by fun_prop
    refine continuousOn_const.div hden.continuousOn (fun ζ hζ => ?_)
    have hζ' : ‖ζ‖ = 1 := by simpa using hζ
    have : ζ - w ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      rw [h] at hζ'
      linarith
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 this)
  have hP : ContinuousOn (fun ζ => (poisson w ζ : ℂ) * φ ζ) (sphere 0 1) :=
    (continuous_ofReal.comp_continuousOn hP0).mul (hψ.mono sphere_subset_closedBall)
  rw [integral_circleMeasure (WP2.aestronglyMeasurable_circleMeasure_of_continuousOn hP),
    Real.circleAverage_def, WP2.integral_diskMeasure_eq, Complex.real_smul, Complex.real_smul]
  have hI : ∫ v in unitDisc, (greenFn w v : ℂ) * Δ φ v = 2 * π * φ w -
      ∫ θ in (0 : ℝ)..2 * π, (poisson w (circleMap 0 1 θ) : ℂ) * φ (circleMap 0 1 θ) := by
    linear_combination key
  rw [hI]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  push_cast
  field_simp
  ring

/-- `∫_𝔻 G(w,v) dμ(v) = (|w|²-1)/2`. -/
theorem integral_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ v, greenFn w v ∂diskMeasure = (‖w‖ ^ 2 - 1) / 2 := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hnn : 0 ≤ᵐ[diskMeasure] fun v => -greenFn w v :=
    ae_diskMeasure_mem.mono fun v hv => neg_nonneg.2 (greenFn_nonpos hw hv)
  have h := integral_eq_lintegral_of_nonneg_ae hnn
    (WP2.measurable_greenFn_right w).neg.aestronglyMeasurable
  rw [WP2.lintegral_neg_greenFn hw', ENNReal.toReal_ofReal (by nlinarith [norm_nonneg w]),
    integral_neg] at h
  linarith

theorem integrable_greenFn_prod :
    Integrable (fun z : ℂ × ℂ => greenFn z.1 z.2) (diskMeasure.prod diskMeasure) := by
  have hm : Measurable (fun z : ℂ × ℂ => greenFn z.1 z.2) := by
    unfold greenFn
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_diskMeasure_mem] with x hx using integrable_greenFn hx
  · have h : (fun x => ∫ y, ‖greenFn x y‖ ∂diskMeasure) =ᵐ[diskMeasure]
        fun x => (1 - ‖x‖ ^ 2) / 2 := by
      filter_upwards [ae_diskMeasure_mem] with x hx
      have : ∫ y, ‖greenFn x y‖ ∂diskMeasure = ∫ y, -greenFn x y ∂diskMeasure :=
        integral_congr_ae (ae_diskMeasure_mem.mono fun y hy => by
          simp only [Real.norm_eq_abs, abs_of_nonpos (greenFn_nonpos hx hy)])
      rw [this, integral_neg, integral_greenFn hx]
      ring
    refine Integrable.congr ?_ h.symm
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_diskMeasure_mem] with x hx
    have hx' : ‖x‖ < 1 := by simpa using hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [norm_nonneg x]

namespace WP2

/-! ### Interior terms of Green's identity for `P^m` and `|v-ζ|^{2m} φ` -/

/-- `W̃φ`, the bounded factor of `Δ(|v-ζ|^{2m} φ) = |v-ζ|^{2m-2} W̃φ`. -/
def wTilde (ζ : ℂ) (m : ℕ) (φ : ℂ → ℂ) (v : ℂ) : ℂ :=
  4 * ((m : ℂ) ^ 2 * φ v + m * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
    ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)

theorem continuousOn_wTilde {φ : ℂ → ℂ} {R : ℝ} (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (ζ : ℂ)
    (m : ℕ) : ContinuousOn (wTilde ζ m φ) (ball 0 R) := by
  intro x hx
  have hφx : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (isOpen_ball.mem_nhds hx)
  have c1 : ContinuousAt φ x := hφx.continuousAt
  have c2 : ContinuousAt (wirtBar φ) x := (contDiffAt_two_wirtBar_one hφx).continuousAt
  have c3 : ContinuousAt (wirt φ) x := (contDiffAt_two_wirt_one hφx).continuousAt
  have c4 : ContinuousAt (wirt (wirtBar φ)) x :=
    (contDiffAt_wirt (n := 0) (by simpa using contDiffAt_two_wirtBar_one hφx)).continuousAt
  unfold wTilde
  refine ContinuousAt.continuousWithinAt ?_
  fun_prop

theorem poisson_mul_norm_sq {ζ v : ℂ} (hv : v ≠ ζ) : poisson v ζ * ‖v - ζ‖ ^ 2 = 1 - ‖v‖ ^ 2 := by
  have : ‖v - ζ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hv)
  rw [poisson, norm_sub_rev ζ v]
  field_simp

theorem interior_A {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hm : 1 ≤ m) {φ : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {v : ℂ} (hv : v ∈ unitDisc) :
    ((poisson v ζ ^ m : ℝ) : ℂ) * Δ (fun x => ((‖x - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ x) v =
      ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v := by
  have hφv : ContDiffAt ℝ 2 φ v :=
    hφ.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hv))
  have h := laplacian_norm_sub_pow_mul' (k := m + 1) (by omega) (ζ := ζ) hφv
  rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) - 4 = 2 * (m - 1) by omega] at h
  have hvζ : v ≠ ζ := ne_of_mem_unitDisc hζ hv
  have hpow : poisson v ζ ^ m * ‖v - ζ‖ ^ (2 * (m - 1)) =
      poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) := by
    rw [← poisson_mul_norm_sq hvζ, mul_pow, pow_mul, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hm]
  rw [h, ← hpow, wTilde]
  push_cast
  ring

theorem interior_B {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hm : 1 ≤ m) (φ : ℂ → ℂ) {v : ℂ}
    (hv : v ∈ unitDisc) :
    ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v * Δ (fun x => ((poisson x ζ ^ m : ℝ) : ℂ)) v =
      4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v := by
  have hvζ : v ≠ ζ := ne_of_mem_unitDisc hζ hv
  rw [laplacian_poisson_pow hζ hvζ hm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases n with _ | n
  · simp
  · have hd : ‖v - ζ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hvζ)
    have hpd := poisson_mul_norm_sq hvζ
    rw [show n + 1 + 1 - 2 = n by omega]
    have key : ‖v - ζ‖ ^ (2 * (n + 1 + 1)) * poisson v ζ ^ n * (4 / ‖ζ - v‖ ^ 4) =
        4 * (1 - ‖v‖ ^ 2) ^ n := by
      rw [← hpd, norm_sub_rev ζ v]
      field_simp
      ring
    calc _ = ((n + 1 + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) - 1) *
          (((‖v - ζ‖ ^ (2 * (n + 1 + 1)) * poisson v ζ ^ n * (4 / ‖ζ - v‖ ^ 4)) : ℝ) : ℂ) *
            φ v := by
          push_cast
          ring
      _ = _ := by
          rw [key]
          push_cast
          ring

theorem integrableOn_interior_A {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) {φ : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    IntegrableOn (fun v => ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v)
      unitDisc := by
  obtain ⟨CW, hCW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((continuousOn_wTilde hφ ζ m).mono (closedBall_subset_ball hR))
  have hP : IntegrableOn (fun v => poisson v ζ) unitDisc :=
    integrable_diskMeasure_iff.1 (integrable_poisson_left hζ)
  refine Integrable.mono' (hP.mul_const CW) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    have hPc : ContinuousOn (fun v => poisson v ζ) unitDisc :=
      (continuous_poisson_left_on ζ).mono fun v hv => ne_of_mem_unitDisc hζ hv
    exact (continuous_ofReal.comp_continuousOn
      (hPc.mul (Continuous.continuousOn (by fun_prop)))).mul
      ((continuousOn_wTilde hφ ζ m).mono (ball_subset_ball hR.le))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    have hv' : ‖v‖ < 1 := by simpa using hv
    have hP0 : 0 ≤ poisson v ζ := poisson_nonneg_of_norm_le hv'.le
    have h0 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have h1 : (1 - ‖v‖ ^ 2) ^ (m - 1) ≤ 1 := pow_le_one₀ h0 (by nlinarith [norm_nonneg v])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hP0 (pow_nonneg h0 _))]
    calc poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) * ‖wTilde ζ m φ v‖ ≤ poisson v ζ * 1 * CW :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hP0) (hCW v (ball_subset_closedBall hv))
            (norm_nonneg _) (by positivity)
      _ = poisson v ζ * CW := by ring

theorem integrableOn_interior_B (m : ℕ) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    IntegrableOn (fun v => 4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v)
      unitDisc :=
  integrableOn_unitDisc_of_continuousOn hR
    ((Continuous.continuousOn (by fun_prop)).mul hφ.continuousOn)

/-- Green's identity for `P(·,ζ)^m` and `|v-ζ|^{2m} φ` on `|v| < ρ`, in the limit `ρ → 1⁻`. -/
theorem tendsto_green_aux {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hm : 1 ≤ m) {φ : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ) (𝓝[<] 1)
      (𝓝 (∫ v in unitDisc,
        (((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v -
          4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v))) := by
  have heq : EqOn (fun v => ((poisson v ζ ^ m : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) v -
      ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v * Δ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) v)
      (fun v => ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v -
        4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v) unitDisc :=
    fun v hv => by
      simp only
      rw [interior_A hζ hm hR hφ hv, interior_B hζ hm φ hv]
  have hint := (integrableOn_interior_A hζ m hR hφ).sub (integrableOn_interior_B m hR hφ)
  have h := tendsto_setIntegral_ball (hint.congr_fun heq.symm measurableSet_ball)
  rw [setIntegral_congr_fun measurableSet_ball heq] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
  exact integral_ball_eq_bndTerm hζ hR hφ m hρ.1 hρ.2

end WP2

/-- **Lemma 2.1(b)** (local Douglas formula). -/
theorem green_boundary {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ ξ, φ ξ ∂circleMeasure =
      (1 / 4 : ℂ) * ∫ w, (poisson w ζ : ℂ) * Δ (fun v => ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * φ v) w
        ∂diskMeasure := by
  obtain ⟨R, hR, hφR⟩ := hφ
  have key := tendsto_nhds_unique (WP2.tendsto_green_aux hζ le_rfl hR hφR)
    (WP2.tendsto_bndTerm_integral_one hζ hR hφR)
  have hA : ∫ v in unitDisc, (poisson v ζ : ℂ) * Δ (fun v => ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * φ v) v =
      ∫ v in unitDisc, (((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (1 - 1) : ℝ) : ℂ) * WP2.wTilde ζ 1 φ v -
        4 * ((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (1 - 2) : ℝ) : ℂ) * φ v) := by
    refine setIntegral_congr_fun measurableSet_ball (fun v hv => ?_)
    have := WP2.interior_A hζ le_rfl hR hφR hv
    simp only [pow_one, mul_one] at this
    simp only [this, Nat.cast_one, sub_self, mul_zero, zero_mul, sub_zero]
  have hcont : ContinuousOn φ (sphere 0 1) :=
    hφR.continuousOn.mono (sphere_subset_ball hR)
  rw [integral_circleMeasure (WP2.aestronglyMeasurable_circleMeasure_of_continuousOn hcont),
    Real.circleAverage_def, WP2.integral_diskMeasure_eq, hA, key, Complex.real_smul,
    Complex.real_smul]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  push_cast
  field_simp
  ring

/-- **Lemma 3.3** (weighted local Douglas formula), `k ≥ 3`. -/
theorem green_boundary_weighted {k : ℕ} (hk : 3 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂weightedDiskMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  obtain ⟨R, hR, hφR⟩ := hφ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  rw [Nat.add_sub_cancel, show 2 * (m + 1) - 2 = 2 * m by omega]
  have key := tendsto_nhds_unique (WP2.tendsto_green_aux hζ (by omega) hR hφR)
    (WP2.tendsto_bndTerm_integral_zero hζ hR hφR hm)
  rw [integral_sub (WP2.integrableOn_interior_A hζ m hR hφR)
    (WP2.integrableOn_interior_B m hR hφR), sub_eq_zero] at key
  have hA : ∫ v in unitDisc, ((poisson v ζ ^ m : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) v =
      ∫ v in unitDisc, ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * WP2.wTilde ζ m φ v :=
    setIntegral_congr_fun measurableSet_ball (fun v hv => WP2.interior_A hζ (by omega) hR hφR hv)
  have hdm : Measurable fun w => ENNReal.ofReal (diskWeight m w) :=
    ENNReal.measurable_ofReal.comp (by unfold diskWeight; fun_prop)
  have hB : ∫ v in unitDisc, (ENNReal.ofReal (diskWeight m v)).toReal • φ v =
      ∫ v in unitDisc, ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v := by
    refine setIntegral_congr_fun measurableSet_ball (fun v hv => ?_)
    have hv' : ‖v‖ < 1 := by simpa using hv
    have h0 : 0 ≤ diskWeight m v := by
      unfold diskWeight
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      exact mul_nonneg (by linarith) (pow_nonneg (by nlinarith [norm_nonneg v]) _)
    rw [ENNReal.toReal_ofReal h0, Complex.real_smul, diskWeight]
    push_cast
    ring
  have hB' : ∫ v in unitDisc, 4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v =
      4 * m * ∫ v in unitDisc, ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v := by
    rw [← integral_const_mul]
    congr 1
    ext v
    ring
  rw [weightedDiskMeasure, integral_withDensity_eq_integral_toReal_smul hdm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), WP2.integral_diskMeasure_eq,
    WP2.integral_diskMeasure_eq, hA, key, hB, hB', Complex.real_smul, Complex.real_smul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast
  simp only [add_sub_cancel_right]
  field_simp

/-- Uniform version of Lemmas 2.1(b) and 3.3: for `k ≥ 2`, with `ν₁ = m` and `ν_k = μ_k`. -/
theorem green_boundary_chain {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂chainMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [show 2 - 1 = 1 from rfl, chainMeasure_one, green_boundary hφ hζ]
    norm_num
  · rw [chainMeasure_of_two_le (by omega)]
    exact green_boundary_weighted hk3 hφ hζ

end RudinDiag
```
<!-- /lean-source -->

### Helper modules of this work package

<!-- lean-source: RudinDiag/WP2/LemmaG.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import Mathlib

/-!
# Green's second identity on centred discs (Lemma G)

For `A, B` of class `C²` on a disc `|v| < ρ'` and `0 < ρ < ρ'`,
`∫_{|v|<ρ} (A ΔB - B ΔA) = ρ ∫₀^{2π} (A ∂ᵣB - B ∂ᵣA)(ρ e^{iθ}) dθ`.

The proof works in polar coordinates `(r, θ) ∈ (0, ρ) × (-π, π)`.  With `z = r e^{iθ}`,
`e = e^{iθ}`, the integrand `r (A ΔB - B ΔA)(z)` is `∂ᵣ h + ∂_θ g` with
`h = r (A DB(z) e - B DA(z) e)` and `g = A DB(z)(ie) - B DA(z)(ie)`, both of which are
`C¹` up to `r = 0`.  The fundamental theorem of calculus in `r` (for `h`) and in `θ` (for `g`,
using `2π`-periodicity) then gives the formula.

Blueprint: `blueprint/modules/05-green-disc.md`, §2.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped Laplacian Real

namespace RudinDiag.WP2

/-! ## Polar coordinates on a centred disc -/

/-- Polar coordinates on a centred disc. -/
theorem integral_ball_eq_polar' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {ρ : ℝ} :
    ∫ v in ball (0 : ℂ) ρ, f v =
      ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2) := by
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm, ht,
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
  congr 1
  ext ⟨r, θ⟩
  have hc : (Complex.polarCoord.symm (r, θ)) = circleMap 0 r θ := by
    simp [circleMap, Complex.exp_mul_I]
  have hn : ‖circleMap 0 r θ‖ = |r| := by simp
  simp only [indicator, mem_prod, mem_Ioi, mem_Ioo, mem_ball, dist_zero_right, hc, hn]
  by_cases h1 : 0 < r
  · rw [abs_of_pos h1]
    by_cases h2 : r < ρ <;> by_cases h3 : -π < θ ∧ θ < π <;> simp [h1, h2, h3]
  · simp [h1]

/-! ## Derivatives along rays and circles -/

theorem circleMap_zero_eq_mul (r θ : ℝ) : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp [circleMap_zero]

theorem hasDerivAt_circleMap_radius (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => circleMap 0 s θ) (circleMap 0 1 θ) r := by
  have e : (fun s : ℝ => circleMap 0 s θ) = fun s : ℝ => (s : ℂ) * circleMap 0 1 θ :=
    funext fun s => circleMap_zero_eq_mul s θ
  rw [e]
  simpa using ((hasDerivAt_id r).ofReal_comp).mul_const (circleMap 0 1 θ)

theorem hasDerivAt_circleMap_angle (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => circleMap 0 r t) ((r : ℂ) * (I * circleMap 0 1 θ)) θ := by
  refine (hasDerivAt_circleMap 0 r θ).congr_deriv ?_
  rw [circleMap_zero_eq_mul r θ]
  ring

theorem clm_ofReal_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (r : ℝ) (x : ℂ) : L ((r : ℂ) * x) = r • L x := by
  rw [← Complex.real_smul, map_smul]

variable {F : ℂ → ℂ} {r θ : ℝ}

/-- Radial derivative of `F(r e^{iθ})`. -/
theorem hasDerivAt_radial (hF : DifferentiableAt ℝ F (circleMap 0 r θ)) :
    HasDerivAt (fun s : ℝ => F (circleMap 0 s θ))
      (fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
  hF.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_circleMap_radius r θ)

/-- Angular derivative of `F(r e^{iθ})`. -/
theorem hasDerivAt_angular (hF : DifferentiableAt ℝ F (circleMap 0 r θ)) :
    HasDerivAt (fun t : ℝ => F (circleMap 0 r t))
      ((r : ℂ) * fderiv ℝ F (circleMap 0 r θ) (I * circleMap 0 1 θ)) θ := by
  refine (hF.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap_angle r θ)).congr_deriv ?_
  rw [clm_ofReal_mul, Complex.real_smul]

/-- Radial derivative of `DF(r e^{iθ})(e^{iθ})`. -/
theorem hasDerivAt_radial_fderiv (hF : DifferentiableAt ℝ (fderiv ℝ F) (circleMap 0 r θ)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ F (circleMap 0 s θ) (circleMap 0 1 θ))
      (fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (circleMap 0 1 θ) (circleMap 0 1 θ)) r := by
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ F (circleMap 0 s θ))
      (fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
    hF.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_circleMap_radius r θ)
  have h2 : HasDerivAt (fun _ : ℝ => circleMap 0 1 θ) 0 r := hasDerivAt_const r _
  simpa using h1.clm_apply h2

/-- Angular derivative of `DF(r e^{iθ})(i e^{iθ})`. -/
theorem hasDerivAt_angular_fderiv (hF : DifferentiableAt ℝ (fderiv ℝ F) (circleMap 0 r θ)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (circleMap 0 r t) (I * circleMap 0 1 t))
      ((r : ℂ) * fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (I * circleMap 0 1 θ)
          (I * circleMap 0 1 θ) - fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ)) θ := by
  have hu : HasDerivAt (fun t : ℝ => I * circleMap 0 1 t) (-circleMap 0 1 θ) θ := by
    refine ((hasDerivAt_circleMap 0 1 θ).const_mul I).congr_deriv ?_
    rw [mul_comm (circleMap 0 1 θ) I, ← mul_assoc, I_mul_I, neg_one_mul]
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ F (circleMap 0 r t))
      (fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) ((r : ℂ) * (I * circleMap 0 1 θ))) θ :=
    hF.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap_angle r θ)
  refine (h1.clm_apply hu).congr_deriv ?_
  simp only [map_neg, clm_ofReal_mul, smul_apply, Complex.real_smul]
  ring

/-- The Laplacian in a rotated orthonormal frame `{e^{iθ}, i e^{iθ}}`. -/
theorem laplacian_eq_rotated (F : ℂ → ℂ) (z : ℂ) (θ : ℝ) :
    Δ F z = fderiv ℝ (fderiv ℝ F) z (circleMap 0 1 θ) (circleMap 0 1 θ) +
      fderiv ℝ (fderiv ℝ F) z (I * circleMap 0 1 θ) (I * circleMap 0 1 θ) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set D := fderiv ℝ (fderiv ℝ F) z
  have he : circleMap 0 1 θ = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    simp [circleMap, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Complex.real_smul]
  have hie : I * circleMap 0 1 θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • I := by
    rw [he]
    simp only [Complex.real_smul, ofReal_neg, mul_one]
    ring_nf
    rw [I_sq]
    ring
  rw [hie, he]
  simp only [map_add, map_smul, add_apply, smul_apply]
  simp only [Complex.real_smul, ofReal_neg]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, Real.cos_sq_add_sin_sq, ofReal_one]
  linear_combination (-(D 1 1) - D I I) * hcs

/-! ## Regularity of `C²` functions on a disc -/

theorem differentiableAt_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ'))
    {z : ℂ} (hz : ‖z‖ < ρ') : DifferentiableAt ℝ F z :=
  (hF.differentiableOn (by norm_num)).differentiableAt
    (isOpen_ball.mem_nhds (by simpa using hz))

theorem contDiffOn_fderiv_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ')) :
    ContDiffOn ℝ 1 (fderiv ℝ F) (ball 0 ρ') :=
  hF.fderiv_of_isOpen isOpen_ball (by norm_num)

theorem differentiableAt_fderiv_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ'))
    {z : ℂ} (hz : ‖z‖ < ρ') : DifferentiableAt ℝ (fderiv ℝ F) z :=
  ((contDiffOn_fderiv_of_contDiffOn_ball hF).differentiableOn one_ne_zero).differentiableAt
    (isOpen_ball.mem_nhds (by simpa using hz))

theorem continuous_circleMap_uncurry : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
  simp only [circleMap_zero]
  fun_prop

theorem continuousOn_comp_circleMap {E : Type*} [TopologicalSpace E] {G : ℂ → E} {ρ' : ℝ}
    (hG : ContinuousOn G (ball 0 ρ')) :
    ContinuousOn (fun p : ℝ × ℝ => G (circleMap 0 p.1 p.2)) {p | |p.1| < ρ'} :=
  hG.comp continuous_circleMap_uncurry.continuousOn (fun p hp => by simpa using hp)

/-- The Laplacian of a `C²` function on a disc is continuous there. -/
theorem continuousOn_laplacian_of_contDiffOn_ball {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ')) :
    ContinuousOn (Δ F) (ball 0 ρ') := by
  have hD : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (ball 0 ρ') :=
    (contDiffOn_fderiv_of_contDiffOn_ball hF).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have e : Δ F = fun z => fderiv ℝ (fderiv ℝ F) z (circleMap 0 1 0) (circleMap 0 1 0) +
      fderiv ℝ (fderiv ℝ F) z (I * circleMap 0 1 0) (I * circleMap 0 1 0) :=
    funext fun z => laplacian_eq_rotated F z 0
  rw [e]
  exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-! ## Lemma G -/

/-- `DF(r e^{iθ})(e^{iθ})`. -/
def dR (F : ℂ → ℂ) (r θ : ℝ) : ℂ := fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ)

/-- `DF(r e^{iθ})(i e^{iθ})`. -/
def dT (F : ℂ → ℂ) (r θ : ℝ) : ℂ := fderiv ℝ F (circleMap 0 r θ) (I * circleMap 0 1 θ)

/-- `D²F(r e^{iθ})(e^{iθ}, e^{iθ})`. -/
def dRR (F : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (circleMap 0 1 θ) (circleMap 0 1 θ)

/-- `D²F(r e^{iθ})(i e^{iθ}, i e^{iθ})`. -/
def dTT (F : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ F) (circleMap 0 r θ) (I * circleMap 0 1 θ) (I * circleMap 0 1 θ)

theorem continuous_e : Continuous (fun p : ℝ × ℝ => circleMap 0 1 p.2) :=
  (continuous_circleMap 0 1).comp continuous_snd

theorem continuous_ie : Continuous (fun p : ℝ × ℝ => I * circleMap 0 1 p.2) :=
  continuous_const.mul ((continuous_circleMap 0 1).comp continuous_snd)

section continuity

variable {ρ' : ℝ} (hF : ContDiffOn ℝ 2 F (ball 0 ρ'))
include hF

theorem continuousOn_F : ContinuousOn (fun p : ℝ × ℝ => F (circleMap 0 p.1 p.2))
    {p | |p.1| < ρ'} :=
  continuousOn_comp_circleMap hF.continuousOn

theorem continuousOn_fderiv_comp :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ F (circleMap 0 p.1 p.2)) {p | |p.1| < ρ'} :=
  continuousOn_comp_circleMap (hF.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))

theorem continuousOn_fderiv_fderiv_comp :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ F) (circleMap 0 p.1 p.2))
      {p | |p.1| < ρ'} :=
  continuousOn_comp_circleMap
    ((contDiffOn_fderiv_of_contDiffOn_ball hF).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)

theorem continuousOn_dR : ContinuousOn (fun p : ℝ × ℝ => dR F p.1 p.2) {p | |p.1| < ρ'} :=
  (continuousOn_fderiv_comp hF).clm_apply continuous_e.continuousOn

theorem continuousOn_dT : ContinuousOn (fun p : ℝ × ℝ => dT F p.1 p.2) {p | |p.1| < ρ'} :=
  (continuousOn_fderiv_comp hF).clm_apply continuous_ie.continuousOn

theorem continuousOn_dRR : ContinuousOn (fun p : ℝ × ℝ => dRR F p.1 p.2) {p | |p.1| < ρ'} :=
  ((continuousOn_fderiv_fderiv_comp hF).clm_apply continuous_e.continuousOn).clm_apply
    continuous_e.continuousOn

theorem continuousOn_dTT : ContinuousOn (fun p : ℝ × ℝ => dTT F p.1 p.2) {p | |p.1| < ρ'} :=
  ((continuousOn_fderiv_fderiv_comp hF).clm_apply continuous_ie.continuousOn).clm_apply
    continuous_ie.continuousOn

end continuity

variable {A B : ℂ → ℂ}

/-- The radial part `∂ᵣ h` of the polar integrand. -/
def greenT1 (A B : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (A (circleMap 0 p.1 p.2) * dR B p.1 p.2 - B (circleMap 0 p.1 p.2) * dR A p.1 p.2) +
    (p.1 : ℂ) * (A (circleMap 0 p.1 p.2) * dRR B p.1 p.2 - B (circleMap 0 p.1 p.2) * dRR A p.1 p.2)

/-- The angular part `∂_θ g` of the polar integrand. -/
def greenT2 (A B : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * (A (circleMap 0 p.1 p.2) * dTT B p.1 p.2 - B (circleMap 0 p.1 p.2) * dTT A p.1 p.2) -
    (A (circleMap 0 p.1 p.2) * dR B p.1 p.2 - B (circleMap 0 p.1 p.2) * dR A p.1 p.2)

theorem continuousOn_greenT1 {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) : ContinuousOn (greenT1 A B) {p | |p.1| < ρ'} := by
  have hr : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) {p | |p.1| < ρ'} :=
    (continuous_ofReal.comp continuous_fst).continuousOn
  exact (((continuousOn_F hA).mul (continuousOn_dR hB)).sub
    ((continuousOn_F hB).mul (continuousOn_dR hA))).add
    (hr.mul (((continuousOn_F hA).mul (continuousOn_dRR hB)).sub
      ((continuousOn_F hB).mul (continuousOn_dRR hA))))

theorem continuousOn_greenT2 {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) : ContinuousOn (greenT2 A B) {p | |p.1| < ρ'} := by
  have hr : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) {p | |p.1| < ρ'} :=
    (continuous_ofReal.comp continuous_fst).continuousOn
  exact (hr.mul (((continuousOn_F hA).mul (continuousOn_dTT hB)).sub
      ((continuousOn_F hB).mul (continuousOn_dTT hA)))).sub
    (((continuousOn_F hA).mul (continuousOn_dR hB)).sub
      ((continuousOn_F hB).mul (continuousOn_dR hA)))

theorem hasDerivAt_greenH {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) {r θ : ℝ} (hr : |r| < ρ') :
    HasDerivAt (fun s : ℝ => (s : ℂ) *
        (A (circleMap 0 s θ) * dR B s θ - B (circleMap 0 s θ) * dR A s θ))
      (greenT1 A B (r, θ)) r := by
  have hz : ‖circleMap 0 r θ‖ < ρ' := by simpa using hr
  have hA1 := hasDerivAt_radial (differentiableAt_of_contDiffOn_ball hA hz)
  have hB1 := hasDerivAt_radial (differentiableAt_of_contDiffOn_ball hB hz)
  have hA2 := hasDerivAt_radial_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hA hz)
  have hB2 := hasDerivAt_radial_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hB hz)
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  refine (hs.mul ((hA1.mul hB2).sub (hB1.mul hA2))).congr_deriv ?_
  simp only [greenT1, dR, dRR, Pi.mul_apply, Pi.sub_apply]
  ring

theorem hasDerivAt_greenG {ρ' : ℝ} (hA : ContDiffOn ℝ 2 A (ball 0 ρ'))
    (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) {r θ : ℝ} (hr : |r| < ρ') :
    HasDerivAt (fun t : ℝ =>
        A (circleMap 0 r t) * dT B r t - B (circleMap 0 r t) * dT A r t)
      (greenT2 A B (r, θ)) θ := by
  have hz : ‖circleMap 0 r θ‖ < ρ' := by simpa using hr
  have hA1 := hasDerivAt_angular (differentiableAt_of_contDiffOn_ball hA hz)
  have hB1 := hasDerivAt_angular (differentiableAt_of_contDiffOn_ball hB hz)
  have hA2 := hasDerivAt_angular_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hA hz)
  have hB2 := hasDerivAt_angular_fderiv (differentiableAt_fderiv_of_contDiffOn_ball hB hz)
  refine ((hA1.mul hB2).sub (hB1.mul hA2)).congr_deriv ?_
  simp only [greenT2, dR, dTT]
  ring

theorem greenT1_add_greenT2 (A B : ℂ → ℂ) (p : ℝ × ℝ) :
    p.1 • (A (circleMap 0 p.1 p.2) * Δ B (circleMap 0 p.1 p.2) -
      B (circleMap 0 p.1 p.2) * Δ A (circleMap 0 p.1 p.2)) = greenT1 A B p + greenT2 A B p := by
  rw [laplacian_eq_rotated A _ p.2, laplacian_eq_rotated B _ p.2, Complex.real_smul]
  simp only [greenT1, greenT2, dRR, dTT]
  ring

theorem volume_restrict_prod (s t : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t) =
      (volume.restrict s).prod (volume.restrict t) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem setIntegral_Ioo_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- **Lemma G**: Green's second identity on the centred disc `|v| < ρ`. -/
theorem integral_ball_green_second' {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hA : ContDiffOn ℝ 2 A (ball 0 ρ')) (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) :
    ∫ v in ball (0 : ℂ) ρ, (A v * Δ B v - B v * Δ A v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) := by
  set S := Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π with hS
  have hSK : Icc (0 : ℝ) ρ ×ˢ Icc (-π) π ⊆ {p : ℝ × ℝ | |p.1| < ρ'} := by
    rintro ⟨r, θ⟩ ⟨⟨h0, h1⟩, -⟩
    simp only [mem_ofPred_eq]
    rw [abs_of_nonneg h0]
    linarith
  have hK : IsCompact (Icc (0 : ℝ) ρ ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hSsub : S ⊆ Icc (0 : ℝ) ρ ×ˢ Icc (-π) π :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hT1 : IntegrableOn (greenT1 A B) S :=
    (((continuousOn_greenT1 hA hB).mono hSK).integrableOn_compact hK).mono_set hSsub
  have hT2 : IntegrableOn (greenT2 A B) S :=
    (((continuousOn_greenT2 hA hB).mono hSK).integrableOn_compact hK).mono_set hSsub
  rw [integral_ball_eq_polar', setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p _ => greenT1_add_greenT2 A B p), integral_add hT1 hT2]
  -- the angular part vanishes by periodicity
  have h2 : ∫ p in S, greenT2 A B p = 0 := by
    have hT2' := hT2
    rw [IntegrableOn, hS, volume_restrict_prod] at hT2'
    rw [hS, volume_restrict_prod, integral_prod _ hT2']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' : |r| < ρ' := by rw [abs_of_pos hr.1]; linarith [hr.2]
    rw [setIntegral_Ioo_eq_intervalIntegral (by linarith [Real.pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_greenG hA hB hr')]
    · have hp : circleMap 0 r π = circleMap 0 r (-π) := by
        rw [← periodic_circleMap 0 r (-π)]; ring_nf
      have hp1 : circleMap 0 1 π = circleMap 0 1 (-π) := by
        rw [← periodic_circleMap 0 1 (-π)]; ring_nf
      simp only [dT, hp, hp1, sub_self, Pi.zero_apply]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_greenT2 hA hB).comp (Continuous.continuousOn (by fun_prop)) ?_
      intro θ _
      simpa using hr'
  -- the radial part
  have h1 : ∫ p in S, greenT1 A B p = (ρ : ℂ) * ∫ θ in (-π)..π,
      (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) := by
    have hT1' := hT1
    rw [IntegrableOn, hS, volume_restrict_prod] at hT1'
    rw [hS, volume_restrict_prod, integral_prod_symm _ hT1', ← intervalIntegral.integral_const_mul,
      ← setIntegral_Ioo_eq_intervalIntegral (by linarith [Real.pi_pos])]
    refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    have hρ' : ∀ r ∈ uIcc 0 ρ, |r| < ρ' := by
      intro r hr
      rw [uIcc_of_le hρ.le] at hr
      rw [abs_of_nonneg hr.1]
      linarith [hr.2]
    rw [setIntegral_Ioo_eq_intervalIntegral hρ.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hasDerivAt_greenH hA hB (hρ' r hr))]
    · simp [dR]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_greenT1 hA hB).comp (Continuous.continuousOn (by fun_prop)) ?_
      intro r hr
      exact hρ' r hr
  rw [h1, h2, add_zero]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ =>
      A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
        B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) (2 * π) := by
    intro θ
    simp only [periodic_circleMap 0 ρ θ, periodic_circleMap 0 1 θ]
  have := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

end RudinDiag.WP2
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/WP2/Mollifier.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import Mathlib

/-!
# The approximate identity `2η / (|v - w|² + η)²`

For `ψ` continuous on the closed unit disc and `|w| < 1`,
`∫_𝔻 ψ(v) 2η/(|v-w|²+η)² dv → 2π ψ(w)` as `η = c⁻² → 0`.  This is Mathlib's peak-function
theorem `tendsto_integral_comp_smul_smul_of_integrable'` for the profile
`φ₀(t) = π⁻¹ (1 + |t|²)⁻²`, whose integral over `ℂ` is `1`.

Blueprint: `blueprint/modules/05-green-disc.md`, §3.6, and the review
`reviews/blueprint-review-05-06-green.md`, Minor 3.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped Real

namespace RudinDiag.WP2

/-- The profile `φ₀(t) = π⁻¹ (1 + |t|²)⁻²`. -/
def mollifierProfile (x : ℂ) : ℝ := π⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹

theorem mollifierProfile_nonneg (x : ℂ) : 0 ≤ mollifierProfile x := by
  unfold mollifierProfile
  positivity

/-- `∫₀^∞ y (1+y²)⁻² dy = 1/2`. -/
theorem integral_Ioi_mul_inv_one_add_sq_sq :
    ∫ y in Ioi (0 : ℝ), y * ((1 + y ^ 2) ^ 2)⁻¹ = 1 / 2 := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 * (1 + y ^ 2))⁻¹)
      (x * ((1 + x ^ 2) ^ 2)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 2 * (1 + y ^ 2)) (2 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1).const_mul 2
    have hne : 2 * (1 + x ^ 2) ≠ 0 := by positivity
    refine (h1.inv hne).neg.congr_deriv ?_
    field_simp
  have hlim : Tendsto (fun y : ℝ => -(2 * (1 + y ^ 2))⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun y : ℝ => 2 * (1 + y ^ 2)) atTop atTop :=
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).const_mul_atTop
        two_pos
    simpa using (tendsto_inv_atTop_zero.comp this).neg
  have hpoly : Continuous fun y : ℝ => 2 * (1 + y ^ 2) := by fun_prop
  have hcont : ContinuousWithinAt (fun y : ℝ => -(2 * (1 + y ^ 2))⁻¹) (Ici 0) 0 :=
    (hpoly.inv₀ fun y => by positivity).neg.continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun x hx => by have : (0 : ℝ) < x := hx; positivity) hlim]
  norm_num

theorem integral_mollifierProfile : ∫ x : ℂ, mollifierProfile x = 1 := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => π⁻¹ * ((1 + y ^ 2) ^ 2)⁻¹)
  simp only [Complex.finrank_real_complex] at h
  unfold mollifierProfile
  rw [h]
  have hvol : (volume : Measure ℂ).real (ball 0 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [hvol]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have : ∫ y in Ioi (0 : ℝ), y * (π⁻¹ * ((1 + y ^ 2) ^ 2)⁻¹) =
      π⁻¹ * ∫ y in Ioi (0 : ℝ), y * ((1 + y ^ 2) ^ 2)⁻¹ := by
    rw [← integral_const_mul]
    congr 1
    ext y
    ring
  rw [this, integral_Ioi_mul_inv_one_add_sq_sq]
  field_simp

theorem tendsto_norm_sq_mul_mollifierProfile :
    Tendsto (fun x : ℂ => ‖x‖ ^ Module.finrank ℝ ℂ * mollifierProfile x)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  simp only [Complex.finrank_real_complex, mollifierProfile]
  have hg : Tendsto (fun t : ℝ => t ^ 2 * (π⁻¹ * ((1 + t ^ 2) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => π⁻¹ * (1 + t ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
      have h2 : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      simpa using h2.const_mul π⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun t => by positivity) (fun t => ?_)
    have h1 : 0 < 1 + t ^ 2 := by positivity
    change t ^ 2 * (π⁻¹ * ((1 + t ^ 2) ^ 2)⁻¹) ≤ π⁻¹ * (1 + t ^ 2)⁻¹
    rw [show t ^ 2 * (π⁻¹ * ((1 + t ^ 2) ^ 2)⁻¹) =
      π⁻¹ * (1 + t ^ 2)⁻¹ * (t ^ 2 / (1 + t ^ 2)) by field_simp]
    have : t ^ 2 / (1 + t ^ 2) ≤ 1 := by
      rw [div_le_one h1]
      linarith
    have h2 : 0 ≤ π⁻¹ * (1 + t ^ 2)⁻¹ := by positivity
    nlinarith
  exact hg.comp tendsto_norm_cobounded_atTop

/-- The approximate identity `2η/(|v-w|²+η)²`, with `η = c⁻²`, `c → ∞`. -/
theorem tendsto_integral_mollifier' {ψ : ℂ → ℂ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hψ : ContinuousOn ψ (closedBall 0 1)) :
    Tendsto (fun c : ℝ => ∫ v in ball (0 : ℂ) 1,
        ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * ψ v)
      atTop (𝓝 (2 * π * ψ w)) := by
  set g : ℂ → ℂ := (ball (0 : ℂ) 1).indicator (fun v => (2 * π : ℂ) * ψ v) with hg
  have hgi : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_ball]
    refine (((continuous_const.continuousOn).mul hψ).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hgc : ContinuousAt g w := by
    have hn : ball (0 : ℂ) 1 ∈ 𝓝 w := isOpen_ball.mem_nhds hw
    have hψw : ContinuousAt ψ w :=
      hψ.continuousAt (mem_of_superset hn ball_subset_closedBall)
    have h2 : ContinuousAt (fun v => (2 * π : ℂ) * ψ v) w := continuousAt_const.mul hψw
    refine h2.congr ?_
    filter_upwards [hn] with v hv
    rw [hg, indicator_of_mem hv]
  have key := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    mollifierProfile_nonneg integral_mollifierProfile tendsto_norm_sq_mul_mollifierProfile hgi hgc
  rw [hg, indicator_of_mem hw] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  rw [← integral_indicator measurableSet_ball]
  congr 1
  ext v
  simp only [Complex.finrank_real_complex, mollifierProfile]
  by_cases hv : v ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hv, indicator_of_mem hv, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      norm_sub_rev w v, Complex.real_smul]
    have hr : c ^ 2 * (π⁻¹ * ((1 + (c * ‖v - w‖) ^ 2) ^ 2)⁻¹) * (2 * π) =
        2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 := by
      field_simp
      ring
    rw [← hr]
    push_cast
    ring
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]

end RudinDiag.WP2
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/WP2/Kernels.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# Circle means of the Poisson kernel and of the Green function

* `P(·,ζ) = Re((ζ+v)/(ζ-v))` is harmonic off `ζ`, so its circle means on `|v| = ρ < 1` are
  `P(0,ζ) = 1` (mean-value property);
* the Poisson formula with `f ≡ 1` gives `∫_𝕋 P(w,·) = 1`;
* on `|v| = r`, `G(w,v) = log|v-w| - log|1-w̄v|` off the point `v = w`, so its circle mean is
  `log max(r,|w|)` (Jensen-type formula and mean-value property);
* `∫₀¹ 2r log max(r,a) dr = (a²-1)/2`.

Blueprint: `blueprint/modules/05-green-disc.md`, §3 and §6.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Real

namespace RudinDiag.WP2

/-! ## The Poisson kernel -/

theorem poisson_eq_poissonKernel {ζ : ℂ} (hζ : ‖ζ‖ = 1) (v : ℂ) :
    poisson v ζ = poissonKernel 0 v ζ := by
  simp [poisson, poissonKernel_def, hζ]

theorem poisson_eq_re {ζ : ℂ} (hζ : ‖ζ‖ = 1) (v : ℂ) :
    poisson v ζ = ((ζ + v) / (ζ - v)).re := by
  rw [poisson_eq_poissonKernel hζ, poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

theorem harmonicAt_poisson_left {ζ v : ℂ} (hζ : ‖ζ‖ = 1) (hv : v ≠ ζ) :
    HarmonicAt (fun u => poisson u ζ) v := by
  have h : (fun u => poisson u ζ) = fun u => ((ζ + u) / (ζ - u)).re :=
    funext (poisson_eq_re hζ)
  rw [h]
  have hne : ζ - v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  exact ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
    hne).harmonicAt_re

/-- `P(·,ζ)` has circle means `1` on circles `|v| = ρ < 1` (mean-value property). -/
theorem circleAverage_poisson_left' {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.circleAverage (fun v => poisson v ζ) 0 ρ = 1 := by
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq]
  · simp [poisson, hζ]
  · intro v hv
    refine harmonicAt_poisson_left hζ ?_
    rintro rfl
    rw [mem_closedBall, dist_zero_right, hζ] at hv
    linarith

/-- The Poisson formula for `f ≡ 1`: `∫_𝕋 P(w,·) = 1` as a circle average. -/
theorem circleAverage_poisson_right {w : ℂ} (hw : ‖w‖ < 1) :
    Real.circleAverage (fun ζ => poisson w ζ) 0 1 = 1 := by
  have h := HarmonicContOnCl.circleAverage_poissonKernel_smul
    (harmonicContOnCl_const (c := (1 : ℝ)) (s := ball (0 : ℂ) 1)) (w := w)
    (by simpa using hw)
  refine Eq.trans (Real.circleAverage_congr_sphere (fun ζ hζ => ?_)) h
  have hζ' : ‖ζ‖ = 1 := by simpa using hζ
  simp [poisson_eq_poissonKernel hζ']

theorem continuous_poisson_left_on (ζ : ℂ) :
    ContinuousOn (fun v => poisson v ζ) {v | v ≠ ζ} := by
  intro v hv
  have hne : ‖ζ - v‖ ^ 2 ≠ 0 := by
    have : ζ - v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
    positivity
  unfold poisson
  exact ((continuous_const.sub (continuous_norm.pow 2)).continuousAt.div
    ((continuous_const.sub continuous_id).norm.pow 2).continuousAt hne).continuousWithinAt

/-! ## The Green function -/

theorem norm_one_sub_mul_conj (w v : ℂ) : ‖1 - w * conj v‖ = ‖1 - conj w * v‖ := by
  rw [← Complex.norm_conj (1 - w * conj v)]
  simp [map_sub, mul_comm]

theorem greenFn_eq_log_sub {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) :
    greenFn w v = Real.log ‖v - w‖ - Real.log ‖1 - conj w * v‖ := by
  have h1' : ‖1 - conj w * v‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have h2 : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hv))
  unfold greenFn
  rw [norm_div, norm_one_sub_mul_conj, Real.log_div h2 h1', norm_sub_rev]

theorem one_sub_conj_mul_ne_zero {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ ≤ 1) :
    1 - conj w * v ≠ 0 := by
  intro h
  have : ‖conj w * v‖ = 1 := by
    rw [sub_eq_zero] at h
    rw [← h, norm_one]
  rw [norm_mul, Complex.norm_conj] at this
  nlinarith [norm_nonneg w, norm_nonneg v]

/-- Circle means of `log|1 - w̄ v|` vanish (mean-value property). -/
theorem circleAverage_log_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : |r| ≤ 1) :
    Real.circleAverage (fun v => Real.log ‖1 - conj w * v‖) 0 r = 0 := by
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq]
  · simp
  · intro v hv
    have hv' : ‖v‖ ≤ 1 := by
      rw [mem_closedBall, dist_zero_right] at hv
      linarith
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm
      (one_sub_conj_mul_ne_zero hw hv')

theorem circleIntegrable_log_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : |r| ≤ 1) :
    CircleIntegrable (fun v => Real.log ‖1 - conj w * v‖) 0 r := by
  refine ContinuousOn.circleIntegrable' ?_
  intro v hv
  have hv' : ‖v‖ ≤ 1 := by
    rw [mem_sphere, dist_zero_right] at hv
    linarith
  have hne : ‖1 - conj w * v‖ ≠ 0 := norm_ne_zero_iff.2 (one_sub_conj_mul_ne_zero hw hv')
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousAt.log
    hne).continuousWithinAt

theorem log_add_posLog_eq_log_max {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Real.log r + Real.posLog (r⁻¹ * a) = Real.log (max r a) := by
  rcases le_or_gt a r with h | h
  · rw [max_eq_left h, (Real.posLog_eq_zero_iff _).2, add_zero]
    rw [abs_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ h hr.le
  · rw [max_eq_right h.le, Real.posLog_eq_log, Real.log_mul (inv_ne_zero hr.ne')
      (by linarith), Real.log_inv]
    · ring
    · rw [abs_of_nonneg (by positivity)]
      exact (one_le_inv_mul₀ hr).2 h.le

/-- Circle means of the Green function: `⨍_{|v|=r} G(w,v) = log max(r,|w|)`. -/
theorem circleAverage_greenFn {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.circleAverage (fun v => greenFn w v) 0 r = Real.log (max r ‖w‖) := by
  have habs : |r| ≤ 1 := by rw [abs_of_pos hr0]; exact hr1
  have heq : (fun v => greenFn w v) =ᶠ[codiscreteWithin (sphere 0 |r|)]
      ((fun v => Real.log ‖v - w‖) - fun v => Real.log ‖1 - conj w * v‖) := by
    filter_upwards [compl_singleton_mem_codiscreteWithin w,
      self_mem_codiscreteWithin (sphere (0 : ℂ) |r|)] with v hv hvs
    have hv' : ‖v‖ ≤ 1 := by
      rw [mem_sphere, dist_zero_right] at hvs
      linarith
    exact greenFn_eq_log_sub hv (one_sub_conj_mul_ne_zero hw hv')
  rw [Real.circleAverage_congr_codiscreteWithin heq hr0.ne',
    Real.circleAverage_sub (show CircleIntegrable (fun z => Real.log ‖z - w‖) 0 r by fun_prop)
      (circleIntegrable_log_norm_one_sub hw habs),
    circleAverage_log_norm_one_sub hw habs,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr0.ne', sub_zero, zero_sub,
    norm_neg]
  exact log_add_posLog_eq_log_max hr0 (norm_nonneg w)

/-! ## A radial integral -/

theorem eqOn_two_mul_log_max_left {a : ℝ} (ha0 : 0 ≤ a) :
    EqOn (fun r : ℝ => 2 * r * Real.log (max r a)) (fun r => 2 * r * Real.log a) (uIcc 0 a) := by
  intro r hr
  rw [uIcc_of_le ha0] at hr
  simp only [max_eq_right hr.2]

theorem eqOn_two_mul_log_max_right {a : ℝ} (ha1 : a ≤ 1) :
    EqOn (fun r : ℝ => 2 * r * Real.log (max r a)) (fun r => 2 * (r * Real.log r))
      (uIcc a 1) := by
  intro r hr
  rw [uIcc_of_le ha1] at hr
  simp only [max_eq_left hr.1]
  ring

theorem intervalIntegrable_two_mul_log_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun r : ℝ => 2 * r * Real.log (max r a)) volume 0 1 := by
  have hc : Continuous fun r : ℝ => 2 * (r * Real.log r) :=
    continuous_const.mul Real.continuous_mul_log
  refine IntervalIntegrable.trans (b := a) ?_ ?_
  · exact ContinuousOn.intervalIntegrable ((continuous_const.mul continuous_id).mul
      continuous_const |>.continuousOn.congr (eqOn_two_mul_log_max_left ha0))
  · exact ContinuousOn.intervalIntegrable (hc.continuousOn.congr (eqOn_two_mul_log_max_right ha1))

/-- `∫₀¹ 2r log max(r,a) dr = (a²-1)/2` for `0 ≤ a ≤ 1`. -/
theorem integral_two_mul_log_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ r in (0 : ℝ)..1, 2 * r * Real.log (max r a) = (a ^ 2 - 1) / 2 := by
  have hc : Continuous fun r : ℝ => 2 * (r * Real.log r) :=
    continuous_const.mul Real.continuous_mul_log
  have h1 : IntervalIntegrable (fun r : ℝ => 2 * r * Real.log (max r a)) volume 0 a :=
    ContinuousOn.intervalIntegrable ((continuous_const.mul continuous_id).mul
      continuous_const |>.continuousOn.congr (eqOn_two_mul_log_max_left ha0))
  have h2 : IntervalIntegrable (fun r : ℝ => 2 * r * Real.log (max r a)) volume a 1 :=
    ContinuousOn.intervalIntegrable (hc.continuousOn.congr (eqOn_two_mul_log_max_right ha1))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr (eqOn_two_mul_log_max_left ha0),
    intervalIntegral.integral_congr (eqOn_two_mul_log_max_right ha1)]
  have hF : ∀ x ∈ Ioo a 1, HasDerivAt (fun r : ℝ => r ^ 2 * Real.log r - r ^ 2 / 2)
      (2 * (x * Real.log x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_le_of_lt ha0 hx.1).ne'
    have := (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx0)).sub
      ((hasDerivAt_pow 2 x).div_const 2))
    refine this.congr_deriv ?_
    field_simp
    ring
  have hFc : ContinuousOn (fun r : ℝ => r ^ 2 * Real.log r - r ^ 2 / 2) (Icc a 1) := by
    have : Continuous (fun r : ℝ => r * (r * Real.log r) - r ^ 2 / 2) :=
      (continuous_id.mul Real.continuous_mul_log).sub ((continuous_pow 2).div_const 2)
    refine this.continuousOn.congr (fun r _ => ?_)
    simp only
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha1 hFc hF
    (hc.intervalIntegrable a 1)]
  have hid : ∫ x in (0 : ℝ)..a, 2 * x * Real.log a = a ^ 2 * Real.log a := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hid, Real.log_one]
  ring

end RudinDiag.WP2
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/WP2/Radial.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.WP2.LemmaG
public import RudinDiag.WP2.Kernels

/-!
# Radial derivatives and boundary estimates

Explicit radial derivatives `∂ᵣ` on circles `|v| = ρ` of
* `|v - b|²` (along any ray),
* the Poisson kernel `P(·,ζ)`,
* the mollified Green kernel `K_η(v) = ½ log(|v-w|²+η) - log|1-w̄v|`,

together with the elementary estimates on `|v| = ρ < 1` used in the limits `ρ → 1⁻`
(blueprint 05, (F2)) and `η → 0⁺` (blueprint 05, §3.3–3.4).

Blueprint: `blueprint/modules/05-green-disc.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Real

namespace RudinDiag.WP2

/-! ## Rays -/

theorem fderiv_radial_eq {F : ℂ → ℂ} {r θ : ℝ} {F' : ℂ}
    (hF : DifferentiableAt ℝ F (circleMap 0 r θ))
    (h : HasDerivAt (fun s : ℝ => F (circleMap 0 s θ)) F' r) :
    fderiv ℝ F (circleMap 0 r θ) (circleMap 0 1 θ) = F' :=
  (hasDerivAt_radial hF).unique h

theorem norm_circleMap_one (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp

theorem circleMap_mul_conj (θ : ℝ) : circleMap 0 1 θ * conj (circleMap 0 1 θ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleMap_one]
  norm_num

theorem normSq_ray_eq (a b : ℂ) (s : ℝ) :
    ‖(s : ℂ) * a - b‖ ^ 2 = (s * a.re - b.re) ^ 2 + (s * a.im - b.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
  ring

/-- `∂ₛ |s a - b|² = 2 (s |a|² - Re(b ā))`. -/
theorem hasDerivAt_normSq_ray (a b : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ‖(s : ℂ) * a - b‖ ^ 2)
      (2 * (r * ‖a‖ ^ 2 - (b * conj a).re)) r := by
  have e : (fun s : ℝ => ‖(s : ℂ) * a - b‖ ^ 2) =
      fun s => (s * a.re - b.re) ^ 2 + (s * a.im - b.im) ^ 2 :=
    funext (normSq_ray_eq a b)
  rw [e]
  have h1 := (((hasDerivAt_id r).mul_const a.re).sub_const b.re).pow 2
  have h2 := (((hasDerivAt_id r).mul_const a.im).sub_const b.im).pow 2
  refine (h1.add h2).congr_deriv ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [mul_re, conj_re, conj_im, id, Nat.cast_ofNat]
  ring

/-! ## The Poisson kernel on circles -/

theorem norm_ofReal_mul_circleMap_sq (s θ : ℝ) : ‖(s : ℂ) * circleMap 0 1 θ‖ ^ 2 = s ^ 2 := by
  rw [norm_mul, norm_circleMap_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem poisson_circleMap (ζ : ℂ) (s θ : ℝ) :
    poisson (circleMap 0 s θ) ζ = (1 - s ^ 2) / ‖(s : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2 := by
  rw [poisson, circleMap_zero_eq_mul, norm_sub_rev ζ, norm_ofReal_mul_circleMap_sq]

/-- The radial derivative of `P(·,ζ)`. -/
def poissonRay (ζ : ℂ) (r θ : ℝ) : ℝ :=
  (-(2 * r) * ‖circleMap 0 r θ - ζ‖ ^ 2 -
      (1 - r ^ 2) * (2 * (r - (ζ * conj (circleMap 0 1 θ)).re))) /
    (‖circleMap 0 r θ - ζ‖ ^ 2) ^ 2

theorem hasDerivAt_poisson_ray {ζ : ℂ} {r θ : ℝ} (hne : circleMap 0 r θ ≠ ζ) :
    HasDerivAt (fun s : ℝ => poisson (circleMap 0 s θ) ζ) (poissonRay ζ r θ) r := by
  have e : (fun s : ℝ => poisson (circleMap 0 s θ) ζ) =
      fun s : ℝ => (1 - s ^ 2) / ‖(s : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2 := by
    funext s
    exact poisson_circleMap ζ s θ
  rw [e]
  have hD := hasDerivAt_normSq_ray (circleMap 0 1 θ) ζ r
  have hN : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub 1
  have hd0 : ‖(r : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2 ≠ 0 := by
    rw [← circleMap_zero_eq_mul]
    have : circleMap 0 r θ - ζ ≠ 0 := sub_ne_zero.2 hne
    positivity
  refine (hN.div hD hd0).congr_deriv ?_
  rw [poissonRay, norm_circleMap_one, ← circleMap_zero_eq_mul]
  ring

theorem one_sub_le_norm_circleMap_sub {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (θ : ℝ) :
    1 - ρ ≤ ‖circleMap 0 ρ θ - ζ‖ := by
  have h := norm_sub_norm_le ζ (circleMap 0 ρ θ)
  rw [hζ, norm_circleMap_zero, abs_of_nonneg hρ0, norm_sub_rev] at h
  exact h

theorem norm_circleMap_sub_pos {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) : 0 < ‖circleMap 0 ρ θ - ζ‖ :=
  lt_of_lt_of_le (by linarith) (one_sub_le_norm_circleMap_sub hζ hρ0 θ)

theorem circleMap_ne {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    circleMap 0 ρ θ ≠ ζ := fun h => by
  have := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  rw [h, sub_self, norm_zero] at this
  exact lt_irrefl 0 this

theorem norm_circleMap_sub_le_two {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (θ : ℝ) : ‖circleMap 0 ρ θ - ζ‖ ≤ 2 := by
  have h := norm_sub_le (circleMap 0 ρ θ) ζ
  rw [hζ, norm_circleMap_zero, abs_of_nonneg hρ0] at h
  linarith

theorem abs_sub_re_le (ζ : ℂ) (ρ θ : ℝ) :
    |ρ - (ζ * conj (circleMap 0 1 θ)).re| ≤ ‖circleMap 0 ρ θ - ζ‖ := by
  have e : ρ - (ζ * conj (circleMap 0 1 θ)).re =
      ((circleMap 0 ρ θ - ζ) * conj (circleMap 0 1 θ)).re := by
    rw [circleMap_zero_eq_mul ρ θ, sub_mul, mul_assoc, circleMap_mul_conj]
    simp
  rw [e]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_circleMap_one, mul_one]

theorem poisson_mul_normSq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) : poisson (circleMap 0 ρ θ) ζ * ‖circleMap 0 ρ θ - ζ‖ ^ 2 = 1 - ρ ^ 2 := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  rw [poisson_circleMap, ← circleMap_zero_eq_mul]
  field_simp

theorem poisson_nonneg_circle (ζ : ℂ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    0 ≤ poisson (circleMap 0 ρ θ) ζ := by
  rw [poisson_circleMap]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith

theorem poisson_mul_norm_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) : poisson (circleMap 0 ρ θ) ζ * ‖circleMap 0 ρ θ - ζ‖ ≤ 2 := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hd1 := one_sub_le_norm_circleMap_sub hζ hρ0 θ
  have hP := poisson_mul_normSq hζ hρ0 hρ1 θ
  have hPn := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  set d := ‖circleMap 0 ρ θ - ζ‖
  set P := poisson (circleMap 0 ρ θ) ζ
  -- `P d = (1-ρ²)/d ≤ (1-ρ²)/(1-ρ) = 1 + ρ ≤ 2`
  have : P * d * d ≤ 2 * d := by
    rw [mul_assoc, ← sq, hP]
    nlinarith
  exact le_of_mul_le_mul_right this hd

theorem poissonRay_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    poissonRay ζ ρ θ = -(2 / ‖circleMap 0 ρ θ - ζ‖ ^ 2) *
      (ρ + poisson (circleMap 0 ρ θ) ζ * (ρ - (ζ * conj (circleMap 0 1 θ)).re)) := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hP := poisson_mul_normSq hζ hρ0 hρ1 θ
  rw [poissonRay, ← hP]
  field_simp
  ring

theorem abs_poissonRay_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    |poissonRay ζ ρ θ| ≤ 6 / ‖circleMap 0 ρ θ - ζ‖ ^ 2 := by
  have hd := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hPd := poisson_mul_norm_le hζ hρ0 hρ1 θ
  have hre := abs_sub_re_le ζ ρ θ
  have hPn := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  rw [poissonRay_eq hζ hρ0 hρ1 θ]
  set d := ‖circleMap 0 ρ θ - ζ‖
  set P := poisson (circleMap 0 ρ θ) ζ
  set t := ρ - (ζ * conj (circleMap 0 1 θ)).re
  rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h1 : |ρ + P * t| ≤ 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hρ0, abs_mul, abs_of_nonneg hPn]
    have : P * |t| ≤ P * d := mul_le_mul_of_nonneg_left hre hPn
    linarith
  calc 2 / d ^ 2 * |ρ + P * t| ≤ 2 / d ^ 2 * 3 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 6 / d ^ 2 := by ring


/-! ## The mollified Green kernel -/

/-- The mollified Green kernel `K_η(v) = ½ log(|v-w|²+η) - log|1-w̄v|`. -/
def molKernel (w : ℂ) (η : ℝ) (v : ℂ) : ℝ :=
  2⁻¹ * Real.log (‖v - w‖ ^ 2 + η) - Real.log ‖1 - conj w * v‖

theorem contDiffAt_molKernel {w v : ℂ} {η : ℝ} (hη : 0 < η) (hv : 1 - conj w * v ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (molKernel w η) v := by
  have h1 : ContDiffAt ℝ n (fun x : ℂ => 2⁻¹ * Real.log (‖x - w‖ ^ 2 + η)) v := by
    refine contDiffAt_const.mul (ContDiffAt.log ?_ (by positivity))
    exact ((contDiff_norm_sq ℝ).contDiffAt.comp v (contDiffAt_id.sub contDiffAt_const)).add
      contDiffAt_const
  have h2 : ContDiffAt ℝ n (fun x : ℂ => Real.log ‖1 - conj w * x‖) v := by
    refine ContDiffAt.log ?_ (norm_ne_zero_iff.2 hv)
    exact (contDiffAt_norm ℝ hv).comp v (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
  exact h1.sub h2

theorem harmonicAt_log_norm_one_sub {w v : ℂ} (hv : 1 - conj w * v ≠ 0) :
    HarmonicAt (fun x : ℂ => Real.log ‖1 - conj w * x‖) v :=
  (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm hv

theorem norm_conj_mul_circleMap_sub_one (w : ℂ) (θ : ℝ) :
    ‖conj w * circleMap 0 1 θ - 1‖ = ‖circleMap 0 1 θ - w‖ := by
  have e : conj w * circleMap 0 1 θ - 1 = circleMap 0 1 θ * conj (w - circleMap 0 1 θ) := by
    rw [map_sub, mul_sub, circleMap_mul_conj θ]
    ring
  rw [e, norm_mul, norm_circleMap_one, one_mul, Complex.norm_conj, norm_sub_rev]

/-- The radial derivative of `K_η` at `e^{iθ}`. -/
def molRay (w : ℂ) (η θ : ℝ) : ℝ :=
  (1 - (w * conj (circleMap 0 1 θ)).re) / (‖circleMap 0 1 θ - w‖ ^ 2 + η) -
    (‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re) / ‖circleMap 0 1 θ - w‖ ^ 2

theorem molKernel_ray_eq (w : ℂ) (η θ s : ℝ) :
    molKernel w η (circleMap 0 s θ) =
      2⁻¹ * Real.log (‖(s : ℂ) * circleMap 0 1 θ - w‖ ^ 2 + η) -
        2⁻¹ * Real.log (‖(s : ℂ) * (conj w * circleMap 0 1 θ) - 1‖ ^ 2) := by
  rw [molKernel, circleMap_zero_eq_mul, Real.log_pow, norm_sub_rev (1 : ℂ)]
  congr 1
  rw [mul_left_comm]
  push_cast
  ring

theorem hasDerivAt_molKernel_ray {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => molKernel w η (circleMap 0 s θ)) (molRay w η θ) 1 := by
  have e := funext (molKernel_ray_eq w η θ)
  rw [e]
  have hw0 : 0 < ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    linarith
  have hD1 := hasDerivAt_normSq_ray (circleMap 0 1 θ) w 1
  have hD2 := hasDerivAt_normSq_ray (conj w * circleMap 0 1 θ) 1 1
  have h1 : ‖((1 : ℝ) : ℂ) * circleMap 0 1 θ - w‖ ^ 2 + η ≠ 0 := by
    rw [ofReal_one, one_mul]
    positivity
  have h2 : ‖((1 : ℝ) : ℂ) * (conj w * circleMap 0 1 θ) - 1‖ ^ 2 ≠ 0 := by
    rw [ofReal_one, one_mul, norm_conj_mul_circleMap_sub_one]
    positivity
  refine ((((hD1.add_const η).log h1).const_mul 2⁻¹).sub
    ((hD2.log h2).const_mul 2⁻¹)).congr_deriv ?_
  simp only [molRay, ofReal_one, one_mul, norm_circleMap_one, one_pow,
    norm_conj_mul_circleMap_sub_one, norm_mul, Complex.norm_conj, mul_one, map_mul,
    Complex.conj_conj]
  field_simp

/-- `∂ᵣK_η(e^{iθ}) → P(w, e^{iθ})` as `η → 0`. -/
theorem molRay_zero (w : ℂ) (θ : ℝ) : molRay w 0 θ = poisson w (circleMap 0 1 θ) := by
  rw [molRay, poisson, add_zero, norm_sub_rev (circleMap 0 1 θ) w]
  ring

theorem tendsto_molRay {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    Tendsto (fun c : ℝ => molRay w (c ^ 2)⁻¹ θ) atTop (𝓝 (poisson w (circleMap 0 1 θ))) := by
  have hw0 : 0 < ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    linarith
  have hc : ContinuousAt (fun η : ℝ => molRay w η θ) 0 := by
    unfold molRay
    have hden : ContinuousAt (fun η : ℝ => ‖circleMap 0 1 θ - w‖ ^ 2 + η) 0 := by fun_prop
    refine (continuousAt_const.div hden ?_).sub continuousAt_const
    rw [add_zero]
    positivity
  have h0 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have := hc.tendsto.comp h0
  rwa [molRay_zero] at this

/-! ### Bounds and limits for the mollified kernel -/

theorem abs_log_le_of_mem {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |Real.log x| ≤ |Real.log a| + |Real.log b| := by
  have h1 : Real.log a ≤ Real.log x := Real.log_le_log ha hax
  have h2 : Real.log x ≤ Real.log b := Real.log_le_log (ha.trans_le hax) hxb
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

theorem one_sub_norm_le_norm_one_sub {w v : ℂ} (hv : ‖v‖ ≤ 1) :
    1 - ‖w‖ ≤ ‖1 - conj w * v‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj w * v)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  nlinarith [norm_nonneg w, norm_nonneg v]

theorem molKernel_zero_eq {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) :
    molKernel w 0 v = greenFn w v := by
  rw [molKernel, add_zero, Real.log_pow, greenFn_eq_log_sub hv h1]
  push_cast
  ring

theorem greenFn_circle {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) : greenFn w (circleMap 0 1 θ) = 0 := by
  have hne : circleMap 0 1 θ ≠ w := by
    intro h
    have := norm_circleMap_one θ
    rw [h] at this
    linarith
  have h1 : 1 - conj w * circleMap 0 1 θ ≠ 0 := by
    have := one_sub_norm_le_norm_one_sub (w := w) (norm_circleMap_one θ).le
    intro h
    rw [h, norm_zero] at this
    linarith
  rw [greenFn_eq_log_sub hne h1, norm_sub_rev (1 : ℂ), norm_conj_mul_circleMap_sub_one, sub_self]

theorem tendsto_molKernel {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) :
    Tendsto (fun c : ℝ => molKernel w (c ^ 2)⁻¹ v) atTop (𝓝 (greenFn w v)) := by
  have hd : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have hc : ContinuousAt (fun η : ℝ => molKernel w η v) 0 := by
    unfold molKernel
    have harg : ContinuousAt (fun η : ℝ => ‖v - w‖ ^ 2 + η) 0 := by fun_prop
    refine (continuousAt_const.mul (harg.log ?_)).sub continuousAt_const
    rw [add_zero]
    positivity
  have h0 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have := hc.tendsto.comp h0
  rwa [molKernel_zero_eq hv h1] at this

theorem greenFn_le_molKernel {w v : ℂ} (hv : v ≠ w) (h1 : 1 - conj w * v ≠ 0) {η : ℝ}
    (hη : 0 ≤ η) : greenFn w v ≤ molKernel w η v := by
  rw [← molKernel_zero_eq hv h1, molKernel, molKernel]
  have hd : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have := Real.log_le_log (by positivity : 0 < ‖v - w‖ ^ 2 + 0) (by linarith :
    ‖v - w‖ ^ 2 + 0 ≤ ‖v - w‖ ^ 2 + η)
  linarith

theorem molKernel_le {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) : molKernel w η v ≤ 2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖) := by
  have hvw : ‖v - w‖ ≤ 2 := by
    have := norm_sub_le v w
    linarith
  have h1 : Real.log (‖v - w‖ ^ 2 + η) ≤ Real.log 5 :=
    Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (v - w)])
  have h2 : Real.log (1 - ‖w‖) ≤ Real.log ‖1 - conj w * v‖ :=
    Real.log_le_log (by linarith) (one_sub_norm_le_norm_one_sub hv.le)
  unfold molKernel
  linarith

theorem abs_molKernel_le {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) (hvw : v ≠ w) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    |molKernel w η v| ≤ |greenFn w v| + |2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖)| := by
  have h1 : 1 - conj w * v ≠ 0 := one_sub_conj_mul_ne_zero hw hv.le
  have hl := greenFn_le_molKernel hvw h1 hη.le
  have hu := molKernel_le hw hv hη hη1
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (greenFn w v), abs_nonneg (2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖))]
  · linarith [le_abs_self (2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖)), abs_nonneg (greenFn w v)]

/-- A bound for `K_η` on the unit circle, uniform in `0 ≤ η ≤ 1`. -/
theorem abs_molKernel_circle_le {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (θ : ℝ) : |molKernel w η (circleMap 0 1 θ)| ≤
      2⁻¹ * (|Real.log ((1 - ‖w‖) ^ 2)| + |Real.log 5|) +
        (|Real.log (1 - ‖w‖)| + |Real.log 2|) := by
  have hd1 : 1 - ‖w‖ ≤ ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    exact h
  have hd2 : ‖circleMap 0 1 θ - w‖ ≤ 2 := by
    have := norm_sub_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at this
    linarith
  have hw0 : 0 < 1 - ‖w‖ := by linarith
  unfold molKernel
  rw [norm_sub_rev (1 : ℂ), norm_conj_mul_circleMap_sub_one]
  have hA := abs_log_le_of_mem (pow_pos hw0 2)
    (by nlinarith : (1 - ‖w‖) ^ 2 ≤ ‖circleMap 0 1 θ - w‖ ^ 2 + η)
    (by nlinarith : ‖circleMap 0 1 θ - w‖ ^ 2 + η ≤ 5)
  have hB := abs_log_le_of_mem hw0 hd1 hd2
  calc |2⁻¹ * Real.log (‖circleMap 0 1 θ - w‖ ^ 2 + η) - Real.log ‖circleMap 0 1 θ - w‖|
      ≤ |2⁻¹ * Real.log (‖circleMap 0 1 θ - w‖ ^ 2 + η)| + |Real.log ‖circleMap 0 1 θ - w‖| :=
        abs_sub _ _
    _ ≤ _ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        gcongr

theorem tendsto_molKernel_circle {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    Tendsto (fun c : ℝ => molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ)) atTop (𝓝 0) := by
  have hne : circleMap 0 1 θ ≠ w := by
    intro h
    have := norm_circleMap_one θ
    rw [h] at this
    linarith
  have h1 : 1 - conj w * circleMap 0 1 θ ≠ 0 :=
    one_sub_conj_mul_ne_zero hw (norm_circleMap_one θ).le
  have := tendsto_molKernel hne h1
  rwa [greenFn_circle hw θ] at this

theorem abs_molRay_le {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) (θ : ℝ) :
    |molRay w η θ| ≤ 4 / (1 - ‖w‖) ^ 2 := by
  have hd1 : 1 - ‖w‖ ≤ ‖circleMap 0 1 θ - w‖ := by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    exact h
  have hw0 : 0 < 1 - ‖w‖ := by linarith
  have hre : |(w * conj (circleMap 0 1 θ)).re| ≤ ‖w‖ := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_circleMap_one, mul_one]
  have hsq : (1 - ‖w‖) ^ 2 ≤ ‖circleMap 0 1 θ - w‖ ^ 2 := by
    exact pow_le_pow_left₀ hw0.le hd1 2
  have hn1 : |1 - (w * conj (circleMap 0 1 θ)).re| ≤ 2 := by
    rw [abs_le] at hre ⊢
    constructor <;> linarith
  have hn2 : |‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re| ≤ 2 := by
    rw [abs_le] at hre ⊢
    constructor <;> nlinarith [norm_nonneg w]
  unfold molRay
  have hpos : 0 < (1 - ‖w‖) ^ 2 := by positivity
  have t1 : |(1 - (w * conj (circleMap 0 1 θ)).re) / (‖circleMap 0 1 θ - w‖ ^ 2 + η)| ≤
      2 / (1 - ‖w‖) ^ 2 := by
    have hden : 0 < ‖circleMap 0 1 θ - w‖ ^ 2 + η := by linarith
    rw [abs_div, abs_of_pos hden]
    exact div_le_div₀ (by norm_num) hn1 hpos (by linarith)
  have t2 : |(‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re) / ‖circleMap 0 1 θ - w‖ ^ 2| ≤
      2 / (1 - ‖w‖) ^ 2 := by
    have hden : 0 < ‖circleMap 0 1 θ - w‖ ^ 2 := by linarith
    rw [abs_div, abs_of_pos hden]
    exact div_le_div₀ (by norm_num) hn2 hpos hsq
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 2 / (1 - ‖w‖) ^ 2 + 2 / (1 - ‖w‖) ^ 2 := add_le_add t1 t2
    _ = 4 / (1 - ‖w‖) ^ 2 := by ring

end RudinDiag.WP2
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/WP2/Boundary.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.WP2.Radial

/-!
# Boundary terms of Green's identity for `P(·,ζ)^m` and `|v-ζ|^{2m} φ`

For `|ζ| = 1`, `m ≥ 1` and `φ` of class `C²` near the closed disc, Lemma G on `|v| < ρ < 1`
gives a boundary integral `ρ ∫ (A ∂ᵣV - V ∂ᵣA)(ρ e^{iθ}) dθ` with `A = P(·,ζ)^m`,
`V = |v-ζ|^{2m} φ`.  We compute its limit as `ρ → 1⁻`:
* for `m ≥ 2` it tends to `0` (the integrand is `O((1-ρ²)^{m-1})`);
* for `m = 1` it tends to `2 ∫₀^{2π} φ(e^{iθ}) dθ` (the integrand is `2ρφ + P g` with
  `|g| ≤ C|v-ζ|`, and `∫ P |v-ζ| dθ ≤ 2π √(1-ρ²)` by AM–GM).

We also record the exhaustion `∫_{|v|<ρ} f → ∫_𝔻 f`.

Blueprint: `blueprint/modules/05-green-disc.md`, §4.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Real Laplacian

namespace RudinDiag.WP2

/-! ## Regularity -/

theorem contDiffAt_ofReal_comp {f : ℂ → ℝ} {u : ℂ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f u) :
    ContDiffAt ℝ n (fun x => (f x : ℂ)) u :=
  ofRealCLM.contDiff.contDiffAt.comp u hf

theorem contDiffAt_poisson_left {ζ u : ℂ} (hu : u ≠ ζ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun x => poisson x ζ) u := by
  have hne : ‖ζ - u‖ ^ 2 ≠ 0 := by
    have : ζ - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
    positivity
  unfold poisson
  exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).div
    ((contDiff_norm_sq ℝ).contDiffAt.comp u (contDiffAt_const.sub contDiffAt_id)) hne

theorem ne_of_mem_unitDisc {ζ v : ℂ} (hζ : ‖ζ‖ = 1) (hv : v ∈ ball (0 : ℂ) 1) : v ≠ ζ := by
  rintro rfl
  rw [mem_ball_zero_iff, hζ] at hv
  exact lt_irrefl _ hv

theorem contDiffOn_poissonPow {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) :
    ContDiffOn ℝ 2 (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) (ball 0 1) := fun _ hv =>
  (contDiffAt_ofReal_comp ((contDiffAt_poisson_left (ne_of_mem_unitDisc hζ hv)).pow m)
    ).contDiffWithinAt

theorem contDiff_normPow (ζ : ℂ) (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun v : ℂ => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ)) := by
  have e : (fun v : ℂ => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ)) =
      fun v => (((‖v - ζ‖ ^ 2) ^ m : ℝ) : ℂ) := funext fun _ => by rw [pow_mul]
  rw [e]
  exact ofRealCLM.contDiff.comp (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).pow m)

theorem contDiffOn_normPowMul {φ : ℂ → ℂ} {R : ℝ} (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (ζ : ℂ)
    (m : ℕ) : ContDiffOn ℝ 2 (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) (ball 0 R) :=
  (contDiff_normPow ζ m).contDiffOn.mul hφ

/-! ## The boundary integrand -/

/-- The integrand `A ∂ᵣV - V ∂ᵣA` of Lemma G on `|v| = ρ`. -/
def bndTerm (ζ : ℂ) (m : ℕ) (φ : ℂ → ℂ) (ρ θ : ℝ) : ℂ :=
  ((poisson (circleMap 0 ρ θ) ζ ^ m : ℝ) : ℂ) *
      fderiv ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) (circleMap 0 ρ θ) (circleMap 0 1 θ) -
    ((‖circleMap 0 ρ θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ (circleMap 0 ρ θ) *
      fderiv ℝ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) (circleMap 0 ρ θ) (circleMap 0 1 θ)

/-- Lemma G for `A = P(·,ζ)^m` and `V = |v-ζ|^{2m} φ` on `|v| < ρ < 1`. -/
theorem integral_ball_eq_bndTerm {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (m : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ v in ball (0 : ℂ) ρ, (((poisson v ζ ^ m : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) v -
      ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v * Δ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ :=
  integral_ball_green_second' hρ0 hρ1 (contDiffOn_poissonPow hζ m)
    ((contDiffOn_normPowMul hφ ζ m).mono (ball_subset_ball hR.le))

theorem fderiv_poissonPow_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) (m : ℕ) :
    fderiv ℝ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) (circleMap 0 ρ θ) (circleMap 0 1 θ) =
      ((m * poisson (circleMap 0 ρ θ) ζ ^ (m - 1) * poissonRay ζ ρ θ : ℝ) : ℂ) := by
  have hne := circleMap_ne hζ hρ0 hρ1 θ
  refine fderiv_radial_eq ?_ (((hasDerivAt_poisson_ray hne).pow m).ofReal_comp)
  exact (contDiffAt_ofReal_comp ((contDiffAt_poisson_left hne (n := 1)).pow m)).differentiableAt
    (by norm_num)

theorem fderiv_normPowMul_circle (ζ : ℂ) {φ : ℂ → ℂ} {ρ θ : ℝ} (m : ℕ)
    (hφ : DifferentiableAt ℝ φ (circleMap 0 ρ θ)) :
    fderiv ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) (circleMap 0 ρ θ)
        (circleMap 0 1 θ) =
      ((m * (‖circleMap 0 ρ θ - ζ‖ ^ 2) ^ (m - 1) *
          (2 * (ρ - (ζ * conj (circleMap 0 1 θ)).re)) : ℝ) : ℂ) * φ (circleMap 0 ρ θ) +
        ((‖circleMap 0 ρ θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) *
          fderiv ℝ φ (circleMap 0 ρ θ) (circleMap 0 1 θ) := by
  have hd : DifferentiableAt ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v)
      (circleMap 0 ρ θ) :=
    ((contDiff_normPow ζ m (n := 1)).differentiable (by norm_num) _).mul hφ
  refine fderiv_radial_eq hd ?_
  have h1 := ((hasDerivAt_normSq_ray (circleMap 0 1 θ) ζ ρ).pow m).ofReal_comp
  have h2 := hasDerivAt_radial hφ
  have e : (fun s : ℝ => ((‖circleMap 0 s θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ (circleMap 0 s θ)) =
      fun s : ℝ => (((‖(s : ℂ) * circleMap 0 1 θ - ζ‖ ^ 2) ^ m : ℝ) : ℂ) *
        φ (circleMap 0 s θ) := by
    funext s
    rw [← circleMap_zero_eq_mul s θ, pow_mul]
  rw [e]
  refine (h1.mul h2).congr_deriv ?_
  rw [Pi.pow_apply, norm_circleMap_one, one_pow, mul_one, ← circleMap_zero_eq_mul,
    pow_mul (‖circleMap 0 ρ θ - ζ‖) 2 m]

/-! ## Estimates on `|v| = ρ` -/

theorem circleMap_mem_closedBall {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    circleMap 0 ρ θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
  exact hρ1

theorem differentiableAt_circle {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    DifferentiableAt ℝ φ (circleMap 0 ρ θ) := by
  have h : circleMap 0 ρ θ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
    linarith
  exact (hφ.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds h)

theorem norm_fderiv_circle_le {φ : ℂ → ℂ} {C₁ : ℝ}
    (hC₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (θ : ℝ) :
    ‖fderiv ℝ φ (circleMap 0 ρ θ) (circleMap 0 1 θ)‖ ≤ C₁ := by
  refine ((fderiv ℝ φ (circleMap 0 ρ θ)).le_opNorm _).trans ?_
  rw [norm_circleMap_one, mul_one]
  exact hC₁ _ (circleMap_mem_closedBall hρ0 hρ1 θ)

/-- For `m ≥ 2` the boundary integrand is `O((1-ρ²)^{m-1})`. -/
theorem norm_bndTerm_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {C₀ C₁ : ℝ}
    (hC₀ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖φ v‖ ≤ C₀)
    (hC₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁)
    {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ‖bndTerm ζ m φ ρ θ‖ ≤ (10 * m * C₀ + C₁) * (1 - ρ ^ 2) ^ (m - 1) := by
  have hφz := hC₀ _ (circleMap_mem_closedBall hρ0 hρ1.le θ)
  have hDz := norm_fderiv_circle_le hC₁ hρ0 hρ1.le θ
  rw [bndTerm, fderiv_poissonPow_circle hζ hρ0 hρ1 θ m,
    fderiv_normPowMul_circle ζ m (differentiableAt_circle hR hφ hρ0 hρ1.le θ)]
  have hd : 0 < ‖circleMap 0 ρ θ - ζ‖ := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hP : 0 ≤ poisson (circleMap 0 ρ θ) ζ := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  have hPd2 := poisson_mul_normSq hζ hρ0 hρ1 θ
  have hPd := poisson_mul_norm_le hζ hρ0 hρ1 θ
  have ht := abs_sub_re_le ζ ρ θ
  have hP' := abs_poissonRay_le hζ hρ0 hρ1 θ
  set z := circleMap 0 ρ θ
  set P := poisson z ζ
  set d := ‖z - ζ‖
  set t := ρ - (ζ * conj (circleMap 0 1 θ)).re
  set D := fderiv ℝ φ z (circleMap 0 1 θ)
  set s := 1 - ρ ^ 2 with hs
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans hφz
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hDz
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  have hsn : 0 ≤ s ^ (n + 1) := pow_nonneg hs0 _
  -- the three terms
  have k1 : P ^ (n + 2) * |((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t)| ≤
      4 * (n + 2) * s ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 2 : ℕ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d ^ 2) ^ (n + 1))]
    have e : P ^ (n + 2) * (((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * |t|)) =
        2 * (n + 2) * ((P * d ^ 2) ^ (n + 1) * (P * |t|)) := by
      push_cast
      ring
    rw [e, hPd2]
    have h1 : P * |t| ≤ 2 := (mul_le_mul_of_nonneg_left ht hP).trans hPd
    calc 2 * ((n : ℝ) + 2) * (s ^ (n + 1) * (P * |t|)) ≤ 2 * ((n : ℝ) + 2) * (s ^ (n + 1) * 2) := by
          gcongr
      _ = 4 * (n + 2) * s ^ (n + 1) := by ring
  have k2 : P ^ (n + 2) * d ^ (2 * (n + 2)) ≤ s ^ (n + 1) := by
    rw [pow_mul, ← mul_pow, hPd2, pow_succ]
    exact mul_le_of_le_one_right hsn hs1
  have k3 : d ^ (2 * (n + 2)) * |((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * poissonRay ζ ρ θ| ≤
      6 * (n + 2) * s ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 2 : ℕ)),
      abs_of_nonneg (pow_nonneg hP _)]
    have hle : d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * |poissonRay ζ ρ θ|) ≤
        d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * (6 / d ^ 2)) := by
      gcongr
    refine hle.trans (le_of_eq ?_)
    rw [← hPd2]
    field_simp
    push_cast
    ring
  have hsplit : ((P ^ (n + 2) : ℝ) : ℂ) *
        (((((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t) : ℝ) : ℂ) * φ z +
          ((d ^ (2 * (n + 2)) : ℝ) : ℂ) * D) -
        ((d ^ (2 * (n + 2)) : ℝ) : ℂ) * φ z *
          (((n + 2 : ℕ) * P ^ (n + 1) * poissonRay ζ ρ θ : ℝ) : ℂ) =
      ((P ^ (n + 2) * (((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t)) : ℝ) : ℂ) * φ z +
        ((P ^ (n + 2) * d ^ (2 * (n + 2)) : ℝ) : ℂ) * D -
        ((d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * poissonRay ζ ρ θ) : ℝ) : ℂ) *
          φ z := by
    push_cast
    ring
  rw [hsplit]
  have n1 : ‖((P ^ (n + 2) * (((n + 2 : ℕ) : ℝ) * (d ^ 2) ^ (n + 1) * (2 * t)) : ℝ) : ℂ) *
      φ z‖ ≤ 4 * (n + 2) * s ^ (n + 1) * C₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hP _)]
    exact mul_le_mul k1 hφz (norm_nonneg _) (by positivity)
  have n2 : ‖((P ^ (n + 2) * d ^ (2 * (n + 2)) : ℝ) : ℂ) * D‖ ≤ s ^ (n + 1) * C₁ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul k2 hDz (norm_nonneg _) hsn
  have n3 : ‖((d ^ (2 * (n + 2)) * (((n + 2 : ℕ) : ℝ) * P ^ (n + 1) * poissonRay ζ ρ θ) : ℝ) : ℂ) *
      φ z‖ ≤ 6 * (n + 2) * s ^ (n + 1) * C₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd.le _)]
    exact mul_le_mul k3 hφz (norm_nonneg _) (by positivity)
  have e : (10 * ((n + 2 : ℕ) : ℝ) * C₀ + C₁) * s ^ (n + 1) =
      4 * (n + 2) * s ^ (n + 1) * C₀ + s ^ (n + 1) * C₁ + 6 * (n + 2) * s ^ (n + 1) * C₀ := by
    push_cast
    ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)

/-- For `m = 1` the boundary integrand is `2ρφ + P g` with `|P g| ≤ K (σ/2 + P σ/2)`,
`σ = √(1-ρ²)` (AM–GM). -/
theorem norm_bndTerm_one_sub_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {C₀ C₁ : ℝ}
    (hC₀ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖φ v‖ ≤ C₀)
    (hC₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ‖bndTerm ζ 1 φ ρ θ - 2 * ρ * φ (circleMap 0 ρ θ)‖ ≤
      (4 * C₀ + 2 * C₁) *
        (√(1 - ρ ^ 2) / 2 + poisson (circleMap 0 ρ θ) ζ * √(1 - ρ ^ 2) / 2) := by
  have hφz := hC₀ _ (circleMap_mem_closedBall hρ0 hρ1.le θ)
  have hDz := norm_fderiv_circle_le hC₁ hρ0 hρ1.le θ
  have hd : 0 < ‖circleMap 0 ρ θ - ζ‖ := norm_circleMap_sub_pos hζ hρ0 hρ1 θ
  have hP : 0 ≤ poisson (circleMap 0 ρ θ) ζ := poisson_nonneg_circle ζ hρ0 hρ1.le θ
  have hPd2 := poisson_mul_normSq hζ hρ0 hρ1 θ
  have ht := abs_sub_re_le ζ ρ θ
  have hd2 := norm_circleMap_sub_le_two hζ hρ0 hρ1.le θ
  rw [bndTerm, fderiv_poissonPow_circle hζ hρ0 hρ1 θ 1,
    fderiv_normPowMul_circle ζ 1 (differentiableAt_circle hR hφ hρ0 hρ1.le θ),
    poissonRay_eq hζ hρ0 hρ1 θ]
  set z := circleMap 0 ρ θ
  set P := poisson z ζ
  set d := ‖z - ζ‖
  set t := ρ - (ζ * conj (circleMap 0 1 θ)).re
  set D := fderiv ℝ φ z (circleMap 0 1 θ)
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans hφz
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hDz
  have hd' : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  have e : ((P ^ 1 : ℝ) : ℂ) * (((((1 : ℕ) : ℝ) * (d ^ 2) ^ (1 - 1) * (2 * t) : ℝ) : ℂ) * φ z +
        ((d ^ (2 * 1) : ℝ) : ℂ) * D) -
      ((d ^ (2 * 1) : ℝ) : ℂ) * φ z *
        ((((1 : ℕ) : ℝ) * P ^ (1 - 1) * (-(2 / d ^ 2) * (ρ + P * t)) : ℝ) : ℂ) -
      2 * ρ * φ z = (P : ℂ) * (((4 * t : ℝ) : ℂ) * φ z + ((d ^ 2 : ℝ) : ℂ) * D) := by
    simp only [Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_self, pow_one]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP]
  have h1 : ‖((4 * t : ℝ) : ℂ) * φ z + ((d ^ 2 : ℝ) : ℂ) * D‖ ≤ d * (4 * C₀ + 2 * C₁) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (sq_nonneg d)]
    have h2 : 4 * |t| * ‖φ z‖ ≤ 4 * (d * C₀) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ht hφz (norm_nonneg _) hd.le) (by norm_num)
    have h3 : d ^ 2 * ‖D‖ ≤ (2 * d) * C₁ := by
      refine mul_le_mul ?_ hDz (norm_nonneg _) (by positivity)
      nlinarith
    linarith
  set σ := √(1 - ρ ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by nlinarith)
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hamgm : P * d ≤ σ / 2 + P * σ / 2 := by
    have h2 : 2 * σ * d ≤ d ^ 2 + σ ^ 2 := by nlinarith [sq_nonneg (d - σ)]
    have h3 : P * (2 * σ * d) ≤ P * (d ^ 2 + σ ^ 2) := mul_le_mul_of_nonneg_left h2 hP
    rw [mul_add, hPd2, hσ2] at h3
    have h4 : 2 * σ * (P * d) ≤ 2 * σ * (σ / 2 + P * σ / 2) := by
      have : 2 * σ * (σ / 2 + P * σ / 2) = σ ^ 2 + P * σ ^ 2 := by ring
      rw [this, hσ2]
      linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  calc P * ‖((4 * t : ℝ) : ℂ) * φ z + ((d ^ 2 : ℝ) : ℂ) * D‖ ≤ P * (d * (4 * C₀ + 2 * C₁)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = (4 * C₀ + 2 * C₁) * (P * d) := by ring
    _ ≤ (4 * C₀ + 2 * C₁) * (σ / 2 + P * σ / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)

theorem continuous_bndTerm {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous fun θ => bndTerm ζ m φ ρ θ := by
  have hmem1 : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ => by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
    exact hρ1
  have hmemR : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) R := fun θ =>
    ball_subset_ball hR.le (hmem1 θ)
  have hA := contDiffOn_poissonPow hζ m
  have hV := contDiffOn_normPowMul hφ ζ m
  have c1 : Continuous fun θ => ((poisson (circleMap 0 ρ θ) ζ ^ m : ℝ) : ℂ) :=
    hA.continuousOn.comp_continuous (continuous_circleMap 0 ρ) hmem1
  have c2 : Continuous fun θ => fderiv ℝ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v)
      (circleMap 0 ρ θ) (circleMap 0 1 θ) :=
    ((hV.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous
      (continuous_circleMap 0 ρ) hmemR).clm_apply (continuous_circleMap 0 1)
  have c3 : Continuous fun θ =>
      ((‖circleMap 0 ρ θ - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ (circleMap 0 ρ θ) :=
    hV.continuousOn.comp_continuous (continuous_circleMap 0 ρ) hmemR
  have c4 : Continuous fun θ => fderiv ℝ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ))
      (circleMap 0 ρ θ) (circleMap 0 1 θ) :=
    ((hA.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous
      (continuous_circleMap 0 ρ) hmem1).clm_apply (continuous_circleMap 0 1)
  exact (c1.mul c2).sub (c3.mul c4)

theorem exists_bounds {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    ∃ C₀ C₁ : ℝ, (∀ v ∈ closedBall (0 : ℂ) 1, ‖φ v‖ ≤ C₀) ∧
      ∀ v ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ φ v‖ ≤ C₁ := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hφ.continuousOn.mono (closedBall_subset_ball hR))
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hφ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      (closedBall_subset_ball hR))
  exact ⟨C₀, C₁, hC₀, hC₁⟩

/-- For `m ≥ 2` the boundary term of Lemma G tends to `0` as `ρ → 1⁻`. -/
theorem tendsto_bndTerm_integral_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ) (𝓝[<] 1)
      (𝓝 0) := by
  obtain ⟨C₀, C₁, hC₀, hC₁⟩ := exists_bounds hR hφ
  set K := 10 * m * C₀ + C₁
  have hlim : Tendsto (fun ρ : ℝ => K * (1 - ρ ^ 2) ^ (m - 1) * (2 * π)) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun ρ : ℝ => K * (1 - ρ ^ 2) ^ (m - 1) * (2 * π)) (𝓝 1)
        (𝓝 (K * (1 - 1 ^ 2) ^ (m - 1) * (2 * π))) :=
      ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow _)).mul
        continuous_const).tendsto 1
    rw [one_pow, sub_self, zero_pow (by omega), mul_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (fun θ _ => norm_bndTerm_le hζ hR hφ hC₀ hC₁ hm hρ.1.le hρ.2 θ)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
  calc ρ * ‖∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ‖ ≤
        1 * (K * (1 - ρ ^ 2) ^ (m - 1) * (2 * π)) :=
      mul_le_mul hρ.2.le hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem tendsto_integral_circle_radius {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 ρ θ)) (𝓝[<] 1)
      (𝓝 (∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 1 θ))) := by
  obtain ⟨C₀, -, hC₀, -⟩ := exists_bounds hR hφ
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C₀) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
    refine (hφ.continuousOn.comp_continuous (continuous_circleMap 0 ρ) (fun θ => ?_)
      ).aestronglyMeasurable
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ.1]
    linarith [hρ.2]
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
    exact Eventually.of_forall fun θ _ => hC₀ _ (circleMap_mem_closedBall hρ.1.le hρ.2.le θ)
  · refine Eventually.of_forall fun θ _ => ?_
    have hc : ContinuousAt φ (circleMap 0 1 θ) :=
      hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simpa using hR))
    have hr : Continuous fun ρ : ℝ => circleMap 0 ρ θ := by
      simp only [circleMap_zero]
      fun_prop
    exact (hc.tendsto.comp (hr.tendsto 1)).mono_left nhdsWithin_le_nhds

theorem integral_poisson_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..2 * π, poisson (circleMap 0 ρ θ) ζ = 2 * π := by
  have h := circleAverage_poisson_left' hζ (by rw [abs_of_nonneg hρ0]; exact hρ1)
  rw [Real.circleAverage_def, smul_eq_mul] at h
  field_simp at h
  linarith

theorem continuous_poisson_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous fun θ => poisson (circleMap 0 ρ θ) ζ :=
  (continuous_poisson_left_on ζ).comp_continuous (continuous_circleMap 0 ρ)
    (fun θ => circleMap_ne hζ hρ0 hρ1 θ)

/-- For `m = 1` the boundary term of Lemma G tends to `2 ∫₀^{2π} φ(e^{iθ}) dθ`. -/
theorem tendsto_bndTerm_integral_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ 1 φ ρ θ) (𝓝[<] 1)
      (𝓝 (2 * ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 1 θ))) := by
  obtain ⟨C₀, C₁, hC₀, hC₁⟩ := exists_bounds hR hφ
  set K := 4 * C₀ + 2 * C₁
  have hmain : Tendsto (fun ρ : ℝ => (ρ : ℂ) *
      ∫ θ in (0 : ℝ)..2 * π, 2 * (ρ : ℂ) * φ (circleMap 0 ρ θ)) (𝓝[<] 1)
      (𝓝 (2 * ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 1 θ))) := by
    have h1 : Tendsto (fun ρ : ℝ => (ρ : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have h := h1.mul ((h1.const_mul 2).mul (tendsto_integral_circle_radius hR hφ))
    simp only [one_mul, mul_one] at h
    refine h.congr' (Eventually.of_forall fun ρ => ?_)
    simp only [intervalIntegral.integral_const_mul]
  refine hmain.congr_dist ?_
  have hσ : Tendsto (fun ρ : ℝ => K * (2 * π * √(1 - ρ ^ 2))) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun ρ : ℝ => K * (2 * π * √(1 - ρ ^ 2))) (𝓝 1)
        (𝓝 (K * (2 * π * √(1 - 1 ^ 2)))) :=
      (continuous_const.mul (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))).tendsto 1
    rw [one_pow, sub_self, Real.sqrt_zero, mul_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hσ
  filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
  have hρ0 := hρ.1.le
  have hint1 : IntervalIntegrable (fun θ => bndTerm ζ 1 φ ρ θ) volume 0 (2 * π) :=
    (continuous_bndTerm hζ hR hφ 1 hρ0 hρ.2).intervalIntegrable _ _
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) R := fun θ => by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ0]
    linarith [hρ.2]
  have hint2 : IntervalIntegrable (fun θ => 2 * (ρ : ℂ) * φ (circleMap 0 ρ θ)) volume 0
      (2 * π) :=
    (continuous_const.mul (hφ.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
      hmem)).intervalIntegrable _ _
  have hPc := continuous_poisson_circle hζ hρ0 hρ.2
  set σ := √(1 - ρ ^ 2)
  have hg : IntervalIntegrable (fun θ => K * (σ / 2 + poisson (circleMap 0 ρ θ) ζ * σ / 2))
      volume 0 (2 * π) :=
    (continuous_const.mul (continuous_const.add ((hPc.mul continuous_const).div_const 2))
      ).intervalIntegrable _ _
  have hb : ‖∫ θ in (0 : ℝ)..2 * π, (bndTerm ζ 1 φ ρ θ - 2 * ρ * φ (circleMap 0 ρ θ))‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, K * (σ / 2 + poisson (circleMap 0 ρ θ) ζ * σ / 2) :=
    intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall fun θ _ => norm_bndTerm_one_sub_le hζ hR hφ hC₀ hC₁ hρ0 hρ.2 θ) hg
  have hi : IntervalIntegrable (fun θ => poisson (circleMap 0 ρ θ) ζ * σ / 2) volume 0
      (2 * π) := ((hPc.mul continuous_const).div_const 2).intervalIntegrable _ _
  have hgi : ∫ θ in (0 : ℝ)..2 * π, K * (σ / 2 + poisson (circleMap 0 ρ θ) ζ * σ / 2) =
      K * (2 * π * σ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      hi, intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_mul_const, integral_poisson_circle hζ hρ0 hρ.2]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hgi, intervalIntegral.integral_sub hint1 hint2] at hb
  rw [dist_comm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ.1]
  have hK : 0 ≤ K * (2 * π * σ) := (norm_nonneg _).trans hb
  calc ρ * ‖(∫ θ in (0 : ℝ)..2 * π, bndTerm ζ 1 φ ρ θ) -
        ∫ θ in (0 : ℝ)..2 * π, 2 * (ρ : ℂ) * φ (circleMap 0 ρ θ)‖ ≤ 1 * (K * (2 * π * σ)) :=
      mul_le_mul hρ.2.le hb (norm_nonneg _) zero_le_one
    _ = K * (2 * π * σ) := one_mul _

/-! ## Exhaustion of the disc -/

theorem tendsto_setIntegral_ball {f : ℂ → ℂ} (hf : IntegrableOn f (ball (0 : ℂ) 1)) :
    Tendsto (fun ρ : ℝ => ∫ v in ball (0 : ℂ) ρ, f v) (𝓝[<] 1)
      (𝓝 (∫ v in ball (0 : ℂ) 1, f v)) := by
  have e : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∫ v in ball (0 : ℂ) 1, (ball (0 : ℂ) ρ).indicator f v =
      ∫ v in ball (0 : ℂ) ρ, f v := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_right.2 (ball_subset_ball (show ρ ≤ (1 : ℝ) from le_of_lt hρ))]
  refine Tendsto.congr' e ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖f v‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun ρ => hf.aestronglyMeasurable.indicator measurableSet_ball
  · exact Eventually.of_forall fun ρ =>
      Eventually.of_forall fun v => norm_indicator_le_norm_self _ _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    have hv' : ‖v‖ < 1 := by simpa using hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hv'] with ρ hρ
    rw [indicator_of_mem (by simpa using hρ.1)]

end RudinDiag.WP2
```
<!-- /lean-source -->
