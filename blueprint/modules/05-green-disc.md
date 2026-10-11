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
import RudinDiag.Basic.Measures
import RudinDiag.Wirtinger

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

Blueprint: `blueprint/modules/05-green-disc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian ENNReal Real

namespace RudinDiag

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
  sorry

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

/-- `P(·,ζ)` has circle means `1` on circles `|v| = ρ < 1` (mean-value property). -/
theorem circleAverage_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.circleAverage (fun v => poisson v ζ) 0 ρ = 1 := by
  sorry

theorem integrable_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Integrable (fun w => poisson w ζ) diskMeasure := by
  sorry

theorem integral_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, poisson w ζ ∂diskMeasure = 1 := by
  sorry

theorem integrable_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    Integrable (fun v => greenFn w v) diskMeasure := by
  sorry

/-! ## Tools -/

/-- Polar coordinates on a centred disc. -/
theorem integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- **Lemma G**: Green's second identity on the centred disc `|v| < ρ`. -/
theorem integral_ball_green_second {A B : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hA : ContDiffOn ℝ 2 A (ball 0 ρ')) (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) :
    ∫ v in ball (0 : ℂ) ρ, (A v * Δ B v - B v * Δ A v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) := by
  sorry

/-- The approximate identity `2η/(|v-w|²+η)²`, with `η = c⁻²`, `c → ∞`. -/
theorem tendsto_integral_mollifier {ψ : ℂ → ℂ} {w : ℂ} (hw : w ∈ unitDisc)
    (hψ : ContinuousOn ψ (closedBall 0 1)) :
    Tendsto (fun c : ℝ => ∫ v in unitDisc,
        ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * ψ v)
      atTop (𝓝 (2 * π * ψ w)) := by
  sorry

/-- `Δ(|v-ζ|^{2k-2} φ) = |v-ζ|^{2k-4} W̃_k φ` (one-variable `W_k`), valid at every point. -/
theorem laplacian_norm_sub_pow_mul {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ} {ζ v : ℂ}
    (hφ : ContDiffAt ℝ 2 φ v) :
    Δ (fun x => ((‖x - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ x) v =
      ((‖v - ζ‖ ^ (2 * k - 4) : ℝ) : ℂ) *
        (4 * (((k : ℂ) - 1) ^ 2 * φ v +
          ((k : ℂ) - 1) * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
          ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)) := by
  sorry

/-! ## Green's formulas -/

/-- **Lemma 2.1(a)** (Green representation formula). -/
theorem green_representation {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {w : ℂ} (hw : w ∈ unitDisc) :
    φ w = ∫ ζ, (poisson w ζ : ℂ) * φ ζ ∂circleMeasure +
      (1 / 2 : ℂ) * ∫ v, (greenFn w v : ℂ) * Δ φ v ∂diskMeasure := by
  sorry

/-- `∫_𝔻 G(w,v) dμ(v) = (|w|²-1)/2`. -/
theorem integral_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ v, greenFn w v ∂diskMeasure = (‖w‖ ^ 2 - 1) / 2 := by
  sorry

theorem integrable_greenFn_prod :
    Integrable (fun z : ℂ × ℂ => greenFn z.1 z.2) (diskMeasure.prod diskMeasure) := by
  sorry

/-- **Lemma 2.1(b)** (local Douglas formula). -/
theorem green_boundary {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ ξ, φ ξ ∂circleMeasure =
      (1 / 4 : ℂ) * ∫ w, (poisson w ζ : ℂ) * Δ (fun v => ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * φ v) w
        ∂diskMeasure := by
  sorry

/-- **Lemma 3.3** (weighted local Douglas formula), `k ≥ 3`. -/
theorem green_boundary_weighted {k : ℕ} (hk : 3 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂weightedDiskMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  sorry

/-- Uniform version of Lemmas 2.1(b) and 3.3: for `k ≥ 2`, with `ν₁ = m` and `ν_k = μ_k`. -/
theorem green_boundary_chain {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂chainMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
