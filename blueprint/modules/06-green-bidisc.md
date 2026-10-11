# 06 — The defect formulas on the bidisc (Lemmas 1.2 and 3.4)

**Lean module:** `RudinDiag.GreenBidisc`.

**Source:** Lemma 1.2 and its proof (§2); Lemma 3.4 ("Following the proof of Lemma 1.2 …
We omit the details") together with the two "new ingredients" listed after it.

**Depends on:** `GreenDisc` (`green_boundary_chain`, `green_representation`, `greenFn_*`,
`integral_poisson`), `Operators` (`Wk`, `Wk_eq_paper`, `Wk_two_eq`, `Wk_diag`,
`sixteen_Qop_eq_lap₂_Wk`), `Basic.Measures` (Fubini/Tonelli, probability measures).
**Used by:** `Defect`.

## 1. Statements

For $k\ge2$, $u$ of class $C^4$ on $\{\|z\|_\infty<R\}$ for some $R>1$, with $\nu_1=m$, $\nu_k=\mu_k$:
$$\int_{\mathbb T}\int u(w,\zeta)\,d\nu_{k-1}(w)\,dm(\zeta)=\int_{\mathbb D}Du\,d\mu_k-\frac{2}{(k-1)^2}\int_{\mathbb D}\int_{\mathbb D}G(z_1,z_2)\,\mathcal Q_ku(z)\,d\mu(z_2)\,d\mu_k(z_1).$$

| Lean | Statement | Uses |
| --- | --- | --- |
| `green_bidisc_chain` | uniform formula, $k\ge2$ | §2 |
| `green_bidisc` | **Lemma 1.2** ($k=2$, product measures) | `green_bidisc_chain`, Fubini |
| `green_bidisc_weighted` | **Lemma 3.4** ($k\ge3$) | `green_bidisc_chain`, `chainMeasure_of_two_le` |

## 2. Proof of `green_bidisc_chain`

Write $\delta=z_1-z_2$ and $W=W_ku$ (module 03). Since $u$ is $C^4$ on a neighbourhood of the
compact closed bidisc, $u$, its Wirtinger derivatives up to order 4, $W$ and $\mathcal Q_ku$ are
continuous and bounded on $\overline{\mathbb D}^2$.

**Step 1 (boundary variable $\zeta_2$ frozen; first application of Green).** Fix $\zeta_2\in\mathbb T$.
The slice $\varphi=u(\cdot,\zeta_2)$ is $C^2$ on $|v|<R$. By `green_boundary_chain`,
$$\int u(w,\zeta_2)\,d\nu_{k-1}(w)=\frac{1}{4(k-1)}\int_{\mathbb D}P(z_1,\zeta_2)^{k-1}\,\Delta_{z_1}\big(|z_1-\zeta_2|^{2k-2}u(z_1,\zeta_2)\big)\,d\mu(z_1).$$

**Step 2 (change of weight).** For $z_1\in\mathbb D$ we have $z_1\ne\zeta_2$, so by `Wk_eq_paper`
(or `Wk_two_eq` if $k=2$)
$\Delta_{z_1}\big(|z_1-\zeta_2|^{2k-2}u(z_1,\zeta_2)\big)=|z_1-\zeta_2|^{2k-4}\,W(z_1,\zeta_2)$. Moreover
$$P(z_1,\zeta_2)^{k-1}|z_1-\zeta_2|^{2k-4}=P(z_1,\zeta_2)(1-|z_1|^2)^{k-2}=\frac{P(z_1,\zeta_2)\,w_k(z_1)}{k-1},$$
$w_k=(k-1)(1-|z_1|^2)^{k-2}$ the density of $\mu_k$. This is the paper's identity
$(k-1)P^{k-1}d\mu=P|z_1-\zeta_2|^{4-2k}d\mu_k$. Hence
$$\int u(w,\zeta_2)\,d\nu_{k-1}(w)=\frac{1}{4(k-1)^2}\int_{\mathbb D}P(z_1,\zeta_2)\,W(z_1,\zeta_2)\,d\mu_k(z_1).$$

**Step 3 (Fubini).** $|P\,W|\le\|W\|_\infty P$ and $\iint P(z_1,\zeta_2)\,dm(\zeta_2)\,d\mu_k(z_1)=1$
(`integral_poisson`), so the integrand is integrable for $m\otimes\mu_k$ and
$$\int_{\mathbb T}\int u(w,\zeta)\,d\nu_{k-1}\,dm(\zeta)=\frac{1}{4(k-1)^2}\int_{\mathbb D}\Big(\int_{\mathbb T}P(z_1,\zeta_2)W(z_1,\zeta_2)\,dm(\zeta_2)\Big)d\mu_k(z_1).$$

**Step 4 (second application of Green, in $z_2$ at the point $z_1$).** Fix $z_1\in\mathbb D$. The
slice $\psi=W(z_1,\cdot)$ is $C^2$ on $|z_2|<R$ (it involves derivatives of $u$ of order $\le2$).
By `green_representation` at $w=z_1$, `Wk_diag` and `sixteen_Qop_eq_lap₂_Wk`
($\Delta\psi(z_2)=$ `lap₂ (Wk k u) (z₁,z₂)` $=16\,\mathcal Q_ku(z_1,z_2)$),
$$\int_{\mathbb T}P(z_1,\zeta_2)W(z_1,\zeta_2)\,dm(\zeta_2)=4(k-1)^2u(z_1,z_1)-8\int_{\mathbb D}G(z_1,z_2)\,\mathcal Q_ku(z_1,z_2)\,d\mu(z_2).$$

**Step 5 (combine).** Both terms on the right are $\mu_k$-integrable in $z_1$
($u$ bounded; $|G\,\mathcal Q_ku|\le\|\mathcal Q_ku\|_\infty|G|$ and `integrable_greenFn_prod`,
$\mu_k\le(k-1)\mu$), so Step 3 gives
$$\frac{1}{4(k-1)^2}\int_{\mathbb D}\Big(4(k-1)^2Du(z_1)-8\int G\,\mathcal Q_ku\,d\mu(z_2)\Big)d\mu_k(z_1)
=\int Du\,d\mu_k-\frac{2}{(k-1)^2}\iint G\,\mathcal Q_ku\,d\mu(z_2)\,d\mu_k(z_1).$$

**Specializations.** For $k=2$: $\nu_1=m$, $\mu_2=\mu$, `weightConst 2 = 1`,
$2/(2-1)^2=2$, and the iterated integrals are the product-measure integrals by Fubini
($u$ is bounded continuous on $\mathbb T^2$; $G\,\mathcal Qu\in L^1(\mu\otimes\mu)$). For $k\ge3$,
$\nu_{k-1}=\mu_{k-1}$.

## 3. Remarks

* The paper's proof of Lemma 1.2 writes $16\mathcal Qu=\Delta_1\Delta_2U$ with $U=|\delta|^2u$ and uses the
  formula for $\Delta_1U$; this is `Wk_two_eq`. The uniform proof above with $W_k$ treats
  Lemmas 1.2 and 3.4 simultaneously and supplies the details omitted for Lemma 3.4.
* Lemma 3.4 is stated in the paper only for $k\ge3$; for $k=2$ the same formula is Lemma 1.2
  once $\mu_1$ is interpreted as $m$ (our $\nu_1$).

## 4. Revisions after review (reviews/blueprint-review-05-06-green.md)

* Step 2 should use `lap₁_normPow_mul_eq` (natural exponents, valid everywhere) rather than the
  `zpow` form `Wk_eq_paper`.
* Measurability: `u`, `W_k u`, `𝒬_k u` are defined via `fderiv` of slices; use
  `ContinuousOn.aestronglyMeasurable` on `ball 0 R` (all measures live on the closed bidisc), and
  `AEStronglyMeasurable.integral_prod_right'`; change of weight by
  `integral_withDensity_eq_integral_smul`. Finite-measure instances now exist for `μ_k`.
* `green_bidisc`: `integral_prod` puts the first coordinate outside, the chain form has `ζ` (second
  coordinate) outside: use `integral_prod_symm`.

## Exact Lean declarations

<!-- lean-source: RudinDiag/GreenBidisc.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Operators
import RudinDiag.GreenDisc

/-!
# The defect formulas on the bidisc (Lemmas 1.2 and 3.4)

For `u` of class `C⁴` on a neighbourhood of the closed bidisc,
`∫_𝕋 ∫ u(w,ζ) dν_{k-1}(w) dm(ζ) = ∫_𝔻 Du dμ_k - 2/(k-1)² ∫_𝔻 ∫_𝔻 G 𝒬_k u dμ(z₂) dμ_k(z₁)`,
for every `k ≥ 2`; `k = 2` is Lemma 1.2 and `k ≥ 3` is Lemma 3.4.

Blueprint: `blueprint/modules/06-green-bidisc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ComplexConjugate ENNReal Real

namespace RudinDiag

/-- Uniform statement of Lemmas 1.2 and 3.4 (`k ≥ 2`, `ν₁ = m`, `ν_k = μ_k`). -/
theorem green_bidisc_chain {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ}
    (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ ζ, ∫ w, u (w, ζ) ∂chainMeasure (k - 1) ∂circleMeasure =
      ∫ w, u (w, w) ∂weightedDiskMeasure k -
        (2 / ((k : ℂ) - 1) ^ 2) * ∫ z₁, ∫ z₂, (greenFn z₁ z₂ : ℂ) *
          Qop (-1) (weightConst k) u (z₁, z₂) ∂diskMeasure ∂weightedDiskMeasure k := by
  sorry

/-- **Lemma 1.2.** -/
theorem green_bidisc {u : ℂ × ℂ → ℂ} (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ z, u z ∂torusMeasure₂ =
      ∫ w, u (w, w) ∂diskMeasure -
        2 * ∫ z, (greenFn z.1 z.2 : ℂ) * Qop (-1) 1 u z ∂(diskMeasure.prod diskMeasure) := by
  sorry

/-- **Lemma 3.4** (`k ≥ 3`). -/
theorem green_bidisc_weighted {k : ℕ} (hk : 3 ≤ k) {u : ℂ × ℂ → ℂ}
    (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ ζ, ∫ w, u (w, ζ) ∂weightedDiskMeasure (k - 1) ∂circleMeasure =
      ∫ w, u (w, w) ∂weightedDiskMeasure k -
        (2 / ((k : ℂ) - 1) ^ 2) * ∫ z₁, ∫ z₂, (greenFn z₁ z₂ : ℂ) *
          Qop (-1) (weightConst k) u (z₁, z₂) ∂diskMeasure ∂weightedDiskMeasure k := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
