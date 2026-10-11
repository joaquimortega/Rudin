# 10 — The restriction step and its defect

**Lean module:** `RudinDiag.Defect`.

**Source:** proof of Theorem 1.1 (first paragraph: "Using Lemmas 1.2 and 2.3 and letting
$\varepsilon\to0^+$, we get $\|f_r\|_{H^p}\ge\|Df_r\|_{A^p}$"; second paragraph: the limit of the Green
term and "two applications of Fatou's lemma"); proof of Theorem 3.2 (the claim $I_k\le I_{k-1}$).

**Depends on:** `GreenBidisc` (`green_bidisc_chain`, `green_bidisc`), `Positivity`
(`Qop_regPow_nonneg`, `tendsto_Qop_regPow`, `hqc_neg_one_one`), `GreenDisc` (`greenFn_nonpos`,
`integrable_greenFn_prod`), `Basic.Measures`.
**Used by:** `MainBidisc`, `Polydisc`.

## 1. Statements

Let $g$ be holomorphic on $\{\|z\|_\infty<R\}$, $R>1$, $p\ge2$, $q=p/2$, and
$\Phi_g=|g|^{2q-4}|h_qg|^2\mathbf 1_{\{g\ne0\}}$ (`defectDensity`).

| Lean | Statement |
| --- | --- |
| `step_le` | $\int_{\mathbb D}|g(w,w)|^pd\mu_k\le\int_{\mathbb T}\int|g(w,\zeta)|^pd\nu_{k-1}(w)\,dm(\zeta)$, $k\ge2$ |
| `defect_lower_bound` | $\int_{\mathbb D}|Dg|^pd\mu+2q^2\iint(-G)\,\Phi_g\,d\mu\,d\mu\le\int_{\mathbb T^2}|g|^pdm_2$ |

## 2. Proof of `step_le`

For $0<\varepsilon\le1$ let $u_\varepsilon=(|g|^2+\varepsilon)^q$ (`regPow q ε g`). It is $C^\infty$ on
$\{\|z\|<R\}$ (composition of the smooth map $t\mapsto(t+\varepsilon)^q$ on $(0,\infty)$ with
$|g|^2=g\bar g$), in particular $C^4$, and real-valued. By `green_bidisc_chain`,
$$\int_{\mathbb T}\int u_\varepsilon(w,\zeta)\,d\nu_{k-1}\,dm=\int u_\varepsilon(w,w)\,d\mu_k+\frac{2}{(k-1)^2}\int\!\!\int(-G)\,\mathcal Q_ku_\varepsilon\,d\mu\,d\mu_k .$$
On $\mathbb D\times\mathbb D$, $-G\ge0$ (`greenFn_nonpos`) and $\mathcal Q_ku_\varepsilon\ge0$ (`Qop_regPow_nonneg`), so the last
term is a nonnegative real number and
$\int u_\varepsilon(w,w)\,d\mu_k\le\int_{\mathbb T}\int u_\varepsilon(w,\zeta)\,d\nu_{k-1}\,dm$.
As $\varepsilon\downarrow0$, $u_\varepsilon\downarrow|g|^p$ pointwise with $0\le u_\varepsilon\le(\|g\|_\infty^2+1)^q$ on the closed bidisc,
and all measures are finite: dominated convergence on both sides. Finally pass to `lintegral`
(`ofReal_integral_eq_lintegral_ofReal`, `ENNReal.ofReal_rpow_of_nonneg`).

## 3. Proof of `defect_lower_bound`

Take $k=2$ (`green_bidisc`): with
$T_\varepsilon=\iint(-G)\,\mathcal Qu_\varepsilon\,d(\mu\otimes\mu)\ge0$,
$$2T_\varepsilon=\int_{\mathbb T^2}u_\varepsilon\,dm_2-\int_{\mathbb D}u_\varepsilon(w,w)\,d\mu\ \xrightarrow[\varepsilon\to0]{}\ \int_{\mathbb T^2}|g|^pdm_2-\int_{\mathbb D}|Dg|^pd\mu$$
(dominated convergence as in §2). Fix $z\in\mathbb D^2$:
* if $g(z)\ne0$, `tendsto_Qop_regPow` (with `hqc_neg_one_one`) gives
  $\mathcal Qu_\varepsilon(z)\to q^2|g(z)|^{2q-4}|h_qg(z)|^2=q^2\Phi_g(z)$;
* if $g(z)=0$, $\Phi_g(z)=0\le\liminf_\varepsilon\mathcal Qu_\varepsilon(z)$.

Fatou's lemma (`lintegral_liminf_le'` along `𝓝[>] 0`, a countably generated filter;
measurability: the integrands are continuous off the diagonal) applied to
$\mathrm{ofReal}((-G)\mathcal Qu_\varepsilon)$:
$$\iint\mathrm{ofReal}\big(q^2(-G)\Phi_g\big)\le\liminf_{\varepsilon\to0}T_\varepsilon=\tfrac12\Big(\int_{\mathbb T^2}|g|^p-\int_{\mathbb D}|Dg|^p\Big).$$
Multiply by $2$ and rearrange in `ℝ≥0∞` (all quantities are finite: $g$ is bounded on the
closed bidisc).

## 4. Remarks for the source

* The paper takes $u=(|f_r|^2+\varepsilon)^{p/2}$ with $f\in H^p$ and $0<r<1$; here this is $g=f_r$, which is
  holomorphic on the polydisc of radius $1/r>1$ (module 11).
* The pointwise limit of $\mathcal Qu_\varepsilon$ is computed from the explicit formula (module 04) instead
  of "$(|f_r|^2+\varepsilon)^{p/2}$ depends smoothly on $\varepsilon\ge0$ near $z$" and branches $F_r$ of $f_r^{p/2}$.
* For the inequality alone ($k=2$ or $k\ge3$) Fatou is not needed; it is needed for the defect
  bound used in the equality cases.

## 5. Revisions after review

* `u_ε` is `C⁴` on `ball 0 R` by `contDiffOn_regPow` (module 04).
* Measurability for Fatou/dominated convergence: `greenFn` is globally measurable; `𝒬 u_ε` is
  continuous on `ball 0 R` (`continuousAt_Qop`).
* The constant `2(p/2)²` was confirmed numerically by a reviewer (`g = 3+z₁+z₂`, `p = 3`: relative
  error `10⁻⁵` between the defect and `2q²∬(−G)Φ`).

## Exact Lean declarations

<!-- lean-source: RudinDiag/Defect.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.GreenBidisc
import RudinDiag.Positivity
import RudinDiag.Basic.Measures

/-!
# The restriction step and its defect

For `g` holomorphic near the closed bidisc and `p ≥ 2` (`q = p/2`):

* `step_le` — `∫_𝔻 |g(w,w)|^p dμ_k ≤ ∫_𝕋 ∫ |g(w,ζ)|^p dν_{k-1}(w) dm(ζ)` for `k ≥ 2`;
* `defect_lower_bound` — for `k = 2`, the defect
  `∫_{𝕋²}|g|^p - ∫_𝔻 |Dg|^p dμ` dominates `2q² ∫∫ (-G) |g|^{2q-4} |h_q g|² 1_{g≠0}`.

Both follow from Lemma 1.2 / 3.4 applied to `u_ε = (|g|²+ε)^q`, the positivity of
`𝒬_k u_ε` (Lemma 2.3 / 3.5), `G ≤ 0`, and `ε → 0⁺` (dominated convergence for the two
boundary terms, Fatou for the Green term).

Blueprint: `blueprint/modules/10-defect.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The defect density `|g|^{2q-4} |h_q g|²` on `{g ≠ 0}`, extended by `0`. -/
def defectDensity (q : ℝ) (g : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ :=
  if g z = 0 then 0 else ‖g z‖ ^ (2 * q - 4) * ‖hq q g z‖ ^ 2

/-- The restriction step (`I_k ≤ I_{k-1}` in the proof of Theorem 3.2; `k = 2` gives the
inequality of Theorem 1.1 for functions holomorphic near the closed bidisc). -/
theorem step_le {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 2 ≤ p) {g : ℂ × ℂ → ℂ}
    (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, w)‖ₑ ^ p ∂weightedDiskMeasure k ≤
      ∫⁻ ζ, ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure (k - 1) ∂circleMeasure := by
  sorry

/-- The defect bound for the first restriction step. -/
theorem defect_lower_bound {p : ℝ} (hp : 2 ≤ p) {g : ℂ × ℂ → ℂ}
    (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, w)‖ₑ ^ p ∂diskMeasure +
        ∫⁻ z, ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) * defectDensity (p / 2) g z)
          ∂(diskMeasure.prod diskMeasure) ≤
      ∫⁻ z, ‖g z‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
