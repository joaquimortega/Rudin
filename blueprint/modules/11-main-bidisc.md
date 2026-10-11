# 11 — Theorem 1.1

**Lean module:** `RudinDiag.MainBidisc`.

**Source:** Theorem 1.1 and its proof at the end of §2; the paragraph after Theorem 2.2
(extremal nonvanishing iff $a$ univalent; area $\pi\|a'\|^2_{A^2}$).

**Depends on:** `Defect` (`step_le`, `defect_lower_bound`), `Rigidity` (`rigidity`),
`Operators` (`hq_dilation`, `analyticOnNhd_hq`), `RudinPolydisc` (`rudin_bidisc_eq_iff`,
`hardyNormPow₂_divDiff₂`), `DividedDifference` (`analyticOnNhd_divDiff₂`),
`Basic.HardyBergman` (`bergmanNormPow_le_liminf`, `tendsto_bergman_dilation`,
`lintegral_le_hardyNormPow₂`, `eqOn_zero_of_hardyNormPow₂_eq_zero`), `Basic.HolLog`,
`Basic.Area`, `GreenDisc` (`greenFn_neg`).
**Used by:** `Polydisc` (the case $d=2$ and the first restriction step), `Applications`.

## 1. Statements

| Lean | Statement |
| --- | --- |
| `diag_bergman_le_hardy` | **(eq:mainbound)** for all $2\le p$ |
| `ne_zero_of_diag_bergman_eq_hardy` | extremals ($p>2$, $f\not\equiv0$) are zero-free |
| `diag_bergman_eq_hardy_iff` | **equality cases** for $p>2$ |
| `exists_log_divDiff₂` | for univalent $a$, $a[z_1,z_2]$ has a holomorphic logarithm (so the branch clause in the equality statement is automatic) |

*Formulation of "$f=(a[z_1,z_2])^{2/p}$".* We say: there is $\ell$ holomorphic on $\mathbb D^2$ with
$e^{\ell}=a[z_1,z_2]$ and $f=e^{(2/p)\ell}$, i.e. $f$ is a holomorphic branch of $(a[z])^{2/p}$. All branches
differ by unimodular constants $e^{2\pi i k\cdot2/p}$, and constants can be absorbed in $a$; by
`exists_log_divDiff₂` a branch exists for every univalent $a$.

## 2. Proof of the inequality

Let $2\le p$, $f$ holomorphic on $\mathbb D^2$, $0<r<1$. The dilation $g=f_r=f(r\,\cdot)$ is holomorphic on the
polydisc of radius $1/r>1$. By `step_le` ($k=2$) and Tonelli,
$\int_{\mathbb D}|f(rw,rw)|^pd\mu\le\int_{\mathbb T^2}|f(r\zeta)|^pdm_2\le\|f\|^p_{H^p}$. The function $Df$ is
continuous on $\mathbb D$, so Fatou (`bergmanNormPow_le_liminf`) gives
$\|Df\|^p_{A^p}\le\liminf_{r\to1}\int|Df(rw)|^pd\mu\le\|f\|^p_{H^p}$.

## 3. Extremals have no zeros

Let $p>2$, $q=p/2>1$, $\|f\|_{H^p}<\infty$, $\|Df\|_{A^p}=\|f\|_{H^p}$, $f\not\equiv0$.

1. By `defect_lower_bound` for $g=f_r$:
   $\int|Df_r|^pd\mu+\Theta_r\le\int_{\mathbb T^2}|f_r|^p\le\|f\|^p_{H^p}$, with
   $\Theta_r=2q^2\iint(-G)\Phi_{f_r}\,d\mu\,d\mu$.
2. By `tendsto_bergman_dilation`, $\int|Df_r|^pd\mu\to\|Df\|^p=\|f\|^p<\infty$, hence $\Theta_r\to0$.
3. By `hq_dilation`, $\Phi_{f_r}(z)=r^2|f(rz)|^{2q-4}|h_qf(rz)|^2\mathbf 1_{\{f(rz)\ne0\}}$. If $f(z)\ne0$ then
   $\Phi_{f_r}(z)\to\Phi_f(z)$ as $r\to1^-$ (continuity; $f(rz)\ne0$ eventually); if $f(z)=0$ then
   $\Phi_f(z)=0$. Fatou: $\iint\mathrm{ofReal}(2q^2(-G)\Phi_f)\le\liminf\Theta_r=0$.
4. Hence $(-G)\Phi_f=0$ $(\mu\otimes\mu)$-a.e.; since $-G>0$ off the diagonal (`greenFn_neg`) and the
   diagonal is $\mu\otimes\mu$-null, $\Phi_f=0$ a.e. On the open set $V=\mathbb D^2\cap\{f\ne0\}$ the function
   $\Phi_f=|f|^{2q-4}|h_qf|^2$ is continuous, and $\mu\otimes\mu$ charges every nonempty open subset of
   $\mathbb D^2$; so $h_qf=0$ on $V$.
5. $V\neq\emptyset$; by the identity theorem (`analyticOnNhd_hq`, $\mathbb D^2$ connected) $h_qf\equiv0$ on $\mathbb D^2$.
6. $Df\not\equiv0$: otherwise $\|f\|^p_{H^p}=\|Df\|^p_{A^p}=0$ and $f\equiv0$
   (`eqOn_zero_of_hardyNormPow₂_eq_zero`).
7. `rigidity` with $q>1$: $f$ has no zeros in $\mathbb D^2$.

This is the paper's argument with the branches $F_r$ of $f_r^{p/2}$ replaced by $h_q$ (module 04, §5;
module 07, §6).

## 4. Proof of the equality cases

($\Rightarrow$) Let $f\not\equiv0$. By §3 and `exists_analytic_log` (the bidisc is convex) there is $\lambda$
holomorphic with $e^\lambda=f$. Put $F=e^{q\lambda}$: holomorphic, $|F|^2=|f|^p$ on $\mathbb D^2$. Hence
$\|F\|^2_{H^2}=\|f\|^p_{H^p}<\infty$ and $\|DF\|^2_{A^2}=\|Df\|^p_{A^p}=\|F\|^2_{H^2}$, and `rudin_bidisc_eq_iff` gives
$a$ holomorphic on $\mathbb D$ with $a'\in A^2$ and $F=a[z_1,z_2]$ on $\mathbb D^2$. Since $F$ has no zeros,
$a$ is univalent (`injOn_of_divDiff₂_ne_zero`), and `volume_image_eq` gives
$\operatorname{area}(a(\mathbb D))=\pi\|a'\|^2_{A^2}<\infty$. With $\ell=q\lambda$: $e^\ell=F=a[z_1,z_2]$ and
$f=e^\lambda=e^{(2/p)\ell}$.

($\Leftarrow$) If $f\equiv0$ both sides vanish. Otherwise $F:=a[z_1,z_2]=e^\ell$ on $\mathbb D^2$,
$\|a'\|^2_{A^2}=\operatorname{area}(a(\mathbb D))/\pi<\infty$, $F$ is holomorphic (`analyticOnNhd_divDiff₂`) and
$\|F\|^2_{H^2}=\|a'\|^2_{A^2}<\infty$ (`hardyNormPow₂_divDiff₂`); `rudin_bidisc_eq_iff` gives
$\|DF\|_{A^2}=\|F\|_{H^2}$. Finally $|f|^p=|e^{(2/p)\ell}|^p=e^{2\Re\ell}=|F|^2$ on $\mathbb D^2$, so the norms of
$f$ coincide with those of $F$.

`exists_log_divDiff₂`: `analyticOnNhd_divDiff₂`, `divDiff₂_ne_zero_of_injOn`, `exists_analytic_log`.

## 5. Remarks for the source

* The inequality is proved for $2\le p$ by the same argument (the paper states Theorem 1.1 for
  $2<p$ and treats $p=2$ separately as Theorem 2.2).
* "Equality in (eq:mainbound) holds if and only if
  $\lim_{r\to1^-}\lim_{\varepsilon\to0^+}\int G\,\mathcal Q(|f_r|^2+\varepsilon)^{p/2}=0$": only the forward implication is used,
  and it needs $\int_{\mathbb T^2}|f_r|^p\le\|f\|^p$ (trivial from the definition as a supremum) together with
  $\int|Df_r|^p\to\|Df\|^p$ (which the paper leaves implicit; here `tendsto_bergman_dilation`).
* "Since $G<0$ almost everywhere, $\mathcal L(f^{p/2})=0$ almost everywhere, and hence everywhere, in the open set
  $\{f\ne0\}$": the passage from "a.e." to "everywhere" uses that $\mu\otimes\mu$ has full support on $\mathbb D^2$.
* "$\|Df\|_{A^p}=\|f\|_{H^p}\ne0$": this uses $\|f\|_{H^p}=0\Rightarrow f\equiv0$ (module 01, §3.10).

## 6. Revisions after review (reviews/blueprint-review-10-12-main.md)

* §3 step 4: work on the open set `V \ Δ` (nonempty when `V` is, `−G > 0` there) and use
  `diskMeasure_prod_pos_of_isOpen`; the null diagonal is not needed.
* `ne_zero_of_diag_bergman_eq_hardy` was found correct in all steps.

## Exact Lean declarations

<!-- lean-source: RudinDiag/MainBidisc.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Defect
import RudinDiag.Rigidity
import RudinDiag.RudinPolydisc
import RudinDiag.Basic.HardyBergman
import RudinDiag.Basic.HolLog
import RudinDiag.Basic.Area

/-!
# Theorem 1.1: contractivity of `D : H^p(𝔻²) → A^p(𝔻)` for `p ≥ 2`, and its extremals

Blueprint: `blueprint/modules/11-main-bidisc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- **Theorem 1.1**, inequality `(eq:mainbound)`; valid for all `2 ≤ p` (the case `p = 2` is
Rudin's Theorem 2.2). -/
theorem diag_bergman_le_hardy {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) :
    bergmanNormPow 2 p (diag₂ f) ≤ hardyNormPow₂ p f := by
  sorry

/-- **Theorem 1.1**, equality cases (`2 < p`): for `f ∈ H^p(𝔻²)`, equality holds iff `f ≡ 0`
or `f` is an analytic branch of `(a[z₁,z₂])^{2/p}` with `a` univalent on `𝔻` and `a(𝔻)` of
finite area. -/
theorem diag_bergman_eq_hardy_iff {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤) :
    bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f ↔
      EqOn f 0 bidisc ∨
        ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ InjOn a unitDisc ∧
          volume (a '' unitDisc) < ⊤ ∧
          ∃ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ bidisc ∧
            (∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a z) ∧
            ∀ z ∈ bidisc, f z = exp (((2 / p : ℝ) : ℂ) * ℓ z) := by
  sorry

/-- The branch condition in Theorem 1.1 is automatic: for univalent `a`, `a[z₁,z₂]` has an
analytic logarithm on the bidisc. -/
theorem exists_log_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) :
    ∃ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ bidisc ∧ ∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a z := by
  sorry

/-- Extremals for `p > 2` have no zeros in the bidisc. -/
theorem ne_zero_of_diag_bergman_eq_hardy {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤)
    (heq : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f) (hne : ¬ EqOn f 0 bidisc) :
    ∀ z ∈ bidisc, f z ≠ 0 := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
