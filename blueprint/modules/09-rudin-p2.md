# 09 — The case $p=2$ (Theorems 2.2 and 3.1)

**Lean module:** `RudinDiag.RudinPolydisc`.

**Source:** Theorem 2.2 (Rudin) with its proof via Lemma 1.2; Theorem 3.1 with its
coefficient proof (orthogonality, `eq:binom`, Cauchy–Schwarz); the remark after Theorem 2.2
("the extremal … does not vanish in $\mathbb D^2$ iff $a$ is univalent, in which case $a(\mathbb D)$ has area
$\pi\|a'\|^2_{A^2}$").

**Depends on:** `Basic.Measures` (`integral_norm_pow_weightedDiskMeasure`, torus Fubini,
rotation invariance), `Basic.HardyBergman` (`tendsto_bergman_dilation`,
`bergmanNormPow_le_liminf`, `lintegral_le_hardyNormPow`, `hardyNormPow_fin_two`),
`DividedDifference` (`hasSum_divDiff`/§2 of module 08, `divDiff_diag`, `divDiff_fin_two`,
`completeHom`).
**Used by:** `MainBidisc` (Theorem 2.2), `Polydisc` (Theorem 3.1), `Applications.Douglas`.

## 1. Statements

| Lean | Statement |
| --- | --- |
| `rudin_polydisc_le` | **Thm 3.1** $\|D_df\|^2_{A^2_d}\le\|f\|^2_{H^2(\mathbb D^d)}$ for all holomorphic $f$ |
| `rudin_polydisc_eq_iff` | **Thm 3.1** equality for $f\in H^2$ iff $f=a[z]$ with $a^{(d-1)}\in A^2_d$ |
| `hardyNormPow_divDiff` | $\|a[\cdot]\|^2_{H^2}=\|D_d(a[\cdot])\|^2_{A^2_d}$ for every holomorphic $a$ |
| `rudin_bidisc_le`, `rudin_bidisc_eq_iff` | **Thm 2.2** |
| `hardyNormPow₂_divDiff₂` | $\|a[z_1,z_2]\|^2_{H^2}=\|a'\|^2_{A^2}$ |

## 2. Homogeneous expansion

Let $f$ be holomorphic on $\mathbb D^d$, $p$ its Taylor series at $0$ (`HasFPowerSeriesAt f p 0`) and
$P_n(z)=p_n(z,\dots,z)$.

1. *Radial expansion.* For $z\in\mathbb D^d$, $g(\lambda)=f(\lambda z)$ is holomorphic on $|\lambda|<1/\|z\|_\infty$
   ($>1$), hence equals its Taylor series on that whole disc (one-variable theory:
   `Complex.hasSum_taylorSeries_on_ball`). Near $\lambda=0$, $g(\lambda)=\sum\lambda^nP_n(z)$ (from the
   series of $f$ at $0$), so by uniqueness of one-variable coefficients
   `iteratedDeriv n g 0 / n! = P n z`, and $f(\lambda z)=\sum_n\lambda^nP_n(z)$ for $|\lambda|<1/\|z\|$; in
   particular $f=\sum_nP_n$ on $\mathbb D^d$.
2. *Cauchy estimates.* For $\|z\|\le r<s<1$: $P_n(z)=\frac1{2\pi i}\oint_{|\lambda|=s/r}g(\lambda)\lambda^{-n-1}d\lambda$,
   so $|P_n(z)|\le M_s(r/s)^n$, $M_s=\max_{\|\xi\|\le s}|f|$. The series converges uniformly on
   $\|z\|\le r$.
3. *Monomials.* By multilinearity,
   $P_n(z)=\sum_{i:\mathrm{Fin}\,n\to\mathrm{Fin}\,d}\big(\prod_lz_{i_l}\big)\,p_n(e_{i_1},\dots,e_{i_n})=\sum_{|\alpha|=n}c_\alpha z^\alpha$, grouping
   the $i$ by their counting multi-index $\alpha(i)$ (`ContinuousMultilinearMap.map_sum`).
4. *Uniqueness of coefficients.* $c_\alpha=\int_{\mathbb T^d}P_n(\zeta)\bar\zeta^\alpha\,dm_d$ (orthogonality, §3).

## 3. Orthogonality

* On the torus, $\int_{\mathbb T^d}\zeta^\alpha\overline{\zeta^\beta}\,dm_d=\prod_j\int_{\mathbb T}\zeta^{\alpha_j}\bar\zeta^{\beta_j}\,dm=\delta_{\alpha\beta}$
  (`MeasureTheory.integral_fintype_prod_eq_prod`; one-variable: $\int_0^{2\pi}e^{ik\theta}d\theta=2\pi\delta_{k0}$).
  Hence $\int|P_n(r\zeta)|^2dm_d=r^{2n}S_n$, $S_n=\sum_{|\alpha|=n}|c_\alpha|^2$, and $P_n\perp P_m$ for $n\ne m$. By
  uniform convergence (§2.2) on $\|z\|=r$,
  $$\int_{\mathbb T^d}|f(r\zeta)|^2dm_d(\zeta)=\sum_nr^{2n}S_n .$$
* On the disc, $D_df(w)=\sum_nP_n(w,\dots,w)=\sum_n\sigma_nw^n$ with $\sigma_n=P_n(1,\dots,1)=\sum_{|\alpha|=n}c_\alpha$
  (homogeneity). The measure $\mu_d$ is radial, so $\int w^n\bar w^m\,d\mu_d=0$ for $n\ne m$ and
  $\int|w|^{2n}d\mu_d=1/N_n$, $N_n=\binom{n+d-1}{n}$ (`integral_norm_pow_weightedDiskMeasure`). By uniform
  convergence on $|w|\le r$,
  $$\int_{\mathbb D}|D_df(rw)|^2d\mu_d(w)=\sum_n\frac{|\sigma_n|^2}{N_n}r^{2n}.$$

## 4. The per-degree inequality

$N_n=\#\{\alpha\in\mathbb N_0^d:|\alpha|=n\}$ (module 08, §2). With $b_n=\sigma_n/N_n$, the variance identity
$$S_n-\frac{|\sigma_n|^2}{N_n}=\sum_{|\alpha|=n}|c_\alpha-b_n|^2\ \ (\ge0)$$
is the Cauchy–Schwarz inequality of the paper *with its equality case*: equality iff
$c_\alpha=b_n$ for all $|\alpha|=n$. Consequently, for every $0<r<1$,
$$\int_{\mathbb T^d}|f(r\zeta)|^2dm_d-\int_{\mathbb D}|D_df(rw)|^2d\mu_d=\sum_nr^{2n}\sum_{|\alpha|=n}|c_\alpha-b_n|^2\ \ge0. \tag{D}$$

## 5. Proofs of the theorems

**`rudin_polydisc_le`.** By `bergmanNormPow_le_liminf` (Fatou), (D) and
`lintegral_le_hardyNormPow`:
$\|D_df\|^2\le\liminf_{r\to1}\int|D_df(rw)|^2d\mu_d\le\sup_r\int|f(r\zeta)|^2dm_d=\|f\|^2_{H^2}$.

**Norms as series.** $\|f\|^2_{H^2}=\sup_r\sum r^{2n}S_n=\sum_nS_n$ (monotone in $r$; `ENNReal.tsum` and
`iSup`), and by `tendsto_bergman_dilation`, $\|D_df\|^2_{A^2_d}=\lim_r\sum\frac{|\sigma_n|^2}{N_n}r^{2n}=\sum_n\frac{|\sigma_n|^2}{N_n}$.

**`rudin_polydisc_eq_iff`, ($\Rightarrow$).** If $\|f\|_{H^2}<\infty$ and the norms agree, then
$\sum_n\sum_\alpha|c_\alpha-b_n|^2=0$, so $P_n=b_nh_n$. Since $\sum_nN_n|b_n|^2=\sum S_n<\infty$, the $b_n$ are
bounded and $a(w)=\sum_nb_nw^{n+d-1}$ is holomorphic on $\mathbb D$ (radius $\ge1$), with Taylor coefficients
$a_{n+d-1}=b_n$ and $a_m=0$ for $m<d-1$. By module 08,
$a[z]=\sum_na_{n+d-1}h_n(z)=\sum_nP_n(z)=f(z)$ on $\mathbb D^d$, and
$a^{(d-1)}/(d-1)!=D_d(a[\cdot])=D_df$ (`divDiff_diag`), whence
$\|a^{(d-1)}\|^2_{A^2_d}=((d-1)!)^2\|D_df\|^2<\infty$.

**($\Leftarrow$) and `hardyNormPow_divDiff`.** For any $a$ holomorphic on $\mathbb D$, $F=a[\cdot]$ satisfies
$F(\lambda z)=\sum_n\lambda^na_{n+d-1}h_n(z)$ (homogeneity of $h_n$), so by §2.1/§2.4 its monomial
coefficients are $c_\alpha=a_{|\alpha|+d-1}$, constant on each level $|\alpha|=n$. Then (D) vanishes for
every $r$, and taking $\sup_r$ (both sides are nondecreasing in $r$),
$\|F\|^2_{H^2}=\sum_nN_n|a_{n+d-1}|^2=\|D_dF\|^2_{A^2_d}$. If moreover $f=F$ on $\mathbb D^d$, the norms of $f$ are those of
$F$ (they only see values in $\mathbb D^d$), and $\|D_dF\|=\|a^{(d-1)}\|/(d-1)!$.

**Theorem 2.2.** Transport `ℂ × ℂ` ↔ `Fin 2 → ℂ` (`hardyNormPow_fin_two`; the diagonal maps
correspond; $\mu_2=\mu$), use `divDiff_fin_two` and `iteratedDeriv_one`. `hardyNormPow₂_divDiff₂`
is `hardyNormPow_divDiff` for $d=2$ together with $D(a[\cdot])=a'$.

## 6. Remarks for the source

* The paper proves Theorem 2.2 via Lemma 1.2 (with $u=|f_r|^2$, $\mathcal Q|f_r|^2=|\mathcal Lf_r|^2$) and then solves
  $\mathcal Lf\equiv0$. In the formalization Theorem 2.2 is the case $d=2$ of the coefficient proof of
  Theorem 3.1, which avoids solving the PDE (a fallback proof along the paper's lines: from
  $\partial_1\partial_2((z_1-z_2)f)=0$ on the convex bidisc, $(z_1-z_2)f=A(z_1)+B(z_2)$ with
  $A(z_1)=(z_1-0)f(z_1,0)-c$, $B=-A$ from the diagonal, so $f=A[z_1,z_2]$).
* In the proof of Theorem 3.1, "Hence $f$ belongs to $H^2(\mathbb D^d)$ if and only if $a^{(d-1)}$ is in $A^2_d$"
  is the identity `hardyNormPow_divDiff`, valid for every holomorphic $a$ (both sides may be $\infty$).

## 7. Revisions after review (reviews/blueprint-review-07-09-rigidity-p2.md)

* **Gap fixed (M1):** the (⇐) direction and `hardyNormPow_divDiff` applied the expansion machinery to
  `a[·]`, which needs `a[·]` analytic on `𝔻^d`; now `analyticOnNhd_divDiff` is stated (module 08). For
  (⇐) of `rudin_polydisc_eq_iff` itself, `f` is analytic by hypothesis and its radial expansion
  `f(λz) = ∑ λⁿ P_n(z) = ∑ λⁿ a_{n+d-1} h_n(z)` gives `P_n = a_{n+d-1}h_n` by one-variable uniqueness.
* `hasSum_radial` (stated) is the radial expansion without assuming `z ∈ 𝔻^d` and without `1/‖z‖`
  (needed at `z = (1,…,1)` for the diagonal).
* **Simpler route (recommended):** average over the diagonal rotation `ζ ↦ e^{iθ}ζ` (rotation
  invariance of `m`) and apply one-variable Parseval to `λ ↦ f(λrζ)`:
  `∫_{𝕋^d}|f(rζ)|² dm_d = ∑ r^{2n} ∫|P_n|² dm_d` with `lintegral_tsum` and finite orthogonality; on the
  Bergman side, polar coordinates and Parseval give `‖D_d f‖² = ∑ |σ_n|²/N_n` exactly. No Cauchy
  estimates, no several-variable uniform convergence, no Fatou/dilation step.
* Norm congruence lemmas (`hardyNormPow_congr`, `bergmanNormPow_congr`) are now in `Basic`.

## Exact Lean declarations

<!-- lean-source: RudinDiag/RudinPolydisc.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.HardyBergman
import RudinDiag.DividedDifference

/-!
# The case `p = 2` (Theorems 2.2 and 3.1)

Rudin's coefficient argument: the homogeneous expansion `f = ∑ P_n`, orthogonality of the
`P_n` on the torus and of `wⁿ` in `L²(μ_d)`, the moment formula `(eq:binom)`, and the
Cauchy–Schwarz inequality over `{|α| = n}`, whose cardinality is `binom(n+d-1, n)`.

Theorem 2.2 is deduced from the case `d = 2` of Theorem 3.1.

Blueprint: `blueprint/modules/09-rudin-p2.md`.
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped ENNReal

namespace RudinDiag

/-- The radial expansion `f(c z) = ∑ cⁿ pₙ(z,…,z)` along complex lines through `0`, for any power
series `p` of `f` at `0`, whenever `|c| ‖z‖_∞ < 1` (no assumption `z ∈ 𝔻^d`). -/
theorem hasSum_radial {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d))
    {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r)
    {z : Fin d → ℂ} {c : ℂ} (hz : ‖c‖ * ‖z‖ < 1) :
    HasSum (fun n => c ^ n * p n (fun _ => z)) (f (c • z)) := by
  sorry

/-- **Theorem 3.1**, inequality. -/
theorem rudin_polydisc_le {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    bergmanNormPow d 2 (diag f) ≤ hardyNormPow d 2 f := by
  sorry

/-- **Theorem 3.1**, equality cases. -/
theorem rudin_polydisc_eq_iff {d : ℕ} (hd : 2 ≤ d) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) (hH2 : hardyNormPow d 2 f < ⊤) :
    bergmanNormPow d 2 (diag f) = hardyNormPow d 2 f ↔
      ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧
        bergmanNormPow d 2 (iteratedDeriv (d - 1) a) < ⊤ ∧ EqOn f (divDiff a) (polydisc d) := by
  sorry

/-- **Theorem 2.2** (Rudin), inequality. -/
theorem rudin_bidisc_le {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    bergmanNormPow 2 2 (diag₂ f) ≤ hardyNormPow₂ 2 f := by
  sorry

/-- **Theorem 2.2** (Rudin), equality cases. -/
theorem rudin_bidisc_eq_iff {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hH2 : hardyNormPow₂ 2 f < ⊤) :
    bergmanNormPow 2 2 (diag₂ f) = hardyNormPow₂ 2 f ↔
      ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ bergmanNormPow 2 2 (deriv a) < ⊤ ∧
        EqOn f (divDiff₂ a) bidisc := by
  sorry

/-- The norm identity for divided differences: `‖a[z₁,z₂]‖²_{H²} = ‖a'‖²_{A²}`. -/
theorem hardyNormPow₂_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    hardyNormPow₂ 2 (divDiff₂ a) = bergmanNormPow 2 2 (deriv a) := by
  sorry

/-- The norm identity for divided differences of order `d-1`:
`‖a[z₁,…,z_d]‖²_{H²(𝔻^d)} = ‖D_d(a[·])‖²_{A²_d} = ‖a^{(d-1)}/(d-1)!‖²_{A²_d}`. -/
theorem hardyNormPow_divDiff {d : ℕ} (hd : 2 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    hardyNormPow d 2 (divDiff (d := d) a) = bergmanNormPow d 2 (diag (divDiff (d := d) a)) := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
