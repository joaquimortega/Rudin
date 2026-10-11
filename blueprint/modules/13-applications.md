# 13 — Applications (Corollaries 4.1, 4.2, 4.3)

**Lean modules:** `RudinDiag.Applications.Nikolskii`, `RudinDiag.Applications.Khinchin`,
`RudinDiag.Applications.Douglas`; index of paper results in `RudinDiag.MainResults`.

**Source:** §4.1 (Corollary 4.1 and the trigonometric version), §4.2 (Corollary 4.2), §4.3
(`eq:adjoint`, Corollary 4.3, the Douglas formula for $p=2$).

**Depends on:** `MainBidisc`, `Polydisc`, `RudinPolydisc`, `DividedDifference`,
`Basic.Measures` (`integral_norm_rpow_weightedDiskMeasure`, rotation invariance),
`Basic.HardyBergman` (`hardyNormPow₂_eq_lintegral`), `Operators` (`Lop_eq_paper`,
`Lop_exp_mul_log`).

## 1. Statements

| Lean | Paper |
| --- | --- |
| `nikolskii` | Cor. 4.1: $|P(\zeta)|^p\le(np/2+1)\int_{\mathbb T}|P|^pdm$, $\zeta\in\mathbb T$, $\deg P\le n$ |
| `nikolskii_trig` | $\|T\|_\infty^p\le(np+1)\|T\|_p^p$ for $T=\sum_{|k|\le n}c_ke^{ik\theta}$ |
| `khinchinConstPow` | $B^p_{p,d}$ (supremum over $\|a\|_2=1$) |
| `hardyNormPow_linear` | $\|\sum a_jz_j\|^p_{H^p}=\int_{\mathbb T^d}|\sum a_j\zeta_j|^p\,dm_d=\mathbb E|\sum a_jZ_j|^p$ |
| `hardyNormPow_sum_gt` | $\|z_1+\dots+z_d\|^p_{H^p}>d^p\Gamma(d)\Gamma(1+p/2)/\Gamma(d+p/2)$ |
| `khinchin_lower_bound` | Cor. 4.2, lower bound |
| `douglas_le`, `douglas_eq_iff` | Cor. 4.3 in Hardy-norm form |
| `douglas_boundary`, `douglas_boundary_eq_iff` | Cor. 4.3 in the boundary form `eq:boundary`, for $a$ holomorphic near $\overline{\mathbb D}$ |
| `douglas_formula` | $\|D^*g\|_{H^2}=\|g\|_{A^2}$ (Douglas) |

## 2. Corollary 4.1

Let $P(w)=\sum_{k\le n}c_kw^k$ and $\zeta_0\in\mathbb T$. The paper normalizes $\|P\|_\infty=P(1)$ (by a rotation
and a unimodular factor); we instead put the point into the polynomial:
$f(z_1,z_2)=\sum_kc_k\zeta_0^kz_1^kz_2^{n-k}$. Then
* $f$ is a polynomial, hence holomorphic everywhere, and homogeneous of degree $n$, so
  $\int|f(r\zeta)|^pdm_2=r^{np}\int|f|^pdm_2$ and $\|f\|^p_{H^p}=\int_{\mathbb T^2}|f|^pdm_2$;
* for $\zeta\in\mathbb T^2$, $f(\zeta)=\zeta_2^nP(\zeta_0\zeta_1\bar\zeta_2)$, so by Tonelli and rotation invariance of $m$
  (`circleMeasure_map_mul`), $\int_{\mathbb T^2}|f|^pdm_2=\int_{\mathbb T}|P|^pdm$;
* $Df(w)=P(\zeta_0)w^n$ and $\int_{\mathbb D}|w|^{np}d\mu=\frac{\Gamma(2)\Gamma(1+np/2)}{\Gamma(2+np/2)}=\frac1{np/2+1}$
  (`integral_norm_rpow_weightedDiskMeasure` with $d=2$, $s=np/2$).
Theorem 1.1 gives $|P(\zeta_0)|^p/(np/2+1)\le\int|P|^pdm$.

*Trigonometric version.* On $\mathbb T$, $Q(\zeta)=\zeta^nT(\zeta)=\sum_{|k|\le n}c_k\zeta^{k+n}$ is a polynomial of degree
$\le2n$ with $|Q|=|T|$; apply Corollary 4.1 with $2n$: $2n\cdot p/2+1=np+1$.

## 3. Corollary 4.2 (lower bound)

* `hardyNormPow_linear`: $f=\sum a_jz_j$ is homogeneous of degree 1, so
  $\int|f(r\zeta)|^p=r^p\int|f|^p$, and the supremum over $r<1$ is $\int|f|^pdm_d$ ($p>0$).
* For $f=z_1+\dots+z_d$: $D_df(w)=dw$, and by `eq:binom` with $s=p/2$,
  $\|D_df\|^p_{A^p_d}=d^p\Gamma(d)\Gamma(1+p/2)/\Gamma(d+p/2)$. Theorem 3.2 gives "$\le$"; equality is impossible because
  $f(0)=0$ while extremals other than $0$ are zero-free (`ne_zero_of_polydisc_eq`), and $f\not\equiv0$;
  $\|f\|_{H^p}<\infty$ since $|f|\le d$ on $\mathbb T^d$.
* With $a=(d^{-1/2},\dots,d^{-1/2})$: $\|\sum a_jz_j\|^p=d^{-p/2}\|z_1+\dots+z_d\|^p>d^{p/2}\Gamma(d)\Gamma(1+p/2)/\Gamma(d+p/2)$,
  and $B^p_{p,d}$ is at least this.

The paper's identity $B_{p,d}=\|z_1+\dots+z_d\|_{H^p}/\sqrt d$ (`eq:Bpd`, from [BC2002]) and the upper bound
$B^p_{p,d}<\Gamma(1+p/2)$ (from [BOCS2023, Lemma 5.1] and the CLT) are literature results and are not
formalized; the lower bound does not need them.

## 4. Corollary 4.3

Let $f=a[z_1,z_2]$ (`divDiff₂ a`), holomorphic on $\mathbb D^2$ (`analyticOnNhd_divDiff₂`) with $Df=a'$.

* `douglas_le`: Theorem 1.1 for $f$.
* `douglas_eq_iff`. ($\Leftarrow$) If $a(w)=\alpha w+\beta$ on $\mathbb D$, then $a'\equiv\alpha$ and $f\equiv\alpha$ on $\mathbb D^2$; both norms
  are $|\alpha|^p$. ($\Rightarrow$) Assume equality and $\|a'\|_{A^p}<\infty$ (so $f\in H^p$). If $f\equiv0$ then $a'\equiv0$.
  Otherwise Theorem 1.1 gives $\ell$ with $f=e^{(2/p)\ell}$ and $e^\ell=b[z_1,z_2]$. Put $\lambda=(2/p)\ell$, $q=p/2$,
  so $f=e^\lambda$ and $e^{q\lambda}=b[\cdot]$. Divided differences satisfy $\mathcal L\equiv0$:
  $(z_1-z_2)b[z]=b(z_1)-b(z_2)$, so $\partial_1\partial_2((z_1-z_2)b[z])=0$ and `Lop_eq_paper`. Hence
  $0=\mathcal L(e^{q\lambda})=q\,e^{(q-2)\lambda}h_qf$ (`Lop_exp_mul_log`), i.e. $f\mathcal Lf+(q-1)\delta\partial_1f\partial_2f=0$; and
  $\mathcal Lf=0$ for the same reason. So $\delta\,\partial_1f\,\partial_2f\equiv0$, hence $\partial_1f\,\partial_2f\equiv0$ (off the diagonal,
  then by continuity). The holomorphic functions on the connected bidisc form an integral domain
  (identity theorem), so $\partial_1f\equiv0$ or $\partial_2f\equiv0$; by symmetry of $f$ both vanish, $f$ is constant
  on the convex bidisc, $a'=Df$ is constant, and $a$ is affine on $\mathbb D$.
* `douglas_boundary`, `douglas_boundary_eq_iff`: if $a$ is holomorphic on $|w|<R$, $R>1$, then $f$ is
  holomorphic on the bidisc of radius $s\in(1,R)$ (apply `analyticOnNhd_divDiff₂` to $a(s\,\cdot)$ and
  rescale: $a[z]=s^{-1}\,(a(s\,\cdot))[z/s]$), so $\|f\|^p_{H^p}=\int_{\mathbb T^2}|f|^pdm_2$
  (`hardyNormPow₂_eq_lintegral`), and $f(\zeta)=(a(\zeta_1)-a(\zeta_2))/(\zeta_1-\zeta_2)$ off the $m_2$-null diagonal.
  $a'$ is bounded on $\mathbb D$, so `douglas_eq_iff` applies.
* `douglas_formula`: a primitive $a$ of $g$ on $\mathbb D$ exists (`DifferentiableOn.isExactOn_ball`);
  $D^*g=a[z_1,z_2]$ on $\mathbb D^2$ (`diagAdjoint_deriv`) and `hardyNormPow₂_divDiff₂`.

## 5. Remarks for the source

* Corollary 4.3 is stated with the boundary integral of $(a(\zeta_1)-a(\zeta_2))/(\zeta_1-\zeta_2)$ under the sole
  hypothesis $a'\in A^p$. Identifying this boundary integral with $\|D^*a'\|^p_{H^p}$ requires the boundary
  theory of $H^p(\mathbb D^2)$ (radial limits, $\|f\|_{H^p}=\|f^*\|_{L^p}$) together with the continuity of $a$ on
  $\overline{\mathbb D}$ for $p>2$, which are not formalized; the Hardy-norm form is proved in general and the
  boundary form for $a$ holomorphic near $\overline{\mathbb D}$.
* The equivalence "$g\in A^p\iff D^*g\in H^p$" for $1<p<\infty$ (duality and M. Riesz) and the remarks
  (Levin–Lubinsky, Nessel–Wilmes, Riesz projection formula, non-contractivity of $D^*D$) are
  discussion and are not formalized.

## Exact Lean declarations

<!-- lean-source: RudinDiag/Applications/Nikolskii.lean -->
```lean
import RudinDiag.MainBidisc

/-!
# Corollary 4.1: a sharp Nikolskii-type estimate for polynomials

For `2 < p` and a polynomial `P` of degree at most `n`,
`‖P‖_{L^∞(𝕋)} ≤ (np/2 + 1)^{1/p} ‖P‖_{L^p(𝕋)}`; we state it as
`|P(ζ)|^p ≤ (np/2+1) ∫_𝕋 |P|^p dm` for every `ζ ∈ 𝕋`.  The trigonometric version
`‖T‖_∞ ≤ (np+1)^{1/p} ‖T‖_p` for `T = ∑_{|k| ≤ n} c_k e^{ikθ}` follows.

Blueprint: `blueprint/modules/13-applications.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-- **Corollary 4.1.** -/
theorem nikolskii {p : ℝ} (hp : 2 < p) {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖P.eval ζ‖ ^ p ≤ (n * p / 2 + 1) * ∫ ξ, ‖P.eval ξ‖ ^ p ∂circleMeasure := by
  sorry

/-- The trigonometric-polynomial version. -/
theorem nikolskii_trig {p : ℝ} (hp : 2 < p) (n : ℕ) (c : ℤ → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ζ ^ k‖ ^ p ≤
      (n * p + 1) * ∫ ξ, ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ξ ^ k‖ ^ p ∂circleMeasure := by
  sorry

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/Khinchin.lean -->
```lean
import RudinDiag.Polydisc

/-!
# Corollary 4.2: a lower bound in Khinchin's inequality for Steinhaus variables

`B_{p,d} = sup_{‖a‖₂ = 1} ‖∑ aⱼ zⱼ‖_{H^p(𝔻^d)}`; we work with `B_{p,d}^p` and prove the lower
bound `d^{p/2} Γ(d) Γ(1+p/2)/Γ(d+p/2) < B_{p,d}^p` of Corollary 4.2.  The upper bound
`B_{p,d}^p < Γ(1+p/2)` is quoted in the paper from [BOCS2023, Lemma 5.1] and is not
formalized.

Blueprint: `blueprint/modules/13-applications.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-- `B_{p,d}^p`, the `p`-th power of the best constant in Khinchin's inequality. -/
def khinchinConstPow (p : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1), hardyNormPow d p (fun z => ∑ j, a j * z j)

/-- For linear polynomials the Hardy norm is the torus integral, i.e. `𝔼|∑ aⱼ Zⱼ|^p` for
independent Steinhaus variables `Zⱼ`. -/
theorem hardyNormPow_linear {d : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) = ∫⁻ ζ, ‖∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d := by
  sorry

/-- The strict inequality for `z₁ + ⋯ + z_d`. -/
theorem hardyNormPow_sum_gt {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < hardyNormPow d p (fun z => ∑ j, z j) := by
  sorry

/-- **Corollary 4.2** (lower bound). -/
theorem khinchin_lower_bound {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < khinchinConstPow p d := by
  sorry

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/Douglas.lean -->
```lean
import RudinDiag.MainBidisc

/-!
# Corollary 4.3: an `L^p` Douglas inequality

For `2 < p` and `a' ∈ A^p(𝔻)`: `‖a'‖^p_{A^p} ≤ ‖a[z₁,z₂]‖^p_{H^p(𝔻²)}`, with equality iff `a`
is affine.  The paper states the right-hand side as the boundary integral
`∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`; we prove that form for `a` holomorphic near the
closed disc, where the identification of the Hardy norm with the boundary integral is
elementary.  For `p = 2`, `D*` is an isometry `A²(𝔻) → H²(𝔻²)` (Douglas' formula).

Blueprint: `blueprint/modules/13-applications.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-- **Corollary 4.3**, inequality, in Hardy-norm form. -/
theorem douglas_le {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    bergmanNormPow 2 p (deriv a) ≤ hardyNormPow₂ p (divDiff₂ a) := by
  sorry

/-- **Corollary 4.3**, equality cases. -/
theorem douglas_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : bergmanNormPow 2 p (deriv a) < ⊤) :
    bergmanNormPow 2 p (deriv a) = hardyNormPow₂ p (divDiff₂ a) ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  sorry

/-- **Corollary 4.3** in the paper's boundary form `(eq:boundary)`, for `a` holomorphic on a
neighbourhood of the closed disc. -/
theorem douglas_boundary {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure ≤
      ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  sorry

/-- Equality in the boundary form holds iff `a` is affine. -/
theorem douglas_boundary_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure =
        ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  sorry

/-- Douglas' formula: `D*` is an isometry from `A²(𝔻)` to `H²(𝔻²)`. -/
theorem douglas_formula {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitDisc) :
    hardyNormPow₂ 2 (diagAdjoint g) = bergmanNormPow 2 2 g := by
  sorry

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/MainResults.lean -->
```lean
import RudinDiag.Polydisc
import RudinDiag.Applications.Nikolskii
import RudinDiag.Applications.Khinchin
import RudinDiag.Applications.Douglas

/-!
# Main results, indexed by the numbering of `paper/rudinfinal.tex`

| Paper | Lean |
| --- | --- |
| Theorem 1.1 (inequality) | `RudinDiag.diag_bergman_le_hardy` |
| Theorem 1.1 (equality) | `RudinDiag.diag_bergman_eq_hardy_iff` |
| Lemma 1.2 | `RudinDiag.green_bidisc` |
| Lemma 2.1 (a), (b) | `RudinDiag.green_representation`, `RudinDiag.green_boundary` |
| Theorem 2.2 | `RudinDiag.rudin_bidisc_le`, `RudinDiag.rudin_bidisc_eq_iff` |
| Lemma 2.3 | `RudinDiag.positivity_bidisc` |
| Lemma 2.4 | `RudinDiag.onevar` |
| Lemma 2.5 | `RudinDiag.rigidity_of_branches` (and `RudinDiag.rigidity`) |
| Theorem 3.1 | `RudinDiag.rudin_polydisc_le`, `RudinDiag.rudin_polydisc_eq_iff` |
| Theorem 3.2 | `RudinDiag.polydisc_bergman_le_hardy`, `RudinDiag.polydisc_bergman_eq_hardy_iff` |
| Lemma 3.3 | `RudinDiag.green_boundary_weighted` |
| Lemma 3.4 | `RudinDiag.green_bidisc_weighted` |
| Lemma 3.5 | `RudinDiag.positivity_weighted` |
| Corollary 4.1 | `RudinDiag.nikolskii` (and `RudinDiag.nikolskii_trig`) |
| Corollary 4.2 (lower bound) | `RudinDiag.khinchin_lower_bound` |
| Corollary 4.3 | `RudinDiag.douglas_le`, `RudinDiag.douglas_eq_iff`, `RudinDiag.douglas_boundary`, `RudinDiag.douglas_boundary_eq_iff` |
| (eq:binom) | `RudinDiag.integral_norm_rpow_weightedDiskMeasure` |

Blueprint: `blueprint/README.md`.
-/
```
<!-- /lean-source -->
