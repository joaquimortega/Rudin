# Blueprint: *Contractivity of Rudin's diagonal restriction operator for $H^p$ of the polydisc*

Source: `rudinfinal.tex`, the authors' manuscript of 11 October 2026, not in the repository; the paper is
[arXiv:2610.16227](https://arxiv.org/abs/2610.16227)
(SHA-256 `0c1139e0365ea6a339dcd22c705d0660681f0f605d2887f56a0be9732af5f5f4`).

**Implementation status: complete.** Every statement of every module is proved; see
[`../reviews/README.md`](../reviews/README.md).

The blueprint is split into 14 module notes. Each note gives the source location, the
explicit dependencies (modules and named Lean declarations), detailed proofs that fill
every step the paper leaves to the reader, formalization notes, and — synchronized
verbatim by `scripts/sync_blueprint.py` — the exact Lean source of the module.

## Conventions (summary; details in [01](modules/01-basic.md))

* `ℂ × ℂ` for two variables, `Fin d → ℂ` for $d$ variables, both with the sup norm, so
  `ball 0 1` is the open polydisc and "holomorphic near the closed polydisc" is
  `∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R)`.
* Norms are encoded by $p$-th powers in `ℝ≥0∞`: `hardyNormPow₂ p f`, `hardyNormPow d p f`,
  `bergmanNormPow k p g`. Inequalities hold for all holomorphic $f$ (both sides may be
  $\infty$); equality statements carry the paper's finiteness hypothesis ($f\in H^p$, i.e.
  `hardyNormPow … < ⊤`, or $a'\in A^p$ in Corollary 4.3).
* Measures: $m$ (`circleMeasure`), $\mu$ (`diskMeasure`), $\mu_k$ (`weightedDiskMeasure k`),
  $\nu_1=m$, $\nu_k=\mu_k$ (`chainMeasure k`), $m_d$ (`torusMeasure d`), $m_2$ (`torusMeasure₂`).
* Operators: Wirtinger derivatives `wirt`, `wirtBar`, partials `d₁ d₁b d₂ d₂b`; $\mathcal L_{c_1,c_2}$
  (`Lop`), $\bar{\mathcal L}$ (`LbarOp`), $\mathcal Q$ (`Qop`); $\mathcal L=\mathcal L_{-1,1}$, $\mathcal L_k=\mathcal L_{-1,k-1}$.
* "$f=(a[z])^{2/p}$" is formalized as: $\exists\,\ell$ holomorphic with $e^\ell=a[z]$ and $f=e^{(2/p)\ell}$.

## Modules

| # | Note | Lean modules | Paper content |
| --- | --- | --- | --- |
| 01 | [Foundations](modules/01-basic.md) | `Basic.Defs`, `Basic.Measures`, `Basic.HardyBergman`, `Basic.HolLog`, `Basic.Area` | definitions, `eq:binom`, dilations, Poisson majorization, logarithms, area formula |
| 02 | [Wirtinger calculus](modules/02-wirtinger.md) | `Wirtinger` | $\partial,\bar\partial$, $\Delta=4\partial\bar\partial$ |
| 03 | [Operators](modules/03-operators.md) | `Operators` | $\mathcal L,\mathcal Q,\mathcal L_k,\mathcal Q_k$, `eq:Lkdef`, $16\mathcal Q_ku=\Delta_2W_ku$, $h_q$ |
| 04 | [Positivity](modules/04-positivity.md) | `Positivity` | Lemmas 2.3, 3.5, `eq:chainrule`, `eq:quadratic` |
| 05 | [Green on the disc](modules/05-green-disc.md) | `GreenDisc` | Lemma 2.1(a)(b), Lemma 3.3 |
| 06 | [Green on the bidisc](modules/06-green-bidisc.md) | `GreenBidisc` | Lemmas 1.2, 3.4 |
| 07 | [Rigidity](modules/07-rigidity.md) | `OneVar`, `Rigidity` | Lemmas 2.4, 2.5 |
| 08 | [Divided differences](modules/08-divided-differences.md) | `DividedDifference` | `eq:dd`, `eq:adjoint` |
| 09 | [The case $p=2$](modules/09-rudin-p2.md) | `RudinPolydisc` | Theorems 2.2, 3.1 |
| 10 | [Restriction step and defect](modules/10-defect.md) | `Defect` | $\varepsilon\to0$ in the proofs of Thms 1.1, 3.2 |
| 11 | [Theorem 1.1](modules/11-main-bidisc.md) | `MainBidisc` | Theorem 1.1 |
| 12 | [Theorem 3.2](modules/12-polydisc.md) | `Polydisc` | Theorem 3.2, `eq:chain` |
| 13 | [Applications](modules/13-applications.md) | `Applications.Nikolskii`, `Applications.Khinchin`, `Applications.Douglas`, `MainResults` | Corollary 4.1, Corollary 4.2 (lower bound), Corollary 4.3 (Hardy-norm form) |
| 14 | [Khinchin upper bound, Douglas boundary form](modules/14-khinchin-upper-douglas-boundary.md) | `Applications.CircleConvexity`, `Applications.KhinchinUpper`, `Applications.DouglasBoundary` | Corollary 4.2 (upper bound), `eq:Bpd`, Corollary 4.3 (`eq:boundary` for every $a$ with $a'\in A^p$) |

## Source map

| Paper | Lean declaration | Note |
| --- | --- | --- |
| Theorem 1.1 (`thm:d2`), inequality `eq:mainbound` | `diag_bergman_le_hardy` (for $2\le p$) | 11 |
| Theorem 1.1, equality | `diag_bergman_eq_hardy_iff`, `ne_zero_of_diag_bergman_eq_hardy`, `exists_log_divDiff₂` | 11 |
| `eq:2defect` | no standalone statement: identity (D) in the proof of Theorem 3.1 | 09 |
| `eq:p2ext` | equality case of `rudin_bidisc_eq_iff` | 09 |
| Lemma 1.2 (`lem:green2`) | `green_bidisc` (uniform: `green_bidisc_chain`) | 06 |
| $16\mathcal Qu=\Delta_1\Delta_2(|z_1-z_2|^2u)$ | `sixteen_Qop_eq_lap_lap` | 03 |
| Lemma 2.1(a) (`lem:green1`) | `green_representation` | 05 |
| Lemma 2.1(b) | `green_boundary` (uniform: `green_boundary_chain`) | 05 |
| Theorem 2.2 (`thm:rudin`) | `rudin_bidisc_le`, `rudin_bidisc_eq_iff`, `hardyNormPow₂_divDiff₂` | 09 |
| area of $a(\mathbb D)$ after Theorem 2.2 | `volume_image_eq`, `divDiff₂_ne_zero_of_injOn`, `injOn_of_divDiff₂_ne_zero` | 01 |
| Lemma 2.3 (`lem:positivity`), `eq:chainrule`, `eq:quadratic` | `positivity_bidisc`, `Qop_regPow_nonneg`, `Qop_regPow`, `coeff_discriminant` | 04 |
| Lemma 2.4 (`lem:onevar`) | `onevar` | 07 |
| Lemma 2.5 (`lem:rigidity`) | `rigidity_of_branches`, `rigidity`, `not_isolated_zero` | 07 |
| `eq:dd` and its properties | `divDiff`, `hasSum_divDiff`, `divDiff_diag`, `divDiff_fin_two`, `divDiff_perm`, `divDiff_monomial` | 08 |
| Theorem 3.1 (`thm:rudind`), `eq:binom` | `rudin_polydisc_le`, `rudin_polydisc_eq_iff`, `integral_norm_rpow_weightedDiskMeasure` | 09, 01 |
| Theorem 3.2 (`thm:dgen`), `eq:maindbound`, `eq:chain` | `polydisc_bergman_le_hardy`, `polydisc_bergman_eq_hardy_iff`, `chainIntegral_merge_le` | 12 |
| Lemma 3.3 (`lem:greend1`) | `green_boundary_weighted` | 05 |
| `eq:Lkdef`, $16\mathcal Q_k$ identity | `Lop_weighted_eq_paper`, `Wk_eq_paper`, `sixteen_Qop_eq_lap₂_Wk` | 03 |
| Lemma 3.4 (`lem:greend2`) | `green_bidisc_weighted` | 06 |
| Lemma 3.5 (`lem:positivityd`) | `positivity_weighted` | 04 |
| Corollary 4.1 (`cor:nikolskii`) and trigonometric version | `nikolskii`, `nikolskii_trig` | 13 |
| Corollary 4.2 (`cor:khinchin`), as printed | `khinchin_bounds` | 14 |
| Corollary 4.2, lower bound | `khinchin_lower_bound`, `hardyNormPow_sum_gt`, `hardyNormPow_linear` | 13 |
| Corollary 4.2, upper bound (quoted in the paper) | `khinchin_upper_bound` | 14 |
| `eq:Bpd`, monotonicity of $B_{p,d}$ in $d$, Khinchin's inequality for Steinhaus variables and its optimality (quoted in the paper) | `khinchinConstPow_eq`, `strictMono_khinchinConstPow`, `khinchin_inequality`, `tendsto_khinchinConstPow` | 14 |
| Corollary 4.3 (`cor:boundary`), `eq:boundary`, every $a$ with $a'\in A^p$ | `douglas_radialLimit_le`, `douglas_radialLimit_eq_iff`; boundary values `radialLimit`, `ae_tendsto_radialLimit`; `hardyNormPow₂_divDiff₂_eq_radialLimit` | 14 |
| `eq:adjoint`, Corollary 4.3 in other forms | `diagAdjoint_deriv`, `douglas_le`, `douglas_eq_iff`, `bergmanNormPow_le_hardyNormPow₂_diagAdjoint` (Hardy-norm form); `douglas_boundary(_eq_iff)` ($a$ holomorphic near $\overline{\mathbb D}$) | 13, 08 |
| Douglas' formula (l. 453) | `douglas_formula_radialLimit` (every $a$ with $a'\in A^2$), `douglas_formula`, `douglas_formula_boundary` | 14, 13 |
| `𝓛` annihilates `eq:p2ext` (l. 80) | `Lop_divDiff₂` | 13 |
| Final remark of §4 ($D^*D$ not contractive on $H^p$) | `diagAdjoint_diag_not_contractive` | 13 |
| Theorem 1.1, audit form with Mathlib primitives | `thm_1_1_le` | 13 |

**Not formalized** (discussion or literature):
* the ratio for $z_1+z_2$ when $0<p<2$ (cited from [BBHOCP2019]) and the failure of `eq:boundary` for
  $p<2$; "the norm of $D$ equals 1" (trivial from `diag_bergman_le_hardy` and $f\equiv1$, not stated);
* the power trick for $p=2k$; Duren–Shields / Horowitz–Oberlin boundedness for $0<p<\infty$;
* the Remark after Theorem 3.2 (Hermite interpolation);
* Levin–Lubinsky; Jackson and the Ibragimov–Timan power-trick bound; Instanes' results;
  Nessel–Wilmes (the box/simplex improvements are derivable from formalized results but not stated);
* the sphere-averaging proof of the lower bound of Corollary 4.2; the Stirling expansions;
* the Riesz projection remark; the duality equivalence $g\in A^p\iff D^*g\in H^p$; that $D^*$ is the
  adjoint of $D$ on $A^2$ and $D^*D$ the orthogonal projection onto divided differences; contractivity
  of $D^*D$ on $H^\infty$;
* the AI-disclosure claim that Corollary 4.1 is equivalent to `eq:mainbound` for homogeneous
  polynomials (only the direction used is formalized).

## Dependency graph (generated from the Lean imports)

<!-- dep-graph -->
```mermaid
graph TD
  Applications_CircleConvexity["Applications.CircleConvexity"]
  Basic_Measures --> Applications_CircleConvexity
  Applications_Douglas["Applications.Douglas"]
  MainBidisc --> Applications_Douglas
  Applications_DouglasBoundary["Applications.DouglasBoundary"]
  Applications_Douglas --> Applications_DouglasBoundary
  Applications_Khinchin["Applications.Khinchin"]
  Polydisc --> Applications_Khinchin
  Applications_KhinchinUpper["Applications.KhinchinUpper"]
  Applications_CircleConvexity --> Applications_KhinchinUpper
  Applications_Khinchin --> Applications_KhinchinUpper
  Applications_Nikolskii["Applications.Nikolskii"]
  MainBidisc --> Applications_Nikolskii
  Basic_Area["Basic.Area"]
  Basic_Defs --> Basic_Area
  Basic_Defs["Basic.Defs"]
  Basic_HardyBergman["Basic.HardyBergman"]
  Basic_Measures --> Basic_HardyBergman
  Basic_HolLog["Basic.HolLog"]
  Basic_Defs --> Basic_HolLog
  Basic_Measures["Basic.Measures"]
  Basic_Defs --> Basic_Measures
  Defect["Defect"]
  GreenBidisc --> Defect
  Positivity --> Defect
  Basic_Measures --> Defect
  DividedDifference["DividedDifference"]
  Basic_Defs --> DividedDifference
  GreenBidisc["GreenBidisc"]
  Operators --> GreenBidisc
  GreenDisc --> GreenBidisc
  GreenDisc["GreenDisc"]
  Basic_Measures --> GreenDisc
  Wirtinger --> GreenDisc
  WP2_LemmaG --> GreenDisc
  WP2_Mollifier --> GreenDisc
  WP2_Kernels --> GreenDisc
  WP2_Radial --> GreenDisc
  WP2_Boundary --> GreenDisc
  MainBidisc["MainBidisc"]
  Defect --> MainBidisc
  Rigidity --> MainBidisc
  RudinPolydisc --> MainBidisc
  Basic_HardyBergman --> MainBidisc
  Basic_HolLog --> MainBidisc
  Basic_Area --> MainBidisc
  MainResults["MainResults"]
  Polydisc --> MainResults
  Applications_Nikolskii --> MainResults
  Applications_Khinchin --> MainResults
  Applications_Douglas --> MainResults
  Applications_KhinchinUpper --> MainResults
  Applications_DouglasBoundary --> MainResults
  OneVar["OneVar"]
  Basic_Defs --> OneVar
  Operators["Operators"]
  Wirtinger --> Operators
  Polydisc["Polydisc"]
  MainBidisc --> Polydisc
  WP8_Box --> Polydisc
  Positivity["Positivity"]
  Operators --> Positivity
  Rigidity["Rigidity"]
  Operators --> Rigidity
  OneVar --> Rigidity
  Basic_HolLog --> Rigidity
  RudinPolydisc["RudinPolydisc"]
  Basic_HardyBergman --> RudinPolydisc
  DividedDifference --> RudinPolydisc
  WP6_Coefficients --> RudinPolydisc
  WP2_Boundary["WP2.Boundary"]
  WP2_Radial --> WP2_Boundary
  WP2_Kernels["WP2.Kernels"]
  Basic_Defs --> WP2_Kernels
  WP2_LemmaG["WP2.LemmaG"]
  WP2_Mollifier["WP2.Mollifier"]
  WP2_Radial["WP2.Radial"]
  WP2_LemmaG --> WP2_Radial
  WP2_Kernels --> WP2_Radial
  WP6_Coefficients["WP6.Coefficients"]
  DividedDifference --> WP6_Coefficients
  WP8_Box["WP8.Box"]
  WP8_Slices --> WP8_Box
  WP8_Slices["WP8.Slices"]
  Basic_Defs --> WP8_Slices
  Wirtinger["Wirtinger"]
  Basic_Defs --> Wirtinger
```
<!-- /dep-graph -->

## Work packages for the implementation

| WP | Modules | Main difficulty |
| --- | --- | --- |
| 1 | `Wirtinger`, `Operators`, `Positivity` | fourth-order Wirtinger calculus with neighbourhood formulas |
| 2 | `GreenDisc` | polar Green identity, mollified log kernel, boundary limits |
| 3 | `GreenBidisc`, `Defect` | Fubini bookkeeping, $\varepsilon\to0$ (dominated convergence, Fatou) |
| 4 | `Basic.Measures`, `Basic.HardyBergman`, `Basic.HolLog`, `Basic.Area` | measure theory, Poisson majorization |
| 5 | `OneVar`, `Rigidity` | orders of zeros, minimum modulus |
| 6 | `DividedDifference`, `RudinPolydisc` | multivariable power series, orthogonality |
| 7 | `MainBidisc` | assembly, Fatou in $r$ |
| 8 | `Polydisc` | the chain over `Fin.cons`, Step B of the equality case |
| 9 | `Applications.Nikolskii`, `Applications.Khinchin`, `Applications.Douglas` | Gamma integrals, homogeneous polynomials |
| 10 | `Applications.CircleConvexity`, `Applications.KhinchinUpper`, `Applications.DouglasBoundary` | convexity of circle moments, Gaussian comparison, slices of $a[z_1,z_2]$ at the boundary |

Statements were fixed by the scaffold, and each work package proved the `sorry`s of its own
files, adding helper lemmas there or in helper modules `RudinDiag/WP2`, `WP6` and `WP8`. WP 10 was added on
2026-12-28 with new statements, for the two parts of §4 that were missing until then. All ten
packages are complete, and no statement of the scaffold was changed.
