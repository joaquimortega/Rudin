# Blueprint: *Contractivity of Rudin's diagonal restriction operator for $H^p$ of the polydisc*

Source: [`paper/rudinfinal.tex`](../paper/rudinfinal.tex)
(SHA-256 `0c1139e0365ea6a339dcd22c705d0660681f0f605d2887f56a0be9732af5f5f4`).

The blueprint is split into 13 module notes. Each note gives the source location, the
explicit dependencies (modules and named Lean declarations), detailed proofs that fill
every step the paper leaves to the reader, formalization notes, and — synchronized
verbatim by `scripts/sync_blueprint.py` — the exact Lean source of the module.

## Conventions (summary; details in [01](modules/01-basic.md))

* `ℂ × ℂ` for two variables, `Fin d → ℂ` for $d$ variables, both with the sup norm, so
  `ball 0 1` is the open polydisc and "holomorphic near the closed polydisc" is
  `∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R)`.
* Norms are encoded by $p$-th powers in `ℝ≥0∞`: `hardyNormPow₂ p f`, `hardyNormPow d p f`,
  `bergmanNormPow k p g`. Inequalities hold for all holomorphic $f$ (both sides may be
  $\infty$); equality statements assume $f\in H^p$, i.e. `hardyNormPow … < ⊤`.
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
| 13 | [Applications](modules/13-applications.md) | `Applications.*`, `MainResults` | Corollaries 4.1–4.3 |

## Source map

| Paper | Lean declaration | Note |
| --- | --- | --- |
| Theorem 1.1 (`thm:d2`), inequality `eq:mainbound` | `diag_bergman_le_hardy` (for $2\le p$) | 11 |
| Theorem 1.1, equality | `diag_bergman_eq_hardy_iff`, `ne_zero_of_diag_bergman_eq_hardy`, `exists_log_divDiff₂` | 11 |
| `eq:2defect`, `eq:p2ext` | proof of Theorem 3.1 with $d=2$ (`rudin_polydisc_eq_iff`) | 09 |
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
| Corollary 4.2 (`cor:khinchin`), lower bound | `khinchin_lower_bound`, `hardyNormPow_sum_gt`, `hardyNormPow_linear` | 13 |
| `eq:adjoint`, Corollary 4.3 (`cor:boundary`), Douglas formula | `diagAdjoint_deriv`, `douglas_le`, `douglas_eq_iff`, `douglas_boundary(_eq_iff)`, `douglas_formula` | 13, 08 |

**Not formalized** (discussion or literature): the ratio for $z_1+z_2$ when $0<p<2$ (cited from
[BBHOCP2019]); the power trick for $p=2k$; Duren–Shields / Horowitz–Oberlin boundedness for $0<p<\infty$;
the Remark after Theorem 3.2 (Hermite interpolation); Levin–Lubinsky, Nessel–Wilmes and Stirling
remarks; `eq:Bpd` and the upper bound in Corollary 4.2 (from [BC2002], [BOCS2023]); the Riesz
projection remark; the duality equivalence $g\in A^p\iff D^*g\in H^p$; non-contractivity of $D^*D$.

## Dependency graph (generated from the Lean imports)

<!-- dep-graph -->
```mermaid
graph TD
  Applications_Douglas["Applications.Douglas"]
  MainBidisc --> Applications_Douglas
  Applications_Khinchin["Applications.Khinchin"]
  Polydisc --> Applications_Khinchin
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
  Basic_Defs --> GreenDisc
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
  OneVar["OneVar"]
  Basic_Defs --> OneVar
  Operators["Operators"]
  Wirtinger --> Operators
  Polydisc["Polydisc"]
  MainBidisc --> Polydisc
  Positivity["Positivity"]
  Operators --> Positivity
  Rigidity["Rigidity"]
  Operators --> Rigidity
  OneVar --> Rigidity
  RudinPolydisc["RudinPolydisc"]
  Basic_HardyBergman --> RudinPolydisc
  DividedDifference --> RudinPolydisc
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
| 9 | `Applications.*` | Gamma integrals, homogeneous polynomials |

Statements are fixed by the scaffold; each work package proves the `sorry`s of its own
files and may add helper lemmas there. Interface changes are recorded in the notebook.
