# Review 13 — Applications (Corollaries 4.1–4.3) and global fidelity audit

Reviewer scope: (A) `blueprint/modules/13-applications.md`, `RudinDiag/Applications/{Nikolskii,Khinchin,Douglas}.lean`,
`RudinDiag/MainResults.lean`; (B) every numbered result and labelled equation of
`paper/rudinfinal.tex` against the source map in `blueprint/README.md` and the Lean statements in all
`RudinDiag/**/*.lean`.

Method: I read the whole paper and every Lean file. I elaborated the application statements with
`pp.coercions`/`pp.numericTypes` (`lake env lean`, no `lake build`). I recomputed every constant with
sympy/mpmath (Appendix) and compiled all the Lean text proposed below against the current scaffold
(scratch files `/tmp/claude-1000/review13*.lean`, `/tmp/claude-1000/review13_consts.py`; not in the repo).

## Summary verdict

**Approve for implementation. No blocking issues.** All nine declarations of the application modules are
true, not vacuous, and faithful to §4 of the paper. The one exception is the restriction of `eq:boundary` to
functions `a` that are holomorphic near the closed disc, which is justified and documented in the notebook
(N16) and in the Lean docstring. The proofs in note 13 are correct. They need four small helper facts that no
scaffold file provides (see m1–m4).

Global audit: every numbered result (Theorems 1.1, 2.2, 3.1, 3.2; Lemmas 1.2, 2.1, 2.3, 2.4, 2.5, 3.3, 3.4,
3.5; Corollaries 4.1–4.3) and every requested equation (`eq:mainbound`, `eq:maindbound`, `eq:binom`,
`eq:dd`, `eq:adjoint`, `eq:boundary`) is mapped to an existing declaration. Each of those statements captures
the paper's claim. The deviations fall into three groups:

* strengthenings: `2 ≤ p` for the inequalities and for positivity; arbitrary constants `c₁ c₂`; complex-valued
  `u`; inequalities for *all* holomorphic `f`, with values in `ℝ≥0∞`;
* regular reformulations: `Wk`, `hq`, the analytic form of Lemma 2.5, and the branch encoding of `(·)^{2/p}`;
* one documented weakening: the boundary form of Corollary 4.3.

The definitions of $H^p$ (supremum over dilations), $m$, $\mu$, $\mu_d$, $A^p_d$, $D$, $D_d$, $a[z]$ (both `dslope`
and the contour form) and $D^*$ match the paper. No statement is vacuous. Junk values (`Real.log 0 = 0` in
`greenFn`, `x/0 = 0` in `douglas_boundary`, `0^(-k) = 0` in `nikolskii_trig`, `0^s` in `eq:binom`) occur only on
null sets of the relevant measures, and every Bochner integral that appears is of an integrable function.
The README's "Not formalized" list is accurate but incomplete (m8). Its source-map rows do not mention the
`eq:boundary` restriction (M1).

## Blocking issues

None.

## Major issues

**M1. The README and `MainResults.lean` present Corollary 4.3 as formalized without the restriction on `a`.**
The paper's `eq:boundary` assumes only $a'\in A^p$. `douglas_boundary`/`douglas_boundary_eq_iff` assume
`∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)`. The general statement is formalized only in Hardy-norm form
(`douglas_le`, `douglas_eq_iff`).

The weakening is acceptable. Removing it needs boundary-value theory for $H^p(\mathbb D^2)$ and the duality
$a'\in A^p\Rightarrow D^*a'\in H^p$. A dilation argument does not help either: the Lipschitz bound
$|a(\zeta_1)-a(\zeta_2)|\lesssim|\zeta_1-\zeta_2|^{1-2/p}$ gives the integrand $|\zeta_1-\zeta_2|^{-2}$, which is not
integrable on $\mathbb T^2$, so dominated convergence fails.

The weakening is recorded in N16, in note 13 §5 and in the `Douglas.lean` docstring. It is *not* recorded in
the README, which is the document a reader of the fidelity claims consults. There the source-map row reads
"`eq:adjoint`, Corollary 4.3 … → `douglas_boundary(_eq_iff)`", and the "Not formalized" list says nothing
about it. The `MainResults.lean` row "Corollary 4.3 | … `douglas_boundary` …" has the same gap.
*Fix (text):* add to the README "Not formalized" list:
> `eq:boundary` under the sole hypothesis $a'\in A^p$ (boundary values of $H^p(\mathbb D^2)$, duality); it is
> formalized in Hardy-norm form for every holomorphic $a$ (`douglas_le`, `douglas_eq_iff`) and in boundary
> form for $a$ holomorphic near $\overline{\mathbb D}$ (`douglas_boundary`, `douglas_boundary_eq_iff`).

Also append "(boundary form: $a$ holomorphic near $\overline{\mathbb D}$)" to the source-map row and to the
`MainResults.lean` row.

## Minor issues

### Part A — proof check of note 13 (helper facts not provided by the scaffold)

**m1. `douglas_eq_iff` needs "$\mathcal L$ annihilates divided differences".** The paper claims this at l. 80
("which annihilates $f$ of the form (1.3)") and uses it twice in the proof of Cor. 4.3, once for $f$ and once
for $f^q$. Note 13 proves it inline from `sub_mul_divDiff₂` and `Lop_eq_paper`, but no declaration states it.
Suggest `Lop_divDiff₂` (text below).

With `Lop_divDiff₂`, the step "$0=\mathcal L(e^{q\lambda})$" needs **no locality lemma for `Lop`**:
`fun x => exp (q * ((2/p) * ℓ x))` and `fun x => exp (1 * ℓ x)` are equal as functions (by `funext` and
`ring`, since $q\cdot 2/p=1$). So `Lop_exp_mul_log` with `q := 1` and `f := divDiff₂ b` gives
$\mathcal L(e^{\ell}) = e^{-\ell}\,(b[z]\,\mathcal L b[z]) = 0$. Without this trick one would need `Lop_congr`
(below), because `exp ∘ ℓ` and `divDiff₂ b` agree only on the bidisc.

**m2. `douglas_boundary` needs the $m_2$-null diagonal.** In Lean the boundary integrand is
`‖(a ζ.1 - a ζ.2)/(ζ.1 - ζ.2)‖ₑ ^ p = 0` on the diagonal. Identifying it with `‖divDiff₂ a ζ‖ₑ ^ p` therefore
needs `∀ᵐ z ∂torusMeasure₂, z.1 ≠ z.2`, i.e. that $m$ has no atoms. Note 13 says "off the $m_2$-null
diagonal", but no scaffold lemma provides this. Suggest `ae_torusMeasure₂_ne`.

**m3. Congruence of the norms under `EqOn`.** The `⇐` direction of `douglas_eq_iff` and `douglas_formula`
(`diagAdjoint g` vs `divDiff₂ a` on $\mathbb D^2$; `g` vs `deriv a` on $\mathbb D$) need
`hardyNormPow₂ p f = hardyNormPow₂ p g` when `EqOn f g bidisc`, and the Bergman analogue. Notes 09, 11 and 12
need the same lemmas, e.g. `rudin_polydisc_eq_iff` (⇐) with `EqOn f (divDiff a)`. Suggest placing
`hardyNormPow₂_congr`, `hardyNormPow_congr` and `bergmanNormPow_congr` once, in `Basic.HardyBergman`
(true: for $r<1$, $r\zeta\in\mathbb D^d$ for $m_d$-a.e. $\zeta$, and $\mu_k$ is carried by $\mathbb D$).

**m4. Conversions and homogeneity left implicit.**
* `nikolskii` is stated with a Bochner integral, but Theorem 1.1 is about `lintegral`s, and `eq:binom` is
  again a Bochner integral. The proof needs `ofReal_integral_eq_lintegral_ofReal`,
  `ENNReal.ofReal_rpow_of_nonneg`, integrability (a continuous integrand and a finite measure carried by
  $\mathbb T$), and finiteness of the right side to return to `ℝ`.
* `khinchin_lower_bound` uses $\|c f\|^p_{H^p}=|c|^p\|f\|^p_{H^p}$ with $c=d^{-1/2}$. Suggest `hardyNormPow_smul`.
* `hardyNormPow_sum_gt` uses `diag (fun z => ∑ j, z j) = fun w => (d : ℂ) * w` and the same
  Bochner-to-`lintegral` conversion of `eq:binom` with $s=p/2$.

None of these is a mathematical gap.

**m5. `douglas_le` and `nikolskii` could take `2 ≤ p`.** `diag_bergman_le_hardy` holds for `2 ≤ p` (N1). With
`2 ≤ p`, `douglas_le` is a three-line proof (compiled below). `nikolskii` at $p=2$ is the Cauchy–Schwarz bound
$|P|^2\le(n+1)\|P\|_2^2$. The paper states both for $2<p$, so this is optional, but it would be uniform with
Theorems 1.1/3.2. Strictness genuinely needs $p>2$ in `hardyNormPow_sum_gt` and `khinchin_lower_bound`: at $p=2$
both sides equal $d$ and $1$, since $z_1+\dots+z_d$ is a divided difference of $w^d$.

**m6. The D\*-form of the inequality (l. 437) is not stated.** The paper first proves
$\|g\|_{A^p}\le\|D^*g\|_{H^p}$ and only then "writes $g=a'$". `douglas_le` is the $a$-form. The two are equivalent
via a primitive (`DifferentiableOn.isExactOn_ball` exists in Mathlib), `diagAdjoint_deriv` and m3.
Suggested statement below. Optional.

### Part B — global audit

**m7. Paper properties with no declaration.** None of them is used in any main *statement*.
* Analyticity of $a[z_1,\dots,z_d]$ on $\mathbb D^d$ for $d\ge3$ (l. 253, "a symmetric analytic function"). Only
  $d=2$ is stated (`analyticOnNhd_divDiff₂`). It is not needed by the statements of Theorems 3.1/3.2 (in
  Theorem 3.1 (⇐) the function `f = divDiff a` is assumed analytic; in Theorem 3.2 `ℓ` is given). It is a
  stated property and is cheap from `hasSum_divDiff`. Suggest `analyticOnNhd_divDiff`.
* "$\mathcal L$ annihilates (1.3)" (l. 80): m1.
* `eq:2defect` exists only as identity (D) inside the proof of `rudin_polydisc_le` (note 09 §4). The README
  row "`eq:2defect`, `eq:p2ext` → proof of Theorem 3.1 with $d=2$ (`rudin_polydisc_eq_iff`)" should say
  "no standalone statement" for `eq:2defect`. `eq:p2ext` is exactly the equality case of
  `rudin_bidisc_eq_iff`, which is the better reference.
* The source map omits several existing faithful declarations of paper claims: `Qop_normSq`
  ($|\mathcal Lf|^2=\mathcal L\bar{\mathcal L}|f|^2$, l. 81), `Qop_eq_Lbar_L` ($\mathcal Q=\mathcal L\bar{\mathcal L}=\bar{\mathcal L}\mathcal L$, l. 83 and
  l. 306), `Lop_eq_paper` (definition of $\mathcal L$, l. 79), `Lop_dilation` (l. 156),
  `integral_norm_pow_weightedDiskMeasure` (the case $s=n$ of `eq:binom`), `diagAdjoint_diag` ($g=DD^*g$,
  l. 437), `Wk_diag` (l. 318), `sub_mul_divDiff₂`. The label `eq:nikolskii` is also not named (it is
  covered by `nikolskii`).

**m8. The "Not formalized" list is accurate but incomplete.** Every listed item is indeed unformalized and is
described correctly. Missing items:
1. l. 433: "the restriction of $D^*$ to $A^2$ is the adjoint of $D:H^2(\mathbb D^2)\to A^2(\mathbb D)$";
   l. 456: "$D^*D$ is the orthogonal projection onto divided differences" and "$D^*D$ is contractive on
   $H^\infty$". Only the non-contractivity on $H^p$ is listed.
2. l. 391–397: the sharp Khinchin inequality itself ([BC2002], [KK2001]), optimality as $d\to\infty$,
   monotonicity (strict: [BOCS2023, Lemma 5.1]) of $B_{p,d}$ in $d$, and the CLT limit. "The upper bound in
   Cor. 4.2" covers only part of this.
3. l. 409–410: the alternative proof of the lower bound by averaging over the sphere ($\mu_d$ is the law of
   $a_1$, [BBHOCP2019, Lemma 7]).
4. l. 378–382: Jackson, and the Ibragimov–Timan power-trick bound $(2n\lceil p/2\rceil+1)^{1/p}$ for
   trigonometric polynomials. "The power trick for $p=2k$" refers to l. 63.
5. l. 370: Instanes' results ($2\le p\le4$, $n\le4$; $p\ge6.8$).
6. l. 453: the classical Douglas formula in *boundary* form for $p=2$. Only the Hardy-norm form
   `douglas_formula` is formalized; a boundary version for $a$ holomorphic near $\overline{\mathbb D}$ is a
   two-line corollary (suggested below). Also l. 453 "eq:boundary fails for every $0<p<2$" via
   $D^*(2w)=z_1+z_2$, which depends on the listed ratio item.
7. l. 65: "the norm of $D$ equals 1 for $2<p<\infty$". This is trivial from $f\equiv1$ and
   `diag_bergman_le_hardy`, but it is not stated.
8. l. 103 (AI disclosure): "Corollary 4.1 is equivalent to eq:mainbound for homogeneous polynomials". Only
   the direction used by `nikolskii` is formalized.
9. M1 (`eq:boundary` in full generality).

The Nessel–Wilmes paragraph (l. 384–386) is listed as a "remark". It actually contains *new consequences*
of Corollary 4.1 and Theorem 3.2 (box and simplex spectra, with $\lceil p/2\rceil\to p/2$), derivable from
formalized results. The list could say "derivable, not formalized".

**m9. `MainResults.lean` is a docstring only.** Nothing in it is checked by the build, so its table can
drift silently from the code. It also omits rows that the README has: `douglas_formula`,
`hardyNormPow_sum_gt`, `exists_log_divDiff₂`, `ne_zero_of_*`, and the equation rows `eq:mainbound`,
`eq:maindbound`, `eq:dd`, `eq:adjoint`, `eq:boundary`, `eq:chain`, `eq:Lkdef`. Suggest:
* compile-time anchors such as `example := @RudinDiag.nikolskii`, one per row (verified to elaborate);
* at least one audit restatement of Theorem 1.1 with the custom norms unfolded into Mathlib primitives
  (`circleMeasure.prod circleMeasure`, `⨆ r ∈ Ioo 0 1`). It compiles from the scaffold with a 2-line proof
  (below), so a reader can audit the headline theorem by checking only `circleMeasure` and `diskMeasure`.

**m10. README conventions sentence.** "equality statements assume $f\in H^p$" is not true of `douglas_eq_iff`.
That statement assumes `bergmanNormPow 2 p (deriv a) < ⊤`, which is the paper's $a'\in A^p$ and is the correct
choice: without it, any `a` with $a'\notin A^p$ would satisfy `⊤ = ⊤`. `douglas_boundary_eq_iff` needs no
finiteness hypothesis. Rephrase as "equality statements carry the paper's finiteness hypothesis".

**m11. Docstring nits.**
* `hardyNormPow_sum_gt` could say what it is: "$\|D_d(z_1+\dots+z_d)\|^p_{A^p_d}<\|z_1+\dots+z_d\|^p_{H^p}$".
* In `Khinchin.lean` the upper bound is attributed to "[BOCS2023, Lemma 5.1]"; the paper also uses the CLT.
* In note 13 §1, the `hardyNormPow_linear` row writes $\mathbb E|\sum a_jZ_j|^p$. The Lean statement is the
  torus integral, which is the same quantity by definition of Steinhaus variables. Fine, but say so.

## Suggested statement changes (exact Lean text)

All of the following were elaborated against the current scaffold (`lake env lean`, imports
`RudinDiag.MainResults`). The first two compile with the proofs shown, from scaffold lemmas only.

```lean
-- Applications/Douglas.lean: generalize the inequality to `2 ≤ p` (m5); proof verified
theorem douglas_le {p : ℝ} (hp : 2 ≤ p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    bergmanNormPow 2 p (deriv a) ≤ hardyNormPow₂ p (divDiff₂ a) := by
  have h := diag_bergman_le_hardy hp (analyticOnNhd_divDiff₂ ha)
  have : diag₂ (divDiff₂ a) = deriv a := funext fun w => divDiff₂_diag a w
  rwa [this] at h
-- (callers with `hp : 2 < p` pass `hp.le`)

-- MainResults.lean: audit restatement of Theorem 1.1 with the norms unfolded (m9); proof verified
theorem thm_1_1_le {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ × ℂ) 1)) :
    ∫⁻ w, ‖f (w, w)‖ₑ ^ p ∂diskMeasure ≤
      ⨆ r ∈ Set.Ioo (0 : ℝ) 1, ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂(circleMeasure.prod circleMeasure) := by
  have h := diag_bergman_le_hardy hp hf
  rwa [bergmanNormPow, weightedDiskMeasure_two] at h
-- MainResults.lean: compile-time anchors, one per table row, e.g.
example := @RudinDiag.nikolskii
```

```lean
-- Applications/Douglas.lean (imports both Operators and DividedDifference via MainBidisc) (m1)
/-- `𝓛` annihilates divided differences (paper, l. 80). -/
theorem Lop_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : Lop (-1) 1 (divDiff₂ a) z = 0

/-- `‖g‖^p_{A^p} ≤ ‖D* g‖^p_{H^p}` (paper, l. 437) (m6). -/
theorem bergmanNormPow_le_hardyNormPow₂_diagAdjoint {p : ℝ} (hp : 2 ≤ p) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g unitDisc) :
    bergmanNormPow 2 p g ≤ hardyNormPow₂ p (diagAdjoint g)

/-- Douglas' formula in boundary form (paper, l. 453) (m8.6). -/
theorem douglas_formula_boundary {a : ℂ → ℂ} (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ (2 : ℝ) ∂torusMeasure₂ =
      ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure

/-- Optional: non-contractivity of `D*D` on `H^p`, `2 < p` (final Remark of §4);
witness `f = exp ((2/p) log (2 + z₁ + z₂))`, from `douglas_le`, `douglas_eq_iff`,
`diag_bergman_eq_hardy_iff`. -/
theorem diagAdjoint_diag_not_contractive {p : ℝ} (hp : 2 < p) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f bidisc ∧ hardyNormPow₂ p f < ⊤ ∧
      hardyNormPow₂ p f < hardyNormPow₂ p (diagAdjoint (diag₂ f))
```

```lean
-- Basic/HardyBergman.lean (m3, m4)
theorem hardyNormPow₂_congr {p : ℝ} {f g : ℂ × ℂ → ℂ} (h : EqOn f g bidisc) :
    hardyNormPow₂ p f = hardyNormPow₂ p g
theorem hardyNormPow_congr {d : ℕ} {p : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (h : EqOn f g (polydisc d)) : hardyNormPow d p f = hardyNormPow d p g
theorem bergmanNormPow_congr {k : ℕ} {p : ℝ} {f g : ℂ → ℂ} (h : EqOn f g unitDisc) :
    bergmanNormPow k p f = bergmanNormPow k p g
theorem hardyNormPow_smul {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (c : ℂ) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => c * f z) = ‖c‖ₑ ^ p * hardyNormPow d p f

-- Basic/Measures.lean (m2)
theorem ae_torusMeasure₂_ne : ∀ᵐ z ∂torusMeasure₂, z.1 ≠ z.2

-- DividedDifference.lean (m7)
theorem analyticOnNhd_divDiff {d : ℕ} {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff (d := d) a) (polydisc d)

-- Operators.lean (only if the `q := 1` trick of m1 is not used)
theorem Lop_congr {c₁ c₂ : ℂ} {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    Lop c₁ c₂ u z = Lop c₁ c₂ v z
```

No change is needed to the statements of `nikolskii`, `nikolskii_trig`, `khinchinConstPow`,
`hardyNormPow_linear`, `hardyNormPow_sum_gt`, `khinchin_lower_bound`, `douglas_eq_iff`, `douglas_boundary`,
`douglas_boundary_eq_iff` or `douglas_formula`.

## Fidelity table

Verdicts: **F** = faithful; **F+** = faithful and stronger (documented); **F−** = weaker (documented);
**NF** = not formalized; **gap** = paper claim with no declaration.

| Paper item | Lean | Verdict / notes |
| --- | --- | --- |
| §1 defs: $m$, $m_2$, $\mu$, $H^p(\mathbb D^2)$ (sup over $0<r<1$), $A^p$, $D$ | `circleMeasure`, `torusMeasure₂`, `diskMeasure`, `hardyNormPow₂`, `bergmanNormPow 2`, `diag₂` | F. Normalizations checked (`Complex.volume_ball` gives area $\pi$); $p$-th powers in `ℝ≥0∞` |
| §3 defs: $m_d$, $\mu_d$, $A^p_d$, $D_d$ | `torusMeasure`, `weightedDiskMeasure`, `diskWeight`, `bergmanNormPow d`, `diag` | F ($\mu_2=\mu$ by `weightedDiskMeasure_two`) |
| $P$, $G$ | `poisson`, `greenFn` | F (`log 0 = 0` on the diagonal, a null set) |
| $\partial_j,\bar\partial_j,\Delta_j$; $\mathcal L,\bar{\mathcal L},\mathcal Q$ | `wirt`, `d₁`…`lap₂`, `Lop (-1) 1`, `LbarOp`, `Qop`; `Lop_eq_paper`, `Qop_eq_Lbar_L`, `Qop_normSq` | F |
| Thm 1.1 inequality, `eq:mainbound` | `diag_bergman_le_hardy` | F+ (`2 ≤ p`, all holomorphic $f$; N1) |
| Thm 1.1 equality | `diag_bergman_eq_hardy_iff`, `exists_log_divDiff₂`, `ne_zero_of_diag_bergman_eq_hardy` | F (branch encoding N11; univalent = `InjOn`, finite area = `volume … < ⊤`) |
| Ratio for $z_1+z_2$, $0<p<2$ (l. 66) | — | NF (listed); formula recomputed, Appendix |
| Power trick, Duren–Shields/Horowitz–Oberlin (l. 63–65) | — | NF (listed) |
| $\|D\|=1$ for $2<p$ (l. 65) | — | NF (trivial; not listed, m8.7) |
| `eq:2defect` | identity (D) in the proof of `rudin_polydisc_le` | no standalone statement (m7) |
| `eq:p2ext` | `rudin_bidisc_eq_iff` | F (README points to `rudin_polydisc_eq_iff`) |
| "$\mathcal L$ annihilates (1.3)" (l. 80) | — | gap (m1) |
| Lemma 1.2 | `green_bidisc`, `green_bidisc_chain` | F (complex `u` by linearity; integrands integrable) |
| $16\mathcal Qu=\Delta_1\Delta_2(\lvert\delta\rvert^2u)$ | `sixteen_Qop_eq_lap_lap` | F |
| Lemma 2.1(a) | `green_representation` | F (constant $1/2$ with normalized $\mu$ checked) |
| Lemma 2.1(b) | `green_boundary`, `green_boundary_chain` (k=2) | F |
| Thm 2.2 | `rudin_bidisc_le`, `rudin_bidisc_eq_iff`, `hardyNormPow₂_divDiff₂` | F (via Thm 3.1, N20) |
| $\mathcal Lf_r=r\,\mathcal Lf(r\cdot)$ (l. 156) | `Lop_dilation` | F |
| Remark after Thm 2.2 (univalence ⟺ zero-free; area) | `divDiff₂_ne_zero_of_injOn`, `injOn_of_divDiff₂_ne_zero`, `volume_image_eq` | F |
| Lemma 2.3, `eq:chainrule`, `eq:quadratic`, discriminant | `positivity_bidisc`, `Qop_regPow_nonneg`, `Qop_regPow`, `coeff_discriminant`, `coeff*_eq_deriv` | F+ (`2 ≤ p`, any $c_1,c_2$; `0 ≤ ·` in ℂ also forces realness). `eq:chainrule` is an internal step. Coefficients re-verified with sympy |
| Lemma 2.4 | `onevar` | F |
| Lemma 2.5 | `rigidity_of_branches` (paper's form), `rigidity` (analytic form) | F (N8) |
| Proof of Thm 1.1: $\varepsilon\to0$ limit | `tendsto_Qop_regPow`, `defect_lower_bound`, `step_le` | F |
| `eq:dd` and properties | `divDiff`, `hasSum_divDiff`, `divDiff_diag`, `divDiff_fin_two`, `divDiff_perm`, `divDiff_monomial`, `analyticOnNhd_divDiff₂` | F; analyticity only for $d=2$ (m7) |
| Thm 3.1 | `rudin_polydisc_le`, `rudin_polydisc_eq_iff`, `hardyNormPow_divDiff` | F |
| `eq:binom` (and $s=n$) | `integral_norm_rpow_weightedDiskMeasure`, `integral_norm_pow_weightedDiskMeasure` | F (re-derived symbolically for $d=2..5$; $s=n$ for $d\le6$, $n\le7$) |
| Thm 3.2, `eq:maindbound` | `polydisc_bergman_le_hardy`, `polydisc_bergman_eq_hardy_iff`, `ne_zero_of_polydisc_eq` | F+ (`2 ≤ p`) / F |
| `eq:chain` | `chainIntegral`, `chainIntegral_merge_le` | F (orientation of `Fin.cons` checked against $I_k$) |
| Remark after Thm 3.2 (Hermite) | — | NF (listed) |
| Lemma 3.3 | `green_boundary_weighted` | F |
| `eq:Lkdef`, $16\mathcal Q_k$ identity, $W_k$ on the diagonal | `Lop_weighted_eq_paper`, `Wk`, `Wk_eq_paper`, `sixteen_Qop_eq_lap₂_Wk`, `Wk_diag` | F (regularized off the diagonal, N2) |
| Lemma 3.4 | `green_bidisc_weighted`, `green_bidisc_chain` | F (constant $2/(k-1)^2$ and measure placement re-derived) |
| Lemma 3.5 | `positivity_weighted` | F+ |
| Cor 4.1, `eq:nikolskii` | `nikolskii` | F (pointwise form ⟺ sup-norm form; Bochner integral of an integrable function) |
| Trigonometric version (l. 378–379) | `nikolskii_trig` | F (zpow junk at $0$ is $m$-null; integrand measurable, checked with `fun_prop`) |
| Jackson, Ibragimov–Timan, Instanes, Levin–Lubinsky | — | NF (Levin–Lubinsky listed; the others not, m8) |
| Nessel–Wilmes and box/simplex improvements | — | NF (listed as "remarks"; derivable, m8) |
| $\mathbb E\lvert\sum a_jZ_j\rvert^p=\lVert\sum a_jz_j\rVert^p_{H^p}$ | `hardyNormPow_linear` | F |
| Sharp Khinchin, monotonicity of $B_{p,d}$, CLT | — | NF (literature; not listed, m8.2) |
| `eq:Bpd` | `khinchinConstPow` (definition of $B^p_{p,d}$ only) | definition F; identity NF (listed) |
| Cor 4.2 lower bound | `khinchin_lower_bound`, `hardyNormPow_sum_gt` | F (constants re-derived; numerics in Appendix) |
| Cor 4.2 upper bound | — | NF (listed) |
| Sphere-averaging remark (l. 409) | — | NF (not listed, m8.3) |
| Stirling expansions (l. 412–418) | — | NF (listed; verified numerically) |
| Riesz-projection remark | — | NF (listed) |
| `eq:adjoint`, $D^*a'=a[z]$ | `diagAdjoint`, `diagAdjoint_deriv` | F |
| $D^*$ is the adjoint of $D$ on $A^2$ (l. 433) | — | NF (not listed, m8.1) |
| $g\in A^p\iff D^*g\in H^p$ | — | NF (listed) |
| $g=DD^*g$; $\lVert g\rVert_{A^p}\le\lVert D^*g\rVert_{H^p}$ (l. 437) | `diagAdjoint_diag`; `douglas_le` ($a$-form) | F; D\*-form missing (m6) |
| Cor 4.3, inequality `eq:boundary` | `douglas_le` (Hardy form, all $a$); `douglas_boundary` ($a$ near $\overline{\mathbb D}$) | Hardy form F; boundary form F− (N16; README gap, M1) |
| Cor 4.3, equality | `douglas_eq_iff`; `douglas_boundary_eq_iff` | same as above |
| Douglas formula $p=2$ (l. 453) | `douglas_formula` (Hardy form, every holomorphic $g$) | F+; boundary form NF (m8.6) |
| Remark on $D^*D$ (l. 456) | — | NF (non-contractivity listed; projection and $H^\infty$ claims not listed) |

Vacuity check: every hypothesis set in scope is satisfiable, and every conclusion is non-trivial. Every Bochner
integral (`nikolskii*`, `eq:binom`, Lemmas 1.2/2.1/3.3/3.4) is of an integrable function, so no statement
collapses to `0 = 0` or `x ≤ 0`. The infinitely valued `ℝ≥0∞` inequalities are intended: they are the
"for every holomorphic $f$" strengthening.

## Notes for the source notebook

Proposed new entries (Part II):

* **Cor. 4.3, l. 448–450 — Clarification.** "As $f$ is symmetric, this means $\partial_1f\equiv0$" compresses three steps:
  1. cancel $z_1-z_2$ off the diagonal and conclude by continuity;
  2. the ring $\mathcal O(\mathbb D^2)$ is an integral domain (identity theorem), so $\partial_1f\equiv0$ or $\partial_2f\equiv0$;
  3. symmetry, $\partial_2f(z_1,z_2)=\partial_1f(z_2,z_1)$.

  The proof also uses l. 80 ($\mathcal L$ kills divided differences) for both $f$ and $f^q$.
  *Formalization trick:* since $q\cdot\frac2p=1$, $e^{q\lambda}=e^{\ell}$ as functions, so `Lop_exp_mul_log` with
  $q=1$ applied to $b[z]$ avoids any locality argument for $\mathcal L$.
* **l. 456 (Remark on $D^*D$) — Clarification.** $f=(2+z_1+z_2)^{2/p}$ is extremal: it is $(a[z])^{2/p}$ with $a(w)=2w+w^2$,
  which is univalent because $2+z_1+z_2\ne0$ on $\mathbb D^2$. The strict inequality from Cor. 4.3 needs
  $Df=(2+2w)^{2/p}\in A^p$ (it is bounded) and $Df$ non-constant. Numerically, $\|f\|^p_{H^p}=\|Df\|^p_{A^p}=6$, while
  $\|D^*Df\|^p_{H^p}\approx6.0058,\ 6.0130,\ 6.0233$ for $p=3,4,6$.
* **l. 384–386 (Nessel–Wilmes) — Clarification.** "$\binom{d+np/2}{d}$" must be read as
  $\Gamma(d+1+np/2)/(\Gamma(d+1)\Gamma(1+np/2))$. "$\lceil p/2\rceil$ may be replaced by $p/2$ in the resulting formula" refers to
  the closed formulas $\prod_j(n_j\lceil p/2\rceil+1)$ and $\binom{d+n\lceil p/2\rceil}{d}$, not to a lattice-point count. The
  simplex case follows from Theorem 3.2 in $d+1$ variables with $f(z_0,z)=\sum_\alpha c_\alpha\zeta^\alpha z^\alpha z_0^{\,n-|\alpha|}$,
  for which $D_{d+1}f(w)=T(\zeta)w^n$ and $\|f\|_{H^p}=\|T\|_{L^p(\mathbb T^d)}$. I checked this.
* **l. 433 — Gap (discussion).** "The restriction of $D^*$ to $A^2$ is the adjoint of $D$" is stated without proof
  (standard: $D^*$ maps $A^2$ isometrically onto the divided differences, and $DD^*=\mathrm{id}$). Not formalized.
* **l. 103 — Clarification.** "Corollary 4.1 is equivalent to eq:mainbound for homogeneous polynomials" holds in
  both directions: an $n$-homogeneous $f$ satisfies $f(z)=z_2^nP(z_1/z_2)$, and the computation in the proof of
  Cor. 4.1 then gives the equivalence. Not formalized.
* **Formalization — Cor. 4.3 boundary form.** The Lean integrand $(a(\zeta_1)-a(\zeta_2))/(\zeta_1-\zeta_2)$ equals $0$ on the
  diagonal (division by zero). It is identified with $|a[\zeta]|^p$ through the $m_2$-nullity of the diagonal, i.e.
  $m$ has no atoms.
* **Verification record (append to the header list).** The following were recomputed independently and all
  agree with the paper:
  * `eq:binom`;
  * $\|D_d(z_1+\dots+z_d)\|^p_{A^p_d}=d^p\Gamma(d)\Gamma(1+p/2)/\Gamma(d+p/2)$, and its strict comparison with
    $\mathbb E|\sum Z_j|^p$ (exact for $p=4,6,8$, $d\le8$; quadrature for $d=2,3$, $p\in(2,8]$);
  * Cor. 4.2, both bounds, for $d=2,3$;
  * the intro ratio $p\,\mathrm B(p/2,\tfrac12)/(2+p)=2^p\Gamma(1+p/2)^2/((1+p/2)\Gamma(p+1))$;
  * the Stirling expansion $1-p(p-2)/(8d)$, and for even $p$ the exact values
    $B^p_{p,d}/\Gamma(1+p/2)=1-\frac1{2d}$ ($p=4$), $1-\frac3{2d}+\frac2{3d^2}$ ($p=6$), $1-\frac3d+\frac{41}{12d^2}-\frac{11}{8d^3}$ ($p=8$),
    consistent with $1-p(p-2)/(16d)$;
  * Cor. 4.1 and its trigonometric version on 300 random polynomials each; the maximal ratio is $1$, attained
    only by constants;
  * `eq:boundary` on $a=w^2,\ w+0.3w^2,\ w+0.3w^3$, with equality for affine $a$ and for $p=2$.

## Appendix: recomputed constants

| Quantity | Result |
| --- | --- |
| $(d-1)\int_0^1t^s(1-t)^{d-2}dt$ vs $\Gamma(d)\Gamma(1+s)/\Gamma(d+s)$ | equal, symbolic, $d=2..5$ |
| $\Gamma(d)\Gamma(1+n)/\Gamma(d+n)=1/\binom{n+d-1}{n}$ | exact, $d\le6$, $n\le7$ |
| $d=2$: $\|z_1+z_2\|^p_{H^p}=\Gamma(p+1)/\Gamma(1+p/2)^2$ | agrees with quadrature to $10^{-29}$ |
| `hardyNormPow_sum_gt`, $d=2$, $p=2.5,3,4,5.5,8$ | $2.514<2.589$, $3.2<3.395$, $5.333<6$, $12.07<14.72$, $51.2<70$ |
| `hardyNormPow_sum_gt`, $d=3$, same $p$ | $4.264<4.347$, $6.171<6.452$, $13.5<15$, $47.26<58.22$, $437.4<639$ |
| Cor. 4.2, $d^{p/2}\Gamma(d)/\Gamma(d+p/2)<B^p/\Gamma(1+p/2)<1$, $d=2$, $p=2.5,3,4,6$ | $0.933<0.961$, $0.851<0.903$, $0.667<0.75$, $0.333<0.417$ |
| Cor. 4.2, $d=3$, same $p$ | $0.953<0.972$, $0.893<0.934$, $0.75<0.833$, $0.45<0.574$ |
| Intro ratio, $p=0.5,1,1.5,2,3,4$ | $1.0488, 1.0472, 1.0270, 1, 0.9425, 0.8889$ (both formulas agree) |
| $d\,(\text{lower}/\Gamma\text{-ratio}-1)$ at $d=10^6$ | $-0.15625, -0.375, -1.0, -4.375$ for $p=2.5,3,4,7$; equals $-p(p-2)/8$ |
| Lemma 2.3: $A_\varepsilon,B_\varepsilon,C_\varepsilon$, discriminant, $\varepsilon\to0$ limit $q^2x^{q-2}\lvert f\mathcal Lf+(q-1)E\rvert^2$ | identities exact (sympy) |
