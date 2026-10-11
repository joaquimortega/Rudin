# Implementation report — WP9 (applications: Corollaries 4.1–4.3)

Files: `RudinDiag/Applications/Nikolskii.lean` (176 lines), `RudinDiag/Applications/Khinchin.lean`
(159 lines), `RudinDiag/Applications/Douglas.lean` (508 lines). I created no helper files under
`RudinDiag/WP9/`.

## Status

All `sorry`s in the three files are closed. No scaffold statement was changed: a script compared every
declaration header with `git show HEAD:…`.

| Declaration | Status | Axioms (`#print axioms`) |
| --- | --- | --- |
| `nikolskii`, `nikolskii_trig` | proved | `sorryAx` from other WPs only |
| `hardyNormPow_linear` | proved | `propext, Classical.choice, Quot.sound` (clean) |
| `hardyNormPow_sum_gt`, `khinchin_lower_bound` | proved | `sorryAx` from other WPs only |
| `Lop_divDiff₂` | proved | `propext, Classical.choice, Quot.sound` (clean) |
| `douglas_le` (scaffold proof, unchanged) | proved | `sorryAx` from other WPs only |
| `bergmanNormPow_le_hardyNormPow₂_diagAdjoint`, `douglas_eq_iff`, `douglas_boundary`, `douglas_boundary_eq_iff`, `douglas_formula`, `douglas_formula_boundary`, `diagAdjoint_diag_not_contractive` | proved | `sorryAx` from other WPs only |

**Checks.** Each file was elaborated with `scripts/check_file.sh` and again with `lake env lean` using the
lakefile options plus `-DwarningAsError=true`. All three exit 0 with no warnings. The files contain no
`sorry`, `admit`, `native_decide`, `set_option` or `nolint`. I did not run `lake build`.

**External statements used.** Only declarations that exist in the scaffold (`HEAD`) are used, never
helpers that other agents added later. For example, I avoided `eventually_mem_Ioo_nhdsLT_one`,
`wirt_const` and `analyticAt_d₁`, whose names may still change. Those of the used declarations that are
still `sorry` will make my theorems axiom-clean once they are proved:
* `MainBidisc`: `diag_bergman_le_hardy`, `diag_bergman_eq_hardy_iff`;
* `Polydisc`: `polydisc_bergman_le_hardy`, `ne_zero_of_polydisc_eq`;
* `RudinPolydisc`: `hardyNormPow₂_divDiff₂`;
* `Basic.HardyBergman`: `hardyNormPow₂_eq_lintegral`;
* `Operators`: `Lop_exp_mul_log`, and `Lop_eq_paper` (already proved, since `Lop_divDiff₂` is clean);
* `Wirtinger`: `analyticOnNhd_d₁`, `analyticOnNhd_d₂`, `d₁_of_differentiableAt`,
  `d₂_of_differentiableAt`; `d₁_comp_swap` is `rfl`;
* `DividedDifference`: `analyticOnNhd_divDiff₂`, `diagAdjoint_deriv`;
* `Basic.Measures`: `lintegral_torusMeasure₂`, `circleMeasure_map_mul`,
  `lintegral_enorm_rpow_weightedDiskMeasure`, `ae_torusMeasure₂_ne`, and others.

The definitions `hq`, `Lop` (through `Lop_eq_paper`), `d₁`, `d₂`, `wirt`, `divDiff₂` and `diagAdjoint` are
unfolded.

## Helper lemmas added (all `private`)

`Nikolskii.lean`
* `nikHom P n ζ`, a private `def`: $f(z_1,z_2)=\sum_{k\le n}c_k\zeta^kz_1^kz_2^{n-k}$.
* `analyticOnNhd_nikHom`: it is analytic on every set.
* `diag₂_nikHom`: $Df(w)=P(\zeta)w^n$.
* `nikHom_slice`: $f(w,\xi)=\xi^nP(\zeta\xi^{-1}w)$ for $\xi\ne0$.
* `lintegral_nikHom`: $\int_{\mathbb T^2}|f|^p\,dm_2=\int_{\mathbb T}|P|^p\,dm$, by Tonelli and rotation invariance.
* `bergmanNormPow_nikHom`: $\|Df\|^p_{A^p}=|P(\zeta)|^p/(np/2+1)$, from `eq:binom` with $d=2$, $s=np/2$, and
  $\Gamma(2+s)=(1+s)\Gamma(1+s)$.
* `lintegral_eval_lt_top` and `integral_eval_eq`: convert between the Bochner integral and the `lintegral`.

`Khinchin.lean`: no helpers. `hardyNormPow_linear` is proved by homogeneity: the $r$-integral is
$\|r\|_e^p\cdot I$ and $\sup_{r<1}r^p=1$, by a limit along `𝓝[<] 1`.

`Douglas.lean`
* Membership: `fst_snd_mem_of_mem_bidisc`, `mk_mem_bidisc`.
* Divided differences: `divDiff₂_of_ne` (the difference quotient off the diagonal) and `divDiff₂_swap`
  ($a[z_2,z_1]=a[z_1,z_2]$ everywhere).
* Affine functions: `exists_affine_of_deriv_eq` (via `IsOpen.exists_eq_add_of_deriv_eq`),
  `deriv_eq_of_affine`, `divDiff₂_of_affine`.
* Norms: `bergmanNormPow_const`, `hardyNormPow₂_const`, `bergmanNormPow_lt_top_of_bound`,
  `hardyNormPow₂_lt_top_of_bound`.
* Primitives: `exists_primitive` (from `DifferentiableOn.isExactOn_ball`), `diagAdjoint_congr` ($D^*g$ only
  sees $g|_{\mathbb D}$, by convexity), `diagAdjoint_eq_divDiff₂` ($D^*g=a[z]$ on $\mathbb D^2$ when $a'=g$ on $\mathbb D$).
* Equality case:
  * `d₁_mul_d₂_eq_zero` gives $\partial_1f\,\partial_2f=0$ off the diagonal. It uses `Lop_exp_mul_log` twice: with
    $q=p/2$ for $f$, and with $q=1$ for $b[z]$, which is the review's `q := 1` trick. No `Lop_congr` is needed.
  * `d₁_d₂_diag_eq_zero` gives $\partial_1f=\partial_2f=0$ on the diagonal; see Observation 1.
  * `deriv_const_of_d₁_d₂_diag_eq_zero` gives $(Df)'=\partial_1f+\partial_2f=0$ on the diagonal, so $a'$ is constant.
* Boundary form:
  * `analyticOnNhd_divDiff₂_ball`: $a[z]$ is analytic on the bidisc of radius $R$ when $a$ is analytic on
    `ball 0 R`. The proof rescales, $a[z]=R^{-1}(a(R\,\cdot))[z/R]$; the diagonal case uses `deriv_comp_mul_left`.
  * `hardyNormPow₂_divDiff₂_eq_boundary`: `hardyNormPow₂_eq_lintegral`, then a.e. congruence off the null
    diagonal.
  * `bergmanNormPow_two_eq` and `analyticOnNhd_unitDisc_of_ball`.
* Non-contractivity: `norm_exp_mul_log` ($|e^{c\log w}|=e^{c\log|w|}$ for real $c$) and `two_add_mem_slitPlane`.

## Interface changes

None.

## Problems in the blueprint

None of them blocks anything. There are some deviations and simplifications:
* **`douglas_eq_iff` (note 13 §4).** The blueprint argues as follows: "$\partial_1f\,\partial_2f\equiv0$ ⇒ integral domain
  ⇒ $\partial_1f\equiv0$ or $\partial_2f\equiv0$ ⇒ both, by symmetry ⇒ $f$ constant". The implementation is shorter
  (Observation 1). It needs one application of the identity theorem and symmetry at diagonal points
  only. It never shows that $f$ is constant.
* **`douglas_boundary` (note 13 §4).** The blueprint rescales with an intermediate radius $s\in(1,R)$. That is
  unnecessary: rescaling by $R$ itself gives analyticity on `ball 0 R`, and `hardyNormPow₂_eq_lintegral`
  only needs some radius $>1$.
* **`nikolskii` (note 13 §2).** The identity $\|f\|^p_{H^p}=\int_{\mathbb T^2}|f|^p$ is taken from `hardyNormPow₂_eq_lintegral`
  ($f$ is a polynomial, so $R=2$ works) rather than from homogeneity. Homogeneity is needed only in
  `hardyNormPow_linear`, where $0<p<1$ is allowed and `hardyNormPow_eq_lintegral` (which needs $p\ge1$) does not
  apply.
* **`diagAdjoint_diag_not_contractive`.** The "if" direction of `diag_bergman_eq_hardy_iff` needs
  `hardyNormPow₂ p f < ⊤`. This comes from the bound $|f|\le4^{2/p}$ on $\mathbb D^2$, not from a boundary integral
  (Observation 3). The hypothesis `hfin` of `douglas_eq_iff` for the primitive $A$ of $Df$ is free:
  $\|A'\|^p_{A^p}=\|Df\|^p_{A^p}=\|f\|^p_{H^p}<\infty$ by extremality.
* **`douglas_boundary_eq_iff`.** As the blueprint says, `hfin` follows from boundedness of $a'$ on
  $\overline{\mathbb D}$ (compactness, `IsCompact.exists_bound_of_continuousOn`).

## New observations about the paper (for the notebook)

1. **Cor. 4.3, l. 448–450 — Simplification.** "As $f$ is symmetric, this means that $\partial_1f\equiv0$, so $f$ is constant"
   can be replaced by an argument on the diagonal alone. From $\partial_1f\,\partial_2f\equiv0$ on $\mathbb D^2$ (off the diagonal by
   cancelling $z_1-z_2$, then by continuity or the identity theorem), and from symmetry, which gives
   $\partial_1f(w,w)=\partial_2f(w,w)$, we get $(\partial_1f(w,w))^2=0$. Hence $(a')'(w)=(Df)'(w)=\partial_1f(w,w)+\partial_2f(w,w)=0$, so $a'$ is
   constant and $a$ is affine. Neither the fact that $\mathcal O(\mathbb D^2)$ is an integral domain nor the constancy of $f$
   is needed. This shortens the three-step clarification proposed in review 13 (cancel, integral
   domain, symmetry) to two steps (cancel and continuity; symmetry on the diagonal). The Lean proof
   (`d₁_d₂_diag_eq_zero`) follows this route.
2. **l. 80, "$\mathcal L$ annihilates $f$ of the form (1.3)" — Clarification (formalization).** With the convention
   $a[z,z]=a'(z)$, the identity $(z_1-z_2)\,a[z_1,z_2]=a(z_1)-a(z_2)$ holds at every point of $\mathbb C^2$. So
   $\mathcal La[z]=\partial_1\partial_2(a(z_1)-a(z_2))=0$ follows at once from $\mathcal Lu=\partial_1\partial_2((z_1-z_2)u)$, with no continuity argument
   across the diagonal. The only regularity used is that $a[z]$ is $C^2$ (it is analytic).
3. **Remark after Cor. 4.3, l. 456 — Clarification.** The example $f=(2+z_1+z_2)^{2/p}$ is bounded on $\mathbb D^2$
   ($|f|\le4^{2/p}$), which is how $f\in H^p$ is seen. It is not holomorphic on any neighbourhood of $\overline{\mathbb D}^2$, because
   $2+z_1+z_2$ vanishes at $(-1,-1)\in\mathbb T^2$, a branch point of the power. So its Hardy norm cannot be computed
   as a boundary integral by the elementary argument used for `douglas_boundary`. The hypothesis $a'\in A^p$
   of Cor. 4.3 for $a'=Df$ is automatic from extremality ($\|Df\|_{A^p}=\|f\|_{H^p}<\infty$). $Df$ is non-constant
   because $|Df(0)|=2^{2/p}\ne3^{2/p}=|Df(1/2)|$.
4. **§4.2, l. 389 ($\mathbb E|\sum a_jZ_j|^p=\|\sum a_jz_j\|^p_{H^p}$) — Clarification.** This holds for every $p>0$ (indeed for $p\ge0$) by
   homogeneity alone: $\int_{\mathbb T^d}|f(r\zeta)|^p\,dm_d=r^p\int_{\mathbb T^d}|f|^p\,dm_d$ and $\sup_{r<1}r^p=1$. No subharmonicity or boundary
   theory is involved. This matters for $0<p<1$, where the general identification of $H^p$ norms with boundary
   integrals is less elementary.
5. **Cor. 4.1 — Confirmation.** The formal proof of `nikolskii`/`nikolskii_trig` uses only `2 ≤ p`, which
   confirms review item m5: Corollary 4.1 and its trigonometric version hold for $p=2$ with the same proof.
   The scaffold statements keep the paper's $2<p$.
