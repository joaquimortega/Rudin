# 13 — Applications (Corollaries 4.1, 4.2, 4.3)

**Lean modules:** `RudinDiag.Applications.Nikolskii`, `RudinDiag.Applications.Khinchin`,
`RudinDiag.Applications.Douglas`; index of paper results in `RudinDiag.MainResults`.

**Source:** §4.1 (Corollary 4.1 and the trigonometric version), §4.2 (Corollary 4.2), §4.3
(`eq:adjoint`, Corollary 4.3, the Douglas formula for $p=2$).

**Depends on:** `MainBidisc`, `Polydisc`, `RudinPolydisc`, `DividedDifference`,
`Basic.Measures` (`integral_norm_rpow_weightedDiskMeasure`, rotation invariance),
`Basic.HardyBergman` (`hardyNormPow₂_eq_lintegral`), `Operators` (`Lop_eq_paper`,
`Lop_exp_mul_log`).

**Continued in** [14](14-khinchin-upper-douglas-boundary.md): the upper bound of Corollary 4.2, `eq:Bpd`, and
the boundary form of Corollary 4.3 for every $a$ with $a'\in A^p$.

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
$B^p_{p,d}<\Gamma(1+p/2)$ (from [BOCS2023, Lemma 5.1] and the CLT) are literature results; the lower bound
does not need them. They are proved in [note 14](14-khinchin-upper-douglas-boundary.md), §§2–3.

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
  hypothesis $a'\in A^p$. This note proves the Hardy-norm form in general and the boundary form for $a$
  holomorphic near $\overline{\mathbb D}$. Identifying the boundary integral with $\|D^*a'\|^p_{H^p}$ in general does not
  need the boundary theory of $H^p(\mathbb D^2)$: see [note 14](14-khinchin-upper-douglas-boundary.md), §4.
* The equivalence "$g\in A^p\iff D^*g\in H^p$" for $1<p<\infty$ (duality and M. Riesz) and the remarks
  (Levin–Lubinsky, Nessel–Wilmes, Riesz projection formula, non-contractivity of $D^*D$) are
  discussion and are not formalized.

## 6. Revisions after review (reviews/blueprint-review-13-fidelity.md)

* `douglas_le` now holds for `2 ≤ p` (proved from `diag_bergman_le_hardy`).
* New statements: `Lop_divDiff₂` (`𝓛` annihilates divided differences, paper l. 80),
  `bergmanNormPow_le_hardyNormPow₂_diagAdjoint` (the `D*`-form, l. 437), `douglas_formula_boundary`
  (Douglas' formula in boundary form, l. 453), `diagAdjoint_diag_not_contractive` (final remark of §4,
  witness `f = (2 + z₁ + z₂)^{2/p}`).
* `douglas_eq_iff`: with `Lop_divDiff₂`, `0 = 𝓛(e^{qλ})` needs no locality lemma — since
  `q·(2/p) = 1`, `fun x => exp (q * ((2/p) * ℓ x))` equals `fun x => exp (1 * ℓ x)`, and
  `Lop_exp_mul_log` with `q := 1` applies.
* Helpers now available: `ae_torusMeasure₂_ne` (null diagonal), norm congruence, `hardyNormPow_smul`.
* `MainResults.lean` now contains compile-time anchors for every row and the audit restatement
  `thm_1_1_le` (norms unfolded into Mathlib primitives).

## Exact Lean declarations

<!-- lean-source: RudinDiag/Applications/Nikolskii.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.MainBidisc

/-!
# Corollary 4.1: a sharp Nikolskii-type estimate for polynomials

For `2 < p` and a polynomial `P` of degree at most `n`,
`‖P‖_{L^∞(𝕋)} ≤ (np/2 + 1)^{1/p} ‖P‖_{L^p(𝕋)}`; we state it as
`|P(ζ)|^p ≤ (np/2+1) ∫_𝕋 |P|^p dm` for every `ζ ∈ 𝕋`.  The trigonometric version
`‖T‖_∞ ≤ (np+1)^{1/p} ‖T‖_p` for `T = ∑_{|k| ≤ n} c_k e^{ikθ}` follows.

Blueprint: `blueprint/modules/13-applications.md`.
-/

public noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace RudinDiag

/-! ### The homogeneous polynomial attached to `P` and `ζ` -/

/-- `f(z₁,z₂) = ∑_{k ≤ n} c_k ζ^k z₁^k z₂^{n-k}`, homogeneous of degree `n`. -/
private def nikHom (P : Polynomial ℂ) (n : ℕ) (ζ : ℂ) (z : ℂ × ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), P.coeff k * ζ ^ k * z.1 ^ k * z.2 ^ (n - k)

private theorem analyticOnNhd_nikHom (P : Polynomial ℂ) (n : ℕ) (ζ : ℂ) (s : Set (ℂ × ℂ)) :
    AnalyticOnNhd ℂ (nikHom P n ζ) s := by
  intro z _
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((analyticAt_const.mul analyticAt_const).mul (analyticAt_fst.pow k)).mul
      (analyticAt_snd.pow _)

/-- `D f(w) = P(ζ) w^n`. -/
private theorem diag₂_nikHom {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) (ζ w : ℂ) :
    diag₂ (nikHom P n ζ) w = P.eval ζ * w ^ n := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) ζ, Finset.sum_mul, diag₂, nikHom]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [mul_assoc, pow_mul_pow_sub w hk']

/-- On a slice `z₂ = ξ ≠ 0`: `f(w, ξ) = ξ^n P(ζ ξ⁻¹ w)`. -/
private theorem nikHom_slice {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) (ζ : ℂ)
    {ξ : ℂ} (hξ : ξ ≠ 0) (w : ℂ) :
    nikHom P n ζ (w, ξ) = ξ ^ n * P.eval (ζ * ξ⁻¹ * w) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum, nikHom]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [pow_sub₀ ξ hξ hk', mul_pow, mul_pow, inv_pow]
  ring

/-- `∫_{𝕋²} |f|^p dm₂ = ∫_𝕋 |P|^p dm` (Tonelli and rotation invariance of `m`). -/
private theorem lintegral_nikHom {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (p : ℝ) :
    ∫⁻ z, ‖nikHom P n ζ z‖ₑ ^ p ∂torusMeasure₂ = ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure := by
  have hPc : Continuous fun ξ => P.eval ξ := P.continuous
  have hmeas : Measurable fun z => ‖nikHom P n ζ z‖ₑ ^ p := by
    have : Continuous (nikHom P n ζ) := by unfold nikHom; fun_prop
    exact (this.measurable.eNorm).pow_const _
  rw [lintegral_torusMeasure₂ hmeas.aemeasurable]
  have hin : ∀ᵐ ξ ∂circleMeasure, ∫⁻ w, ‖nikHom P n ζ (w, ξ)‖ₑ ^ p ∂circleMeasure =
      ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
    have hc : ‖ζ * ξ⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hζ, hξ]; norm_num
    have hm : Measurable fun w => ‖P.eval w‖ₑ ^ p := (hPc.measurable.eNorm).pow_const _
    calc ∫⁻ w, ‖nikHom P n ζ (w, ξ)‖ₑ ^ p ∂circleMeasure
        = ∫⁻ w, ‖P.eval (ζ * ξ⁻¹ * w)‖ₑ ^ p ∂circleMeasure := by
          refine lintegral_congr fun w => ?_
          rw [nikHom_slice hP ζ hξ0, eNorm_mul, eNorm_pow, ← ofReal_norm, hξ]
          simp
      _ = ∫⁻ w, ‖P.eval w‖ₑ ^ p ∂(circleMeasure.map fun w => ζ * ξ⁻¹ * w) :=
          (lintegral_map hm (measurable_const_mul _)).symm
      _ = ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure := by rw [circleMeasure_map_mul hc]
  rw [lintegral_congr_ae hin, lintegral_const, measure_univ, mul_one]

/-- `‖D f‖^p_{A^p} = |P(ζ)|^p / (np/2 + 1)`, by `(eq:binom)` with `d = 2`, `s = np/2`. -/
private theorem bergmanNormPow_nikHom {p : ℝ} (hp : 0 ≤ p) {n : ℕ} {P : Polynomial ℂ}
    (hP : P.natDegree ≤ n) (ζ : ℂ) :
    bergmanNormPow 2 p (diag₂ (nikHom P n ζ)) =
      ‖P.eval ζ‖ₑ ^ p * ENNReal.ofReal (1 / (n * p / 2 + 1)) := by
  have hs : (0 : ℝ) ≤ n * p / 2 := by positivity
  have hbin := lintegral_enorm_rpow_weightedDiskMeasure (d := 2) le_rfl
    (s := n * p / 2) (by linarith)
  have hG : Real.Gamma ((2 : ℕ) : ℝ) * Real.Gamma (1 + n * p / 2) /
      Real.Gamma ((2 : ℕ) + n * p / 2) = 1 / (n * p / 2 + 1) := by
    have h2 : ((2 : ℕ) : ℝ) + n * p / 2 = (1 + n * p / 2) + 1 := by push_cast; ring
    have hpos : 0 < Real.Gamma (1 + n * p / 2) := Real.Gamma_pos_of_pos (by linarith)
    rw [h2, Real.Gamma_add_one (by linarith), Nat.cast_ofNat, Real.Gamma_two]
    field_simp
    ring
  rw [hG, show 2 * ((n : ℝ) * p / 2) = n * p by ring] at hbin
  unfold bergmanNormPow
  simp_rw [diag₂_nikHom hP, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp, eNorm_pow,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top)]
  rw [hbin]

/-- `∫_𝕋 |P|^p dm < ∞`. -/
private theorem lintegral_eval_lt_top {p : ℝ} (hp : 0 ≤ p) (P : Polynomial ℂ) :
    ∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure < ⊤ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hae : ∀ᵐ ξ ∂circleMeasure, ‖P.eval ξ‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC ξ (by simpa using hξ))
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top

/-- The Bochner integral of `|P|^p` against `m` is the real part of the `lintegral`. -/
private theorem integral_eval_eq {p : ℝ} (hp : 0 ≤ p) (P : Polynomial ℂ) :
    ∫ ξ, ‖P.eval ξ‖ ^ p ∂circleMeasure = (∫⁻ ξ, ‖P.eval ξ‖ₑ ^ p ∂circleMeasure).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ξ => by positivity)
    ((P.continuous.norm.rpow_const fun _ => Or.inr hp).aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

/-- **Corollary 4.1.** -/
theorem nikolskii {p : ℝ} (hp : 2 < p) {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖P.eval ζ‖ ^ p ≤ (n * p / 2 + 1) * ∫ ξ, ‖P.eval ξ‖ ^ p ∂circleMeasure := by
  have hp0 : 0 ≤ p := by linarith
  have hc : 0 < (n : ℝ) * p / 2 + 1 := by positivity
  have hmain := diag_bergman_le_hardy hp.le (analyticOnNhd_nikHom P n ζ bidisc)
  rw [bergmanNormPow_nikHom hp0 hP,
    hardyNormPow₂_eq_lintegral ⟨2, by norm_num, analyticOnNhd_nikHom P n ζ _⟩ (by linarith),
    lintegral_nikHom hP hζ, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_iff_le_toReal (lintegral_eval_lt_top hp0 P).ne] at hmain
  rw [integral_eval_eq hp0]
  rw [mul_one_div, div_le_iff₀ hc] at hmain
  linarith

/-- The trigonometric-polynomial version. -/
theorem nikolskii_trig {p : ℝ} (hp : 2 < p) (n : ℕ) (c : ℤ → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ζ ^ k‖ ^ p ≤
      (n * p + 1) * ∫ ξ, ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ξ ^ k‖ ^ p ∂circleMeasure := by
  set T : ℂ → ℂ := fun ξ => ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ξ ^ k with hT
  set Q : Polynomial ℂ := ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    Polynomial.C (c k) * Polynomial.X ^ (k + n).toNat with hQdef
  have hQ : Q.natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_Icc.1 hk
    omega
  have hQT : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖Q.eval ξ‖ = ‖T ξ‖ := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
    have hev : Q.eval ξ = ξ ^ n * T ξ := by
      simp only [hQdef, hT, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h0 : 0 ≤ k + n := by have := Finset.mem_Icc.1 hk; omega
      rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_add₀ hξ0, zpow_natCast]
      ring
    rw [hev, norm_mul, norm_pow, hξ, one_pow, one_mul]
  have hint : ∫ ξ, ‖Q.eval ξ‖ ^ p ∂circleMeasure = ∫ ξ, ‖T ξ‖ ^ p ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_circleMeasure_norm_eq_one] with ξ hξ
    rw [hQT ξ hξ]
  have h := nikolskii hp hQ hζ
  rw [hQT ζ hζ, hint] at h
  convert h using 2
  push_cast
  ring

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/Khinchin.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Polydisc

/-!
# Corollary 4.2: a lower bound in Khinchin's inequality for Steinhaus variables

`B_{p,d} = sup_{‖a‖₂ = 1} ‖∑ aⱼ zⱼ‖_{H^p(𝔻^d)}`; we work with `B_{p,d}^p` and prove the lower
bound `d^{p/2} Γ(d) Γ(1+p/2)/Γ(d+p/2) < B_{p,d}^p` of Corollary 4.2.  The upper bound
`B_{p,d}^p < Γ(1+p/2)`, which the paper quotes from [BOCS2023, Lemma 5.1], is proved in
`RudinDiag.Applications.KhinchinUpper`.

Blueprint: `blueprint/modules/13-applications.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Topology
open scoped ENNReal

namespace RudinDiag

/-- `B_{p,d}^p`, the `p`-th power of the best constant in Khinchin's inequality. -/
def khinchinConstPow (p : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1), hardyNormPow d p (fun z => ∑ j, a j * z j)

/-- For linear polynomials the Hardy norm is the torus integral, i.e. `𝔼|∑ aⱼ Zⱼ|^p` for
independent Steinhaus variables `Zⱼ`. -/
theorem hardyNormPow_linear {d : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) = ∫⁻ ζ, ‖∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d := by
  set I := ∫⁻ ζ, ‖∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d
  have hr : ∀ r : ℝ, ∫⁻ z, ‖∑ j, a j * (r • z) j‖ₑ ^ p ∂torusMeasure d = ‖(r : ℂ)‖ₑ ^ p * I := by
    intro r
    have hlin : ∀ z : Fin d → ℂ, ∑ j, a j * (r • z) j = (r : ℂ) * ∑ j, a j * z j := by
      intro z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, Complex.real_smul]
      ring
    simp_rw [hlin, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top)
  unfold hardyNormPow
  simp_rw [hr]
  refine le_antisymm (iSup₂_le fun r hr => ?_) ?_
  · have h1 : ‖(r : ℂ)‖ₑ ^ p ≤ 1 := by
      refine ENNReal.rpow_le_one ?_ hp.le
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact ENNReal.ofReal_le_one.2 hr.2.le
    calc ‖(r : ℂ)‖ₑ ^ p * I ≤ 1 * I := by gcongr
      _ = I := one_mul I
  · have hc : Continuous fun r : ℝ => ‖(r : ℂ)‖ₑ ^ p :=
      ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp Complex.continuous_ofReal)
    have ht : Filter.Tendsto (fun r : ℝ => ‖(r : ℂ)‖ₑ ^ p * I) (𝓝[<] 1) (𝓝 I) := by
      have h0 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simp only [Complex.ofReal_one, eNorm_one, ENNReal.one_rpow] at h0
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inl one_ne_zero)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) => ‖(r : ℂ)‖ₑ ^ p * I) r hr

/-- The strict inequality for `z₁ + ⋯ + z_d`. -/
theorem hardyNormPow_sum_gt {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < hardyNormPow d p (fun z => ∑ j, z j) := by
  have hp0 : 0 < p := by linarith
  set f : (Fin d → ℂ) → ℂ := fun z => ∑ j, z j with hfdef
  have hf : AnalyticOnNhd ℂ f (polydisc d) := fun z _ =>
    Finset.analyticAt_fun_sum _ fun j _ => (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin d => ℂ) j).analyticAt z
  have hB : bergmanNormPow d p (diag f) = ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d *
      Real.Gamma (1 + p / 2) / Real.Gamma (d + p / 2)) := by
    have hbin := lintegral_enorm_rpow_weightedDiskMeasure hd (s := p / 2) (by linarith)
    rw [show 2 * (p / 2) = p by ring] at hbin
    have hdiag : ∀ w, diag f w = (d : ℂ) * w := fun w => by simp [hfdef, diag]
    unfold bergmanNormPow
    simp_rw [hdiag, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top), hbin,
      ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg d)
        hp0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hle := polydisc_bergman_le_hardy hd hp.le hf
  rw [hB] at hle
  refine lt_of_le_of_ne hle fun heq => ?_
  have hfin : hardyNormPow d p f < ⊤ := by
    have hlin := hardyNormPow_linear (d := d) hp0 (fun _ => 1)
    simp only [one_mul] at hlin
    rw [hlin]
    have hae : ∀ᵐ ζ ∂torusMeasure d, ‖∑ j, ζ j‖ₑ ^ p ≤ ENNReal.ofReal d ^ p := by
      filter_upwards [ae_torusMeasure_norm_eq_one d] with ζ hζ
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
      simp [hζ]
    refine (lintegral_mono_ae hae).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hne : ¬ EqOn f 0 (polydisc d) := by
    intro h
    have hz : (fun _ : Fin d => (1 / 2 : ℂ)) ∈ polydisc d := by
      rw [mem_ball_zero_iff]
      refine (pi_norm_const_le _).trans_lt ?_
      norm_num
    have h0 := h hz
    simp only [hfdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h0
    norm_num at h0
    omega
  have hnz := ne_zero_of_polydisc_eq hd hp hf hfin (by rw [hB]; exact heq) hne 0
    (mem_ball_self one_pos)
  exact hnz (by simp [hfdef])

/-- **Corollary 4.2** (lower bound). -/
theorem khinchin_lower_bound {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2)) < khinchinConstPow p d := by
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c : ℝ := (d : ℝ) ^ (-(1 / 2 : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hd0 _
  set a : Fin d → ℂ := fun _ => (c : ℂ) with ha
  have hnorm : ∑ j, ‖a j‖ ^ 2 = 1 := by
    simp only [ha, Complex.norm_real, Real.norm_of_nonneg hc0.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      mul_inv_cancel₀ hd0.ne']
  have hlin : hardyNormPow d p (fun z => ∑ j, a j * z j) =
      ENNReal.ofReal (c ^ p) * hardyNormPow d p (fun z => ∑ j, z j) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hc0.le hp0.le, ← Real.norm_of_nonneg hc0.le,
      ← Complex.norm_real, ofReal_norm, ← hardyNormPow_smul hp0.le]
    congr 1
    funext z
    rw [Finset.mul_sum]
  have hcp : c ^ p * ((d : ℝ) ^ p * Real.Gamma d * Real.Gamma (1 + p / 2) /
      Real.Gamma (d + p / 2)) = (d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2) := by
    rw [hc, ← Real.rpow_mul hd0.le, mul_div_assoc, mul_div_assoc, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add hd0]
    congr 3
    ring
  have hcne : ENNReal.ofReal (c ^ p) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d * Real.Gamma (1 + p / 2) /
        Real.Gamma (d + p / 2))
      = ENNReal.ofReal (c ^ p) * ENNReal.ofReal ((d : ℝ) ^ p * Real.Gamma d *
          Real.Gamma (1 + p / 2) / Real.Gamma (d + p / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hcp]
    _ < ENNReal.ofReal (c ^ p) * hardyNormPow d p (fun z => ∑ j, z j) :=
        (ENNReal.mul_lt_mul_iff_right hcne ENNReal.ofReal_ne_top).2 (hardyNormPow_sum_gt hp hd)
    _ = hardyNormPow d p (fun z => ∑ j, a j * z j) := hlin.symm
    _ ≤ khinchinConstPow p d :=
        le_iSup₂ (f := fun (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1) =>
          hardyNormPow d p fun z => ∑ j, a j * z j) a hnorm

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/Applications/Douglas.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.MainBidisc

/-!
# Corollary 4.3: an `L^p` Douglas inequality

For `2 < p` and `a' ∈ A^p(𝔻)`: `‖a'‖^p_{A^p} ≤ ‖a[z₁,z₂]‖^p_{H^p(𝔻²)}`, with equality iff `a`
is affine.  The paper states the right-hand side as the boundary integral
`∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`; we prove that form for `a` holomorphic near the
closed disc, where the identification of the Hardy norm with the boundary integral is
elementary.  The form for every `a` with `a' ∈ A^p`, with radial limits, is in
`RudinDiag.Applications.DouglasBoundary`.  For `p = 2`, `D*` is an isometry
`A²(𝔻) → H²(𝔻²)` (Douglas' formula).

Blueprint: `blueprint/modules/13-applications.md`.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-! ### Elementary facts -/

private theorem fst_snd_mem_of_mem_bidisc {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    z.1 ∈ unitDisc ∧ z.2 ∈ unitDisc := by
  have h : ‖z‖ < 1 := by simpa using hz
  exact ⟨by simpa using (norm_fst_le z).trans_lt h, by simpa using (norm_snd_le z).trans_lt h⟩

private theorem mk_mem_bidisc {w v : ℂ} (hw : w ∈ unitDisc) (hv : v ∈ unitDisc) :
    (w, v) ∈ bidisc := by
  rw [mem_ball_zero_iff] at hw hv ⊢
  rw [Prod.norm_def]
  exact max_lt hw hv

/-- Off the diagonal, `a[z₁,z₂]` is the difference quotient. -/
private theorem divDiff₂_of_ne (a : ℂ → ℂ) {z : ℂ × ℂ} (h : z.1 ≠ z.2) :
    divDiff₂ a z = (a z.1 - a z.2) / (z.1 - z.2) := by
  rw [eq_div_iff (sub_ne_zero.2 h), mul_comm, sub_mul_divDiff₂]

/-- `a[z₂,z₁] = a[z₁,z₂]`. -/
private theorem divDiff₂_swap (a : ℂ → ℂ) (z : ℂ × ℂ) : divDiff₂ a z.swap = divDiff₂ a z := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · subst h
    rfl
  · rw [Prod.swap_prod_mk, divDiff₂_of_ne a (z := (y, x)) (Ne.symm h),
      divDiff₂_of_ne a (z := (x, y)) h]
    dsimp only
    rw [← neg_sub (a x), ← neg_sub x, neg_div_neg_eq]

/-- An analytic function with constant derivative on the disc is affine there. -/
private theorem exists_affine_of_deriv_eq {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {α : ℂ} (h : EqOn (deriv a) (fun _ => α) unitDisc) :
    ∃ β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  have hlin : DifferentiableOn ℂ (fun w : ℂ => α * w) unitDisc :=
    (differentiable_id.const_mul α).differentiableOn
  exact isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected
    ha.differentiableOn hlin fun w hw => by rw [h hw]; simp

/-- The derivative of a function which is affine on the disc. -/
private theorem deriv_eq_of_affine {a : ℂ → ℂ} {α β : ℂ}
    (h : EqOn a (fun w => α * w + β) unitDisc) : EqOn (deriv a) (fun _ => α) unitDisc := by
  intro w hw
  have he : a =ᶠ[𝓝 w] fun w => α * w + β := eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) h
  rw [he.deriv_eq]
  simp

/-- The divided difference of a function which is affine on the disc. -/
private theorem divDiff₂_of_affine {a : ℂ → ℂ} {α β : ℂ}
    (h : EqOn a (fun w => α * w + β) unitDisc) : EqOn (divDiff₂ a) (fun _ => α) bidisc := by
  intro z hz
  obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
  by_cases hne : z.1 = z.2
  · have hz' : z = (z.1, z.1) := Prod.ext rfl hne.symm
    rw [hz', divDiff₂_diag]
    exact deriv_eq_of_affine h h1
  · rw [divDiff₂_of_ne a hne, h h1, h h2, div_eq_iff (sub_ne_zero.2 hne)]
    ring

private theorem bergmanNormPow_const {p : ℝ} (c : ℂ) :
    bergmanNormPow 2 p (fun _ => c) = ‖c‖ₑ ^ p := by
  have := isProbabilityMeasure_weightedDiskMeasure (k := 2) le_rfl
  rw [bergmanNormPow, lintegral_const, measure_univ, mul_one]

private theorem hardyNormPow₂_const {p : ℝ} (c : ℂ) :
    hardyNormPow₂ p (fun _ => c) = ‖c‖ₑ ^ p := by
  simp only [hardyNormPow₂, lintegral_const, measure_univ, mul_one]
  exact biSup_const ⟨1 / 2, by norm_num, by norm_num⟩

private theorem bergmanNormPow_lt_top_of_bound {p : ℝ} (hp : 0 ≤ p) {g : ℂ → ℂ} {C : ℝ}
    (hC : ∀ w ∈ unitDisc, ‖g w‖ ≤ C) : bergmanNormPow 2 p g < ⊤ := by
  have := isProbabilityMeasure_weightedDiskMeasure (k := 2) le_rfl
  have hae : ∀ᵐ w ∂weightedDiskMeasure 2, ‖g w‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC w hw)
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top

private theorem hardyNormPow₂_lt_top_of_bound {p : ℝ} (hp : 0 ≤ p) {f : ℂ × ℂ → ℂ} {C : ℝ}
    (hC : ∀ z ∈ bidisc, ‖f z‖ ≤ C) : hardyNormPow₂ p f < ⊤ := by
  refine lt_of_le_of_lt (iSup₂_le fun r hr => ?_)
    (ENNReal.rpow_lt_top_of_nonneg hp (ENNReal.ofReal_ne_top (r := C)))
  have hae : ∀ᵐ z ∂torusMeasure₂, ‖f (r • z)‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    filter_upwards [ae_torusMeasure₂_norm_eq_one] with z hz
    have hmem : r • z ∈ bidisc := by
      rw [mem_ball_zero_iff, norm_smul, Prod.norm_def, hz.1, hz.2, max_self, mul_one,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ hmem)
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### `𝓛` kills divided differences -/

/-- `𝓛` annihilates divided differences (paper, l. 80). -/
theorem Lop_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : Lop (-1) 1 (divDiff₂ a) z = 0 := by
  have hC : ContDiffAt ℝ 2 (divDiff₂ a) z :=
    (analyticOnNhd_divDiff₂ ha z hz).contDiffAt.restrict_scalars ℝ
  rw [Lop_eq_paper hC]
  have h1 : (fun x : ℂ × ℂ => (x.1 - x.2) * divDiff₂ a x) = fun x => a x.1 - a x.2 :=
    funext (sub_mul_divDiff₂ a)
  have h2 : d₂ (fun x : ℂ × ℂ => a x.1 - a x.2) = fun x => -wirt a x.2 := by
    funext x
    simp only [d₂, wirt, fderiv_const_sub, neg_apply]
    ring
  rw [h1, h2]
  simp [d₁, wirt]

/-- **Corollary 4.3**, inequality, in Hardy-norm form (valid for `2 ≤ p`). -/
theorem douglas_le {p : ℝ} (hp : 2 ≤ p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    bergmanNormPow 2 p (deriv a) ≤ hardyNormPow₂ p (divDiff₂ a) := by
  have h := diag_bergman_le_hardy hp (analyticOnNhd_divDiff₂ ha)
  have : diag₂ (divDiff₂ a) = deriv a := funext fun w => divDiff₂_diag a w
  rwa [this] at h

/-! ### Primitives and `D*` -/

/-- A holomorphic function on the disc has a primitive. -/
private theorem exists_primitive {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitDisc) :
    ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ EqOn (deriv a) g unitDisc := by
  obtain ⟨a, ha⟩ := hg.differentiableOn.isExactOn_ball
  have hd : DifferentiableOn ℂ a unitDisc := fun z hz =>
    (ha z hz).differentiableAt.differentiableWithinAt
  exact ⟨a, hd.analyticOnNhd isOpen_ball, fun z hz => (ha z hz).deriv⟩

/-- `D* g` only depends on the values of `g` in the disc. -/
private theorem diagAdjoint_congr {g₁ g₂ : ℂ → ℂ} (h : EqOn g₁ g₂ unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : diagAdjoint g₁ z = diagAdjoint g₂ z := by
  obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
  refine intervalIntegral.integral_congr fun t ht => h ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hc := (convex_ball (0 : ℂ) 1) h1 h2 (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1
    (by ring)
  simpa [Complex.real_smul] using hc

/-- `D* g = a[z₁,z₂]` on the bidisc for a primitive `a` of `g`. -/
private theorem diagAdjoint_eq_divDiff₂ {g a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hag : EqOn (deriv a) g unitDisc) : EqOn (diagAdjoint g) (divDiff₂ a) bidisc :=
  fun _ hz => by rw [← diagAdjoint_congr hag hz, diagAdjoint_deriv ha hz]

/-- The inequality in the paper's form `‖g‖_{A^p} ≤ ‖D* g‖_{H^p}` (l. 437). -/
theorem bergmanNormPow_le_hardyNormPow₂_diagAdjoint {p : ℝ} (hp : 2 ≤ p) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g unitDisc) :
    bergmanNormPow 2 p g ≤ hardyNormPow₂ p (diagAdjoint g) := by
  obtain ⟨a, ha, hag⟩ := exists_primitive hg
  rw [← bergmanNormPow_congr hag, hardyNormPow₂_congr (diagAdjoint_eq_divDiff₂ ha hag)]
  exact douglas_le hp ha

/-! ### The equality case -/

/-- For an extremal divided difference `f = a[z] = exp((2/p) ℓ)` with `exp ℓ = b[z]`:
`∂₁f ∂₂f = 0` off the diagonal. -/
private theorem d₁_mul_d₂_eq_zero {p : ℝ} (hp : 2 < p) {a b : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hb : AnalyticOnNhd ℂ b unitDisc) {ℓ : ℂ × ℂ → ℂ}
    (hℓ : AnalyticOnNhd ℂ ℓ bidisc) (hexp : ∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ b z)
    (hf : ∀ z ∈ bidisc, divDiff₂ a z = exp (((2 / p : ℝ) : ℂ) * ℓ z)) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) (hne : z.1 ≠ z.2) :
    d₁ (divDiff₂ a) z * d₂ (divDiff₂ a) z = 0 := by
  have hp0 : p ≠ 0 := by linarith
  have hlam : AnalyticOnNhd ℂ (fun x => ((2 / p : ℝ) : ℂ) * ℓ x) bidisc := fun x hx =>
    analyticAt_const.mul (hℓ x hx)
  have h1 := Lop_exp_mul_log (q := p / 2) isOpen_ball (analyticOnNhd_divDiff₂ ha) hlam
    (fun x hx => (hf x hx).symm) hz
  have hfun : (fun x => exp (((p / 2 : ℝ) : ℂ) * (((2 / p : ℝ) : ℂ) * ℓ x))) =
      fun x => exp (((1 : ℝ) : ℂ) * ℓ x) := by
    funext x
    congr 1
    rw [← mul_assoc]
    congr 1
    have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0
    push_cast
    field_simp
  have h2 := Lop_exp_mul_log (q := 1) isOpen_ball (analyticOnNhd_divDiff₂ hb) hℓ hexp hz
  have h3 : hq 1 (divDiff₂ b) z = 0 := by
    simp [hq, Lop_divDiff₂ hb hz]
  rw [hfun, h2, h3, mul_zero] at h1
  have hq0 : ((p / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]
    exact div_ne_zero hp0 two_ne_zero
  have h4 : hq (p / 2) (divDiff₂ a) z = 0 :=
    (mul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero hq0 (exp_ne_zero _))
  simp only [hq, Lop_divDiff₂ ha hz, mul_zero, zero_add] at h4
  have hq1 : ((p / 2 : ℝ) : ℂ) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [sub_re, ofReal_re, one_re, zero_re] at this
    linarith
  have key : (((p / 2 : ℝ) : ℂ) - 1) * (z.1 - z.2) *
      (d₁ (divDiff₂ a) z * d₂ (divDiff₂ a) z) = 0 := by
    rw [← h4]
    ring
  exact (mul_eq_zero.1 key).resolve_left (mul_ne_zero hq1 (sub_ne_zero.2 hne))

/-- If `∂₁ f ∂₂ f = 0` off the diagonal for `f = a[z]`, then `∂₁ f = ∂₂ f = 0` on the
diagonal: the product vanishes on the bidisc (identity theorem), and `∂₁ f(w,w) = ∂₂ f(w,w)`
by symmetry of `f`, so `(∂₁ f(w,w))² = 0`. -/
private theorem d₁_d₂_diag_eq_zero {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hG : ∀ z ∈ bidisc, z.1 ≠ z.2 → d₁ (divDiff₂ a) z * d₂ (divDiff₂ a) z = 0) {w : ℂ}
    (hw : w ∈ unitDisc) : d₁ (divDiff₂ a) (w, w) = 0 ∧ d₂ (divDiff₂ a) (w, w) = 0 := by
  set f := divDiff₂ a with hfdef
  have hfa : AnalyticOnNhd ℂ f bidisc := analyticOnNhd_divDiff₂ ha
  have hz₀ : ((1 / 2 : ℂ), (0 : ℂ)) ∈ bidisc := mk_mem_bidisc (by norm_num) (by simp)
  have hprod : EqOn (fun x => d₁ f x * d₂ f x) 0 bidisc := by
    refine ((analyticOnNhd_d₁ isOpen_ball hfa).mul (analyticOnNhd_d₂ isOpen_ball hfa))
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ × ℂ) 1).isPreconnected hz₀ ?_
    have hopen : IsOpen (bidisc ∩ {x : ℂ × ℂ | x.1 ≠ x.2}) :=
      isOpen_ball.inter (isOpen_ne_fun continuous_fst continuous_snd)
    filter_upwards [hopen.mem_nhds ⟨hz₀, by norm_num⟩] with x hx
    exact hG x hx.1 hx.2
  have hsym : d₂ f (w, w) = d₁ f (w, w) := by
    have h := congrFun (d₁_comp_swap f) (w, w)
    have hfs : (fun y => f y.swap) = f := funext fun y => divDiff₂_swap a y
    rw [hfs, Prod.swap_prod_mk] at h
    exact h.symm
  have h0 : d₁ f (w, w) ^ 2 = 0 := by
    have h := hprod (mk_mem_bidisc hw hw)
    simp only [Pi.zero_apply] at h
    rwa [hsym, ← sq] at h
  have h1 : d₁ f (w, w) = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
  exact ⟨h1, hsym.trans h1⟩

/-- If `∂₁ a[z] = ∂₂ a[z] = 0` on the diagonal, then `a' = D(a[z])` has derivative
`∂₁ a[z] + ∂₂ a[z] = 0`, so it is constant on the disc. -/
private theorem deriv_const_of_d₁_d₂_diag_eq_zero {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (h : ∀ w ∈ unitDisc, d₁ (divDiff₂ a) (w, w) = 0 ∧ d₂ (divDiff₂ a) (w, w) = 0) :
    ∃ α : ℂ, EqOn (deriv a) (fun _ => α) unitDisc := by
  have hfa : AnalyticOnNhd ℂ (divDiff₂ a) bidisc := analyticOnNhd_divDiff₂ ha
  have hderiv : ∀ w ∈ unitDisc, HasDerivAt (deriv a) 0 w := by
    intro w hw
    have hmem : (w, w) ∈ bidisc := mk_mem_bidisc hw hw
    have hd : DifferentiableAt ℂ (divDiff₂ a) (w, w) := (hfa _ hmem).differentiableAt
    have h1 : HasDerivAt (fun v : ℂ => (v, v)) ((1 : ℂ), (1 : ℂ)) w :=
      (hasDerivAt_id w).prodMk (hasDerivAt_id w)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => (v, v)) w hd.hasFDerivAt h1
    have hval : fderiv ℂ (divDiff₂ a) (w, w) ((1 : ℂ), (1 : ℂ)) = 0 := by
      have hsplit : ((1 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) := by simp
      rw [hsplit, map_add, ← d₁_of_differentiableAt hd, ← d₂_of_differentiableAt hd,
        (h w hw).1, (h w hw).2, add_zero]
    have hcomp : (divDiff₂ a ∘ fun v : ℂ => (v, v)) = deriv a :=
      funext fun v => divDiff₂_diag a v
    rwa [hval, hcomp] at h2
  obtain ⟨α, hα⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hderiv w hw).deriv)
  exact ⟨α, hα⟩

/-- **Corollary 4.3**, equality cases. -/
theorem douglas_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : bergmanNormPow 2 p (deriv a) < ⊤) :
    bergmanNormPow 2 p (deriv a) = hardyNormPow₂ p (divDiff₂ a) ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  constructor
  · intro heq
    have hfa := analyticOnNhd_divDiff₂ ha
    have hdiag : diag₂ (divDiff₂ a) = deriv a := funext fun w => divDiff₂_diag a w
    have hHp : hardyNormPow₂ p (divDiff₂ a) < ⊤ := by rw [← heq]; exact hfin
    have heq' : bergmanNormPow 2 p (diag₂ (divDiff₂ a)) = hardyNormPow₂ p (divDiff₂ a) := by
      rw [hdiag]
      exact heq
    obtain ⟨α, hα⟩ : ∃ α : ℂ, EqOn (deriv a) (fun _ => α) unitDisc := by
      rcases (diag_bergman_eq_hardy_iff hp hfa hHp).1 heq' with
        h0 | ⟨b, hb, -, -, ℓ, hℓ, hexp, hf⟩
      · refine ⟨0, fun w hw => ?_⟩
        rw [← divDiff₂_diag]
        exact h0 (mk_mem_bidisc hw hw)
      · exact deriv_const_of_d₁_d₂_diag_eq_zero ha fun w hw => d₁_d₂_diag_eq_zero ha
          (fun z hz hne => d₁_mul_d₂_eq_zero hp ha hb hℓ hexp hf hz hne) hw
    obtain ⟨β, hβ⟩ := exists_affine_of_deriv_eq ha hα
    exact ⟨α, β, hβ⟩
  · rintro ⟨α, β, h⟩
    rw [bergmanNormPow_congr (deriv_eq_of_affine h), hardyNormPow₂_congr (divDiff₂_of_affine h),
      bergmanNormPow_const, hardyNormPow₂_const]

/-! ### The boundary form -/

/-- `a[z]` is holomorphic on the bidisc of radius `R` if `a` is holomorphic on the disc of
radius `R` (rescale: `a[z] = R⁻¹ (a(R ·))[z/R]`). -/
private theorem analyticOnNhd_divDiff₂_ball {a : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ a (ball 0 R)) : AnalyticOnNhd ℂ (divDiff₂ a) (ball 0 R) := by
  set c : ℂ := (R : ℂ) with hcdef
  have hc0 : c ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hcn : ‖c‖ = R := by rw [hcdef, Complex.norm_real, Real.norm_of_nonneg hR.le]
  set aR : ℂ → ℂ := fun w => a (c * w) with haRdef
  have haR : AnalyticOnNhd ℂ aR unitDisc := by
    intro w hw
    have hmem : c * w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, hcn]
      calc R * ‖w‖ < R * 1 := mul_lt_mul_of_pos_left hw hR
        _ = R := mul_one R
    exact (ha _ hmem).comp (analyticAt_const.mul analyticAt_id)
  have hF : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => c⁻¹ * divDiff₂ aR (c⁻¹ • z)) (ball 0 R) := by
    intro z hz
    have hmem : c⁻¹ • z ∈ bidisc := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, norm_inv, hcn, inv_mul_lt_iff₀ hR, mul_one]
      exact hz
    exact analyticAt_const.mul ((analyticOnNhd_divDiff₂ haR _ hmem).comp
      ((analyticAt_const (v := c⁻¹)).smul analyticAt_id))
  refine hF.congr isOpen_ball fun z _ => ?_
  obtain ⟨x, y⟩ := z
  simp only [Prod.smul_mk, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [divDiff₂_diag, divDiff₂_diag, haRdef, deriv_comp_mul_left, smul_eq_mul,
      mul_inv_cancel_left₀ hc0, inv_mul_cancel_left₀ hc0]
  · have hxy' : c⁻¹ * x ≠ c⁻¹ * y := fun h => hxy (mul_left_cancel₀ (inv_ne_zero hc0) h)
    rw [divDiff₂_of_ne aR (z := (c⁻¹ * x, c⁻¹ * y)) hxy', divDiff₂_of_ne a (z := (x, y)) hxy]
    simp only [haRdef, mul_inv_cancel_left₀ hc0]
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
    field_simp

/-- For `a` holomorphic near the closed disc, `‖a[z]‖^p_{H^p}` is the boundary integral of
the difference quotient (the diagonal of `𝕋²` is `m₂`-null). -/
private theorem hardyNormPow₂_divDiff₂_eq_boundary {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    hardyNormPow₂ p (divDiff₂ a) =
      ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  obtain ⟨R, hR, haR⟩ := ha
  rw [hardyNormPow₂_eq_lintegral ⟨R, hR, analyticOnNhd_divDiff₂_ball (by linarith) haR⟩ hp]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_torusMeasure₂_ne] with ζ hζ
  rw [divDiff₂_of_ne a hζ]

private theorem bergmanNormPow_two_eq (p : ℝ) (g : ℂ → ℂ) :
    bergmanNormPow 2 p g = ∫⁻ w, ‖g w‖ₑ ^ p ∂diskMeasure := by
  rw [bergmanNormPow, weightedDiskMeasure_two]

private theorem analyticOnNhd_unitDisc_of_ball {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) : AnalyticOnNhd ℂ a unitDisc := by
  obtain ⟨R, hR, haR⟩ := ha
  exact haR.mono (ball_subset_ball hR.le)

/-- **Corollary 4.3** in the paper's boundary form `(eq:boundary)`, for `a` holomorphic on a
neighbourhood of the closed disc. -/
theorem douglas_boundary {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure ≤
      ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  rw [← bergmanNormPow_two_eq, ← hardyNormPow₂_divDiff₂_eq_boundary (by linarith) ha]
  exact douglas_le hp.le (analyticOnNhd_unitDisc_of_ball ha)

/-- Equality in the boundary form holds iff `a` is affine. -/
theorem douglas_boundary_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure =
        ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  rw [← bergmanNormPow_two_eq, ← hardyNormPow₂_divDiff₂_eq_boundary (by linarith) ha]
  refine douglas_eq_iff hp (analyticOnNhd_unitDisc_of_ball ha) ?_
  obtain ⟨R, hR, haR⟩ := ha
  have hcont : ContinuousOn (deriv a) (closedBall 0 1) :=
    haR.deriv.continuousOn.mono (closedBall_subset_ball hR)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  exact bergmanNormPow_lt_top_of_bound (by linarith) fun w hw =>
    hC w (ball_subset_closedBall hw)

/-- Douglas' formula: `D*` is an isometry from `A²(𝔻)` to `H²(𝔻²)`. -/
theorem douglas_formula {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitDisc) :
    hardyNormPow₂ 2 (diagAdjoint g) = bergmanNormPow 2 2 g := by
  obtain ⟨a, ha, hag⟩ := exists_primitive hg
  rw [hardyNormPow₂_congr (diagAdjoint_eq_divDiff₂ ha hag), hardyNormPow₂_divDiff₂ ha,
    bergmanNormPow_congr hag]

/-- Douglas' formula in boundary form (paper, l. 453). -/
theorem douglas_formula_boundary {a : ℂ → ℂ} (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ (2 : ℝ) ∂torusMeasure₂ =
      ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure := by
  rw [← bergmanNormPow_two_eq, ← hardyNormPow₂_divDiff₂_eq_boundary one_le_two ha,
    hardyNormPow₂_divDiff₂ (analyticOnNhd_unitDisc_of_ball ha)]

/-! ### `D* D` is not contractive -/

private theorem norm_exp_mul_log (c : ℝ) (w : ℂ) :
    ‖exp ((c : ℂ) * log w)‖ = Real.exp (c * Real.log ‖w‖) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]

private theorem two_add_mem_slitPlane {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    2 + z.1 + z.2 ∈ slitPlane := by
  obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
  rw [mem_ball_zero_iff] at h1 h2
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have e1 := Complex.abs_re_le_norm z.1
  have e2 := Complex.abs_re_le_norm z.2
  simp only [add_re, re_ofNat]
  linarith [neg_abs_le z.1.re, neg_abs_le z.2.re]

/-- `D* D` is not contractive on `H^p` for `2 < p` (final Remark of §4). -/
theorem diagAdjoint_diag_not_contractive {p : ℝ} (hp : 2 < p) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f bidisc ∧ hardyNormPow₂ p f < ⊤ ∧
      hardyNormPow₂ p f < hardyNormPow₂ p (diagAdjoint (diag₂ f)) := by
  have hp0 : 0 < p := by linarith
  set ℓ : ℂ × ℂ → ℂ := fun z => log (2 + z.1 + z.2) with hℓdef
  set f : ℂ × ℂ → ℂ := fun z => exp (((2 / p : ℝ) : ℂ) * ℓ z) with hfdef
  have hℓ : AnalyticOnNhd ℂ ℓ bidisc := fun z hz =>
    ((analyticAt_const.add analyticAt_fst).add analyticAt_snd).clog (two_add_mem_slitPlane hz)
  have hf : AnalyticOnNhd ℂ f bidisc := fun z hz => (analyticAt_const.mul (hℓ z hz)).cexp'
  -- `f` is bounded, hence in `H^p`
  have hbound : ∀ z ∈ bidisc, ‖f z‖ ≤ Real.exp (2 / p * Real.log 4) := by
    intro z hz
    obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
    rw [mem_ball_zero_iff] at h1 h2
    have hne : 2 + z.1 + z.2 ≠ 0 := slitPlane_ne_zero (two_add_mem_slitPlane hz)
    have hle : ‖2 + z.1 + z.2‖ ≤ 4 := by
      calc ‖2 + z.1 + z.2‖ ≤ ‖(2 : ℂ)‖ + ‖z.1‖ + ‖z.2‖ := norm_add₃_le
        _ ≤ 4 := by rw [Complex.norm_ofNat]; linarith
    simp only [hfdef, hℓdef, norm_exp_mul_log]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (Real.log_le_log (norm_pos_iff.2 hne) hle) (by positivity))
  have hHp : hardyNormPow₂ p f < ⊤ := hardyNormPow₂_lt_top_of_bound hp0.le hbound
  -- `f` is extremal: `f = (a₀[z])^{2/p}` with the univalent `a₀(w) = 2w + w²`
  set a₀ : ℂ → ℂ := fun w => 2 * w + w ^ 2 with ha₀def
  have hdd₀ : ∀ z, divDiff₂ a₀ z = 2 + z.1 + z.2 := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      have hd : HasDerivAt a₀ (2 * 1 + ((2 : ℕ) : ℂ) * x ^ (2 - 1)) x :=
        ((hasDerivAt_id' x).const_mul (2 : ℂ)).add (hasDerivAt_pow 2 x)
      rw [divDiff₂_diag, hd.deriv]
      dsimp only
      push_cast
      ring
    · rw [divDiff₂_of_ne a₀ (z := (x, y)) hxy, div_eq_iff (sub_ne_zero.2 hxy), ha₀def]
      ring
  have ha₀ : AnalyticOnNhd ℂ a₀ unitDisc := fun w _ =>
    (analyticAt_const.mul analyticAt_id).add (analyticAt_id.pow 2)
  have hinj : InjOn a₀ unitDisc := by
    intro x hx y hy hxy
    have h := sub_mul_divDiff₂ a₀ (x, y)
    rw [hdd₀] at h
    simp only at h
    rw [hxy, sub_self] at h
    have hne : 2 + x + y ≠ 0 := slitPlane_ne_zero (two_add_mem_slitPlane (mk_mem_bidisc hx hy))
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)
  have hvol : volume (a₀ '' unitDisc) < ⊤ := by
    refine (measure_mono (t := ball (0 : ℂ) 3) ?_).trans_lt measure_ball_lt_top
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    calc ‖2 * w + w ^ 2‖ ≤ ‖2 * w‖ + ‖w ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖w‖ + ‖w‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_ofNat]
      _ < 3 := by nlinarith [norm_nonneg w]
  have hexp : ∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a₀ z := fun z hz => by
    rw [hdd₀, hℓdef, exp_log (slitPlane_ne_zero (two_add_mem_slitPlane hz))]
  have hext : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f :=
    (diag_bergman_eq_hardy_iff hp hf hHp).2
      (Or.inr ⟨a₀, ha₀, hinj, hvol, ℓ, hℓ, hexp, fun z _ => rfl⟩)
  -- a primitive `A` of `D f`; `A` is not affine since `D f` is not constant
  obtain ⟨A, hA, hAg⟩ := exists_primitive (analyticOnNhd_diag₂ hf)
  have hBA : bergmanNormPow 2 p (deriv A) = bergmanNormPow 2 p (diag₂ f) :=
    bergmanNormPow_congr hAg
  have hfinA : bergmanNormPow 2 p (deriv A) < ⊤ := by rw [hBA, hext]; exact hHp
  have hnaff : ¬ ∃ α β : ℂ, EqOn A (fun w => α * w + β) unitDisc := by
    rintro ⟨α, β, h⟩
    have hd := deriv_eq_of_affine h
    have hm0 : (0 : ℂ) ∈ unitDisc := mem_ball_self one_pos
    have hm1 : (1 / 2 : ℂ) ∈ unitDisc := by rw [mem_ball_zero_iff]; norm_num
    have h0 : diag₂ f 0 = diag₂ f (1 / 2) := by
      rw [← hAg hm0, ← hAg hm1, hd hm0, hd hm1]
    have hn := congrArg norm h0
    simp only [diag₂, hfdef, hℓdef, norm_exp_mul_log] at hn
    rw [Real.exp_eq_exp] at hn
    have e0 : ‖(2 : ℂ) + 0 + 0‖ = 2 := by norm_num
    have e1 : ‖(2 : ℂ) + 1 / 2 + 1 / 2‖ = 3 := by norm_num
    rw [e0, e1] at hn
    have hlog : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < 2 / p)
    linarith
  refine ⟨f, hf, hHp, ?_⟩
  calc hardyNormPow₂ p f = bergmanNormPow 2 p (deriv A) := by rw [hBA, hext]
    _ < hardyNormPow₂ p (divDiff₂ A) := lt_of_le_of_ne (douglas_le hp.le hA)
        fun h => hnaff ((douglas_eq_iff hp hA hfinA).1 h)
    _ = hardyNormPow₂ p (diagAdjoint (diag₂ f)) :=
        (hardyNormPow₂_congr (diagAdjoint_eq_divDiff₂ hA hAg)).symm

end RudinDiag
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/MainResults.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Polydisc
public import RudinDiag.Applications.Nikolskii
public import RudinDiag.Applications.Khinchin
public import RudinDiag.Applications.Douglas
public import RudinDiag.Applications.KhinchinUpper
public import RudinDiag.Applications.DouglasBoundary

/-!
# Main results, indexed by the numbering of `paper/rudinfinal.tex`

* Theorem 1.1, `(eq:mainbound)`: `diag_bergman_le_hardy` (for `2 ≤ p`);
  audit form with the norms unfolded: `thm_1_1_le`.
* Theorem 1.1, equality: `diag_bergman_eq_hardy_iff`, `ne_zero_of_diag_bergman_eq_hardy`,
  `exists_log_divDiff₂`.
* Lemma 1.2: `green_bidisc` (uniform version `green_bidisc_chain`).
* `𝒬 = 𝓛𝓛̄ = 𝓛̄𝓛`, `𝒬|f|² = |𝓛f|²`, `16𝒬u = Δ₁Δ₂(|z₁-z₂|²u)`: `Qop_eq_Lbar_L`, `Qop_normSq`,
  `sixteen_Qop_eq_lap_lap`.
* Lemma 2.1 (a), (b): `green_representation`, `green_boundary`.
* Theorem 2.2: `rudin_bidisc_le`, `rudin_bidisc_eq_iff`, `hardyNormPow₂_divDiff₂`.
* Area of `a(𝔻)` after Theorem 2.2: `volume_image_eq`, `divDiff₂_ne_zero_of_injOn`,
  `injOn_of_divDiff₂_ne_zero`.
* Lemma 2.3, `(eq:chainrule)`, `(eq:quadratic)`: `positivity_bidisc`, `Lop_regPow`, `Qop_regPow`.
* Lemma 2.4: `onevar`.
* Lemma 2.5: `rigidity_of_branches` (analytic form `rigidity`).
* `(eq:dd)` and its properties: `divDiff`, `hasSum_divDiff`, `analyticOnNhd_divDiff`,
  `divDiff_diag`, `divDiff_perm`.
* Theorem 3.1, `(eq:binom)`: `rudin_polydisc_le`, `rudin_polydisc_eq_iff`,
  `integral_norm_rpow_weightedDiskMeasure`.
* Theorem 3.2, `(eq:maindbound)`, `(eq:chain)`: `polydisc_bergman_le_hardy`,
  `polydisc_bergman_eq_hardy_iff`, `chainIntegral_full_le`.
* Lemma 3.3: `green_boundary_weighted`.
* `(eq:Lkdef)` and the `16𝒬_k` identity: `Lop_weighted_eq_paper`,
  `sixteen_Qop_weighted_eq_paper`, `sixteen_Qop_eq_lap₂_Wk`.
* Lemma 3.4: `green_bidisc_weighted`.
* Lemma 3.5: `positivity_weighted`.
* Corollary 4.1, `(eq:nikolskii)` and the trigonometric version: `nikolskii`, `nikolskii_trig`.
* Corollary 4.2: `khinchin_bounds` (both bounds, as printed); lower bound
  `khinchin_lower_bound`, `hardyNormPow_sum_gt`, `hardyNormPow_linear`; upper bound
  `khinchin_upper_bound`.
* The facts quoted in §4.2: Khinchin's inequality for Steinhaus variables
  `khinchin_inequality`, `(eq:Bpd)` `khinchinConstPow_eq`, strict monotonicity in `d`
  `strictMono_khinchinConstPow`, optimality of the constant `tendsto_khinchinConstPow`.
* `(eq:adjoint)`: `diagAdjoint`, `diagAdjoint_deriv`, `diagAdjoint_diag`.
* Corollary 4.3, `(eq:boundary)`: `douglas_radialLimit_le`, `douglas_radialLimit_eq_iff`, for
  every `a` with `a' ∈ A^p`; the boundary values are the radial limits `radialLimit`, which exist
  a.e. (`ae_tendsto_radialLimit`).
  Hardy-norm form (every holomorphic `a`): `douglas_le`, `douglas_eq_iff`,
  `bergmanNormPow_le_hardyNormPow₂_diagAdjoint`; the two forms agree by
  `hardyNormPow₂_divDiff₂_eq_radialLimit`.  For `a` holomorphic near the closed disc, with the
  values of `a` itself: `douglas_boundary`, `douglas_boundary_eq_iff`.
* Douglas' formula (`p = 2`): `douglas_formula_radialLimit` (every `a` with `a' ∈ A²`),
  `douglas_formula`, `douglas_formula_boundary`.
* Final remark of §4 (`D*D` is not contractive on `H^p`): `diagAdjoint_diag_not_contractive`.

The `example`s below check at compile time that every declaration of the table exists.

Blueprint: `blueprint/README.md`.
-/

public section

open MeasureTheory

namespace RudinDiag

/-- Theorem 1.1, inequality, with the norms written out in Mathlib terms, for auditing:
`∫_𝔻 |f(w,w)|^p dμ ≤ sup_{0<r<1} ∫_{𝕋²} |f(rz)|^p dm₂(z)`. -/
theorem thm_1_1_le {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ × ℂ) 1)) :
    ∫⁻ w, ‖f (w, w)‖ₑ ^ p ∂diskMeasure ≤
      ⨆ r ∈ Set.Ioo (0 : ℝ) 1, ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂(circleMeasure.prod circleMeasure) := by
  have h := diag_bergman_le_hardy hp hf
  rwa [bergmanNormPow, weightedDiskMeasure_two] at h

example := @diag_bergman_le_hardy
example := @diag_bergman_eq_hardy_iff
example := @ne_zero_of_diag_bergman_eq_hardy
example := @exists_log_divDiff₂
example := @green_bidisc
example := @green_bidisc_chain
example := @Qop_eq_Lbar_L
example := @Qop_normSq
example := @sixteen_Qop_eq_lap_lap
example := @green_representation
example := @green_boundary
example := @rudin_bidisc_le
example := @rudin_bidisc_eq_iff
example := @hardyNormPow₂_divDiff₂
example := @volume_image_eq
example := @divDiff₂_ne_zero_of_injOn
example := @injOn_of_divDiff₂_ne_zero
example := @positivity_bidisc
example := @Lop_regPow
example := @Qop_regPow
example := @onevar
example := @rigidity_of_branches
example := @rigidity
example := @hasSum_divDiff
example := @analyticOnNhd_divDiff
example := @divDiff_diag
example := @divDiff_perm
example := @rudin_polydisc_le
example := @rudin_polydisc_eq_iff
example := @integral_norm_rpow_weightedDiskMeasure
example := @polydisc_bergman_le_hardy
example := @polydisc_bergman_eq_hardy_iff
example := @chainIntegral_full_le
example := @green_boundary_weighted
example := @Lop_weighted_eq_paper
example := @sixteen_Qop_weighted_eq_paper
example := @sixteen_Qop_eq_lap₂_Wk
example := @green_bidisc_weighted
example := @positivity_weighted
example := @nikolskii
example := @nikolskii_trig
example := @khinchin_lower_bound
example := @hardyNormPow_sum_gt
example := @hardyNormPow_linear
example := @khinchin_upper_bound
example := @khinchin_bounds
example := @khinchin_inequality
example := @khinchinConstPow_eq
example := @strictMono_khinchinConstPow
example := @tendsto_khinchinConstPow
example := @diagAdjoint_deriv
example := @diagAdjoint_diag
example := @douglas_le
example := @douglas_eq_iff
example := @bergmanNormPow_le_hardyNormPow₂_diagAdjoint
example := @douglas_boundary
example := @douglas_boundary_eq_iff
example := @douglas_formula
example := @douglas_formula_boundary
example := @ae_tendsto_radialLimit
example := @hardyNormPow₂_divDiff₂_eq_radialLimit
example := @douglas_radialLimit_le
example := @douglas_radialLimit_eq_iff
example := @douglas_formula_radialLimit
example := @diagAdjoint_diag_not_contractive

end RudinDiag
```
<!-- /lean-source -->
