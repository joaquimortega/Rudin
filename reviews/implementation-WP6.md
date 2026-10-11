# Implementation report — WP6 (divided differences, the case `p = 2`)

Files: `RudinDiag/DividedDifference.lean` (566 lines), `RudinDiag/RudinPolydisc.lean` (781 lines),
new helper `RudinDiag/WP6/Coefficients.lean` (159 lines, imports only `RudinDiag.DividedDifference`).

## Status

* **All `sorry`s are closed** in the three files. No `admit`, `axiom`, `native_decide` or `unsafe`.
* All three files elaborate with **zero warnings** under the project options
  (`autoImplicit false`, `weak.linter.mathlibStandardSet`, the header/licence option):
  `scripts/check_file.sh <file>` reports `exit 0, 0 sorry warnings` and no other output for each.
* `lake build RudinDiag.DividedDifference RudinDiag.WP6.Coefficients` succeeds.
  `RudinPolydisc` was only checked with `lake env lean` (it imports WP4's modules).
* `#print axioms` for the declarations of `DividedDifference` and `WP6.Coefficients`:
  `[propext, Classical.choice, Quot.sound]`. `RudinPolydisc` additionally depends on the
  (fixed) statements of WP4 listed below.
* All scaffold statements are unchanged (checked textually against `HEAD`), and the order of the
  scaffold declarations is preserved.

### WP4 statements used by `RudinPolydisc`

`Basic/Measures`: instances `isProbabilityMeasure_circleMeasure`, `isProbabilityMeasure_torusMeasure`,
`isFiniteMeasure_weightedDiskMeasure`; `ae_circleMeasure_norm_eq_one`, `ae_torusMeasure_norm_eq_one`,
`ae_weightedDiskMeasure_mem`, `integral_circleMeasure`, `circleMeasure_map_mul`,
`lintegral_diskMeasure_polar`, `lintegral_weightedDiskMeasure`,
`integral_norm_pow_weightedDiskMeasure`.
`Basic/HardyBergman`: `measurable_indicator_unitDisc`, `hardyNormPow_congr`, `bergmanNormPow_congr`,
`hardyNormPow_fin_two`.
(Not used: `tendsto_bergman_dilation`, `bergmanNormPow_le_liminf`, `lintegral_le_hardyNormPow`,
torus Fubini, `analyticOnNhd_diag`.)

## Proof routes

**`DividedDifference`.**
* `completeHom_cons` by `Finset.sum_bij'` with `α ↦ (α 0, Fin.tail α)` on the sigma finset;
  `completeHom_const` from `Finset.prod_pow_eq_pow_sum` and `card_antidiagonalTuple`.
* Kernel expansion (private `hasSum_inv_prod_sub`): `HasSum (hₙ(z) w^{-(n+d)}) (∏(w-zⱼ))⁻¹` *and*
  norm-summability, by induction on `d` via `Fin.cons_self_tail`, `completeHom_cons` and
  `hasSum_sum_range_mul_of_summable_norm` / `summable_norm_sum_mul_range_of_summable_norm`
  (base case `d = 0`: `h_n = δ_{n0}`). On `|w| = ρ` the term norms are independent of `w`, so the
  domination for termwise integration is the same lemma at `w = ρ`; no `hₙ(|z|)` is needed.
* Termwise integration: `intervalIntegral.hasSum_integral_of_dominated_convergence`, template
  `hasSum_two_pi_I_cauchyPowerSeries_integral`.
* Cauchy coefficients: `DifferentiableOn.hasFPowerSeriesOnBall` + `cauchyPowerSeries_apply` +
  `HasFPowerSeriesOnBall.factorial_smul`. The same `factorial_smul` gives
  `P.coeff k = a^{(k)}(0)/k!` for any power series `P`, so
  `hasSum_divDiff_of_hasFPowerSeriesOnBall` is a one-line corollary.
* `divDiff_monomial`: Mathlib's `iteratedDeriv_fun_pow_zero` + `hasSum_ite_eq`.
* `divDiff_diag`: Taylor series (`Complex.hasSum_taylorSeries_on_ball`) of `a^{(d-1)}`
  (review m5); `binom(n+d-1,n) n! (d-1)! = (n+d-1)!`. Proved as a private lemma placed before
  `divDiff_fin_two`, which uses it on the diagonal.
* `divDiff_fin_two`: off the diagonal, `(z₀-z₁) hₙ = z₀^{n+1}-z₁^{n+1}` (`geom_sum₂_mul`) and the
  shifted Taylor series (`hasSum_nat_add_iff'`); on the diagonal, `divDiff_diag` with `d = 2`.
* `analyticOnNhd_divDiff` (all `d`): `Pₙ = a_{n+d-1} Hₙ`,
  `Hₙ = ∑_{α ∈ T_n} (mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap (proj ∘ s_α)`, where
  `s_α : Fin n → Fin d` has counts `α` (constructed with `finSigmaFinEquiv`, chosen by
  `Classical.choose` over `T_n.attach`); `‖Hₙ‖ ≤ #T_n`. Radius `≥ 1`: Cauchy estimates
  (`norm_cauchyPowerSeries_le`) for `a` on `|w| = ρ` and the *kernel lemma at `z = (r,…,r)`,
  `w = ρ`*, which gives `∑ binom(n+d-1,n) rⁿ ρ^{-n-d} < ∞` for free (no growth estimate for the
  binomials). `d = 0` is trivial (`Fin 0 → ℂ` is a subsingleton).
* `analyticOnNhd_divDiff₂` from the `d = 2` case composed with
  `(ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm` and `divDiff_fin_two` (eventual equality).
* `diagAdjoint_deriv`: FTC (`integral_eq_sub_of_hasDerivAt`) along `γ(t) = z₁ + t(z₂-z₁)`.

**`RudinPolydisc`** (the "simpler route" of 09 §7, entirely in `ℝ≥0∞`).
* `hasSum_radial`: no coefficient uniqueness needed. With `L x = x • z`,
  `HasFPowerSeriesOnBall.compContinuousLinearMap` + `factorial_smul` give
  `(f ∘ L)^{(n)}(0) = n! pₙ(z,…,z)`, and `Complex.hasSum_taylorSeries_on_ball` on a disc of radius
  `R > ‖c‖`, `R‖z‖ < 1` finishes.
* Circle Parseval (private `lintegral_circleMeasure_enorm_sq`): if `∑ bₙ xⁿ = g(x)` for
  `|x| < R`, `R > 1`, then `∫|g|² dm = ∑ |bₙ|²`. Proof: `∑|bₙ| < ∞` from convergence at
  `x₀ = (1+R)/2`; `∫ x̄^m G = b_m` and `∫ Ḡ G = ∑ b̄_m b_m` by two single-index dominated
  convergences; orthogonality from `integral_circleMeasure` and `integral_exp_mul_complex`.
* Hardy side (`lintegral_torusMeasure_dilation`, `hardyNormPow_two_eq_tsum`): rotation invariance of
  `m_d` along the diagonal (`Measure.pi_map_pi` + `circleMeasure_map_mul`, then
  `lintegral_map_equiv`, so **no measurability of `F` is needed** for the rotation step), Tonelli
  (`lintegral_lintegral_swap`; a.e.-measurability from continuity on an open neighbourhood of
  `𝕋 × 𝕋^d`), Parseval in the rotation variable, `lintegral_tsum`. Then
  `‖f‖²_{H²} = ⨆_s ∑ s^{2n} Sₙ = ∑ Sₙ` (`le_of_tendsto` on partial sums for `≥`).
* Bergman side (`bergmanNormPow_two_eq_tsum`): polar coordinates (with the indicator trick for
  measurability), radial weight pulled out, Parseval on each circle; moments from
  `integral_norm_pow_weightedDiskMeasure`. Exact: `‖D_d f‖² = ∑ |Pₙ(1)|²/binom(n+d-1,n)`.
* Per degree: monomial expansion of `ζ ↦ q(ζ,…,ζ)` (`WP6.exists_monomial_expansion`, counting
  map `i ↦ α(i)`), torus orthogonality via `integral_fintype_prod_eq_prod`, and the variance
  identity `∑|c_α - b|² = ∑|c_α|² - |∑c_α|²/N` (`WP6.sum_norm_sub_sq`).
* (⇒) of Theorem 3.1: termwise equality from `ENNReal.tsum_lt_tsum`; `|bₙ|² ≤ ‖f‖²` bounds the
  coefficients; `a := (ofScalars ℂ A).sum` with `A_{n+d-1} = bₙ`; `f = a[·]` from
  `hasSum_divDiff_of_hasFPowerSeriesOnBall` (review m10) and `hasSum_radial` at `c = 1`.
* (⇐) and `hardyNormPow_divDiff`: `Pₙ = a_{n+d-1} hₙ` everywhere by one-variable coefficient
  uniqueness (`WP6.coeff_unique`) applied to `x ↦ f(xζ)` (review M1, fix (a); the
  `analyticOnNhd_divDiff` lemma supplies analyticity of `a[·]` for `hardyNormPow_divDiff`).
* Theorem 2.2 by transport (`hardyNormPow_fin_two`, `iteratedDeriv_one`, `divDiff_fin_two`).

## Helper lemmas added

All helpers in `DividedDifference` and `RudinPolydisc` are **`private`** (so they can never clash
with declarations of the modules importing them); the helper file uses the namespace
`RudinDiag.WP6`.

* `DividedDifference` (private): `completeHom_fin_zero/one/two`, `sub_mul_completeHom_fin_two`,
  `hasSum_inv_sub`, `hasSum_inv_prod_sub`, `two_pi_I_inv_smul_circleIntegral`,
  `hasSum_circleIntegral_completeHom`, `coeff_eq_iteratedDeriv_div`, `monomialML(_apply)`,
  `norm_monomialML_le`, `exists_tuple_of_mem_antidiagonalTuple`, `completeHomML(_apply_diag)`,
  `norm_completeHomML_le`, `divDiffSeries`, `norm_iteratedDeriv_div_le`, `le_radius_divDiffSeries`,
  `hasFPowerSeriesOnBall_divDiff`, `iteratedDeriv_iteratedDeriv`, `divDiff_const`.
* `WP6/Coefficients` (public, namespace `RudinDiag.WP6`):
  `hasFPowerSeriesOnBall_ofScalars_of_hasSum`, `coeff_unique`, `countTuple`, `countTuple_mem`,
  `prod_comp_eq_prod_pow_countTuple`, `exists_monomial_expansion`, `completeHom_smul`,
  `sum_norm_sub_sq`, `norm_sum_sq_div_card_le`, `eq_mean_of_norm_sum_sq_div_card_eq`.
* `RudinPolydisc` (private): `intervalIntegral_conj_pow_mul_pow`,
  `integral_circleMeasure_conj_pow_mul_pow`, `ae_circleMeasure_mem_closedBall_one`,
  `aestronglyMeasurable_circleMeasure`, `hasSum_integral_circleMeasure`,
  `lintegral_circleMeasure_enorm_sq` (Parseval), `integral_torusMeasure_monomial`,
  `integrable_torusMeasure_of_continuous`, `integral_torusMeasure_norm_sq_sum`,
  `torusMeasure_map_diagRotation`, `lintegral_torusMeasure_diagRotation`,
  `lintegral_torusMeasure_dilation`, `hardyNormPow_two_eq_tsum`,
  `lintegral_weightedDiskMeasure_polar_radial`, `bergmanNormPow_two_eq_tsum`,
  `lintegral_enorm_pow_sq_weightedDiskMeasure`, `bergmanNormPow_two_const_mul`,
  `lintegral_torusMeasure_enorm_sq_sum`, `card_antidiagonalTuple_real`,
  `enorm_sq_mul_le_lintegral`, `eq_completeHom_of_enorm_sq_mul_eq`,
  `enorm_sq_mul_eq_of_eq_completeHom`, `bergmanNormPow_diag_eq_tsum`,
  `eq_completeHom_of_eqOn_divDiff`, `bergmanNormPow_diag_eq_of_eqOn_divDiff`,
  `analyticOnNhd_comp_fin_two`.

If another WP wants any of these (e.g. the exact formulas `‖f‖²_{H²} = ∑ₙ ∫|Pₙ|² dm_d`,
`‖D_d f‖²_{A²_d} = ∑ₙ |Pₙ(1)|²/binom(n+d-1,n)`, rotation invariance of `m_d`, circle Parseval, the
`d`-variable power series of `a[·]`), they can be made public under a namespaced name.

## Interface changes

None to statements. Non-statement changes:
* `RudinPolydisc.lean` now also imports `RudinDiag.WP6.Coefficients` (new helper file of this WP;
  the README dependency graph should get `DividedDifference --> WP6.Coefficients --> RudinPolydisc`).
* Extra `open scoped` (`NNReal ENNReal Real` in `DividedDifference`; `NNReal Real
  ComplexConjugate Nat` in `RudinPolydisc`) and expanded module docstrings.

## Problems in the blueprint

No mathematical problems. Remarks:
* 08 §2: carrying `hₙ(|z|)` along the induction (review M3) is unnecessary — on `|w| = ρ` the
  norms `|hₙ(z)| ρ^{-n-d}` do not depend on `w`, and their summability is part of the kernel
  lemma itself.
* 08 §3 / M1(a): the radius bound needs no estimate `binom(n+d-1,n) ≤ (n+1)^{d-1}`; the kernel
  lemma at `z = (r,…,r)` gives the needed summability directly.
* 09 §2.1/§2.4: `hasSum_radial` needs no uniqueness argument: `compContinuousLinearMap` and
  `factorial_smul` identify the Taylor coefficients of `x ↦ f(xz)` at `0` directly.
* 09 §7: the recommended rotation/Parseval route works as described; the Fatou/dilation lemmas of
  `Basic` are not needed for Theorems 2.2/3.1. `lintegral_diskMeasure_polar` requires
  `Measurable f` (not a.e.), handled with `measurable_indicator_unitDisc`.
* Tooling: the original `scripts/check_file.sh` ran `lake env lean` without the lakefile
  `leanOptions` (no linters, `autoImplicit` on); the current version passes them. Results obtained
  with the old script should be re-checked.
* Mathlib renames met in this checkout (useful for other WPs): `integral_finset_sum` →
  `integral_finsetSum`, `integrable_finset_sum` → `integrable_finsetSum`, `tendsto_finset_sum` →
  `tendsto_finsetSum`, `Measurable.ennreal_tsum` → `Measurable.tsum`, `ofReal_norm_eq_enorm` →
  `ofReal_norm`, `ContinuousMultilinearMap.sum_apply` → `sum_apply`, `Set.mem_setOf_eq` →
  `Set.mem_ofPred_eq`, `push_neg` → `push Not`; `iSup₂_congr` does not exist.

## New observations about the paper (for the notebook)

1. **Theorem 3.1: the defect is a squared distance (clarification/strengthening).** The variance
   identity used for the equality case gives, for every holomorphic `f` on `𝔻^d` and in `[0,∞]`,
   `‖f‖²_{H²} = ‖D_d f‖²_{A²_d} + ∑ₙ ∑_{|α|=n} |c_α − bₙ|²`, `bₙ = (∑_{|α|=n} c_α)/binom(n+d−1,n)`.
   Since `{a[·]} ∩ H² = {∑ bₙ hₙ}` and the `hₙ` are orthogonal with `‖hₙ‖² = binom(n+d−1,n)`, the
   function `Πf = ∑ bₙ hₙ` is the orthogonal projection of `f` onto the divided differences and
   `D_d Πf = D_d f`. Hence `‖f‖² − ‖D_d f‖² = ‖f − Πf‖²_{H²}`: `D_d` is a partial isometry from
   `H²(𝔻^d)` onto `A²_d` with initial space the divided differences. This is the `d`-variable
   version of the remark after `eq:adjoint` (`D*D` is the orthogonal projection onto divided
   differences, l. 456), and it gives a stability form of the equality case.
2. **Theorem 3.1 holds in `[0,∞]` for all holomorphic `f` (clarification).** Both norms are computed
   exactly: `‖f‖²_{H²} = ∑ₙ ∫|Pₙ|² dm_d` and `‖D_d f‖²_{A²_d} = ∑ₙ |Pₙ(1,…,1)|²/binom(n+d−1,n)`
   (`Pₙ` the homogeneous parts), so the inequality is a termwise comparison and needs no
   `f ∈ H²`. The displayed identity in the proof (with a subtraction) is only meaningful for
   `f ∈ H²`; the termwise form avoids `∞ − ∞`.
3. **Only one-variable analysis is needed (simplification).** The proof never uses the
   multi-index Taylor series `f = ∑_α c_α z^α` on `𝔻^d`: the `c_α` can be taken as the monomial
   coefficients of the homogeneous polynomials `Pₙ(ζ) = pₙ(ζ,…,ζ)` of the Taylor series at `0`,
   the radial expansion `f(λz) = ∑ λⁿ Pₙ(z)` is one-variable Taylor theory, and the `H²` norm is
   computed by averaging over the diagonal rotations `ζ ↦ e^{iθ}ζ` of `𝕋^d` plus one-variable
   Parseval. (Confirms review m9 and note 8, now formalized.)
4. **`eq:dd` (clarification).** The whole theory of `a[z]` (symmetry aside) follows from the
   single expansion `a[z] = ∑ₙ a_{n+d−1} hₙ(z)`, including several-variable analyticity, via the
   power series `Pₙ = a_{n+d−1} Hₙ` with `‖Hₙ‖ ≤ binom(n+d−1,n)`; the needed summability
   `∑ binom(n+d−1,n) rⁿ ρ^{−n} < ∞` (`r < ρ`) is itself the kernel expansion
   `∏(ρ − r)^{−1} = ∑ hₙ(r,…,r) ρ^{−n−d}`. The coefficients `a₀,…,a_{d−2}` play no role, so in
   the equality case `a` is determined only modulo polynomials of degree `≤ d−2`.
5. **`d = 2` from the diagonal (minor).** In the formal proof of `a[z₁,z₂] = (a(z₁)−a(z₂))/(z₁−z₂)`
   the diagonal case `z₁ = z₂` is not a limit argument: it is the case `d = 2` of
   `a[w,…,w] = a^{(d−1)}(w)/(d−1)!`, which in turn is the Taylor series of `a^{(d−1)}` compared
   termwise with `hₙ(w,…,w) = binom(n+d−1,n) wⁿ`.
