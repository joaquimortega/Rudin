# Implementation report — WP4 (foundations: measures, Hardy/Bergman norms, logarithms, area)

Files: `RudinDiag/Basic/Measures.lean` (569 lines), `RudinDiag/Basic/HardyBergman.lean` (769),
`RudinDiag/Basic/HolLog.lean` (79), `RudinDiag/Basic/Area.lean` (168). `Defs.lean` is untouched.
No helper files were needed (`RudinDiag/WP4/` was not created).

## Status

**All 48 `sorry`s in the four files are closed** (Measures 25, HardyBergman 18, HolLog 1, Area 4). No `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `set_option` or `nolint` remains.

Checks:
* `lake build RudinDiag.Basic.Measures RudinDiag.Basic.HardyBergman RudinDiag.Basic.HolLog
  RudinDiag.Basic.Area`: succeeds with no warnings.
* Each file was also elaborated with the lakefile options passed by hand, with `-DwarningAsError=true`
  added (Mathlib standard linter set, header license, no auto-implicits). Every file exits 0. The updated
  `scripts/check_file.sh` reports 0 warnings for all four.
* `#print axioms` was run on all 96 declarations of the four files (scaffold and helpers). Each uses only
  `propext`, `Classical.choice` and `Quot.sound`.
* No scaffold statement changed type. A script compared every scaffold declaration's text with `HEAD`.
  The only difference is the binder rename described under "Interface changes".

## Proof routes (one line each)

* **Probability, supports, positivity.** These are direct, apart from `μ_k`, which is the case `s = 0` of eq:binom.
  * The diagonal of `𝕋²` is null because `m` has no atoms (`circleMap` is injective on `(0, 2π]`).
  * Positivity of `m` on open sets uses the base point `arg z − π`, so that `arg z` is interior to the window.
* **`circleMeasure_map_mul`.** Rotation becomes `θ ↦ θ + arg c`. Translation invariance of Lebesgue measure
  and `setLIntegral_Ioc_circleMap` (via `AddCircle.lintegral_preimage`) finish the proof.
* **Polar formula.** `Complex.lintegral_comp_polarCoord_symm`, Tonelli on `Ioi 0 ×ˢ Ioo (−π) π`, the split
  `Ioi 0 = Ioo 0 1 ∪ Ici 1`, and `Ioo (−π) π =ᵐ Ioc (−π) π` with the base-point lemma.
* **eq:binom.** Polar formula, then `lintegral_image_eq_lintegral_abs_deriv_mul` for `t = r²`, as review M4
  suggests. The Beta integral comes from **`ProbabilityTheory.lintegral_betaPDF_eq_one`**, Mathlib's
  normalisation of the Beta distribution, which is already in `ℝ≥0∞` form for all `α, β > 0`. This is shorter
  than going through `Complex.betaIntegral`. Last step: `Γ(d) = (d−1)Γ(d−1)`.
  * The Bochner form follows via `integral_eq_lintegral_of_nonneg_ae`. `w ≠ 0` a.e. because `μ_d ≪ Lebesgue`.
  * The case `s = n` uses `Nat.choose_mul_factorial_mul_factorial`.
* **Dilation bound.** As in review minor 6: indicator, then `lintegral_comp_ofReal_mul`, then the pointwise
  weight comparison `W_k(v/r) ≤ W_k(v)`.
* **Fatou.** This uses `(𝔻.indicator g)(r w)`, which is measurable for every `r` (review M3).
  `tendsto_bergman_dilation` then follows from `tendsto_of_le_liminf_of_limsup_le`.
* **Poisson majorization.** Mathlib's `DiffContOnCl.circleAverage_poissonKernel_smul` is applied to
  `G(v) = g(tv)` at `w/t`.
  * On `𝕋`, `poissonKernel 0 w' ζ = poisson w' ζ`.
  * `‖∫‖ₑ ≤ ∫⁻‖·‖ₑ`.
  * Jensen is `eLpNorm_le_eLpNorm_of_exponent_le` (exponents `1 ≤ p`) for the probability measure
    `m.withDensity (P(w',·))`. This needs no case split at `p = 1`.
* **Circle means.** Majorize pointwise, swap with Tonelli, then use `∫_𝕋 P(ρξ, ζ) dm(ξ) = 1` for `ζ ∈ 𝕋`,
  which follows from the symmetry `|ζ − ρξ| = |ξ − ρζ|`.
* **Torus means.** Induction on `d` with `lintegral_torusMeasure_succ`. Each step does two things:
  * applies `circle_mean_mono` in the first variable;
  * swaps, then applies the induction hypothesis to `z ↦ f (Fin.cons (t₀ w) z)`, then swaps back.

  The joint a.e.-measurability on `𝕋^n × 𝕋` comes from continuity on an open set of full measure.
* **`torus₂_mean_mono`, `hardyNormPow₂_eq_lintegral`, `eqOn_zero_of_hardyNormPow₂_eq_zero`.** These are
  deduced from the `Fin d` versions with `d = 2`, using `measurePreserving_finTwoArrow` and
  `hardyNormPow_fin_two`. No separate `ℂ × ℂ` argument is needed.
* **`hardyNormPow_eq_lintegral`.**
  * `≤`: `torus_mean_mono` with radii `r ≤ 1 < R`.
  * `≥`: Fatou along the sequence `r_n = 1 − 1/(n+2)`, as in review M3, option 2.
* **`eqOn_zero_of_hardyNormPow_eq_zero`.** This follows the route of review M6:
  1. The integrand vanishes a.e. at radius `r`.
  2. `torus_mean_mono` with `p = 1` and radii `s_j = |z_j| ≤ r`.
  3. The set `{ζ : f(s∘ζ) ≠ 0}` is open, so `torusMeasure_pos_of_isOpen` makes it empty.
  4. Hence `z = s∘ζ₀` with `ζ₀_j = z_j/|z_j|`, or `1` when `z_j = 0`.
* **`exists_analytic_log`.**
  * Convexity gives contractibility, hence simple connectedness, hence a continuous log by
    `Complex.exists_continuousOn_eqOn_exp_comp`.
  * The log is analytic by the local `2π` argument of review note 8.
* **`volume_image_eq`.** `lintegral_abs_det_fderiv_eq_addHaar_image` with `f' = a' • 1`, together with
  `det (c • 1) = |c|²`.
* **`deriv_ne_zero_of_injOn`.** See observation 4 below.

## Helper lemmas added

All are `private`, except one new **public instance**:
`nullSingletonClass_circleMeasure : NullSingletonClass circleMeasure`. `m` has no atoms; `NoAtoms` is
deprecated in this Mathlib.

I made the helpers private on purpose. Other WPs define helpers with the same names in sub-namespaces:
* `WP2.measurable_poisson_right`;
* `WP2.aestronglyMeasurable_circleMeasure_of_continuousOn`, which has a different signature;
* `WP3.measurable_poisson`;
* `WP8.aemeasurable_of_continuousOn_of_ae`, which has a different argument order.

Public top-level versions would take precedence over those after an `open WPx` inside `namespace RudinDiag`.

* `Measures.lean`:
  * `polarCoord_symm_eq_mul_circleMap`;
  * `lintegral_beta`: `∫⁻_{(0,1)} t^s (1−t)^n = Γ(s+1)Γ(n+1)/Γ(s+n+2)`.
* `HardyBergman.lean`:
  * dilation and Fatou: `diskWeight_inv_mul_le`, `ofReal_mul_mem_unitDisc`, `eventually_mem_Ioo_nhdsLT_one`,
    `abs_le_one_of_mem_Ioo`;
  * Poisson kernel: `aestronglyMeasurable_circleMeasure_of_continuousOn`, `poissonKernel_zero_eq_poisson`,
    `poisson_nonneg`, `measurable_poisson`, `measurable_poisson_right`, `continuousOn_poissonKernel_zero`,
    `integral_poisson_circleMeasure` and `lintegral_poisson_circleMeasure` (`∫_𝕋 P(w,·) dm = 1`);
  * circle means: `poisson_ofReal_mul_comm` (the symmetry on `𝕋 × 𝕋`), `lintegral_poisson_dilation_eq_one`,
    `continuousOn_comp_ofReal_mul`, `isOpen_setOf_mul_norm_lt`, `aemeasurable_circle_dilation`;
  * torus means: `aemeasurable_of_continuousOn_of_ae`, `norm_finCons_lt`, `analyticAt_finCons_left`,
    `analyticAt_finCons_right`, `norm_ofReal_mul_lt_of_torus`, `aemeasurable_torus_dilation`,
    `ofReal_mul_finCons`;
  * transport between `ℂ × ℂ` and `Fin 2 → ℂ`: `lintegral_torusMeasure₂_eq`, `analyticOnNhd_comp_finTwo`,
    `smul_eq_ofReal_mul_pi`.
* `HolLog.lean`: `analyticAt_of_continuousAt_exp_eq`, the local step.
* `Area.lean`:
  * `det_smul_one`;
  * `exists_analyticAt_pow_eq`: a local analytic `m`-th root of a function that does not vanish at the point.

## Interface changes

1. **`bergmanNormPow_le_liminf`: the binder `hp` is renamed to `_hp`.** The type is unchanged and both
   downstream call sites (`Polydisc.lean`, `MainBidisc.lean`) pass it positionally.
   * Reason: `0 < p` is genuinely unused, because Fatou holds for every real `p` (review minor 1). The
     unused-variables linter flags it, and `_hp` is the fix the linter suggests.
   * Alternative: drop the hypothesis altogether (review §5.8). That would require editing callers.
2. **Declaration order and `open`s.** No statement changed; these edits only satisfy dependencies inside
   the files.
   * `Measures.lean`:
     * `isProbabilityMeasure_weightedDiskMeasure` and `isProbabilityMeasure_chainMeasure` now come after
       eq:binom, because `μ_k(ℂ) = 1` is the case `s = 0`;
     * the three positivity lemmas now come after `lintegral_circleMeasure`.
   * `HardyBergman.lean`:
     * `hardyNormPow_fin_two` now comes before `torus₂_mean_mono`;
     * the `ℂ × ℂ` versions of the Hardy-norm and vanishing lemmas now come after the `Fin d` versions.
   * `HolLog.lean` gained `open scoped Real`.
   * `Area.lean` gained `open Filter Topology`.
   * `Area.lean` still imports only `Defs`. `μ₂ = μ` is re-proved inline (3 lines), so the import graph is
     unchanged.
3. **New public instance** `NullSingletonClass circleMeasure`, described above.

## Problems in the blueprint (01-basic) and reviews

* **Deprecated or renamed Mathlib API in this Mathlib version:**
  * `NoAtoms` → `NullSingletonClass`;
  * `ofReal_norm_eq_enorm` → `ofReal_norm`;
  * `ENNReal.tendsto_inv_iff` → `tendsto_inv_iff`;
  * `eLpNorm_eq_lintegral_rpow_enorm` → `eLpNorm_eq_lintegral_rpow_enorm_toReal`;
  * `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`;
  * `iSup₂_congr` does not exist; use `iSup_congr` twice;
  * `measure_prod_null` is `Measure.measure_prod_null`.
* **§3.4:** the review suggests `Complex.betaIntegral_convergent` together with
  `ofReal_integral_eq_lintegral_ofReal`. That is unnecessary, because `ProbabilityTheory.lintegral_betaPDF_eq_one`
  is the `ℝ≥0∞` Beta identity directly.
* **§3.8:** the Poisson total mass needs no separate computation.
  * The Poisson formula applied to `f ≡ 1` gives `∫_𝕋 P(w,·) dm = 1`.
  * Integrability follows from `Integrable.of_integral_ne_zero`, because a Bochner integral equal to 1
    cannot be the junk value.
* **§3.13:** the review's caveat holds: `v₁` and `v₂` must lie in the neighbourhood where `a − a(w₀) = k^m`. The
  inverse function theorem (`HasStrictDerivAt.map_nhds_eq`) replaces the open mapping theorem.
* **Elaboration pitfalls** (not mathematical):
  * Unifying `Measurable ρ` against a composite with `poisson` unfolded `poisson` and hit the heartbeat limit.
    A separate measurability lemma avoids this.
  * `AnalyticAt.comp` with `Fin.cons` and `(w, w)` needs the inner function given explicitly, because
    higher-order unification picks `Prod.mk w`.
  * `HasDerivAt.mul` is stated in `Pi` form; `HasDerivAt.fun_mul` is the lambda version.

## New observations about the paper (for the notebook)

1. **`‖f‖_{H^p} = 0 ⇒ f ≡ 0` and `‖f‖^p_{H^p} = ∫_{𝕋²}|f|^p` on the bidisc reduce to the polydisc case `d = 2`
   (Formalization/Simplification, complements N10 and the review's M6).** The map `z ↦ (z₀, z₁)` from
   `Fin 2 → ℂ` to `ℂ × ℂ` preserves `m_2` and the sup norm, so the bidisc statements of §1 are literally the
   `d = 2` statements of §3. Only one proof of each is needed. `torus₂_mean_mono` is likewise a corollary
   of `torus_mean_mono`.
2. **Poisson normalisation (Formalization).**
   * `∫_𝕋 P(w,ζ) dm(ζ) = 1` follows from the Poisson formula for `f ≡ 1`.
   * The identity `∫_𝕋 P(ρξ,ζ) dm(ξ) = 1` for `ζ ∈ 𝕋`, used for monotone means, follows from the symmetry
     `|ζ − ρξ| = |ξ − ρζ|` on `𝕋 × 𝕋`.

   So subharmonicity of `|g|^p` (`p ≥ 1`) costs one application of Mathlib's Poisson formula plus
   Jensen. Jensen is `‖·‖_{L¹(ν)} ≤ ‖·‖_{L^p(ν)}` for the probability measure `ν = P dm`; this treats
   `p = 1` and `p > 1` uniformly, whereas Hölder with `p'` would need `p > 1`.
3. **eq:binom for all `s > −1` is free (Clarification, complements N38).** After `t = r²` (with
   `lintegral_image_eq_lintegral_abs_deriv_mul`, which allows the singular `t^s`), `(eq:binom)` is exactly the
   normalisation of the Beta`(s+1, d−1)` distribution. Mathlib has that normalisation in `ℝ≥0∞` form. This
   is also the cleanest way to get `μ_d(𝔻) = 1` (case `s = 0`).
4. **`a` univalent ⇒ `a' ≠ 0` (Clarification of N11, "the paper uses implicitly").** Suppose `a'(w₀) = 0`.
   * Write `a − a(w₀) = (w − w₀)^m G` with `G(w₀) ≠ 0`. Then `m ≥ 2`: `m = 0` is impossible, and `m = 1`
     would give `a'(w₀) = G(w₀)`.
   * Take the local root `h = G(w₀)^{1/m}·(G/G(w₀))^{1/m}`, using the principal branch at a point mapping
     to `1`. Then `a − a(w₀) = k^m` with `k = (w − w₀)h` and `k'(w₀) ≠ 0`.
   * By the inverse function theorem, `k` maps every neighbourhood of `w₀` onto a neighbourhood of `0`.
     The two preimages of `ε` and `εe^{2πi/m}` are distinct and have the same `a`-value.

   The open mapping theorem is not needed. The same argument shows that `a[z₁,z₂]` is zero-free on `𝔻²`,
   and conversely (`injOn_of_divDiff₂_ne_zero`).
5. **Fatou's lemma in `r` needs no positivity of `p` (Clarification).** `x ↦ x^p` is continuous on `[0,∞]` for
   every real `p` (`ENNReal.continuous_rpow_const`). The scaffold hypothesis `0 < p` of `bergmanNormPow_le_liminf`
   is therefore unused (now `_hp`).
6. **Hardy norm as a boundary integral (Formalization, complements N18 and N40).** For `f` holomorphic near the
   closed polydisc:
   * `sup_r ∫|f_r|^p ≤ ∫|f|^p` uses monotone means with radii `r ≤ 1 < R`;
   * the reverse inequality uses only Fatou along a sequence `r_n ↑ 1`, with the integrands measurable for
     every `n` because `r_n < 1 < R`.

   This is the only place where monotonicity enters the `H^p` side, besides the vanishing lemma (p = 1).
