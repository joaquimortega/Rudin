# Implementation report — WP3 (bidisc Green formulas and the defect: modules 06, 10)

Files: `RudinDiag/GreenBidisc.lean` (419 lines), `RudinDiag/Defect.lean` (430 lines).
No helper files were created under `RudinDiag/WP3/`. All helpers live in the namespace
`RudinDiag.WP3` inside the two files.

## Status

All five `sorry`s are closed. No scaffold statement was changed.

| Declaration | Status |
| --- | --- |
| `green_bidisc_chain` (uniform Lemmas 1.2/3.4, `k ≥ 2`) | proved |
| `green_bidisc` (Lemma 1.2) | proved |
| `green_bidisc_weighted` (Lemma 3.4) | proved |
| `step_le` | proved |
| `defect_lower_bound` | proved |

`#print axioms` for all five gives `propext, sorryAx, Classical.choice, Quot.sound`. The
`sorryAx` comes only from upstream lemmas that are still `sorry` in their own files (list
below). Once those are proved, all five should be axiom-clean.

### Checks

* `scripts/check_file.sh RudinDiag/GreenBidisc.lean`: exit 0, no output, no warnings.
* `RudinDiag/Defect.lean` **cannot be checked with `scripts/check_file.sh` yet.** The shared
  `.lake/build/.../GreenBidisc.olean` is still the scaffold version, which lacks the new
  `WP3` helpers. Running `lake build RudinDiag.GreenBidisc` is not allowed for this WP, because
  its imports belong to WP1, WP2 and WP4. I worked around this without touching any shared build
  artifact:
  * I set up a private olean directory in my scratchpad. It symlinks every shared `RudinDiag`
    `.olean` except `GreenBidisc.olean`, which I compiled there from the current source with
    `lake env lean -o`.
  * I checked `Defect.lean` with that directory prepended to `LEAN_PATH`.
  * Options: the lakefile's options (`mathlibStandardSet`, the header license,
    `autoImplicit=false`), plus `-DwarningAsError=true`.

  Result: exit 0, no warnings, for both files. I also confirmed that the linters really run in
  this setup: an injected 101-character line was reported.
* **Integrator:** rebuild `GreenBidisc` before `Defect`. A normal `lake build` does this.
* Neither file contains `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `set_option` or
  `nolint`.

### External statements used (still `sorry` in their own files at the time of writing)

* `GreenDisc` (WP2): `integral_poisson`, `green_boundary_chain`, `green_representation`,
  `integrable_greenFn`, `integral_greenFn`, `integrable_greenFn_prod`. Also `poisson_pos` and
  `greenFn_nonpos`, which are already proved.
* `Operators` (WP1): `lap₁_normPow_mul_eq`, `Wk_diag`, `sixteen_Qop_eq_lap₂_Wk`,
  `contDiffAt_Wk`, `continuousAt_Qop`. The definitions `lap₁`, `lap₂` and `Wk` are unfolded by
  `rfl`.
* `Positivity` (WP1): `contDiffOn_regPow`, `contDiffAt_regPow`, `Qop_regPow_nonneg`,
  `tendsto_Qop_regPow`, `hqc_neg_one_one`.
* `Basic.Measures` (WP4): `ae_circleMeasure_norm_eq_one`, `ae_weightedDiskMeasure_mem`,
  `ae_diskMeasure_mem`, `chainMeasure_one`, `chainMeasure_of_two_le`, `weightedDiskMeasure_two`,
  and the finite/probability-measure instances (all already proved). The splitting lemmas
  `lintegral_torusMeasure*` are **not** used, so review M2 (10–12) does not affect WP3.

## Helper lemmas added (namespace `RudinDiag.WP3`, public so that `Defect` can reuse them)

### `GreenBidisc.lean`

**Support and measurability.** Every measure lives on the closed unit (bi)disc, and every
function used is continuous on `ball 0 R` with `R > 1`. The following lemmas package this:
* `ae_circleMeasure_norm_le`, `ae_weightedDiskMeasure_norm_le`, `ae_diskMeasure_norm_le`,
  `ae_chainMeasure_norm_le` give `‖w‖ ≤ 1` a.e.;
* `ae_prod_norm_le` and `ae_prod_mem_ball` lift this to product measures;
* `ae_mem_ball`, `mem_ball_of_norm_le` and `mk_mem_ball` handle ball membership;
* `aestronglyMeasurable_of_continuousOn`: continuous on an open set of full measure implies
  a.e.-strongly measurable. `aestronglyMeasurable_prod` is its product-measure version.
* `exists_bound_of_continuousOn`: a function continuous on `ball 0 R`, `R > 1`, is bounded on
  the closed bidisc;
* `integrable_prod_of_continuousOn` and `integrable_of_continuousOn`: bounded and measurable on
  a finite measure;
* `continuousOn_slice₁`, `continuousOn_slice₂`, `continuousOn_diag`;
* `measurable_greenFn` and `measurable_poisson`, both by `fun_prop`.

**Change of weight.** `diskWeight_nonneg` and `integral_weightedDiskMeasure_eq`, which gives
`∫ f dμ_k = ∫ w_k f dμ` (via `integral_withDensity_eq_integral_toReal_smul`).

**Steps 1–2.**
* `poisson_pow_mul_norm_pow`: `P^{k-1}|w-ζ|^{2k-4} = (1-|w|²)^{k-2} P`, with natural exponents
  only.
* `green_boundary_integrand_eq`: the pointwise integrand identity, through
  `lap₁_normPow_mul_eq`.
* `inner_integral_eq`:
  `∫ u(w,ζ) dν_{k-1} = (4(k-1)²)⁻¹ ∫ P(w,ζ) W_k u(w,ζ) dμ_k(w)` for `‖ζ‖ = 1`.

**Step 3.** `integrable_poisson_mul` shows that `P · W` is integrable for `μ_k ⊗ m`. It uses
`integrable_prod_iff` with `z₁` outside, plus `∫_𝕋 P(z₁,·) dm = 1`. Integrability of
`P(z₁,·)` itself comes from `Integrable.of_integral_ne_zero`.

**Step 4.** `poisson_Wk_integral_eq` is `green_representation` applied to `W_k u(z₁,·)`.

**Step 5.** `integrable_integral_greenFn_mul` bounds the Green term:
`|∫ G(z₁,·) Q(z₁,·) dμ| ≤ ‖Q‖_∞ (1-|z₁|²)/2`, using `integral_greenFn`.

**Small facts.** `natCast_sub_one_ne_zero` and `contDiffAt_of_mem_ball`.

### `Defect.lean`

* **The sequence `ε_n`:** `epsSeq n = 1/(n+1)`, with `epsSeq_pos`, `epsSeq_le_one`,
  `tendsto_epsSeq_zero` and `tendsto_epsSeq` (to `𝓝[>] 0`).
* **Real-variable facts:**
  * `sq_rpow_half`: `(t²)^{p/2} = t^p`;
  * `tendsto_rpow_epsSeq`;
  * `rpow_epsSeq_le`, the uniform bound `(M²+1)^{p/2}`;
  * `continuous_rpow_add`.
* **Generic, for any finite measure and bounded a.e.-measurable `h`:**
  * `tendsto_integral_rpow_epsSeq`: dominated convergence for `∫(|h|²+ε_n)^{p/2}`;
  * `integrable_norm_rpow`;
  * `lintegral_enorm_rpow_eq`: `∫⁻ |h|^p = ofReal ∫ |h|^p`.
* **Measurability:**
  * `mapsTo_swap_ball` and `continuousOn_comp_swap`;
  * `aestronglyMeasurable_integral_slice`: `ζ ↦ ∫ f(w,ζ) dν`, through
    `AEStronglyMeasurable.integral_prod_right'`;
  * `ae_bidisc` and `mem_ball_of_mem_unitDisc`.
* **The operator `𝒬` on `u_ε`:** `Qop_regPow_eq_re` says that `𝒬_{c₁,c₂} u_ε` is a
  nonnegative real. It is read off `Qop_regPow_nonneg` through `Complex.nonneg_iff`.
  `continuousOn_Qop_regPow` gives continuity.
* **The identities for fixed `ε`:**
  * `step_le_eps`: the inequality at level `ε`, obtained from `green_bidisc_chain` for
    `u_ε` in real form;
  * `defect_eq_eps`: `B_ε = A_ε + 2 ∬(-G) 𝒬u_ε`, from `green_bidisc`;
  * `defect_le_liminf`: the pointwise Fatou bound `q²(-G)Φ_g ≤ liminf (-G)𝒬u_{ε_n}`, with
    the two cases `g = 0` and `g ≠ 0` (`tendsto_Qop_regPow`).

## Interface changes

None.

## Problems in the blueprint

1. **10 §3, "Fatou along `𝓝[>] 0`".** `lintegral_liminf_le'` needs `AEMeasurable (f i)` for
   **every** index `i` of the filter. Along `𝓝[>] 0` (indexed by `ℝ`) that includes `ε ≤ 0`,
   where `regPow` is not smooth and `𝒬` is a junk value of unclear measurability. I used the
   sequence `ε_n = 1/(n+1)` instead, together with `tendsto_epsSeq`. The pointwise limit along
   the sequence follows from `tendsto_Qop_regPow` by composition. Dominated convergence was
   handled the same way, with `tendsto_integral_of_dominated_convergence` on `atTop`.
2. **06 Step 5 cites `integrable_greenFn_prod` and `μ_k ≤ (k-1)μ`.** Neither is needed for
   `green_bidisc_chain`. For each `z₁ ∈ 𝔻`, `integrable_greenFn` and `integral_greenFn` give
   `|∫ G(z₁,·)𝒬_k u dμ| ≤ ‖𝒬_k u‖_∞ (1-|z₁|²)/2`. Measurability comes from
   `integral_prod_right'`. This avoids comparing `μ_k ⊗ μ` with `μ ⊗ μ` altogether.
   `integrable_greenFn_prod` is used only in `green_bidisc` (`k = 2`), to turn the iterated
   integral into the `μ ⊗ μ` integral, and in `defect_lower_bound`.
3. **06 Step 3.** The integrability of `P W` on `μ_k ⊗ m` needs only `integral_poisson`
   (`∫_𝕋 P(z₁,·) dm = 1`), taken with `z₁` outside. The disc-side Poisson facts
   `integrable_poisson_left` and `integral_poisson_left` (05 helpers) are not needed by
   module 06.
4. **06 Step 2.** The blueprint now says `lap₁_normPow_mul_eq`; that is what was used, so the
   case split `Wk_two_eq` / `Wk_eq_paper` never arises.
5. **The constant.** The constant `2/(k-1)²` and the measure placement (`μ` inner, `μ_k`
   outer) came out of the formal computation exactly as stated. The final algebra is
   `(4(k-1)²)⁻¹(4(k-1)²A − 8B) = A − 2B/(k-1)²`.

## New observations about the paper (for the notebook)

* **Clarification — realness of the Green term (Lemmas 1.2 and 3.4, proof of Thm 1.1).**
  * The inequality "`∫∫ G 𝒬u_ε ≤ 0`" presupposes that `𝒬_k u` is real. This holds for every
    real `C⁴` function `u`, not only for `u_ε`: `16𝒬_k u = Δ₂ W_k u` and
    `W_k u = |δ|^{4-2k} Δ₁(|δ|^{2k-2}u)` are real when `u` is real.
  * In the formalization, realness of `𝒬_k u_ε` is read off Lemma 2.3/3.5 directly, since
    `0 ≤ z` in `ℂ` means `z` is real and nonnegative.
  * One sentence in the paper ("`𝒬_k u` is real for real `u`") would make the sign argument
    self-contained.
* **Simplification — Fubini in the proof of Lemma 1.2 / 3.4 ("followed by Fubini's
  theorem", l. 139).**
  * With `z₁` outside, absolute integrability of `P(z₁,ζ) W_k u(z₁,ζ)` on `𝔻 × 𝕋` follows from
    `|P W_k u| ≤ ‖W_k u‖_∞ P` and `∫_𝕋 P(z₁,ζ) dm(ζ) = 1` for each `z₁`.
  * No estimate of `P(·,ζ)` over the disc is needed. This sharpens N-new-3, first two bullets.
* **Simplification — absolute convergence of the Green term in Lemma 3.4.**
  * The iterated integral `∫_𝔻∫_𝔻 G 𝒬_k u dμ(z₂) dμ_k(z₁)` converges absolutely because
    `∫_𝔻 |G(z₁,·)| dμ = (1-|z₁|²)/2 ≤ 1/2`.
  * No product-measure integrability of `G` against `μ_k ⊗ μ` is needed.
  * For `k = 2`, `G ∈ L¹(μ⊗μ)` is needed only to identify the iterated integral with the
    double integral of Lemma 1.2.
* **Clarification — the first Fatou application (proof of Thm 1.1, l. 236–238).**
  * Lemma 1.2 for `u_ε` gives `2T_ε = ∫_{𝕋²}u_ε − ∫_𝔻 Du_ε dμ` exactly, with
    `T_ε = ∬(-G)𝒬u_ε ≥ 0`.
  * By dominated convergence on the right, `T_ε` therefore **converges**, to
    `(∫_{𝕋²}|g|^p − ∫|Dg|^p)/2`. The "liminf" in Fatou's lemma is a genuine limit.
  * Fatou is still the natural tool for the integrand. At `x = |g|² = 0` the coefficients
    `B_ε`, `C_ε` of `(eq:quadratic)` are of order `ε^{q-2}`. So for `p < 4`, `𝒬u_ε` is not
    bounded uniformly in `ε` near the zero set of `g`, and dominated convergence would need an
    extra integrability estimate there.
  * As a by-product, the inequality `∫|Dg|^p dμ ≤ ∫_{𝕋²}|g|^p` holds already for every
    `ε > 0` before the limit, which is how `step_le` is proved.
* **Formalization — measurability.**
  * All integrands (`u`, `W_k u`, `𝒬_k u`, `|g|^p`, slices) are only continuous on
    `ball 0 R`.
  * One uniform device suffices: every measure in play (`m`, `μ`, `μ_k`, `ν_k`, `m₂` and
    their products) is concentrated on the closed unit (bi)disc ⊂ `ball 0 R`. So
    "continuous on `ball 0 R`" gives both a.e.-strong measurability and a.e. boundedness.
  * The iterated integrals in `step_le` are measurable in the outer variable by
    `AEStronglyMeasurable.integral_prod_right'`. No splitting lemma from `Basic.Measures` is
    needed.
