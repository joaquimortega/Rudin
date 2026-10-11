# Implementation report — WP2 (Green's formulas on the disc: Lemmas 2.1 and 3.3)

Files (all new except the first):

| File | Lines | Content |
| --- | --- | --- |
| `RudinDiag/GreenDisc.lean` | 1080 | scaffold; measure glue; Wirtinger computations of Laplacians; final assembly |
| `RudinDiag/WP2/LemmaG.lean` | 382 | polar coordinates; Lemma G (Green's second identity on centred discs) |
| `RudinDiag/WP2/Mollifier.lean` | 139 | the approximate identity `2η/(|v-w|²+η)²` |
| `RudinDiag/WP2/Kernels.lean` | 217 | circle means of `P(·,ζ)`, `P(w,·)`, `G(w,·)`; `∫₀¹ 2r log max(r,a) dr` |
| `RudinDiag/WP2/Radial.lean` | 428 | radial derivatives of `|v-b|²`, `P(·,ζ)`, `K_η`; estimates on `|v| = ρ` |
| `RudinDiag/WP2/Boundary.lean` | 477 | boundary terms of Lemma G for `P^m`, `|v-ζ|^{2m}φ`; limits `ρ → 1⁻`; exhaustion |

The helper files import only Mathlib, `RudinDiag.Basic.Defs` and each other. Everything that needs
`Measures` or `Wirtinger` is in `GreenDisc.lean`. The split was needed because the material is
about 2700 lines.

## Status

**All 14 `sorry`s of `GreenDisc.lean` are closed.** No `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `set_option` or `nolint` occurs in any WP2 file.

Checks:
* `scripts/check_file.sh` on each of the six files reports 0 warnings.
* Each file was also elaborated with the lakefile options plus `-DwarningAsError=true`. All exit 0
  with empty output.
* `lake build RudinDiag.WP2.LemmaG RudinDiag.WP2.Mollifier RudinDiag.WP2.Kernels
  RudinDiag.WP2.Radial RudinDiag.WP2.Boundary` succeeds. `GreenDisc` itself was only checked with
  `lake env lean`, as the rules require; it takes about 9 s.
* `#print axioms` was run on all 206 declarations of the six files. Each uses only `propext`,
  `Classical.choice` and `Quot.sound`. No `sorryAx` appears, because the current `Measures` and
  `Wirtinger` oleans already contain the WP4/WP1 proofs.
* A script compared the header of each of the 20 scaffold declarations with the original scaffold.
  None changed. Declaration order is unchanged too.

## Proof routes

* **Lemma G** (`integral_ball_green_second`) follows the review, minor 1–2.
  * Polar coordinates on `(0,ρ) × (-π,π)`.
  * The integrand `r(AΔB − BΔA)(re^{iθ})` is split as `∂ᵣh + ∂_θ g`, with
    `h = r(A·DB(z)e − B·DA(z)e)` and `g = A·DB(z)(ie) − B·DA(z)(ie)`. There is no `1/r` term.
  * The splitting uses `ΔF(z) = D²F(z)(e,e) + D²F(z)(ie,ie)`, proved by bilinearity
    (`laplacian_eq_rotated`).
  * Fubini (`integral_prod`, `integral_prod_symm`) gives each order of integration. Then FTC in `r`
    (`h(0,θ) = 0`), FTC in `θ` (`g` is `2π`-periodic), and the shift `(-π,π) → (0,2π)`.
  * Integrability comes from continuity on the compact rectangle.
* **Approximate identity.** `tendsto_integral_comp_smul_smul_of_integrable'` with the profile
  `φ₀(t) = π⁻¹(1+|t|²)⁻²` and `g = 𝟙_𝔻 · 2πψ`. The identity `∫ φ₀ = 1` uses `integral_fun_norm_addHaar`
  and `∫₀^∞ y(1+y²)⁻² dy = ½`.
* **Kernel facts.**
  * `integral_poisson`: the harmonic Poisson formula with `f ≡ 1`.
  * `circleAverage_poisson_left`: the mean-value property, since `P(·,ζ) = Re((ζ+v)/(ζ−v))`.
  * `integrable_poisson_left` and `integral_poisson_left`: a lintegral polar formula
    `∫⁻ ofReal g dμ = ∫⁻_{(0,1)} ofReal(2r ⨍_{|v|=r} g)`
    (`lintegral_diskMeasure_ofReal`, from WP4's `lintegral_diskMeasure_polar`).
  * `integrable_greenFn` and `integral_greenFn` are proved **directly**, as in review M1, option 1:
    * `⨍_{|v|=r} G(w,v) = log max(r,|w|)`, from `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`,
      the mean-value property for `log|1−w̄v|`, and a codiscrete congruence off `v = w`;
    * `∫₀¹ 2r log max(r,a) dr = (a²−1)/2`.

    Hence `integral_greenFn` does not depend on Lemma 2.1(a).
  * `integrable_greenFn_prod`: `integrable_prod_iff`. The inner `L¹` norm is `(1−|z₁|²)/2` a.e.
* **`laplacian_norm_sub_pow_mul`.** Write `|x−ζ|^{2m} = N^m` with `N = (x−ζ)\overline{(x−ζ)}`. Then
  `Δ = 4∂∂̄`, the Leibniz rules and `∂∂̄(N^m) = m²N^{m−1}` give the result. The case split on `m`
  handles `m − 1 = 0`.
* **`Δ(P^m)`** (`laplacian_poisson_pow`). `P = (H + H̄)/2` with `H = (ζ+v)/(ζ−v)`, so
  `Δ(P^m) = m(m−1)P^{m−2}|H'|² = 4m(m−1)P^{m−2}/|ζ−v|⁴`. This holds uniformly for every `m ≥ 1`.
* **Lemma 2.1(a)** follows the blueprint, §3, with `η = c⁻²` and `c → ∞`.
  * Kernel: `K_η = ½log(|v−w|²+η) − log|1−w̄v|` (`molKernel`).
  * `ΔK_η = 2η/(|v−w|²+η)²` (Wirtinger, `laplacian_molKernel`).
  * Lemma G is applied on `|v| < 1` inside `|v| < ρ'`, where `ρ' = min(R, 2/(1+|w|))`.
  * Three limits:
    * **interior:** dominated convergence, using `G ≤ K_η ≤ ½log5 − log(1−|w|)`, so
      `|K_η| ≤ |G| + C`;
    * **mollifier:** the approximate identity above;
    * **boundary:** dominated convergence on `[0,2π]`, using the explicit `∂ᵣK_η(e^{iθ}) → P(w,e^{iθ})`
      and `K_η(e^{iθ}) → 0`.
* **Lemmas 2.1(b) and 3.3** use exhaustion by `|v| < ρ < 1`, as in the blueprint, §4.
  * Lemma G is applied to `A = P(·,ζ)^m` and `V = |v−ζ|^{2m}φ`, with `m = k−1`.
  * **Interior:** on `𝔻`, `AΔV = P(1−|v|²)^{m−1} W̃φ`. This is bounded by `C·P ∈ L¹`, so no local
    integrability of `|v−ζ|⁻¹` is needed. Also `VΔA = 4m(m−1)(1−|v|²)^{m−2}φ`. Then
    `∫_{|v|<ρ} f → ∫_𝔻 f` by dominated convergence (`tendsto_setIntegral_ball`).
  * **Boundary:** the radial derivatives are written out explicitly.
    * `m ≥ 2`: the integrand is at most `(10mC₀ + C₁)(1−ρ²)^{m−1}`, so the term tends to `0`.
    * `m = 1`: the integrand is `2ρφ + P(4tφ + |v−ζ|²∂ᵣφ)`, where `t = Re((v−ζ)ē)`. AM–GM gives
      `∫ P|v−ζ| ≤ 2π√(1−ρ²)`, so the term tends to `2∫₀^{2π}φ(e^{iθ})dθ`.
  * **Weight change:** `integral_withDensity_eq_integral_toReal_smul`.
  * `green_boundary_chain` splits into the cases `k = 2` and `k ≥ 3`.

## Helper lemmas added (main ones)

* `WP2/LemmaG.lean`:
  * coordinates and the main identity: `integral_ball_eq_polar'`, `integral_ball_green_second'`;
  * derivatives along rays and circles: `hasDerivAt_radial`, `hasDerivAt_angular`,
    `hasDerivAt_radial_fderiv`, `hasDerivAt_angular_fderiv`;
  * the polar decomposition: `laplacian_eq_rotated`, `greenT1`/`greenT2`, `greenT1_add_greenT2`,
    `hasDerivAt_greenH`, `hasDerivAt_greenG`;
  * regularity: `continuousOn_laplacian_of_contDiffOn_ball`.
* `WP2/Mollifier.lean`: `mollifierProfile`, `integral_mollifierProfile`, `tendsto_integral_mollifier'`.
* `WP2/Kernels.lean`:
  * Poisson kernel: `poisson_eq_re`, `harmonicAt_poisson_left`, `circleAverage_poisson_left'`,
    `circleAverage_poisson_right`;
  * Green function: `greenFn_eq_log_sub`, `circleAverage_greenFn`;
  * radial integral: `integral_two_mul_log_max`.
* `WP2/Radial.lean`:
  * radial derivatives: `hasDerivAt_normSq_ray`, `hasDerivAt_poisson_ray` / `poissonRay`,
    `poissonRay_eq`;
  * estimates on circles: `abs_poissonRay_le` (`≤ 6/|v−ζ|²`), `poisson_mul_norm_le` (`P|v−ζ| ≤ 2`),
    `abs_sub_re_le`;
  * the mollified kernel: `molKernel`, `hasDerivAt_molKernel_ray` / `molRay`, `tendsto_molRay`,
    `abs_molKernel_le`, `abs_molKernel_circle_le`, `abs_molRay_le`.
* `WP2/Boundary.lean`:
  * the boundary integrand: `bndTerm`, `integral_ball_eq_bndTerm`, `fderiv_poissonPow_circle`,
    `fderiv_normPowMul_circle`;
  * its estimates: `norm_bndTerm_le` (`m ≥ 2`), `norm_bndTerm_one_sub_le` (`m = 1`);
  * the limits: `tendsto_bndTerm_integral_zero`, `tendsto_bndTerm_integral_one`,
    `tendsto_setIntegral_ball`.
* `GreenDisc.lean`, namespace `RudinDiag.WP2`:
  * measure glue: `lintegral_diskMeasure_ofReal`, `integral_diskMeasure_eq`,
    `integrable_diskMeasure_iff`, `aestronglyMeasurable_{circle,disk}Measure_of_continuousOn`;
  * Wirtinger toolkit: `normSqSub` and its `wirt`/`wirtBar` rules;
  * Laplacians: `laplacian_norm_sub_pow_mul'`, `laplacian_poisson_pow`, `laplacian_molKernel`;
  * the two Green formulas: `green_repr_identity`, `tendsto_green_repr_{interior,boundary}`,
    `wTilde`, `interior_A`, `interior_B`, `tendsto_green_aux`.

### Statements of other WPs that are used (all scaffold statements)

* `Measures`:
  * `integral_circleMeasure`, `lintegral_circleMeasure`, `lintegral_diskMeasure_polar`;
  * `ae_circleMeasure_norm_eq_one`, `ae_diskMeasure_mem`;
  * `chainMeasure_one`, `chainMeasure_of_two_le`;
  * the finite/probability instance for `diskMeasure`.
* `Wirtinger`:
  * the definitions `wirt` and `wirtBar`;
  * `wirt_congr`, `wirt{,Bar}_of_differentiableAt`, `wirt{,Bar}_conj`, `wirt{,Bar}_add`,
    `wirt{,Bar}_const_mul`, `wirt{,Bar}_mul`, `wirt{,Bar}_comp`;
  * `laplacian_eq_four_wirt_wirtBar`, `contDiffAt_wirt`, `contDiffAt_wirtBar`.

  Lemmas that WP1 added beyond the scaffold (e.g. `wirt_sub`) are deliberately **not** used.

## Interface changes

None. No statement or declaration order was changed. The order problem of review M1 was resolved by
the direct proof of `integral_greenFn`.

## Problems in the blueprint

No mathematical error was found. Points where the formalization deviates from, or sharpens, the text:

1. §3.6: the suggested dominating function `|log|v−w|| + log 5 + |log(1−|w|)|` works. Simpler is
   `G ≤ K_η ≤ ½log5 − log(1−|w|)` on `𝔻`, which gives `|K_η| ≤ |G| + C` with `G ∈ L¹`
   (`abs_molKernel_le`).
2. §3.4 "converges uniformly": pointwise convergence with a constant bound (dominated convergence on
   `[0,2π]`) is enough, and easier to formalize.
3. §4 (F2): instead of the abstract bounds `|DV| ≤ C|v−ζ|^{2k−3}`, the radial derivatives are
   computed exactly. The sharper bounds are:
   * `|P^m |v−ζ|^{2m} ∂ᵣφ| = (1−ρ²)^m |∂ᵣφ|`;
   * `|A ∂ᵣ|v−ζ|^{2m}·φ| ≤ 4m C₀ (1−ρ²)^{m−1}`;
   * `|V ∂ᵣA| ≤ 6m C₀ (1−ρ²)^{m−1}`.
4. §4 (F3): the "`C'/|v−ζ|` locally integrable" route for `k = 2` was not needed. With review item 5
   (`laplacian_norm_sub_pow_mul`), `|P^{k−1}ΔV| ≤ C·P(·,ζ)` for all `k ≥ 2`, and `P(·,ζ) ∈ L¹(μ)`.
5. Not in the blueprint, but needed:
   * **Continuity of `Δφ`** on the open ball, for measurability and bounds. Mathlib has no lemma for
     this. It was proved from `Δφ = D²φ(1,1) + D²φ(I,I)` and the continuity of `fderiv (fderiv φ)`.
   * **Circle integrability of `G(w,·)`.** By symmetry, `G(w,v) = log|(v−w)/(1−w̄v)|`, the log-modulus
     of a meromorphic function of `v`. Then `MeromorphicOn.circleIntegrable_log_norm` applies.
6. Review, item 4 (mean-value property for `∫P(ρe^{iθ},ζ)dθ = 2π`) and item 6 (AM–GM instead of
   Cauchy–Schwarz) were adopted as suggested and work as described.

## New observations about the paper (for the notebook)

* **N-WP2-1 (Lemma 2.1(b), explicit boundary identity) — Clarification / simplification.**
  * Setting: on the circle `|v| = ρ < 1`, with `e = e^{iθ}`, `V = |v−ζ|²φ` and `t = Re((v−ζ)ē)`.
  * Identity:
    `P∂ᵣV − V∂ᵣP = 2ρφ + P(·,ζ)(4tφ + |v−ζ|²∂ᵣφ)`.
  * It follows from `∂ᵣP = −(2/|v−ζ|²)(ρ + P t)` and `P|v−ζ|² = 1 − ρ²`.
  * Since `|t| ≤ |v−ζ|`, AM–GM gives
    `|ρ∫(P∂ᵣV − V∂ᵣP)dθ − 2ρ²∫φ(ρe^{iθ})dθ| ≤ 2π(4‖φ‖_∞ + 2‖∇φ‖_∞)√(1−ρ²)`.
  * Consequence: Green's identity on the smooth discs `|v| < ρ` proves 2.1(b) with an explicit rate,
    without the non-smooth domain `{|w−ζ| > ε}` and its "standard estimates".
* **N-WP2-2 (Lemma 3.3, boundary terms) — Clarification.** For `k ≥ 3` the boundary integrand on
  `|v| = ρ` is bounded by `(10(k−1)‖φ‖_∞ + ‖∇φ‖_∞)(1−ρ²)^{k−2}`, uniformly in `θ`. So "the boundary
  terms vanish" holds quantitatively, at rate `(1−ρ²)^{k−2}`.
* **N-WP2-3 (the "direct computation" of Lemma 3.3) — Confirmation.**
  * Formula: `Δ(P^m) = m(m−1)P^{m−2}|H'|² = 4m(m−1)P^{m−2}/|v−ζ|⁴`, with `H = (ζ+v)/(ζ−v)`.
  * It holds for **every** `m ≥ 1`; for `m = 1` it is harmonicity.
  * Hence `|v−ζ|^{2m}Δ(P^m) = 4m(m−1)(1−|v|²)^{m−2} = 4m·w_m(v)`, the density of `μ_m`.
  * This is now machine-checked.
* **N-WP2-4 (`∫G dμ` without Lemma 2.1(a)) — Simplification.**
  * Circle means: `⨍_{|v|=r} G(w,v) = log max(r,|w|)` for `0 < r ≤ 1`.
  * Polar coordinates then give `∫_𝔻 G(w,·)dμ = 2∫₀¹ r log max(r,|w|) dr = (|w|²−1)/2`.
  * The same computation gives `G(w,·) ∈ L¹(μ)` and, by Tonelli, `G ∈ L¹(μ⊗μ)`.
* **N-WP2-5 (mollified Green kernel) — Clarification of the proof of 2.1(a).**
  * Kernel: `K_η = ½log(|v−w|²+η) − log|1−w̄v|`.
  * Laplacian: `ΔK_η = 2η/(|v−w|²+η)²` exactly.
  * Sandwich: `G(w,·) ≤ K_η ≤ ½log5 − log(1−|w|)` on `𝔻`.
  * Radial derivative on the unit circle:
    `∂ᵣK_η(e) = (1 − Re(wē))/(|e−w|²+η) − (|w|² − Re(wē))/|e−w|²`, which tends to `P(w,e)`.
  * These facts make the classical representation formula a short limit argument from Green's
    second identity on the unit disc.
* **N-WP2-6 (regularity actually used) — Clarification.** Lemmas 2.1 and 3.3 use the hypothesis
  "`C²` near `𝔻̄`" only through:
  * boundedness of `φ` and `Dφ` on `𝔻̄`;
  * continuity on `𝔻̄` of `∂φ`, `∂̄φ` and `∂∂̄φ` (equivalently of `Δφ`).
* **N-WP2-7 (review findings) — Confirmation.** The review's N-new-2 holds and was essential:
  `|P^{k−1}Δ(|v−ζ|^{2k−2}φ)| ≤ ‖W̃_kφ‖_∞ P(·,ζ)`, with `∫P(·,ζ)dμ = 1`. So the integrals in
  Lemmas 2.1(b) and 3.3 converge absolutely for all `k ≥ 2`.
