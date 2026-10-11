# Independent review — blueprint module 01 (Foundations)

**Scope.** `blueprint/modules/01-basic.md` and `RudinDiag/Basic/{Defs,Measures,HardyBergman,HolLog,Area}.lean`,
checked against `paper/rudinfinal.tex` §1 (l. 48–96), §2 (l. 105–161), §3 (l. 242–289, incl. `eq:dd`, `eq:binom`)
and §4.3 (`eq:adjoint`, l. 428–433). The Lean sources embedded in the note match the five files byte for byte.

**Method.**
* Read every statement looking for junk-value traps: `Real.log 0`, division by zero, `deriv`/`fderiv` of
  non-differentiable functions, Bochner integrals of non-integrable functions, `ℝ≥0∞`-`rpow` with exponent `≤ 0`,
  `ℕ` subtraction, `k ∈ {0,1}`, `d = 0`, coercions.
* Grepped `.lake/packages/mathlib` for every Mathlib name the note cites.
* Compiled scratch files under `/tmp/claude-1000/…/scratchpad/review01{a..g}.lean` with
  `lake env lean`. No file in the repository other than this review was changed.

The following compile:

| Statement | Result |
| --- | --- |
| `isProbabilityMeasure_circleMeasure`, `isProbabilityMeasure_diskMeasure` | full proofs |
| `weightedDiskMeasure_two`, `ae_weightedDiskMeasure_mem` | full proofs |
| `hardyNormPow_fin_two`, `injOn_of_divDiff₂_ne_zero` | full proofs |
| determinant identity `(c • (1 : ℂ →L[ℝ] ℂ)).det = normSq c` | full proof |
| local step of `exists_analytic_log` (continuous log ⇒ analytic) | full proof |
| convex ⇒ `IsSimplyConnected`; `exists_analytic_log` applied on `bidisc` and `polydisc d` | elaborates, no `Module ℝ` diamond |
| scaling identity `∫⁻ F(r w) = r⁻² ∫⁻ F` for *arbitrary* `F` | full proof |
| `AEMeasurable` versions of `lintegral_torusMeasure_succ` and `lintegral_circleMeasure` | full proofs |
| `ae_torusMeasure_norm_eq_one` | full proof |
| `IsFiniteMeasure (weightedDiskMeasure k)` and `IsFiniteMeasure (chainMeasure k)` for all `k` | full proofs |
| base-point independence of `∫⁻ θ in Ioc t (t+2π), F (circleMap 0 1 θ)` | full proof |

Numerically re-checked: `eq:binom` (via the polar formula, with the normalizations of `μ` and `μ_d`) for
d = 2, 3, 4 and s ∈ {−0.6, 0, 0.7, 2}, and the Poisson-mean identity ∫_𝕋 P(ρξ, ζ) dm(ξ) = 1.

---

## 1. Summary verdict

* **No false, unprovable or unfaithful statement found.** All 41 theorem/instance statements (4 already proved,
  37 `sorry`) and all 16 definitions are true as stated and faithful to the paper. All are provable from Mathlib
  with reasonable effort. The faithfulness checks were:
  * the normalization of `m` and `μ`;
  * the weight `(k-1)(1-|w|²)^{k-2}` and `μ_2 = μ`;
  * the Hardy norm as a sup over dilations;
  * the contour radius `(1+‖z‖_∞)/2 ∈ (‖z‖_∞, 1)` (`‖·‖` on `Fin d → ℂ` is the sup norm);
  * `D*` with `(1-↑t)`;
  * `dslope` for `a[z₁,z₂]`.

  Junk values occur only on null sets or at parameter values that the hypotheses exclude:
  * `Real.log 0` on the diagonal;
  * `0 ^ (2s) = 0` at `w = 0`;
  * `chainMeasure 0 = weightedDiskMeasure 0 = weightedDiskMeasure 1 = 0`;
  * `torusMeasure 0 = dirac`.
* **Blocking issues: none.**
* **Major issues: 6.** All concern Lean infrastructure or the proof routes in the note, not the mathematics:
  missing finite-measure instances (M1), `Measurable` hypotheses that the intended integrands cannot satisfy (M2),
  a measurability gap in the Fatou step (M3), an inapplicable substitution lemma for `eq:binom` (M4), Bochner-only
  periodicity lemmas used for `lintegral`s (M5), and an unstated multivariable Poisson majorization behind
  "the polydisc version is identical" (M6). Some cited lemma names do not exist (M4, M5, §4).

---

## 2. Blocking issues (false / unprovable / unfaithful statements)

None.

Points checked adversarially that turned out to be fine:

* `lintegral_dilation_le` (HardyBergman l. 35) holds for **every** real `p`, `p ≤ 0` included. The proof only uses
  that `F = ‖g‖ₑ^p` is some `[0,∞]`-valued function: change of variables for an arbitrary function, plus the
  pointwise weight comparison W_k(v/r) ≤ W_k(v). Example: `g ≡ 0`, `p = -1` gives `⊤ ≤ r⁻²·⊤ = ⊤`.
* `lintegral_weightedDiskMeasure` (Measures l. 79) has no measurability hypothesis. It is still true by
  `lintegral_withDensity_eq_lintegral_mul_non_measurable`, because the density is measurable and finite.
* `integral_norm_rpow_weightedDiskMeasure` (Measures l. 96) is a Bochner integral. The integrand is genuinely
  integrable for `s > -1`, so there is no junk 0.
* `integral_circleMeasure` (Measures l. 58) also holds when `f` is non-integrable, since both sides are then 0.
* `eqOn_zero_of_hardyNormPow*_eq_zero` (HardyBergman l. 96, 100) holds for `d = 0`.
* `hardyNormPow_eq_lintegral` and `torus_mean_mono` hold for `d = 0`.
* `deriv_ne_zero_of_injOn` (Area l. 28) needs `hU : IsOpen U`. Counterexample without it: `z ↦ z³` on `U = ℝ ⊆ ℂ`.

---

## 3. Major issues

### M1. No `SFinite`/`IsFiniteMeasure` instance for `weightedDiskMeasure k`, `chainMeasure k` (Measures l. 26–32)

`isProbabilityMeasure_weightedDiskMeasure` and `isProbabilityMeasure_chainMeasure` are theorems with
hypotheses, not instances. Instance search does not unfold the `def`s (nor the `ite` in `chainMeasure`).
Verified: `example (k : ℕ) : SFinite (weightedDiskMeasure k) := inferInstance` **fails**, and so does
`SigmaFinite`. Yet the downstream statements are iterated integrals against these measures, so every
Tonelli/Fubini step (`lintegral_prod`, `lintegral_lintegral_swap`, `integral_prod`) will need them:
* `GreenBidisc.lean` l. 24–27, 40–43;
* `Defect.lean` l. 36–37;
* `Polydisc.lean` l. 22.

Both measures are finite **for every** `k` (they are the zero measure for `k ≤ 1`), so unconditional instances
are possible. Proofs verified; see §5.1.

### M2. `Measurable f` hypotheses do not fit the intended integrands (Measures l. 63, 85, 91; note §3.5)

In Lean, a function holomorphic only on a ball is arbitrary outside it. So integrands such as
`ζ ↦ ‖f (r • ζ)‖ₑ ^ p` (with `f` analytic on `polydisc d`) or `ζ ↦ ‖g (t * ζ)‖ₑ ^ p` are only **a.e.**-measurable
for `torusMeasure`/`circleMeasure`, which live on 𝕋^d / 𝕋. They are not `Measurable`. Hence:

* `lintegral_torusMeasure_succ`, as stated, cannot be applied directly in the induction proving `torus_mean_mono`,
  nor in module 12's merge step (12 §2: "`g` holomorphic on {‖(w,ζ)‖ < R}").
* The same holds for `lintegral_torusMeasure₂` and `lintegral_circleMeasure` (Poisson majorization, monotone means).

The `AEMeasurable` versions are just as easy. Verified proofs:
* `MeasurePreserving.lintegral_comp_emb` for an arbitrary function, then `lintegral_prod_symm`, which only needs
  `AEMeasurable`, transported by `AEMeasurable.comp_quasiMeasurePreserving`;
* `lintegral_map'` together with `aemeasurable_smul_measure_iff`.

The file also lacks the two facts every caller needs to produce that `AEMeasurable`: the support of `m_d`/`m₂`
(only the circle version `ae_circleMeasure_norm_eq_one` exists), and a "continuous on an open neighbourhood of the
torus ⇒ a.e.-measurable" helper. Suggested Lean text: §5.2.

(`lintegral_diskMeasure_polar`, l. 74, can keep `Measurable f`. Its uses — mass of `μ_k`, `eq:binom` — have
measurable integrands, and an `AEMeasurable` version would need a genuine null-set argument in polar coordinates.)

### M3. Fatou along `r → 1⁻` (note §3.7, §3.9; `bergmanNormPow_le_liminf` l. 42, `hardyNormPow*_eq_lintegral` l. 85, 90)

`lintegral_liminf_le'` does accept any countably generated filter, so `𝓝[<] 1` is fine. But it requires
`∀ i, AEMeasurable (f i) μ` **for every index** `i = r ∈ ℝ`, not just eventually. The note's justification
("integrands are a.e.-measurable: continuous on a full-measure open set") is true only for `|r| ≤ 1`. For `r > 1`,
`w ↦ g (r * w)` evaluates `g` outside `𝔻` on a set of positive `μ_k`-measure, where `g` (only `ContinuousOn g unitDisc`)
can be arbitrary.

Fix (either):
1. Apply Fatou to `F r w := ‖(unitDisc.indicator g) (r * w)‖ₑ ^ p`. This is measurable for every `r` by
   `ContinuousOn.measurable_piecewise` (verified, §5.3). For `r ∈ (0,1)` it agrees `μ_k`-a.e. with the original
   integrand, because `r w ∈ 𝔻` for `w ∈ 𝔻`. Conclude with `Filter.EventuallyEq.liminf_eq`.
2. For §3.9 it is simpler to use a sequence `r_n ↑ 1` with `ι = ℕ`.

### M4. `eq:binom` route (note §3.4, l. 118–122)

* `intervalIntegral.integral_comp_mul_deriv` requires `Continuous g` on all of ℝ. With `g t = t^s (1-t)^{d-2}` this
  **fails for −1 < s < 0**: `Real.rpow` gives `0^s = 0`, a discontinuity at 0. Yet `-1 < s < 0` is part of the
  stated range of `integral_norm_rpow_weightedDiskMeasure`.
* `integral_comp_rpow` does not exist (only `integral_comp_rpow_Ioi*`).

Usable alternatives:
* `lintegral_image_eq_lintegral_abs_deriv_mul` (JacobianOneDim l. 44). It holds for **arbitrary**
  `g : ℝ → ℝ≥0∞`; use it with `s = Ioo 0 1`, `f r = r²`, `f' r = 2r`.
* `intervalIntegral.integral_comp_mul_deriv'''`. It needs only `ContinuousOn g (f '' Ioo 0 1)` plus two
  integrability hypotheses.

Recommendation: first prove a **lintegral** moment formula (§5.4), using `Complex.betaIntegral_convergent` and
`ofReal_integral_eq_lintegral_ofReal` for the Beta step. Then derive the Bochner statement with
`integral_eq_lintegral_of_nonneg_ae`; this also settles integrability. The lintegral formula at `s = 0` gives
`isProbabilityMeasure_weightedDiskMeasure` for free. For the case `s = n`, `Nat.choose_mul_factorial_mul_factorial`
avoids the ℕ-division in `Nat.choose_eq_factorial_div_factorial`.

### M5. Periodicity for `lintegral`s (note §3.2 l. 96–100, §3.3 l. 109)

`Function.Periodic.intervalIntegral_add_eq` is for **Bochner** interval integrals of `E`-valued functions. It does
not apply to the `ℝ≥0∞`-valued integrands of the note's rotation-invariance argument. It is also not what is needed
to move the polar-coordinate angle range from `Ioo (-π) π` to `Ioc 0 (2π)`.

The right tool is `AddCircle.lintegral_preimage (T) (t) (f : AddCircle T → ℝ≥0∞)`, valid for arbitrary `f`, used
with `Function.Periodic.lift`. Verified helper: §5.5. With it:
* **rotation invariance** follows from `Measure.map_map` (`c * circleMap 0 1 θ = circleMap 0 1 (θ + α)`),
  translation invariance of Lebesgue measure and the base-point lemma;
* **polar coordinates** follow from `Complex.lintegral_comp_polarCoord_symm`, which holds for arbitrary `f`;
  `hf` is needed only for the `lintegral_prod` split of the product set integral. Then apply the base-point
  lemma with `t = -π`, since `Ioo` and `Ioc` differ by a null set.

### M6. "The polydisc version is identical (induction on d)" (note §3.10, l. 188–189; `eqOn_zero_of_hardyNormPow_eq_zero` l. 100)

The bidisc argument iterates `norm_rpow_le_poisson` twice. The `d`-variable version needs a **d-fold** Poisson
majorization, |f(z)| ≤ ∫_{𝕋^d} ∏_j P(z_j/t, ζ_j) |f(tζ)| dm_d. It is proved by induction with
`lintegral_torusMeasure_succ` (in its `AEMeasurable` form, M2), is not stated anywhere, and is also what module 12
Step B uses ("Poisson in each of z₁, z₂"). Either state it (§5.6), or use this shorter route:
1. `h` gives `f(rζ) = 0` for `m_d`-a.e. ζ, hence `∫ |f(rζ)| dm_d = 0`.
2. `torus_mean_mono` with `p = 1` and independent radii `s_j ≤ r` gives `f(s∘ζ) = 0` for a.e. ζ, for every
   `s ∈ [0,r]^d`.
3. Continuity and the full support of `m_d` on 𝕋^d give `f(s∘ζ) = 0` for **all** ζ ∈ 𝕋^d.
4. Every `z ∈ 𝔻^d` has the form `s∘ζ` with `s_j = |z_j|`.

This reuses existing lemmas and needs only a full-support lemma for `m_d` (pull back by `θ ↦ (e^{iθ_j})`, where
Lebesgue measure on the open box is `IsOpenPosMeasure`).

### Further API corrections (wrong or nonexistent names)

| Note says | Status | Use instead |
| --- | --- | --- |
| `Measure.lintegral_comp_smul` (§3.6) | does not exist | `Measure.map_addHaar_smul` + `MeasureTheory.lintegral_map_equiv` with `MeasurableEquiv.smul₀ r hr` (verified, §5.7) |
| `MeasurableEquiv.lintegral_map_equiv` (§3.6) | wrong namespace | `MeasureTheory.lintegral_map_equiv (f) (g : α ≃ᵐ β)` |
| `integral_comp_rpow` (§3.4) | does not exist | see M4 |
| `intervalIntegral.integral_comp_mul_deriv` (§3.4) | exists, inapplicable for s < 0 | see M4 |
| `Function.Periodic.intervalIntegral_add_eq` (§3.2) | exists, Bochner only | `AddCircle.lintegral_preimage` (M5) |
| `lintegral_liminf_le'` "along 𝓝[<] 1" (§3.7) | exists, general filters | needs measurability for all r (M3) |

All other cited names exist with compatible signatures:
`DiffContOnCl.circleAverage_poissonKernel_smul`,
`Complex.exists_continuousOn_eqOn_exp_comp` (needs `IsSimplyConnected U`, `IsOpen U`,
`[LocallyPathConnectedSpace X]`; the instance is inferred for complex normed spaces), `Convex.contractibleSpace`
(+ instance `SimplyConnectedSpace.ofContractible`), `lintegral_abs_det_fderiv_eq_addHaar_image`,
`HasDerivAt.complexToReal_fderiv` (gives `HasFDerivAt f (f' • 1) x`), `LinearMap.det_restrictScalars`,
`Algebra.norm_complex_apply`, `det_smulFDeriv`, `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`,
`AnalyticAt.eventually_constant_or_nhds_le_map_nhds`, `measurePreserving_piFinSuccAbove`,
`measurePreserving_finTwoArrow`, `Complex.lintegral_comp_polarCoord_symm`, `Complex.volume_ball`
(`= ofReal r ^ 2 * NNReal.pi`), `Complex.betaIntegral_eq_Gamma_mul_div`, `Complex.Gamma_ofReal`,
`Real.Gamma_nat_eq_factorial`, `Nat.choose_eq_factorial_div_factorial`, `Real.circleAverage_def`,
`Fin.insertNth_zero'`.

---

## 4. Minor issues

1. **Superfluous hypotheses** (harmless; drop only if call sites are adjusted):
   * `hk` in `lintegral_dilation_le` (l. 35) and `tendsto_bergman_dilation` (l. 48). For `k ≤ 1` the measure is 0.
   * `hp` in `bergmanNormPow_le_liminf` (l. 42) and `tendsto_bergman_dilation`. `ENNReal.continuous_rpow_const`
     holds for every real exponent.
   * `hp` in `eqOn_zero_of_hardyNormPow*_eq_zero`. For `p ≤ 0` the hypothesis `h` is impossible, since the
     integrand is everywhere positive and a.e.-measurable.
2. **Inconsistent integrand shapes.** `hardyNormPow*` use `r • z`; the mean lemmas use `(s : ℂ) * z.1` or
   `fun j => (s j : ℂ) * ζ j`. `norm_rpow_le_poisson` uses `ofReal (‖·‖ ^ p)` while the others use `‖·‖ₑ ^ p`.
   Each use needs `Prod.smul_mk`/`Pi.smul_apply`/`Complex.real_smul` or `ENNReal.ofReal_rpow_of_nonneg`
   plus `ofReal_norm_eq_enorm`. Suggestion: state `norm_rpow_le_poisson` as
   `‖g w‖ₑ ^ p ≤ ∫⁻ ζ, ENNReal.ofReal (poisson (w / t) ζ) * ‖g (t * ζ)‖ₑ ^ p ∂circleMeasure`. This is equivalent:
   the integrands agree everywhere because `‖·‖^p ≥ 0`.
3. **`isProbabilityMeasure_torusMeasure`, `isProbabilityMeasure_torusMeasure₂`** (l. 34, 37) are one-liners,
   `by unfold torusMeasure; infer_instance` (the `Measure.pi`/`prod` instances are found; verified).
4. **§3.1.** `μ_k(ℂ) = 1` can be obtained as the case `s = 0` of the lintegral moment formula (M4) instead of a
   separate FTC computation. Also, `Complex.volume_ball 0 1` is `ofReal 1 ^ 2 * NNReal.pi`; to match the
   `ENNReal.ofReal π` in `diskMeasure`, rewrite with `ENNReal.ofReal_coe_nnreal` and `NNReal.coe_real_pi`
   (verified).
5. **§3.2.** `integral_map` needs `AEStronglyMeasurable f (map …)`, but the hypothesis is stated for
   `c • map …`. Mathlib has no `aestronglyMeasurable_smul_measure_iff`; use
   `hf.mono_ac (Measure.absolutelyContinuous_smul hc)`.
6. **§3.6.** Spell out the steps:
   1. `lintegral_smul_measure`;
   2. `lintegral_withDensity_eq_lintegral_mul_non_measurable`;
   3. `lintegral_indicator` (needs only `MeasurableSet unitDisc`);
   4. scaling (§5.7);
   5. `lintegral_mono` with `indicator 𝔻 (v/r) ≤ indicator 𝔻 v` and `W_k(v/r) ≤ W_k(v)` (`pow_le_pow_left₀`).
7. **§3.8.**
   * `norm_rpow_le_poisson` requires `‖w‖ < t`, so the monotonicity proof needs a case split: `s = t` is trivial.
   * Mathlib's Poisson formula can be applied directly at radius `t` (`c = 0`, `R = t`, `f = g`), with no
     rescaling. For `‖ζ‖ = 1`, `poissonKernel 0 w (t * ζ) = poisson (w / t) ζ`; convert with
     `circleAverage_eq_circleAverage_zero_one`.
   * `DiffContOnCl ℂ g (ball 0 t)` follows from `AnalyticOnNhd ℂ g (ball 0 R)`, `t < R`, via
     `DifferentiableOn.diffContOnCl`.
   * For the Jensen step, `eLpNorm_le_eLpNorm_of_exponent_le` for the probability measure `P(w/t,·)·m` is the
     cleanest. `ENNReal.lintegral_mul_le_Lp_mul_Lq` needs `p > 1`.
   * The Tonelli swap needs joint a.e.-measurability on 𝕋². It holds because the integrand is continuous near
     𝕋² when `s < t`.
8. **§3.11.** Connectedness is unnecessary for "continuity ⇒ analyticity". Near `z₁`, continuity gives
   `‖ℓ − ψ‖ < 2π`, and `exp (ℓ − ψ) = 1` then forces `ℓ − ψ = 0`, by `Complex.exp_eq_one_iff` with `|n| ≥ 1 ⇒ ‖2πin‖ ≥ 2π`.
   So `ℓ =ᶠ ψ` and `AnalyticAt.congr` applies. Verified in full; `ψ` is analytic by `AnalyticAt.clog` at a point
   mapping to `1 ∈ slitPlane`. Route 1 (`Convex.contractibleSpace` ⇒ `IsSimplyConnected` ⇒
   `exists_continuousOn_eqOn_exp_comp`) is confirmed to work, so route 2 (the explicit integral) can be dropped.
9. **§3.12.** Take `f' w := deriv a w • (1 : ℂ →L[ℝ] ℂ)`, which is exactly what `HasDerivAt.complexToReal_fderiv`
   produces, rather than `fderiv ℝ a w`. The determinant is
   `rw [ContinuousLinearMap.det, (show (c • 1).toLinearMap = Algebra.lmul ℝ ℂ c by ext; simp), ← Algebra.norm_apply, Algebra.norm_complex_apply]`
   (verified). Then use `bergmanNormPow 2 2` with `‖·‖ₑ ^ (2:ℝ) = ‖·‖ₑ ^ 2`, `weightedDiskMeasure_two`, and
   `ofReal π * (ofReal π)⁻¹ = 1`.
10. **§3.13.**
    * The points `v₁, v₂` must lie in the neighbourhood `V` of `w₀` on which `a − a(w₀) = k^m` holds, not merely
      in `U`.
    * Since `k'(w₀) = h(w₀) ≠ 0`, `HasStrictDerivAt.map_nhds_eq` (inverse function theorem) can replace the open
      mapping theorem.
    * An alternative proof avoids `m`-th roots: the local inverse of `a` is continuous, holomorphic off `a(w₀)`
      (zeros of `a'` are isolated), hence holomorphic at `a(w₀)` by `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`.
      The chain rule then gives `1 = b'(a(w₀))·a'(w₀) = 0`.
11. **Table §2, row `isProbabilityMeasure_*`.** "Uses: polar formula, moments" applies only to `μ_k`. `m`, `μ`,
    `m_d` and `m₂` are direct.
12. **Docstrings.** `HardyBergman.lean` l. 4–9 says monotone means come "via Mathlib's Poisson formula and Jensen".
    That is fine, but it should say `p ≥ 1` throughout. Hardy's convexity theorem for `0 < p < 1` is not proved
    and is not needed: every use has `p ≥ 1` after reducing a.e.-vanishing to `p = 1`.

---

## 5. Suggested statement changes (exact Lean text)

Every snippet below was elaborated against the current project in a scratch file (`review01h.lean`). Proofs are
given and compile for §5.1, §5.2 (except the two support lemmas `ae_torusMeasure₂_norm_eq_one` and
`ae_diskMeasure_mem`), §5.3, §5.5 and §5.7. §5.4, §5.6 and those two support lemmas are statements only. They
type-check, and I believe them true, but they were not proved.

### 5.1 New instances (Measures.lean, after l. 32)

```lean
instance isFiniteMeasure_weightedDiskMeasure (k : ℕ) :
    IsFiniteMeasure (weightedDiskMeasure k) := by
  refine isFiniteMeasure_withDensity ?_
  have hae : ∀ᵐ w ∂diskMeasure, ENNReal.ofReal (diskWeight k w) ≤ ENNReal.ofReal k := by
    have : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc := by
      rw [diskMeasure]
      exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)
    filter_upwards [this] with w hw
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖w‖ < 1 := by simpa using hw
    have h0 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 : (1 - ‖w‖ ^ 2) ^ (k - 2) ≤ 1 := pow_le_one₀ h0 (by nlinarith [norm_nonneg w])
    have h3 : 0 ≤ (1 - ‖w‖ ^ 2) ^ (k - 2) := pow_nonneg h0 _
    unfold diskWeight
    rcases Nat.lt_or_ge k 1 with hk | hk
    · interval_cases k; simp
    · have : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      nlinarith
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hae)
  simp

instance isFiniteMeasure_chainMeasure (k : ℕ) : IsFiniteMeasure (chainMeasure k) := by
  unfold chainMeasure; split_ifs <;> infer_instance
```

### 5.2 `AEMeasurable` splitting lemmas and support lemmas (Measures.lean l. 63–66, 85–93)

```lean
theorem lintegral_circleMeasure {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f circleMeasure) :
    ∫⁻ ζ, f ζ ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), f (circleMap 0 1 θ) := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  rw [lintegral_smul_measure, lintegral_map' ((aemeasurable_smul_measure_iff hc).1 hf)
    (continuous_circleMap 0 1).aemeasurable, smul_eq_mul]

theorem lintegral_torusMeasure_succ {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℝ≥0∞}
    (hf : AEMeasurable f (torusMeasure (n + 1))) :
    ∫⁻ z, f z ∂torusMeasure (n + 1) =
      ∫⁻ ζ, ∫⁻ w, f (Fin.cons w ζ) ∂circleMeasure ∂torusMeasure n := by
  have hmp' := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => circleMeasure) 0).symm
  have key := hmp'.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding f
  unfold torusMeasure
  rw [← key]
  have hF : AEMeasurable (fun x => f ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => ℂ) 0).symm x))
      (circleMeasure.prod (Measure.pi fun _ : Fin n => circleMeasure)) :=
    hf.comp_quasiMeasurePreserving hmp'.quasiMeasurePreserving
  rw [lintegral_prod_symm _ hF]
  congr 1; funext ζ; congr 1; funext w
  simp [MeasurableEquiv.piFinSuccAbove, Fin.consEquiv]

theorem lintegral_torusMeasure₂ {f : ℂ × ℂ → ℝ≥0∞} (hf : AEMeasurable f torusMeasure₂) :
    ∫⁻ z, f z ∂torusMeasure₂ = ∫⁻ ζ, ∫⁻ w, f (w, ζ) ∂circleMeasure ∂circleMeasure :=
  lintegral_prod_symm _ hf

theorem ae_torusMeasure_norm_eq_one (d : ℕ) : ∀ᵐ z ∂torusMeasure d, ∀ j, ‖z j‖ = 1 := by
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => circleMeasure) (i := j))
    ae_circleMeasure_norm_eq_one

theorem ae_torusMeasure₂_norm_eq_one : ∀ᵐ z ∂torusMeasure₂, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1

theorem ae_diskMeasure_mem : ∀ᵐ w ∂diskMeasure, w ∈ unitDisc

theorem aemeasurable_torusMeasure_of_continuousOn {d : ℕ} {F : (Fin d → ℂ) → ℝ≥0∞}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hT : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) → z ∈ U)
    (hF : ContinuousOn F U) : AEMeasurable F (torusMeasure d) := by
  have h := hF.aemeasurable (μ := torusMeasure d) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    ((ae_torusMeasure_norm_eq_one d).mono fun z hz => hT z hz)] at h
```

Analogous helpers are needed for `torusMeasure₂` (U ⊇ 𝕋²), `circleMeasure` (U ⊇ 𝕋) and `weightedDiskMeasure k`
(`ContinuousOn F unitDisc → AEMeasurable F (weightedDiskMeasure k)`).

### 5.3 Measurable extension for the Fatou step (HardyBergman.lean, before l. 42)

```lean
theorem measurable_indicator_unitDisc {g : ℂ → ℂ} (hg : ContinuousOn g unitDisc) :
    Measurable (unitDisc.indicator g) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const measurableSet_ball
```

### 5.4 Lintegral form of `eq:binom` (Measures.lean, before l. 96)

```lean
/-- `(eq:binom)` in `ℝ≥0∞` form; the case `s = 0` gives `IsProbabilityMeasure (weightedDiskMeasure d)`. -/
theorem lintegral_enorm_rpow_weightedDiskMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : -1 < s) :
    ∫⁻ w, ‖w‖ₑ ^ (2 * s) ∂weightedDiskMeasure d =
      ENNReal.ofReal (Real.Gamma d * Real.Gamma (1 + s) / Real.Gamma (d + s))
```

This form is directly usable for `bergmanNormPow` of monomials (module 13, Corollary 4.1, `s = np/2`).

### 5.5 Base-point independence of circle integrals (Measures.lean, before l. 69)

```lean
theorem setLIntegral_Ioc_circleMap (F : ℂ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ θ in Ioc t (t + 2 * π), F (circleMap 0 1 θ) =
      ∫⁻ θ in Ioc 0 (2 * π), F (circleMap 0 1 θ) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun θ => F (circleMap 0 1 θ)) (2 * π) :=
    fun θ => by simp [periodic_circleMap 0 1 θ]
  have h1 := AddCircle.lintegral_preimage (2 * π) t hper.lift
  have h2 := AddCircle.lintegral_preimage (2 * π) 0 hper.lift
  simp only [zero_add] at h2
  simp only [Function.Periodic.lift_coe] at h1 h2
  rw [h1, h2]
```

### 5.6 Optional: multivariable Poisson majorization (HardyBergman.lean, after l. 61)

```lean
theorem norm_le_torus_poisson {d : ℕ} {f : (Fin d → ℂ) → ℂ} {t R : ℝ} (ht : 0 < t) (htR : t < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) {z : Fin d → ℂ} (hz : ‖z‖ < t) :
    ‖f z‖ₑ ≤ ∫⁻ ζ, (∏ j, ENNReal.ofReal (poisson (z j / t) (ζ j))) * ‖f (t • ζ)‖ₑ ∂torusMeasure d
```

This serves `eqOn_zero_of_hardyNormPow_eq_zero` and module 12 Step B. It can be skipped if the M6 alternative is used.

### 5.7 Scaling identity used in `lintegral_dilation_le` (helper, arbitrary `F`)

```lean
theorem lintegral_comp_ofReal_mul {F : ℂ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    ∫⁻ w, F ((r : ℂ) * w) = ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ v, F v := by
  have h := Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne'
  rw [Complex.finrank_real_complex] at h
  have := lintegral_map_equiv F (MeasurableEquiv.smul₀ r hr.ne' : ℂ ≃ᵐ ℂ) (μ := volume)
  have e : (⇑(MeasurableEquiv.smul₀ r hr.ne' : ℂ ≃ᵐ ℂ)) = fun x : ℂ => r • x := by
    funext x; simp
  rw [e, h, lintegral_smul_measure] at this
  simp only [Complex.real_smul] at this
  rw [← this, abs_of_pos (by positivity), smul_eq_mul]
```

### 5.8 Optional simplifications of existing statements

* HardyBergman l. 35:
  `theorem lintegral_dilation_le {k : ℕ} (g : ℂ → ℂ) {p r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : …`
  (drop `hk`).
* HardyBergman l. 42, 48: drop `hp` (and `hk` in l. 48).
* HardyBergman l. 56: use the `‖·‖ₑ` form of Minor 2.

---

## 6. Notes for the source notebook

These relate to the paper or to this module and are not yet in `notebook/formalization-notebook.md`:

1. **Diagonal convention for `(a(z₁)−a(z₂))/(z₁−z₂)` (l. 59, 75, 147, 441) — Clarification.** In Theorems 1.1
   and 2.2, `eq:p2ext` and Corollary 4.3, the quotient is undefined on the diagonal. It is to be read as its analytic
   extension `a'(z₁)`, which `eq:dd` provides for `d = 2` (l. 249–252). *Resolution:* `divDiff₂ a z := dslope a z.2 z.1`.
2. **Area of `a(𝔻)` (l. 161) — Clarification.** "In which case `a(𝔻)` has area `π‖a'‖²_{A²}`" is the area formula
   (change of variables with real Jacobian `|a'|²`) for injective holomorphic maps. It is stated without reference.
   It is exactly what turns the extremal class "`a' ∈ A²`" of Theorem 2.2 into "`a` univalent with `a(𝔻)` of finite
   area" in Theorem 1.1, so it is part of the proof of Theorem 1.1's equality case. Mathlib's area formula needs only
   injectivity and differentiability: neither `a' ≠ 0` nor boundary regularity. *Resolution:* `volume_image_eq`,
   via `lintegral_abs_det_fderiv_eq_addHaar_image`.
3. **`μ_d` is a probability measure (l. 245) — Clarification.** This is the case `s = 0` of `eq:binom`. The
   formalization proves a `ℝ≥0∞` version of `eq:binom` first, valid for `s > −1`, and derives both the probability
   property and the Bochner statement from it.
4. **Measurability of holomorphic functions on domains — Formalization.** Lean functions are total, and a function
   holomorphic on 𝔻^d is arbitrary outside it. Integrals against `m_d`, `m₂`, `m` and `μ_k` only see the domain,
   but Tonelli and Fatou need (a.e.-)measurability. Consequences:
   * the splitting lemmas take `AEMeasurable` hypotheses;
   * Fatou in `r` (`lintegral_liminf_le'`) needs measurability for *every* parameter value, so `g(rw)` is replaced
     by `(𝔻.indicator g)(rw)` (or a sequence `r_n ↑ 1` is used).
5. **Integral means only for `p ≥ 1` — Formalization / Simplification.** Poisson majorization and monotone means are
   proved only for `p ≥ 1`, via Mathlib's Poisson formula and Jensen. This suffices because every use has `p ≥ 1`;
   `‖f‖_{H^p} = 0 ⇒ f ≡ 0` for `0 < p < 1` reduces to `p = 1` through a.e. vanishing. Hardy's convexity theorem is
   not needed (complements N18).
6. **`‖f‖_{H^p(𝔻^d)} = 0 ⇒ f ≡ 0` — Simplification (complements N10).** `torus_mean_mono` with `p = 1` and
   independent radii, continuity, and the full support of `m_d` on 𝕋^d give the claim without a `d`-fold Poisson
   majorization (see M6).
7. **Holomorphic logarithm — Formalization (complements N11).** Mathlib gives a continuous logarithm on simply
   connected open sets (`Complex.exists_continuousOn_eqOn_exp_comp`), and convex sets are contractible
   (`Convex.contractibleSpace`). Analyticity of a continuous logarithm of a holomorphic function is a purely local
   fact: near `z₁`, `‖ℓ−ψ‖ < 2π` forces `ℓ = ψ` for `ψ = ℓ(z₁) + Log(f/f(z₁))`. *Resolution:* `exists_analytic_log`.
8. **`eq:binom` for `−1 < s < 0` — Formalization.** The substitution `t = r²` has to tolerate the singularity of
   `t^s` at 0. Use `lintegral_image_eq_lintegral_abs_deriv_mul` or `integral_comp_mul_deriv'''`, not
   `integral_comp_mul_deriv`. Only `s ≥ 0` is used downstream (Theorem 3.1 with `s = n`, Corollary 4.1 with
   `s = np/2`), but the paper and the Lean statement assert all `s > −1`.
