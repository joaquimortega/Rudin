# Review of blueprint modules 10–12 (`Defect`, `MainBidisc`, `Polydisc`)

Reviewer scope: `blueprint/modules/10-defect.md`, `11-main-bidisc.md`, `12-polydisc.md`, and
`RudinDiag/Defect.lean`, `RudinDiag/MainBidisc.lean`, `RudinDiag/Polydisc.lean`. I also read
the statements they depend on (`Basic/*`, `Operators`, `Positivity`, `GreenDisc`,
`GreenBidisc`, `Rigidity`, `OneVar`, `RudinPolydisc`, `DividedDifference`, `Wirtinger`), the
notebook, and the paper (proof of Thm 1.1, Thm 3.2 and its proof, `eq:chain`).

What I ran (nothing in the repository was modified apart from this file):

* `lake env lean RudinDiag/{Defect,MainBidisc,Polydisc}.lean`: all three elaborate, with only
  `sorry` warnings.
* A numerical check of the constant `2(p/2)²` in `defect_lower_bound`. For a zero-free `g`
  the ε→0 limit is an identity, so I took `g = 3+z₁+z₂`, `p = 3`, where `h_q g = (q-1)(z₁-z₂)`
  because `𝓛g = 0`. Result: defect `∫_{𝕋²}|g|^p − ∫_𝔻|Dg|^p dμ = 0.0318773`, and
  `2q²∬(−G)|g|^{2q−4}|h_q g|² = 0.0318769` (ratio 1.00001). The constant is confirmed.
* Lean probes in `/tmp/claude-1000/review10*.lean`. All of them elaborate; snippets are
  reproduced below where they matter.

---

## Summary verdict

**The main statements are true, faithful to the paper, and not vacuous.** This holds for all
eleven declarations under review: `step_le`, `defect_lower_bound`, `defectDensity`,
`diag_bergman_le_hardy`, `diag_bergman_eq_hardy_iff`, `exists_log_divDiff₂`,
`ne_zero_of_diag_bergman_eq_hardy`, `chainIntegral`, `chainIntegral_merge_le`,
`polydisc_bergman_le_hardy`, `ne_zero_of_polydisc_eq` and `polydisc_bergman_eq_hardy_iff`.
I found no counterexample in the edge cases: values of `f` off the (poly)disc, non-integer
`p`, `p = 2`, `d = 2`, `n = 0` in the chain, and `f ≡ 0`.

**Proofs.**
* Module 10 (ε→0, dominated convergence, Fatou along `𝓝[>] 0`) is correct.
* Module 11 (r→1, Fatou, `tendsto_bergman_dilation`, dilation of `h_q`, a.e. → everywhere,
  identity theorem, rigidity, logarithm, reduction to Thm 2.2) is correct.
* Module 12: the chain (merge step, induction over `Fin.cons`, `eq:chain`) is correct.
  Step A is correct, and Steps C and D are correct.
* **Step B, the new interior argument, is correct for `p ≥ 3`. For `2 < p < 3` it has a gap
  (M1):** there `N = ⌊p−2⌋ = 0`, and the claim "H = 0 where f = 0" is false. The gap is
  repairable with a short null-set lemma (exact text below; its key sub-step is tested in
  Lean). Everything else in Step B checks out:
  * `0 < s ≤ p`;
  * Cauchy–Schwarz;
  * the Poisson bound with constant 9;
  * monotone torus means of the holomorphic function `h f^N`;
  * the limit r→1 with σ fixed;
  * the identity-theorem conclusion `h ≡ 0`.

**Blocking issues: none.**
**Major issues:**
* **M1:** Step B for `2 < p < 3`.
* **M2:** the Tonelli/splitting interface in `Basic.Measures` takes `Measurable` hypotheses
  that the integrands of modules 10–12 do not satisfy.

---

## Blocking issues

None. No statement under review is false, vacuous, or too weak for its downstream use, and
every proof step is either correct or repairable without changing a statement.

---

## Major issues

### M1. Step B (module 12, §3) fails as written for `2 < p < 3`: "H = 0 where f = 0" is false when `N = 0`

Module 12 sets `N = ⌊p−2⌋`, `H = h f^N`, and claims that `|H| = (|h||f|^{q−2})|f|^{s/2}` on
`{f ≠ 0}` and that `H = 0` where `f = 0`. Cauchy–Schwarz then rests on the pointwise bound
`r|H(rz,rξ)| ≤ Φ_{G_{r,ξ}}(z)^{1/2} |f(rz,rξ)|^{s/2}`.

For `2 < p < 3` we have `N = 0`, so `H = h`. At a zero of `f`,
`h = f·𝓛f + (q−1)(z₁−z₂)∂₁f∂₂f = (q−1)(z₁−z₂)∂₁f∂₂f`, which need not vanish.

*Example:* `f = z₁ + 2z₂ − 1` at `(z₁,z₂) = (1/2, 1/4) ∈ K`. There `f = 0` and `𝓛f = 1`, but
`h = (q−1)/2 ≠ 0`, while the right side of the pointwise bound is `0`, because `Φ` carries
the indicator `1_{f≠0}`.

*No other choice of `N` helps.* The constraint `q−2 ≤ N ≤ 2q−2` forces `N = 0` when
`q < 3/2`. With `N ≥ 1` one would need `∬|f(rz,rξ)|^s` for some `s > p`, which `‖f‖_{H^p}`
does not control (take `f(z) = g(ξ₁)` with `g ∈ H^p \ H^s`).

*Repair.* The integral inequality is still true, because the bad set
`{f(rz,rξ) = 0, h(rz,rξ) ≠ 0}` is `μ⊗μ`-null for each `ξ`. Proof by `z₂`-slices: fix `z₁`
and let `φ = F(z₁,·)`.
* If `φ ≡ 0` on `𝔻`, then `∂₂F(z₁,·) ≡ 0`. Hence `h_qF(z₁,·) = F·𝓛F + (q−1)δ∂₁F∂₂F ≡ 0`
  and the section is empty.
* Otherwise the zeros of `φ` are codiscrete-complement in `𝔻`, hence `μ`-null.
  (Mathlib: `AnalyticOnNhd.preimage_zero_mem_codiscreteWithin` plus
  `ae_restrict_le_codiscreteWithin`; tested below.)
* Tonelli finishes (`measure_prod_null`). Measurability: use the piecewise modification on
  `bidisc`.

Apply the lemma to `F = G_{r,ξ}`, using `h_q G_{r,ξ}(z) = r·h(rz,rξ)` (`hq_dilation`). This
gives the pointwise bound for `μ⊗μ`-a.e. `z`, for every `ξ`; then use `lintegral_mono_ae`.
For `N ≥ 1` the lemma is not needed, but using it uniformly costs nothing.

Tested sub-lemma (elaborates):

```lean
example {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ unitDisc) {x : ℂ} (hx : x ∈ unitDisc) (h0 : φ x ≠ 0) :
    ∀ᵐ w ∂diskMeasure, φ w ≠ 0 := by
  have h1 : φ ⁻¹' {0}ᶜ ∈ codiscreteWithin unitDisc :=
    hφ.preimage_zero_mem_codiscreteWithin h0 hx (isConnected_ball (by norm_num))
  have h2 : φ ⁻¹' {0}ᶜ ∈ ae (volume.restrict unitDisc) :=
    ae_restrict_le_codiscreteWithin measurableSet_ball h1
  unfold diskMeasure
  exact (Measure.ae_smul_measure_le _) h2
```

The notebook entry N12 repeats the faulty claim and must be corrected (see the last section).

### M2. `lintegral_torusMeasure_succ` / `lintegral_torusMeasure₂` require `Measurable f`; the integrands in 10–12 are not measurable

This is an interface problem, not a mathematical one. Every function in modules 10–12
(`g`, `f`, `f(r•·)`, the merged `g(w, cons w ζ)`) is only assumed analytic on a ball. Off the
ball it is arbitrary, so `ζ ↦ ∫⁻ w, ‖g(w,ζ)‖ₑ^p ∂ν_k` and `z ↦ ‖f(r•z)‖ₑ^p` are in general
**not** `Measurable`. They are `AEMeasurable` for the torus/disc measures, since those are
concentrated in the closed unit polydisc, where the functions are continuous.

The two splitting lemmas are used at least in:
* 11 §2 (`∫∫ dm dm = ∫ dm₂` after `step_le`);
* the merge step in 12 §2;
* the base `J_1^{(n)}(g₁) = ∫_{𝕋^{n+1}}`;
* the splitting `𝕋^d = 𝕋² × 𝕋^{d−2}` in Step A;
* Tonelli in Step B.

With the current hypotheses, each use needs a detour through a piecewise modification of the
integrand. The `AEMeasurable` versions are true and short; the first was proved in Lean as
follows (elaborates):

```lean
example {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℝ≥0∞}
    (hf : AEMeasurable f (torusMeasure (n + 1))) :
    ∫⁻ z, f z ∂torusMeasure (n + 1) =
      ∫⁻ ζ, ∫⁻ w, f (Fin.cons w ζ) ∂circleMeasure ∂torusMeasure n := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => circleMeasure) 0
  have e' := e.symm
  unfold torusMeasure at hf ⊢
  rw [← e'.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hf' : AEMeasurable (fun x => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm x))
      (circleMeasure.prod (Measure.pi fun _ : Fin n => circleMeasure)) :=
    hf.comp_quasiMeasurePreserving e'.quasiMeasurePreserving
  rw [lintegral_prod_symm _ hf']
  congr 1; ext ζ; congr 1; ext w
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
```

**Recommendation:** change both signatures to `AEMeasurable` now, before WP 3/7/8 start (exact
text in the suggested changes below). Both lemmas belong to `Basic.Measures`, which is outside
this review's files, but modules 10–12 are their main users.

---

## Minor issues

1. **`defect_lower_bound`, `ofReal` of a possibly negative real.** The truncation is harmless.
   * On `𝔻×𝔻`, `−greenFn ≥ 0` (`greenFn_nonpos`; on the diagonal Lean's `log 0 = 0` gives `0`).
   * `defectDensity ≥ 0` everywhere: a real `rpow` of a positive base times a square, and `0`
     on the zero branch. This holds even when `2q−4 < 0`.
   * `2(p/2)² > 0`.
   * `(diskMeasure.prod diskMeasure)((𝔻×𝔻)ᶜ) = 0`.

   So `ofReal` truncates nothing on the support, and the statement is equivalent to its
   real-valued form. Numerically, the constant is the sharp one (see the top of this review).

2. **Full support of `μ⊗μ` is used but not declared.** It is needed in 11 §3 step 4
   ("a.e. → everywhere on `{f ≠ 0}`") and in Step B. No module lists it. I proved it in Lean
   (statement in the suggested changes, proof in `/tmp/claude-1000/review10e.lean`, about 15
   lines with `Measure.prod_restrict` and `IsOpen.measure_pos`).

   Also, 11 §3 step 4 does not need "the diagonal is `μ⊗μ`-null". Work on the open set
   `V \ Δ` instead: it is nonempty when `V` is, and `−G > 0` there.

3. **Step B, "H(z,σξ) = 0 for z ∈ int K, ξ ∈ 𝕋^{d−2} (continuity and full support of the
   measures)"** needs the full support of `m_{d−2}` on the torus, which is also not declared.
   There is a shorter route. From `∬_{K×𝕋}|H(z,σξ)| = 0` for every σ, use continuity of
   `z ↦ ∫_𝕋|H(z,σξ)|dm` together with minor issue 2 to get `∫_𝕋|H(z,σξ)|dm_{d−2} = 0` for all
   `z ∈ int K` and all `σ ∈ (0,1)`. That is `hardyNormPow (d-2) 1 (fun ξ => H (z,ξ)) = 0`, and
   `eqOn_zero_of_hardyNormPow_eq_zero` (p = 1) gives `H(z,·) ≡ 0` on `𝔻^{d−2}` directly. This
   reuses an existing lemma instead of re-running "Poisson majorization as in 01 §3.10".

4. **Step B, "letting r→1 with σ fixed (uniform continuity …)".** Correct, but Fatou alone
   suffices: `H(rz,σξ) → H(z,σξ)` pointwise by continuity, and `∬ liminf ≤ liminf ∬ ≤ lim L(r) = 0`.
   This avoids a compactness argument in Lean.

5. **Step B, the constant `c_K`.** Explicitly, `c_K = log(5/4)`. For `|z_j| ≤ 1/2`,
   `1−ρ² = (1−|z₁|²)(1−|z₂|²)/|1−z₁z̄₂|² ≥ 9/25`, so `ρ ≤ 4/5`. The condition
   `|z₁−z₂| ≥ 1/4` serves only to avoid Lean's convention `greenFn z z = 0`; worth one sentence
   in the note.

6. **12 §2, "for `m_n`-a.e. ζ′ (‖ζ′‖ = 1)".** This is false for `n = 0` (`‖ζ′‖ = 0`). Use
   `‖ζ′‖ ≤ 1`, which is all that is needed for `(z₁,z₂) ↦ g(z₁, cons z₂ ζ′)` to be analytic on
   `ball 0 R`.

7. **Missing interface declarations for WP 8.** Module 12 relies on objects with no Lean
   declaration:
   * the full chain (12 §2, used with `k = 2` in Step A);
   * the d-variable function `h` and its analyticity on `𝔻^d`, needed for `torus_mean_mono`
     and the identity theorem. This is not automatic, because `hq` is defined via Wirtinger
     derivatives of 2-variable slices;
   * permutation invariance of `hardyNormPow` (Step C).

   The policy allows helper lemmas, but these fix how Steps A–D fit together and should be in
   the scaffold (exact text below; all elaborate). Permutation invariance of `torusMeasure` is
   5 lines via `measurePreserving_arrowCongr'` (tested):

   ```lean
   example (d : ℕ) (σ : Equiv.Perm (Fin d)) :
       MeasurePreserving (fun z : Fin d → ℂ => z ∘ σ) (torusMeasure d) (torusMeasure d) := by
     have h := measurePreserving_arrowCongr' (fun _ : Fin d => circleMeasure)
       (fun _ : Fin d => circleMeasure) σ.symm (MeasurableEquiv.refl ℂ)
       (fun _ => MeasurePreserving.id _)
     unfold torusMeasure
     convert h using 1
     ext z i
     simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
   ```

   `diag (fun z => f (z ∘ σ)) = diag f` holds by `rfl`.

8. **Step D, choice of pairs.** The adjacent pairs `(1,2),(2,3),…` need general permutations.
   The pairs `(0,j)`, `j = 1,…,d−1`, work equally well: from `(w,w,z*₂,…)` set `z₀ = z₂ = w`,
   and so on. They need only the transpositions `Equiv.swap 1 j` applied to the `(0,1)` result.
   This is simpler bookkeeping in Lean.

9. **`d = 2` in `ne_zero_of_polydisc_eq` / `polydisc_bergman_eq_hardy_iff`.** The note offers
   two routes: reduce to module 11, or transport via `hardyNormPow_fin_two`. The general
   Steps A–D with `n = 0` work verbatim (`torusMeasure 0` is a Dirac mass, no permutations
   needed), and avoid `divDiff_fin_two` and the univalence/area translation. I recommend
   proving `hPair_eq_zero_of_eq` for all `d = n+2` uniformly.

10. **Redundant clause.** In `polydisc_bergman_eq_hardy_iff`, `(∀ z ∈ polydisc d, divDiff a z ≠ 0)`
    is implied by `exp (ℓ z) = divDiff a z`. It is harmless and mirrors the paper, so keep it,
    but say so in the docstring so that nobody tries to prove it separately. Likewise, in the
    (⇐) direction the finiteness `bergmanNormPow d 2 (iteratedDeriv (d-1) a) < ⊤` is not
    used: `hardyNormPow_divDiff` gives the equality without it.

11. **11 §4 (⇐).** Analyticity of `F = divDiff₂ a` can be taken from `F = exp ∘ ℓ` on the bidisc
    instead of `analyticOnNhd_divDiff₂`. Either works; the note is correct.

12. **10 §3, Fatou "along `𝓝[>] 0`".** This is fine: Mathlib's `lintegral_liminf_le'` takes any
    `[IsCountablyGenerated u]` filter (tested with `𝓝[>] 0`). Dominated convergence along the
    same filter is `tendsto_integral_filter_of_dominated_convergence`. Measurability is easiest
    from the global measurability of `greenFn` (a composition of measurable maps) times the
    continuity of `𝒬u_ε` on `ball 0 R`, rather than "continuous off the diagonal".

13. **`chainIntegral_merge_le` typing.** `Fin.cons x.1 x.2` elaborates as intended
    (`Fin (n+1) → ℂ`). The analyticity hypothesis on `ball 0 R ⊆ ℂ × (Fin (n+1) → ℂ)` (sup norm)
    is what the merge step needs. The merged function maps `ball 0 R` into itself, because
    `‖(w, cons w ζ)‖ = ‖(w, ζ)‖`. The index bookkeeping is right:
    `chainMeasure (k+1) = weightedDiskMeasure (k+1)` for `k ≥ 1`, and `(k+1)−1 = k`.
    `hk : 1 ≤ k` is necessary: `chainMeasure 0 = weightedDiskMeasure 0 = 0` by the
    truncated-subtraction weight, which would make the right side `0`.

---

## Detailed verification notes (for the record)

* **`step_le`** (k ≥ 2). `green_bidisc_chain` with `u_ε = regPow (p/2) ε g` (`C^∞` on
  `ball 0 R`). Since `−G ≥ 0` and `𝒬_k u_ε ≥ 0` (`Qop_regPow_nonneg`, any `c₁, c₂`), the
  Green term `−(2/(k−1)²)∫∫G𝒬_k u_ε` is `≥ 0`. Dominated convergence as ε↓0 with bound
  `(sup|g|²+1)^q`. Correct. `k = 2` gives `ν₁ = m`, matching Lemma 1.2.
* **`defect_lower_bound`.** `2T_ε = ∫u_ε dm₂ − ∫Du_ε dμ`. Pointwise, `liminf 𝒬u_ε ≥ q²Φ_g`
  (`tendsto_Qop_regPow` where `g ≠ 0`; `Φ_g = 0` where `g = 0`). Fatou gives
  `2q²∬(−G)Φ ≤ ∫|g|^p dm₂ − ∫|Dg|^p dμ`. Correct, also for `p = 2` (`Φ = |𝓛g|²` on `{g≠0}`).
* **`diag_bergman_le_hardy`.** Write `f(r•(w,w)) = diag₂ f (↑r*w)`. Then `step_le` (k = 2)
  for `f(r•·)`, analytic on `ball 0 (1/r)`; the splitting; `lintegral_le_hardyNormPow₂`; and
  `bergmanNormPow_le_liminf`. Correct.
* **`ne_zero_of_diag_bergman_eq_hardy`** (11 §3). Step by step:
  1. `B_r + Θ_r ≤ H < ⊤` and `B_r → H`, so `Θ_r → 0` (ENNReal subtraction with `H < ⊤`).
  2. `hq_dilation` gives `Φ_{f_r}(z) = r²|f(rz)|^{2q−4}|h_qf(rz)|²·1`, which converges to
     `Φ_f(z)` where `f(z) ≠ 0`.
  3. Fatou along `𝓝[<] 1`.
  4. a.e. → everywhere on `V \ Δ`.
  5. Identity theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`, valid
     on any normed space; tested on `Fin 3 → ℂ`).
  6. `Df ≢ 0`, since otherwise `‖f‖ = 0` and then `f ≡ 0`.
  7. `rigidity` (q > 1).

  All steps are correct.
* **`diag_bergman_eq_hardy_iff`.**
  * (⇒): `exists_analytic_log` on the convex bidisc; `F = e^{qλ}`, `|F|² = |f|^p` on the
    bidisc (hence a.e. for both measures); `rudin_bidisc_eq_iff`; `F ≠ 0` gives `a` univalent
    (`injOn_of_divDiff₂_ne_zero`); area via `volume_image_eq`; `ℓ = qλ`.
  * (⇐): the area bound gives `‖a'‖_{A²} < ∞`; then `hardyNormPow₂_divDiff₂` and
    `rudin_bidisc_eq_iff`, using `|e^{(2/p)ℓ}|^p = |e^ℓ|²`.
  * `hHp` is needed only for (⇒): with both sides `= ⊤`, equality says nothing.
  * All branches `e^{(2/p)(ℓ+2πik)}` and all unimodular multiples are covered by the
    existential over `a` and `ℓ`, so the right side is exactly the set of extremals.
  * Values off the bidisc are invisible to both norms and to the conclusions (`EqOn … bidisc`).
* **Chain** (12 §2). Merge step = splitting + `step_le` at index `k+1` on slices. The induction
  `n → n+1` uses `cons w (fun _ => w) = fun _ => w`. The base `J_1^{(n)}(f(r•cons·)) =
  ∫_{𝕋^{n+1}}|f(r•ζ)|^p`. Correct.
* **Step A.** Two inputs:
  * `C(r) ≤ B(r)`: full chain from `k = 2`, `n = d−2`.
  * `B(r) + ε(r) ≤ A(r) ≤ H`: `defect_lower_bound` on slices plus the splitting.

  Then `ε(r) ≤ H − C(r) → 0` by `tendsto_bergman_dilation` (k = d). Correct.
* **Step B.**
  * The exponent: `N = ⌊p−2⌋` gives `s = 2N−p+4 ∈ (p−2, p]`, so `0 < s ≤ p` and
    `|f|^s ≤ max(1,|f|^p)`.
  * Cauchy–Schwarz (`ENNReal.lintegral_mul_le_Lp_mul_Lq`, exponents 2, 2) uses
    `∬_KΦ ≤ ε(r)/(2q²c_K)`.
  * Poisson bound: `P(z,ζ) ≤ (1+|z|)/(1−|z|) ≤ 3` for `|z| ≤ 1/2`. Applying it in `z₁` and
    then `z₂` to the functions `w ↦ f(rw,·,·)`, which are analytic for `|w| < 1/r`, at `t = 1`
    gives `∬_{K×𝕋} |f(rz,rξ)|^p ≤ 9A(r)`.
  * Monotone means: `torus_mean_mono` (p = 1, `R = 1`, radii `σ ≤ r < 1`) applied to
    `ξ ↦ H(rz,ξ)`, which is analytic on `ball 0 1` because `|rz_j| ≤ 1/2`.
  * Limit r → 1, then `H ≡ 0` on `int K × 𝔻^{d−2}`; the identity theorem gives `H ≡ 0`, and
    `h = H/f^N` on `{f≠0}` gives `h ≡ 0`.
  * All correct for `N ≥ 1`. For `N = 0` it is correct after the null-set repair of M1.
* **Step C.** `f∘σ` is analytic on the polydisc with the same Hardy norm (`Measure.pi` is
  invariant, tested) and the same diagonal (`rfl`), so it is again extremal. Correct.
* **Step D.** The slice `(z₁,z₂) ↦ f(cons z₁ (cons z₂ ξ))` with `ξ ∈ 𝔻^{d−2}` is analytic on the
  bidisc, and its `hq` is `h(cons z₁ (cons z₂ ξ)) = 0`. `rigidity` gives: if `f(z) = 0`, then
  the slice vanishes on its diagonal. Propagation reaches `D_d f ≡ 0`, hence `‖f‖ = 0` and
  `f ≡ 0`, a contradiction. Correct.
* **`polydisc_bergman_eq_hardy_iff`** (⇒/⇐). Same as for `d = 2`, with `rudin_polydisc_eq_iff`,
  `hardyNormPow_divDiff` and `divDiff_diag`. Correct; see minor issue 10.

---

## Suggested statement changes (exact Lean text)

**No change is needed to any of the eleven declarations under review.** The following are
additions, plus one signature change in `Basic.Measures`. All elaborate against the current
scaffold (tested with `sorry` bodies; the proofs quoted above were checked).

### (a) `RudinDiag/Basic/Measures.lean` (for M2)

```lean
/-- The splitting `m_{n+1} ≅ m × m_n` along `Fin.cons`. -/
theorem lintegral_torusMeasure_succ {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℝ≥0∞}
    (hf : AEMeasurable f (torusMeasure (n + 1))) :
    ∫⁻ z, f z ∂torusMeasure (n + 1) =
      ∫⁻ ζ, ∫⁻ w, f (Fin.cons w ζ) ∂circleMeasure ∂torusMeasure n := by
  sorry

theorem lintegral_torusMeasure₂ {f : ℂ × ℂ → ℝ≥0∞} (hf : AEMeasurable f torusMeasure₂) :
    ∫⁻ z, f z ∂torusMeasure₂ = ∫⁻ ζ, ∫⁻ w, f (w, ζ) ∂circleMeasure ∂circleMeasure := by
  sorry

/-- `μ ⊗ μ` charges every nonempty open subset of the bidisc. -/
theorem diskMeasure_prod_pos_of_isOpen {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hsub : U ⊆ bidisc)
    (hne : U.Nonempty) : 0 < (diskMeasure.prod diskMeasure) U := by
  sorry
```

### (b) `RudinDiag/Defect.lean` (for M1)

```lean
/-- Zeros of `F` at which `h_q F ≠ 0` form a `μ ⊗ μ`-null set.  (On a `z₂`-slice where
`F(z₁,·) ≡ 0` also `∂₂F ≡ 0`, so `h_q F = 0`; otherwise the zeros of the slice are
`μ`-null.)  Needed in Step B of Theorem 3.2 when `⌊p - 2⌋ = 0`, i.e. `2 < p < 3`. -/
theorem ae_hq_eq_zero_of_eq_zero (q : ℝ) {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F bidisc) :
    ∀ᵐ z ∂(diskMeasure.prod diskMeasure), F z = 0 → hq q F z = 0 := by
  sorry
```

### (c) `RudinDiag/Polydisc.lean` (interface for WP 8)

```lean
/-- The full restriction chain `(eq:chain)` from level `k`. -/
theorem chainIntegral_full_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p) (n : ℕ)
    {g : ℂ × (Fin n → ℂ) → ℂ} (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, fun _ => w)‖ₑ ^ p ∂chainMeasure (k + n) ≤ chainIntegral k n p g := by
  sorry

/-- The function `h` of the proof of Theorem 3.2, built from the variables `z₀, z₁`. -/
def hPair (q : ℝ) {n : ℕ} (f : (Fin (n + 2) → ℂ) → ℂ) (z : Fin (n + 2) → ℂ) : ℂ :=
  hq q (fun x : ℂ × ℂ => f (Fin.cons x.1 (Fin.cons x.2 (Fin.tail (Fin.tail z))))) (z 0, z 1)

theorem analyticOnNhd_hPair (q : ℝ) {n : ℕ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) :
    AnalyticOnNhd ℂ (hPair q f) (polydisc (n + 2)) := by
  sorry

/-- Steps A–B: for an extremal, `h` (built from `z₀, z₁`) vanishes identically. -/
theorem hPair_eq_zero_of_eq {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) :
    ∀ z ∈ polydisc (n + 2), hPair (p / 2) f z = 0 := by
  sorry

/-- Step C: permutation invariance of the Hardy norm (the diagonal is invariant by `rfl`). -/
theorem hardyNormPow_comp_perm {d : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin d)) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => f (z ∘ σ)) = hardyNormPow d p f := by
  sorry
```

Optionally, document the redundancy in `polydisc_bergman_eq_hardy_iff`. Docstring addition:
"the nonvanishing clause is implied by the logarithm clause and is kept for fidelity with
the paper".

---

## Notes for the source notebook

Corrections to existing entries:

* **N12 (Gap/Simplification): correct the Step B summary.** "with `N = ⌊p−2⌋` chosen so that
  `|hf^N| ≤ Φ^{1/2}|f|^{s/2}`" is false at zeros of `f` when `N = 0` (`2 < p < 3`). There
  `h = (q−1)(z₁−z₂)∂₁f∂₂f`; example: `f = z₁+2z₂−1` at `(1/2,1/4)`. The bound holds only
  `μ⊗μ`-a.e. in `z`, by the slice argument of M1. Add: "for `2 < p < 3` one needs that
  `{f = 0, h ≠ 0}` is null in every slice (`ae_hq_eq_zero_of_eq_zero`)".
* **N10 (Gap): the "iff" at l. 233–234.** Only the "only if" direction is used. It needs
  `∫_{𝕋²}|f_r|^p ≤ ‖f‖^p` (the definition) and `∫|Df_r|^p → ‖Df‖^p`. The entry's sentence
  "the defect … tends to `‖f‖^p − ‖Df‖^p`" is stronger than what is proved or needed:
  convergence of `∫_{𝕋²}|f_r|^p` to `‖f‖^p` would need monotone means. That is only relevant
  for the unused "if" direction.

New entries (proposed):

* **Clarification (l. 237–238).** The second Fatou application (r→1) needs three facts:
  * the dilation identity `𝓛(f_r^{p/2})(z) = r·𝓛(f^{p/2})(rz)` for branches; in the
    formalization this is `hq_dilation`;
  * `f(rz) ≠ 0` for `r` near 1 when `f(z) ≠ 0`;
  * the region switches from `{f_r ≠ 0}` (integrand at radius `r`) to `{f ≠ 0}` (limit).

  All of this is routine but implicit.
* **Gap (l. 339), the d-analogue of N10.** "By (3.5), we have `I_2 → ‖f‖^p`" uses
  `‖D_d f_r‖^p_{A^p_d} → ‖D_d f‖^p_{A^p_d}` (`tendsto_bergman_dilation` with `k = d`) and the
  equality `‖D_d f‖ = ‖f‖`.
* **Formalization: measurability.** Functions analytic only on a ball are arbitrary outside it.
  Tonelli/splitting lemmas must therefore take `AEMeasurable` hypotheses, using that `m`, `μ_k`
  and `m_d` are concentrated on the closed unit (poly)disc (M2).
* **Simplification (l. 348): pairs `(1, j)` instead of adjacent pairs.** Propagating zeros
  along the pairs `(z₁,z_j)`, `j = 2,…,d`, each time with the same `w`, also reaches
  `(w,…,w)`, and needs only transpositions in Step C.
* **Clarification (l. 59).** The quotient `(a(z₁)−a(z₂))/(z₁−z₂)` is understood as `a'(z₁)` on
  the diagonal. The formalization uses `dslope`. Trivial, but it should be stated, since the
  claim "nonvanishing iff univalent" relies on `a' ≠ 0` on the diagonal (cf. N11).
* **Formalization (Theorem 3.2 statement, l. 285).** With branches formalized as `∃ℓ, e^ℓ = a[z]`,
  the hypothesis "`a[z]` does not vanish" is implied; it is kept for fidelity. Similarly, in the
  converse direction the hypothesis `a^{(d−1)} ∈ A²_d` follows from `f ∈ H^p` and is not needed
  to prove equality.
* **Check (scripts).** It may be worth adding to `scripts/checks/` the numerical check of the
  `ε → 0` defect identity `∫_{𝕋²}|g|^p − ∫|Dg|^p = 2q²∬(−G)|g|^{2q−4}|h_q g|²` for a zero-free
  `g`. For `g = 3+z₁+z₂`, `p = 3`, the two sides agree to `10⁻⁵` relative error (tensor
  Gauss–Legendre in polar coordinates; the integrand `(−G)|z₁−z₂|²` is continuous). This
  confirms the constant `2(p/2)²` used in `defect_lower_bound` and in Step A.
