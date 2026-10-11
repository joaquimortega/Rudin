# Review of blueprint modules 02–04 (Wirtinger calculus, operators, positivity)

Scope: `blueprint/modules/02-wirtinger.md`, `03-operators.md`, `04-positivity.md`;
`RudinDiag/Wirtinger.lean`, `RudinDiag/Operators.lean`, `RudinDiag/Positivity.lean`;
paper §1 (𝓛, 𝒬, `16𝒬u = Δ₁Δ₂(|δ|²u)`), proof of Lemma 1.2 (Δ₁U), Lemma 2.3, `eq:Lkdef`/16𝒬_k,
Lemma 3.5, and the use of `h` in Lemma 2.5 / Theorem 3.2. Throughout δ = z₁ − z₂.

## Method

* **Elaboration.** Every statement was `#check`ed with `pp.numericTypes`. The zpow, npow and rpow
  forms elaborate as intended:
  * `Lop_weighted_eq_paper`: `(x.1 - x.2) ^ ((2 : ℤ) - ↑k)` is a zpow, and `(y.1 - y.2) ^ (k - (1 : ℕ))` is an npow.
  * `Wk_eq_paper`: `‖δ‖ ^ ((4 : ℤ) - 2 * ↑k)` is a zpow on ℝ, and `‖δ‖ ^ (2 * k - 2)` is an npow.
  * `tendsto_Qop_regPow`: `‖f z‖ ^ ((2 : ℝ) * q - 4)` is an rpow, while `q ^ 2` and `‖hqc‖ ^ 2` are npows.
  * `Lop_exp_mul_log`: `cexp ((↑q - 2) * ℓ z)`.
  * `contDiffAt_wirt`: `ContDiffAt ℝ (↑n + 1)`.
* **Hand and sympy recomputation.** Scratch scripts recomputed the following. Each check is
  symbolic, for generic holomorphic `f` and generic `U(z₁,z₂,z̄₁,z̄₂)` unless stated otherwise.
  * `eq:quadratic` for **complex** c₁, c₂ and symbolic q, in both orders 𝓛(𝓛̄u) and 𝓛̄(𝓛u).
  * `eq:chainrule`.
  * The two Step-2 formulas of 04 §3.
  * The completion of the square.
  * The discriminant polynomial.
  * The ε→0 limits of A, B, C, and the limit formula `q²x^{q-2}|fX+(q-1)E|²`.
  * `𝒬|f|² = |𝓛f|²` for complex constants.
  * `𝓛𝓛̄ = 𝓛̄𝓛` for arbitrary, even unrelated, constant pairs.
  * `Lop_exp_mul_log`.
  * The Lemma 2.5 identity `f∂₂g+(q-1)g∂₂f = q h_q f`.
  * `Δ₁(|δ|^{2k-2}u) = |δ|^{2k-4}W_k u` identically (k = 2..7).
  * The swap defect `𝓛(F∘σ)+(𝓛F)∘σ = (c₁+c₂)(∂₁+∂₂)(F∘σ)`.
  * By hand: the two displayed expansions of `¼∂̄₂W_k` and `¼∂₂∂̄₂W_k` in 03 §3, and the
    nine-term expansion of 𝒬_k u.

  `scripts/checks/symbolic_identities.py` was also re-run, and every check passed.
* **Lean feasibility.** I wrote scratch proofs in `/tmp/claude-1000/review02*.lean`, run with
  `lake env lean` and importing `RudinDiag.Positivity`. All of the following compile without `sorry`:
  * `wirt_of_differentiableAt` and `wirtBar_of_differentiableAt`.
  * `laplacian_eq_four_wirt_wirtBar` (about 25 lines), using `ContDiffAt.isSymmSndFDerivAt`,
    `ContDiffAt.fderiv_right`, `laplacian_eq_iteratedFDeriv_complexPlane` and `iteratedFDeriv_two_apply`.
  * `wirt_conj` **without** its differentiability hypothesis, via `conjCLE.comp_fderiv`.
  * A two-variable germ-congruence lemma `d₁_congr_nhds` and `EventuallyEq.d₁`.
  * A real-outer chain rule `wirt_ofReal_comp`.
  * `ContDiffAt ℝ n (regPow q ε f) z` for every `n : WithTop ℕ∞`, including ω.
  * `Wk_diag`.
  * Chaining `contDiffAt_d₁b`/`contDiffAt_d₁` from C⁴ to C³ to C², using `exact_mod_cast`.
  * The definitional swap identities `d₁ (u ∘ swap) = d₂ u ∘ swap`, `d₂ (u ∘ swap) = d₁ u ∘ swap` and
    `d₁ (d₂ (u ∘ swap)) = d₂ (d₁ u) ∘ swap`, all by `rfl`.

  Every Lean statement proposed in §5 below elaborates when stated with `sorry`.
* **Mathlib API.** Every lemma cited in the three notes exists. Their signatures:
  * `ContDiffAt.isSymmSndFDerivAt {n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 2 ≤ n)`. The
    side condition `minSmoothness ℝ 2 = 2` holds by `simp` (`minSmoothness_of_isRCLikeNormedField`).
  * `laplacian_eq_iteratedFDeriv_complexPlane (f : ℂ → F) : Δ f = fun x ↦ iteratedFDeriv ℝ 2 f x ![1,1] + iteratedFDeriv ℝ 2 f x ![I,I]`.
  * `iteratedFDeriv_two_apply (f) (z) (m : Fin 2 → E) : iteratedFDeriv 𝕜 2 f z m = fderiv 𝕜 (fderiv 𝕜 f) z (m 0) (m 1)`.
    It is unconditional.
  * `HasDerivAt.complexToReal_fderiv {f : ℂ → ℂ} (h : HasDerivAt f f' x) : HasFDerivAt f (f' • (1 : ℂ →L[ℝ] ℂ)) x`.
  * `ContDiffAt.fderiv_right (hf : ContDiffAt 𝕜 n f x₀) (hmn : m + 1 ≤ n) : ContDiffAt 𝕜 m (fderiv 𝕜 f) x₀`.
  * Other lemmas that exist: `Filter.EventuallyEq.fderiv_eq`, `laplacian_congr_nhds`, `fderiv_const_mul`,
    `AnalyticOnNhd.fderiv`, `AnalyticAt.eventually_analyticAt`, `ContDiffAt.eventually` (needs `n ≠ ∞`),
    `Real.hasDerivAt_rpow_const`, `Real.continuousAt_rpow_const`, `Real.rpow_add`, `Real.rpow_sub_one`,
    `Complex.ofReal_cpow`, `Complex.ofReal_zpow`, `Complex.normSq_eq_norm_sq`,
    `Complex.hasStrictDerivAt_cpow_const` and `contDiff_norm_sq`.

---

## 1. Summary verdict

**No blocking issues.** Every Lean statement in the three files is true as stated. Each is also a
faithful rendering of the paper (or a correct generalisation of it).

* **Hypothesis strength.** No statement is undermined by junk values.
  * Each statement that involves second- or fourth-order Wirtinger derivatives carries
    `ContDiffAt ℝ 2` or `ContDiffAt ℝ 4` at the point. This is enough because, for a finite order,
    `ContDiffAt` propagates to a neighbourhood (`ContDiffAt.eventually`), and `fderiv` of a Cⁿ⁺¹ map
    is Cⁿ at the point.
  * Each statement about holomorphic `f` carries `AnalyticAt`, which propagates to a neighbourhood
    (`AnalyticAt.eventually_analyticAt`). So the formulas for derivatives of order ≤ 4 can be
    established on a neighbourhood and differentiated again.
  * `regPow` uses the real `rpow` with base ≥ ε > 0, so it is real-analytic wherever `f` is analytic.
    There are no junk values.
* **Explicit formulas.** Every explicit formula is correct for arbitrary complex constants. This
  depends on `LbarOp` using `conj c₁`, `conj c₂`, which is essential for positivity (see N23 below).

The weak points are in the **implementation plan and the API**:
* The `iteratedFDeriv` hint for the fourth-order identities is not supported by Mathlib for C⁴
  functions (M1).
* The positivity computation needs a chain rule with a *real* outer function, which the API lacks (M2).
* A two-variable germ-congruence lemma is missing, and the "neighbourhood versions" pattern is
  mis-specified (M3).
* The Wirtinger API as stated is far from sufficient for the 03/04 computations (M4).
* Several lemmas that downstream modules need are not provided (M5): smoothness of `regPow`,
  continuity of `Qop`/`Wk`, analyticity of `Lop c f`/`crossTerm f`, and an explicit formula for `hq`.

## 2. Blocking issues (false, unprovable or unfaithful statements)

None. The per-statement record follows, with the reason each hypothesis suffices.

**`Wirtinger.lean`**
| Declaration(s) | Verdict |
| --- | --- |
| `wirt_congr`, `wirtBar_congr` | true (`EventuallyEq.fderiv_eq`) |
| `wirt_of_differentiableAt`, `wirtBar_of_differentiableAt` | true; proved in scratch |
| `wirt_conj`, `wirtBar_conj` | true, and true **without** the hypothesis (proved in scratch) |
| `wirt_add`, `wirt_const_mul`, `wirt_mul` and their `Bar` versions | true |
| `wirt_comp`, `wirtBar_comp` (holomorphic outer function) | true: `D(F∘φ) = F'(φ z)·Dφ` |
| `wirt_comp_holomorphic`, `wirtBar_comp_holomorphic` | true by (W): the factors are `a = g'` and `ā` |
| `wirt_wirtBar_comm`, `laplacian_eq_four_wirt_wirtBar` | true under C² at `z`: `fderiv φ` is C¹ at `z`, so `wirtBar φ` is differentiable at `z`, and the second derivative is symmetric. Proved in scratch. |
| `contDiffAt_wirt`/`Bar` and `contDiffAt_d₁`/`d₁b`/`d₂`/`d₂b` | true. The two-variable versions need `ContDiffAt.eventually` (`n+1 ≠ ∞`). |
| `d₁_eq_fderiv` and its siblings | true: `D(u∘ι)(z₁)v = Du(z)(v,0)` with `ι w = (w, z.2)` |
| six commutation lemmas | true under C² at `z`. They cover all six pairs of the four operators. |
| `lap₁_eq`, `lap₂_eq` | true. `d₁ (d₁b u) z` reduces definitionally to `wirt (wirtBar (fun w => u (w, z.2))) z.1`. |
| `d₁b_of_differentiableAt` and its siblings | true |

**`Operators.lean`**
| Declaration | Verdict |
| --- | --- |
| `Lop_eq_paper` | true under C² |
| `Lop_weighted_eq_paper` | true. Near `z`, δ ≠ 0, so the inner expression equals `(k-1)u + δ∂₁u` on a neighbourhood (zpow algebra, `Nat.cast_sub`). Then apply `d₁_d₂_comm`. |
| `Qop_eq_Lbar_L` | true under C⁴, for arbitrary constants (even unrelated pairs) |
| `Wk_eq_paper`, `Wk_two_eq` | true |
| `Wk_diag` | true unconditionally, because the junk values are multiplied by 0. Proved by `simp [Wk]; ring`. |
| `sixteen_Qop_eq_lap₂_Wk` | true for **every** `k : ℕ`, since the identity is polynomial in k |
| `sixteen_Qop_eq_lap_lap` | true, but it needs Δ₁Δ₂ = Δ₂Δ₁ on C⁴, which is not in the API (m6) |
| `Qop_normSq` | true. `AnalyticAt` suffices, and the constants may be complex. |
| `Lop_dilation`, `hq_dilation` | true for **all** real r. For r = 0 both sides are 0 (`f(0 • x)` is constant). For r < 0, `x ↦ r•x` is still ℂ-linear. |
| `hq`, `analyticOnNhd_hq` | true; `IsOpen U` is superfluous |
| `Lop_exp_mul_log` | true (sympy). `hf` is implied by `hℓ` and `hexp`. |
| `hq_swap` | true; `AnalyticAt` at `z.swap` suffices |

**`Positivity.lean`**
| Declaration | Verdict |
| --- | --- |
| `coeffA`/`B`/`C` and `*_eq_deriv` | true for every real q, given `0 < x+ε` |
| `coeff_discriminant` | true for every real q |
| `Qop_regPow` | true for complex constants and for **every real q** (`hq` is superfluous) |
| `Qop_regPow_nonneg` | true. By `Complex.le_def`, `0 ≤ w ↔ 0 ≤ w.re ∧ w.im = 0`, which is exactly what the formula gives (A > 0, discriminant ≥ 0). |
| `positivity_bidisc`, `positivity_weighted` | true; the term-mode proofs compile |
| `hqc_neg_one_one` | true (`ring`) |
| `tendsto_Qop_regPow` | true for every real q: rpow is continuous in ε at the base `x > 0`, and `(‖f‖²)^{q-2} = ‖f‖^{2q-4}` |

## 3. Major issues

**M1. The `iteratedFDeriv` implementation hint (03 §3, `sixteen_Qop_eq_lap₂_Wk`) is not supported by Mathlib for C⁴ functions.**

The hint expresses every derivative monomial through "the symmetric multilinear maps
`iteratedFDeriv ℝ j u z` (j ≤ 4)". Mathlib v4.33 provides symmetry in only two cases:
* the second derivative of a C² map (`ContDiffAt.isSymmSndFDerivAt`, `IsSymmSndFDerivAt.iteratedFDeriv_cons`);
* full permutation symmetry of `iteratedFDeriv` for analytic maps only
  (`ContDiffWithinAt.domDomCongr_iteratedFDerivWithin`, hypothesis `ContDiffWithinAt 𝕜 ω`).

`green_bidisc_chain` needs the identity for C⁴ `u`. So this route would first require proving
symmetry of `iteratedFDeriv ℝ 3` and `ℝ 4` for C⁴ maps. It would also require a conversion lemma
turning nested `d₁ (d₂ (d₁b (d₂b u)))` into `iteratedFDeriv ℝ 4 u z ![…]`; only
`iteratedFDeriv_two_apply` and `iteratedFDeriv_succ_apply_*` exist.

*Recommendation:* use the note's alternative.
1. Normalise derivative orders with **eventual** commutation lemmas and germ congruence (M3), then
   finish with `ring`.
2. The Q_k side has nine monomials:
   * The fourth-order monomial needs three swaps, e.g. `d₁d₂d₁bd₂b → d₂d₁d₁bd₂b → d₂d₁d₂bd₁b → d₂d₂bd₁d₁b`.
   * Each third-order monomial needs one or two swaps.
3. Record in the note that `Qop_eq_Lbar_L` and `sixteen_Qop_eq_lap_lap` have no downstream consumer
   (grep of `blueprint/modules`). With m4, `sixteen_Qop_eq_lap₂_Wk` is then the only proof on the
   critical path that is heavy in commutations.

**M2. Gap in 04 §3, Steps 1–2: the chain rule needed has a *real* outer function, which the API lacks.**

Step 2 applies "for a smooth real function χ …" with χ ∈ {φ, φ', φ'', A_ε, B_ε} composed with the
real-valued x = |f|². `Wirtinger.lean` only has chain rules with a **holomorphic** outer function
(`wirt_comp`, `wirtBar_comp`).

The note's workaround, a holomorphic Ψ(t) = (t+ε)^q with "Ψ^{(m)} agrees with φ^{(m)}
(`Complex.ofReal_cpow`)", does not cover this:
* It handles only χ = φ.
* `ofReal_cpow` is a statement about values (m = 0), not about derivatives.
* One would need holomorphic extensions of φ', φ'', A and B as well, and an identification of their
  complex derivatives with the real lemmas `coeffB_eq_deriv` and `coeffC_eq_deriv`.

*Fix:*
* Add `wirt_ofReal_comp` / `wirtBar_ofReal_comp` and their two-variable versions `d₁_ofReal_comp`, …
  (§5.A). They were proved in scratch in about 10 lines (`HasDerivAt.comp_hasFDerivAt`, `ofRealCLM`).
  With them, `coeffB_eq_deriv` and `coeffC_eq_deriv` apply directly.
* Add explicit derivative lemmas for φ, φ' and φ'', and the identities `A = φ' + xφ''`,
  `B = 2φ'' + xφ'''` (or simply `A' = B`) and `C = B + xB'` (m9).

**M3. Two-variable germ congruence is missing, and the "neighbourhood versions" pattern is mis-specified (02 §4, 03 §3).**

02 §4 says to "conclude pointwise statements by `wirt_congr`". But `wirt_congr` is one-variable.
Passing from `u =ᶠ[𝓝 z] v` on ℂ×ℂ to `d₁ u z = d₁ v z` needs continuity of `w ↦ (w, z.2)`. The
missing lemmas are:
* `d₁_congr_nhds`, and its germ form `EventuallyEq.d₁ : u =ᶠ[𝓝 z] v → d₁ u =ᶠ[𝓝 z] d₁ v` (both proved in scratch);
* the same for `d₁b`, `d₂`, `d₂b`;
* `lap₁_congr_nhds` and `lap₂_congr_nhds`.

These lemmas are what makes "differentiate a neighbourhood formula once more" possible.

Separately restated "neighbourhood versions" of each rule (`EqOn` on open V with `ContDiffOn`) are
**unnecessary**. The pointwise rules (with joint `DifferentiableAt ℝ` hypotheses) already give the
`=ᶠ[𝓝 z]` versions when combined with:
* `ContDiffAt.eventually` (for a finite order) or `AnalyticAt.eventually_analyticAt`;
* `filter_upwards`.

Recommend the filter idiom throughout. It also avoids carrying an open set `V` through every lemma.

**M4. The stated API is insufficient for the 03/04 computations.**

02 §4 acknowledges this only generically. Concretely, the proofs need:
* Two-variable Leibniz, sum, difference, negation, constant-multiple and constant rules for `d₁ d₁b d₂ d₂b`.
* Derivatives of δ and δ̄: `d₁ δ = 1`, `d₂ δ = -1`, `d₁b δ = d₂b δ = 0`, and conjugates.
* Integer powers of δ and δ̄, needed for `Lop_weighted_eq_paper` and `Wk_eq_paper`.
* Conjugation (unconditional): `d₂ (conj ∘ u) = conj ∘ d₂b u`, etc.
* The real-outer chain rule (M2).
* `d₁ |f|² = f̄ d₁ f` and `d₁b |f|² = f conj(d₁ f)` for holomorphic `f`.
* `d₁b f =ᶠ 0` and `d₁ f =ᶠ fun x => fderiv ℂ f x (1,0)` for analytic `f`.
* `AnalyticOnNhd.d₁` and `AnalyticOnNhd.d₂`.
* The chain rule for dilations: `d₁ (u ∘ (r • ·)) z = r * d₁ u (r • z)`.
* The swap identities (`rfl`).
* Eventual versions of the six commutation lemmas.
* `lap₁_lap₂_comm`.

Exact statements are in §5.A. This is roughly 40 small lemmas, and nothing in 03 or 04 can be
proved before them.

**M5. API that downstream modules need is not provided by 03/04.**

(a) **`contDiffOn_regPow`.** Module 10 feeds `regPow q ε g` into `green_bidisc_chain`, whose
hypothesis is `∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)`. Module 10 only asserts "it is C^∞". The pointwise
version, for all orders including ω, was proved in scratch in 8 lines.

(b) **Continuity and boundedness of `Qop c u` and `Wk k u` for C⁴ `u`.** Module 06, Steps 3–5,
says "W and 𝒬_k u are continuous and bounded on the closed bidisc". Module 10's measurability claim
needs the same. Add `contDiffAt_Wk`, `continuousAt_Qop`, and preferably `contDiffAt_Lop`/`contDiffAt_LbarOp`.

(c) **Analyticity of `Lop c f` (general c) and `crossTerm f`.** This is used inside `Qop_normSq` and
`Qop_regPow`: "𝓛f and E behave as constants under 𝓛̄" needs `X` and `E` holomorphic *near* `z`. It
is also used for continuity of the explicit formula in module 10. Only `analyticOnNhd_hq`, for
(c₁, c₂) = (−1, 1), is provided.

(d) **Joint analyticity of the parametric `h` for module 12.** Step B of module 12 uses
`H = h fᴺ`, holomorphic on 𝔻^d, with `h(z) = h_q(f(·,·,ξ))(z₁,z₂)`. `analyticOnNhd_hq` only covers a
fixed two-variable function. The clean route is an explicit formula `hq_eq_fderiv`, expressing
`hq q f z` through `fderiv ℂ`; joint analyticity then follows from `AnalyticOnNhd.fderiv` of the
d-variable function composed with linear maps. This belongs in `Operators.lean` and is not mentioned
in 03.

## 4. Minor issues

**m1. Superfluous hypotheses.** All are harmless. Keep them for faithfulness or drop them for
generality, but consider the unconditional variants.
* `hq : 1 ≤ q` in `Qop_regPow` and `tendsto_Qop_regPow`: both hold for every real q.
* `hU : IsOpen U` in `analyticOnNhd_hq`.
* `hf` in `Lop_exp_mul_log`.
* `(h : DifferentiableAt ℝ φ z)` in `wirt_conj` and `wirtBar_conj`. These are true unconditionally,
  and the unconditional form yields hypothesis-free *function* identities:
  `d₂ (conj ∘ u) = conj ∘ d₂b u` and `LbarOp c u z = conj (Lop c (conj ∘ u) z)` (§5.B).
* `_hk : 3 ≤ k` in `positivity_weighted`, which is there for faithfulness.

**m2. `Wk_eq_paper` has the wrong shape for its only consumer.**
* Module 06, Step 2, needs `Δ₁(|δ|^{2k-2}u) = |δ|^{2k-4}·W_k u`. This holds **everywhere**, for k ≥ 2,
  with ℕ exponents (sympy, k = 2..7).
* `Wk_eq_paper` states the inverse relation with a zpow factor and only off the diagonal.
* Add `lap₁_normPow_mul_eq` (§5.B). `Wk_two_eq` is its k = 2 case, and `Wk_eq_paper` follows from it
  by `zpow` algebra.

**m3. Paper identities without a Lean counterpart.**
* The paper's displayed `16𝒬_k u = Δ₂(|δ|^{4-2k}Δ₁(|δ|^{2k-2}u))` (l. 307) has no Lean statement.
  Add `sixteen_Qop_weighted_eq_paper`. It follows from `Wk_eq_paper` on a neighbourhood off the
  diagonal, plus `lap₂_congr_nhds` and `sixteen_Qop_eq_lap₂_Wk`.
* The README source map lists `eq:chainrule` against declarations that do not state it. Add
  `Lop_regPow` (§5.C), which is also the natural first step of `Qop_regPow`.
* The paper's limit `|𝓛F_r|²` (proof of Theorem 1.1) is stated only in h_q form. An optional bridging
  lemma `tendsto_Qop_regPow_branch` is given in §5.C.

**m4. Simpler proof route for `Qop_regPow` (and `Qop_normSq`).**

For real-valued `u`, `LbarOp c u = conj ∘ Lop c u` unconditionally, so
`Qop c u = Lop c (conj ∘ Lop c u)`. Conjugate `eq:chainrule` to get
`conj(𝓛u) = φ' f X̄ + φ'' f² Ē`. Then use the holomorphic mirror of Step 2,
`∂ⱼ(χ(x)f^m) = (xχ' + mχ)f^{m-1}∂ⱼf`, which gives:
* `𝓛(φ'f) = AX + f̄BE`;
* `𝓛(φ''f²) = fBX + CE`.

The result is `eq:quadratic` directly, checked by sympy in the order `𝓛(𝓛̄u)`. This route needs no
`Qop_eq_Lbar_L`, so no fourth-order commutation is needed in `Positivity`. It also matches the Lean
definition `Qop = Lop ∘ LbarOp`.

**m5. A shorter proof of `hq_swap`.**
* `d₁ (u ∘ swap) = d₂ u ∘ swap` and `d₂ (u ∘ swap) = d₁ u ∘ swap` hold definitionally (tested with
  `rfl`). So `hq_swap` needs only `d₁_d₂_comm` at `z.swap`, followed by `ring`.
* Do **not** generalise `hq_swap` to `hqc`: `𝓛_{c}(F∘σ) + (𝓛_cF)∘σ = (c₁+c₂)(∂₁+∂₂)(F∘σ)`, so the
  antisymmetry holds only when c₁ = −c₂.

**m6. `sixteen_Qop_eq_lap_lap` needs `lap₁_lap₂_comm`, which is not in the API.**
* The paper's proof of Lemma 1.2 actually uses Δ₂Δ₁U (N27 below). The Lean route through
  `lap₂ (Wk 2 u)` needs no commutation of Laplacians.
* The following are leaves with no downstream consumer: `sixteen_Qop_eq_lap_lap`, `Qop_eq_Lbar_L`,
  `Qop_normSq`, `Lop_dilation`, `Lop_weighted_eq_paper` (Theorem 2.2 goes through Theorem 3.1, N20).
  Prioritise WP1 accordingly.

**m7. Documentation slips.**
* The docstring of `d₁_d₂_comm` says "we record the four mixed ones used later", but six are recorded.
* The "Used by" line of note 02 lists `GreenDisc`, but `GreenDisc` imports only `Basic.Defs`.

**m8. 04 §3 overstates `Complex.ofReal_cpow` (see M2).**
* If the cpow route is kept: holomorphy of `t ↦ (t+ε)^q` at `t ≥ 0` comes from
  `Complex.hasStrictDerivAt_cpow_const`, which needs `t + ε ∈ slitPlane`.
* Each of φ', φ'', A and B then needs its own extension.

**m9. Missing coefficient lemmas.**
* φ' appears only inside `coeffA_eq_deriv`, and φ'' has no lemma, although Steps 1–2 use both.
* Add `HasDerivAt` lemmas for `y ↦ (y+ε)^q`, `y ↦ q(y+ε)^{q-1}` and `y ↦ q(q-1)(y+ε)^{q-2}`.
* Add `coeffA = φ' + xφ''` and `coeffC = coeffB + x·coeffB'`. The latter follows from
  `coeffC_eq_deriv` by the product rule.

**m10. The symbolic script under-tests `eq:quadratic`.**
* `symbolic_identities.py` checks `eq:quadratic` only numerically: at three points, for real
  constants and one polynomial `f`.
* The Lean statement is for complex constants. Suggested addition, symbolic and run in about 10 s:
  ```python
  c1,c2,b1,b2 = sp.symbols('c1 c2 b1 b2')          # b_j plays conj(c_j)
  f = sp.Function('f')(z1,z2); F = sp.Function('F')(w1,w2); x = f*F; u = (x+eps)**q
  L  = lambda v: delta*d1(d2(v)) + c1*d1(v) + c2*d2(v)
  Lb = lambda v: deltab*db1(db2(v)) + b1*db1(v) + b2*db2(v)
  X, Xb = L(f), Lb(F); E, Eb = delta*d1(f)*d2(f), deltab*db1(F)*db2(F)
  A = q*(x+eps)**(q-2)*(q*x+eps); B = q*(q-1)*(x+eps)**(q-3)*(q*x+2*eps)
  C = q*(q-1)*(x+eps)**(q-4)*(q*(q-1)*x**2+4*(q-1)*eps*x+2*eps**2)
  for Qu in (L(Lb(u)), Lb(L(u))):
      assert sp.simplify(sp.powsimp(sp.expand((Qu-(A*X*Xb+f*B*X*Eb+F*B*Xb*E+C*E*Eb))/(x+eps)**(q-4)), force=True)) == 0
  ```

**m11. `contDiffAt_wirt` and friends elaborate to `ContDiffAt ℝ (↑n + 1)`.**
* This is usable via `exact_mod_cast` (tested).
* Optionally add variants mirroring `ContDiffAt.fderiv_right`, of the form `{m n : WithTop ℕ∞} (hmn : m + 1 ≤ n)`.

**m12. Missing Mathlib ingredients in the 03 §3 proofs.**
* `Wk_eq_paper` also needs `Complex.ofReal_zpow`, `zpow_add₀` (δ ≠ 0), `Complex.mul_conj` and
  `Complex.normSq_eq_norm_sq`.
* `Lop_weighted_eq_paper` needs `Nat.cast_sub` (`((k-1 : ℕ) : ℂ) = k - 1`) and the power rule with
  ℕ-subtraction exponent `k-2`.

**m13. Missing ingredients in 04 §5.**
* The limit needs `(‖f‖²)^{q-2} = ‖f‖^{2q-4}`, via `Real.rpow_natCast` / `Real.rpow_mul` (base ≥ 0).
* It also needs `Real.continuousAt_rpow_const` (base `x > 0`) for each of A, B and C.
* Name these in the table.

## 5. Suggested statement changes (exact Lean text)

Every statement below elaborates against the current scaffold (checked with `sorry`). Statements
marked † were proved in scratch.

### A. `Wirtinger.lean` (helper lemmas, WP1)

```lean
-- germ congruence (M3)
theorem d₁_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : d₁ u z = d₁ v z  -- †
theorem _root_.Filter.EventuallyEq.d₁ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    d₁ u =ᶠ[𝓝 z] d₁ v                                                                       -- †
theorem lap₂_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : lap₂ u z = lap₂ v z
-- (same for d₁b, d₂, d₂b, lap₁)

-- conjugation, unconditional (m1)
theorem wirt_conj_uncond (φ : ℂ → ℂ) (z : ℂ) :
    wirt (fun w => conj (φ w)) z = conj (wirtBar φ z)                                       -- †
theorem d₂_conj (u : ℂ × ℂ → ℂ) : d₂ (fun x => conj (u x)) = fun x => conj (d₂b u x)
-- (and d₁_conj, d₁b_conj, d₂b_conj)

-- real outer function (M2)
theorem wirt_ofReal_comp {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    wirt (fun w => (χ (g w) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * wirt (fun w => (g w : ℂ)) z  -- †
theorem d₁b_ofReal_comp {χ : ℝ → ℝ} {g : ℂ × ℂ → ℝ} {z : ℂ × ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    d₁b (fun x => (χ (g x) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * d₁b (fun x => (g x : ℂ)) z
-- (and wirtBar_, d₁_, d₂_, d₂b_ versions)

-- algebra (one of each; also add/sub/neg/const_mul/const for all four operators)
theorem d₁_mul {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    d₁ (fun x => u x * v x) z = d₁ u z * v z + u z * d₁ v z
theorem d₁_fst_sub_snd (z : ℂ × ℂ) : d₁ (fun x => x.1 - x.2) z = 1
theorem d₂_fst_sub_snd (z : ℂ × ℂ) : d₂ (fun x => x.1 - x.2) z = -1
theorem d₁b_fst_sub_snd (z : ℂ × ℂ) : d₁b (fun x => x.1 - x.2) z = 0
-- (and the conj (x.1 - x.2) versions: d₁b ↦ 1, d₂b ↦ -1, d₁ = d₂ ↦ 0)
theorem d₁_normSq {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : DifferentiableAt ℂ f z) :
    d₁ (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) z = conj (f z) * d₁ f z

-- change of variables
theorem d₁_comp_swap (u : ℂ × ℂ → ℂ) : d₁ (fun x => u x.swap) = fun x => d₂ u x.swap := rfl  -- †
theorem d₁_comp_smul {u : ℂ × ℂ → ℂ} {r : ℝ} {z : ℂ × ℂ} (hu : DifferentiableAt ℝ u (r • z)) :
    d₁ (fun x => u (r • x)) z = r * d₁ u (r • z)

-- eventual commutation (one of six)
theorem d₁_d₂_comm_eventually {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₂ u) =ᶠ[𝓝 z] d₂ (d₁ u)

-- holomorphic functions
theorem d₁_eventuallyEq_fderiv {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    d₁ f =ᶠ[𝓝 z] fun x => fderiv ℂ f x (1, 0)
theorem AnalyticOnNhd.d₁ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (d₁ f) U

-- Laplacians (needed only for sixteen_Qop_eq_lap_lap)
theorem lap₁_lap₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 4 u z) :
    lap₁ (lap₂ u) z = lap₂ (lap₁ u) z
```

### B. `Operators.lean`

```lean
/-- The form of `Wk_eq_paper` used in module 06; valid everywhere (m2). -/
theorem lap₁_normPow_mul_eq {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z =
      ((‖z.1 - z.2‖ ^ (2 * k - 4) : ℝ) : ℂ) * Wk k u z

/-- The paper's displayed identity (l. 307), off the diagonal (m3). -/
theorem sixteen_Qop_weighted_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 4 u z) (hz : z.1 ≠ z.2) :
    16 * Qop (-1) (weightConst k) u z =
      lap₂ (fun x => ((‖x.1 - x.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
        lap₁ (fun y => ((‖y.1 - y.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u y) x) z

/-- `𝓛̄ v = conj (𝓛 (conj v))`, with no hypotheses (m1, m4). -/
theorem LbarOp_eq_conj_Lop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    LbarOp c₁ c₂ u z = conj (Lop c₁ c₂ (fun x => conj (u x)) z)
theorem Qop_eq_Lop_conj_Lop_of_real (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} (hu : ∀ x, conj (u x) = u x)
    (z : ℂ × ℂ) : Qop c₁ c₂ u z = Lop c₁ c₂ (fun x => conj (Lop c₁ c₂ u x)) z

-- regularity and analyticity for downstream modules (M5)
theorem analyticOnNhd_Lop (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (Lop c₁ c₂ f) U
theorem contDiffAt_Wk (k : ℕ) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ (n + 2) u z) : ContDiffAt ℝ n (Wk k u) z
theorem continuousAt_Qop (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    ContinuousAt (Qop c₁ c₂ u) z
/-- Explicit form of `h_q`; gives joint analyticity of parametric versions (module 12). -/
theorem hq_eq_fderiv {q : ℝ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    hq q f z = f z * ((z.1 - z.2) * fderiv ℂ (fun x => fderiv ℂ f x (0, 1)) z (1, 0)
        - fderiv ℂ f z (1, 0) + fderiv ℂ f z (0, 1)) +
      ((q : ℂ) - 1) * (z.1 - z.2) * fderiv ℂ f z (1, 0) * fderiv ℂ f z (0, 1)
```

### C. `Positivity.lean`

```lean
theorem contDiffAt_regPow {n : WithTop ℕ∞} {q ε : ℝ} (hε : 0 < ε) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) : ContDiffAt ℝ n (regPow q ε f) z                                 -- †
theorem contDiffOn_regPow {n : WithTop ℕ∞} {q ε : ℝ} (hε : 0 < ε) {f : ℂ × ℂ → ℂ}
    {U : Set (ℂ × ℂ)} (hf : AnalyticOnNhd ℂ f U) : ContDiffOn ℝ n (regPow q ε f) U

/-- `eq:chainrule` (m3). -/
theorem Lop_regPow {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Lop c₁ c₂ (regPow q ε f) z =
      ((q * (‖f z‖ ^ 2 + ε) ^ (q - 1) : ℝ) : ℂ) * conj (f z) * Lop c₁ c₂ f z +
        ((q * (q - 1) * (‖f z‖ ^ 2 + ε) ^ (q - 2) : ℝ) : ℂ) * conj (f z) ^ 2 * crossTerm f z

theorem analyticOnNhd_crossTerm {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (crossTerm f) U

/-- Optional bridge to the paper's `|𝓛 F_r|²` (proof of Theorem 1.1). -/
theorem tendsto_Qop_regPow_branch {q : ℝ} {f ℓ : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hℓ : AnalyticOnNhd ℂ ℓ V) (hexp : ∀ z ∈ V, exp (ℓ z) = f z)
    {z : ℂ × ℂ} (hz : z ∈ V) :
    Tendsto (fun ε => Qop (-1) 1 (regPow q ε f) z) (𝓝[>] 0)
      (𝓝 ((‖Lop (-1) 1 (fun x => exp (q * ℓ x)) z‖ ^ 2 : ℝ) : ℂ))
```

### D. Optional edits to existing statements (no semantic risk)

* `Qop_regPow` and `tendsto_Qop_regPow`: drop `(hq : 1 ≤ q)`. This makes the identity and the limit
  usable for every real q.
* `wirt_conj` and `wirtBar_conj`: drop the hypothesis, or keep them and add the `_uncond` variants above.
* `d₁_d₂_comm` docstring: replace "four" with "six".

## 6. Notes for the source notebook

New entries proposed for Part II. They are not covered by N1–N22.

**N23. 𝓛̄ is never defined (l. 81–83, 306) — Clarification.**
* 𝓛̄ (and $\overline{\mathcal L_k}$) must be the complex-conjugate operator,
  $\bar{\mathcal L}v:=\overline{\mathcal L\bar v}$. That is,
  $\bar{\mathcal L}u=\bar\partial_1\bar\partial_2((\bar z_1-\bar z_2)u)$ and
  $\overline{\mathcal L_k}u=\bar\partial_2((\bar z_1-\bar z_2)^{2-k}\bar\partial_1((\bar z_1-\bar z_2)^{k-1}u))$.
* For the remark "only uses that 𝓛 is of the form δ∂₁∂₂ + c₁∂₁ + c₂∂₂" (l. 320–321) with complex
  constants, 𝓛̄ must carry $\bar c_1,\bar c_2$.
* With unconjugated constants `eq:quadratic` still holds formally, with $\overline{\mathcal Lf}$
  replaced by $\bar{\mathcal L}\bar f$. But then $\bar{\mathcal L}\bar f\ne\overline{\mathcal Lf}$, and
  the completion of the square no longer proves positivity.
* All constants used in the paper are real, so nothing is wrong.
* *Resolution:* `LbarOp` uses `conj c₁`, `conj c₂`. `Qop_regPow` is stated for complex constants
  (verified symbolically).

**N24. Lemma 2.3 without 𝓛𝓛̄ = 𝓛̄𝓛 (l. 172–183) — Simplification.**
* For real-valued u, $\bar{\mathcal L}u=\overline{\mathcal Lu}$, so $\mathcal Qu=\mathcal L(\overline{\mathcal Lu})$.
* Conjugating `eq:chainrule` gives
  $\overline{\mathcal Lu}=\varphi'f\,\overline{\mathcal Lf}+\varphi''f^2\,\overline{E}$, with
  $E=\delta\partial_1f\partial_2f$.
* The holomorphic mirror of the paper's step, $\partial_j(\chi(x)f^m)=(x\chi'+m\chi)f^{m-1}\partial_jf$,
  gives $\mathcal L(\varphi'f)=A_\varepsilon\mathcal Lf+\bar fB_\varepsilon E$ and
  $\mathcal L(\varphi''f^2)=fB_\varepsilon\mathcal Lf+C_\varepsilon E$.
* This yields `eq:quadratic` directly. The commutation 𝓛𝓛̄ = 𝓛̄𝓛 (N19), and with it the
  symmetry of fourth-order mixed derivatives, is not needed for Lemmas 2.3 and 3.5.
* *Resolution:* suggested proof route for `Qop_regPow` (review 02–04, m4).

**N25. Scope of `eq:quadratic` and of Lemmas 2.3/3.5 — Clarification.**
* `eq:quadratic` is an identity for every real q and every ε > 0. The hypothesis p ≥ 2 enters only
  through $A_\varepsilon>0$ and the sign of $A_\varepsilon C_\varepsilon-xB_\varepsilon^2=q^2(q-1)\varepsilon(\dots)$.
* Lemmas 2.3 and 3.5 are pointwise: the conclusion holds at every point near which f is analytic.
  "Analytic on a neighbourhood of the closed bidisc" is needed only for applying Lemmas 1.2 and 3.4.
* *Resolution:* `Qop_regPow` and `Qop_regPow_nonneg` take `AnalyticAt ℂ f z`.

**N26. The identity actually used in Lemma 3.4 (l. 316–318) — Clarification / Simplification (refines N2).**
* The proof uses $\Delta_1(|\delta|^{2k-2}u)=|\delta|^{2k-4}W_ku$, where
  $W_k=4((k-1)^2u+(k-1)(\bar\delta\bar\partial_1u+\delta\partial_1u)+|\delta|^2\partial_1\bar\partial_1u)$.
* This holds everywhere for k ≥ 2, with no negative powers.
* The paper's "fact that $|\delta|^{4-2k}\Delta_1(|\delta|^{2k-2}u)$ equals $4(k-1)^2Du$ when $z_2=z_1$"
  becomes the plain evaluation $W_k(w,w)=4(k-1)^2u(w,w)$.
* *Resolution:* proposed `lap₁_normPow_mul_eq`; `Wk_diag`.

**N27. Order of the Laplacians in Lemma 1.2 (l. 92, 132–137) — Clarification.**
* The paper states $16\mathcal Qu=\Delta_1\Delta_2U$.
* The proof applies Lemma 2.1(a) in $z_2$ to $\Delta_1U(z_1,\cdot)$, so it uses $\Delta_2\Delta_1U$.
  The two agree for C⁴ u, but this needs commutation of Δ₁ and Δ₂.
* $16\mathcal Qu=\Delta_2(\Delta_1U)$ can be checked directly: it is the case k = 2 of
  $16\mathcal Q_ku=\Delta_2W_ku$, with $W_2u=\Delta_1U$. No commutation of Laplacians is needed.
* *Resolution:* `sixteen_Qop_eq_lap₂_Wk` with `Wk_two_eq`; `sixteen_Qop_eq_lap_lap` is kept only for
  faithfulness.

**N28. "𝓛(f^q) merely changes sign when z₁, z₂ are interchanged" (l. 227) — Clarification.**
* Precisely: $\mathcal L(F\circ\sigma)=-(\mathcal LF)\circ\sigma$ for every C² F, with
  $\sigma(z_1,z_2)=(z_2,z_1)$. Also, $F\mapsto F\circ\sigma$ maps local branches of $f^q$ to local
  branches of $(f\circ\sigma)^q$.
* In the analytic form (N8): $h_q(f\circ\sigma)=-(h_qf)\circ\sigma$.
* The antisymmetry uses $c_1=-c_2$. For general constants,
  $\mathcal L_{c}(F\circ\sigma)+(\mathcal L_cF)\circ\sigma=(c_1+c_2)(\partial_1+\partial_2)(F\circ\sigma)$.
  So it fails for $\mathcal L_k$ with k ≥ 3. The paper never needs that case, since Lemma 2.5 is
  applied with 𝓛 only.
* *Resolution:* `hq_swap`, stated for `hq` (constants (−1, 1)) only.

**N29. Higher-order symmetric derivatives — Formalization.**
* Mathlib (v4.33) provides symmetry of second derivatives for C² maps.
* It provides full symmetry of `iteratedFDeriv` only for analytic maps.
* The fourth-order identities (`sixteen_Qop_eq_lap₂_Wk`, `Qop_eq_Lbar_L`) are therefore proved by
  repeated second-order commutation on neighbourhoods, not through `iteratedFDeriv ℝ 4`.
* *Resolution:* review 02–04, M1.
