# Implementation report — WP1 (Wirtinger calculus, operators, positivity)

Files: `RudinDiag/Wirtinger.lean` (1006 lines), `RudinDiag/Operators.lean` (≈640 lines),
`RudinDiag/Positivity.lean` (≈530 lines). No helper files under `RudinDiag/WP1/` were needed.

## Status

* **All `sorry`s are closed** in the three files. There is no `sorry`, `admit`, `axiom`,
  `native_decide`, `set_option` or `nolint`.
* `lake build --wfail RudinDiag.Wirtinger RudinDiag.Operators RudinDiag.Positivity` succeeds.
  The project linter set reports **zero warnings**.
* `#print axioms` on the main results reports only `[propext, Classical.choice, Quot.sound]`.
  The results checked include `sixteen_Qop_eq_lap₂_Wk`, `Qop_eq_Lbar_L`, `sixteen_Qop_eq_lap_lap`,
  `sixteen_Qop_weighted_eq_paper`, `Qop_regPow_nonneg`, `tendsto_Qop_regPow_branch`,
  `Lop_exp_mul_log`, `hq_swap`, `Lop_dilation`, `hq_eq_fderiv`, `Wk_eq_paper`, `Qop_normSq`,
  `laplacian_eq_four_wirt_wirtBar` and `continuousAt_Qop`.
* A script compared every scaffold declaration (name, binders, type, and the bodies of `def`s)
  with the original scaffold. The only differences are the binder renamings listed under
  "Interface changes". The order of the scaffold declarations is also unchanged.
* The downstream modules `GreenDisc`, `GreenBidisc` and `Rigidity` elaborate against the new
  oleans with no errors other than their own `sorry`s. `Defect` currently fails, but only on
  helpers of `GreenBidisc` that have not been built yet; this is unrelated to WP1.

## Proof architecture

* **Formula (W) is unconditional.** `clm_apply_eq` and `fderiv_apply_eq_wirt` hold because
  `fderiv` is always ℝ-linear (it is 0 when the function is not differentiable). The chain rule
  with a holomorphic inner function follows directly from it.
* **One generic first-order operator.** Define `wop a b s u x = (Du(x) a + s·Du(x) b)/2`.
  * `wirt = wop 1 I (-I)` and `wirtBar = wop 1 I I` hold by definition (`rfl` / `ring`).
  * At points of differentiability, the four partial operators are `wop` with the directions
    `(1,0), (I,0), (0,1), (0,I)` (`PW.op_eq_wop`). Here `PW` is a four-constructor label type for
    `∂₁, ∂̄₁, ∂₂, ∂̄₂`.
  * `wop_comm` derives commutation from `IsSymmSndFDerivAt`. As a result, `PW.comm` gives all
    16 commutation rules on `C²` functions with a single proof.
  * The six scaffold commutation lemmas, `contDiffAt_d₁…`, `wirt_wirtBar_comm` and
    `laplacian_eq_four_wirt_wirtBar` are all instances of these generic lemmas.
* **Two-variable rules are one-liners on slices.** For example,
  `d₁_mul hu hv := wirt_mul (differentiableAt_slice₁ hu) (differentiableAt_slice₁ hv)`.
* **Neighbourhood identities** use the idiom recommended in the review:
  1. get the regularity at nearby points with `ContDiffAt.eventually` or
     `AnalyticAt.eventually_analyticAt`;
  2. prove the pointwise identity under `filter_upwards`;
  3. differentiate once more after `d₁_congr_nhds` / `PW.congr_nhds`.
* **Derivative computations** are done with
  `simp (disch := fun_prop) only [d₂_add, d₂_mul, d₂_const, d₂_conj_fst_sub_snd, …]`. This works
  because conjugation is registered for `fun_prop` (`differentiableAt_conj`, `contDiffAt_conj`)
  and the needed differentiability facts are local hypotheses.
* **Fourth-order identities.**
  * Both sides are expanded into monomials: `Qop_expand` (nine monomials, arbitrary constants)
    and `d₂_d₂b_Wk`.
  * The order of the derivatives is then normalised with the adjacent-transposition lemmas
    `PW.swap₁₂`, `swap₂₃` (three operators) and `PW.swap₁₂₄`, `swap₂₃₄`, `swap₃₄₄` (four
    operators), each at the minimal regularity.
  * The proof finishes with `ring`. No `iteratedFDeriv ℝ 4` is used.
* **Positivity** follows the route of 04 §6.
  * Since `u_ε` is real-valued, `𝒬u_ε = 𝓛(conj 𝓛u_ε)` (`Qop_eq_Lop_conj_Lop_of_real`).
  * `Lop_regPow` (eq:chainrule), applied at nearby points, gives
    `conj 𝓛u_ε = φ'(|f|²) f · X̄ + φ''(|f|²) f² · Ē` near `z`.
  * `Lop_add` and the new general lemma `Lop_mul_conj`, `𝓛(H·K̄) = (𝓛H)·K̄` for holomorphic `K`,
    reduce the computation to `Lop_G₁ : 𝓛(φ'(|f|²) f) = A X + B f̄ E` and
    `Lop_G₂ : 𝓛(φ''(|f|²) f²) = B f X + C E`.
  * The real calculus needed is only:
    * the first derivatives of `φ`, `φ'`, `φ''`, `A` and `B`;
    * the identities `A = xφ'' + φ'`, `B = xφ''' + 2φ''` and `C = xB' + B`.

    All rpow algebra is reduced to `(x+ε)^{q-4}` (`rpow_shift_eqs`) and closed by `ring`.
  * The final complex identities (completion of the square, value of the limit) are proved by
    mapping to `ℂ`, then rewriting `↑‖w‖² = w w̄` and `↑(Re w) = (w + w̄)/2`, then `ring`.

## Helper lemmas added

**`Wirtinger.lean`** (public API, available to downstream modules):

* *One variable.*
  * `clm_apply_eq`, `fderiv_apply_eq_wirt`.
  * `wirt_sub`, `wirt_neg`, `wirt_const` and their `wirtBar_` versions.
  * Private: `fderiv_ofReal_comp_apply`.
* *Generic operators.*
  * `wop`, `differentiableAt_wop`, `fderiv_wop_apply`, `wop_comm`, `contDiffAt_wop`.
  * `wirt_eq_wop`, `wirtBar_eq_wop`.
  * `differentiableAt_fderiv_of_contDiffAt`, `eventually_differentiableAt_of_contDiffAt`.
* *Slices.*
  * `hasFDerivAt_slice₁/₂` (for any field and any spaces), `differentiableAt_slice₁/₂`,
    `tendsto_slice₁/₂`.
  * `hasDerivAt_slice₁/₂_of_differentiableAt` (holomorphic `f`).
  * `Filter.EventuallyEq.lap₁/lap₂`.
* *`PW`.*
  * Basic: `PW.op`, `PW.a`, `PW.b`, `PW.s`, `PW.op_eq_wop`, `PW.congr_nhds`,
    `PW.congr_eventually`, `PW.eventuallyEq_wop`.
  * Regularity: `PW.contDiffAt` (`C^{n+1} → Cⁿ`), `PW.contDiffAt_three/two/one`,
    `PW.differentiableAt`, `PW.differentiableAt₂`, `PW.differentiableAt₃`.
  * Commutation: `PW.comm`, `PW.comm_eventually`, `PW.swap₁₂`, `PW.swap₂₃`, `PW.swap₁₂₄`,
    `PW.swap₂₃₄`, `PW.swap₃₄₄`.
* *Holomorphic functions.*
  * `d₁_eventuallyEq_fderiv`, `d₂_eventuallyEq_fderiv`.
  * `d₁b_eventuallyEq_zero`, `d₂b_eventuallyEq_zero`.
  * `analyticAt_d₁`, `analyticAt_d₂`.
* *Rules for each of `d₁, d₁b, d₂, d₂b`.*
  * Algebra: `_add`, `_sub`, `_neg`, `_const`, `_const_mul`, `_mul`.
  * Conjugation: `_conj` (unconditional) and `_conj_eq` (function-level form).
  * Chain rules: `_comp` (holomorphic outer function), `_pow`, `_ofReal_comp` (real outer
    function).
  * The functions `δ` and `δ̄`: `_fst_sub_snd`, `_conj_fst_sub_snd`.
  * Further rules: `ofReal_norm_sq_eq_mul_conj`, `d₁_conj_of_differentiableAt`,
    `d₂_conj_of_differentiableAt`, and `d₁_comp_smul`, `d₂_comp_smul` (dilations, any real `r`).
  * `fun_prop` lemmas: `differentiableAt_conj`, `contDiffAt_conj`.

**`Operators.lean`**:

* Public:
  * Explicit forms and expansions: `Lop_eq_fun`, `LbarOp_eq_fun`, `Qop_expand`, `Wk_eq_fun`,
    `d₂_d₂b_Wk`.
  * Regularity: `contDiffAt_Lop`, `contDiffAt_LbarOp`.
  * Other: `eventually_fst_ne_snd`, `lap₁_lap₂_comm` (`Δ₁Δ₂ = Δ₂Δ₁` on `C⁴`), `analyticAt_Lop`,
    `Lop_add`, `Lop_mul_conj`.
* Private:
  * First derivatives: `d₁_LbarOp`, `d₂_LbarOp`, `d₁b_Lop`, `d₂b_Lop`, `d₂b_Wk`.
  * Auxiliary copies used to keep the scaffold order (see below): `contDiffAt_Wk_aux`,
    `lap₁_normPow_mul_eq_aux`.
  * Exponentials: `d₁_exp_mul`, `d₂_exp_mul`, `d₁_d₂_exp_mul`.
  * Casts: `natCast_succ_add_one`.

**`Positivity.lean`**:

* Public: `analyticAt_crossTerm`.
* Private real calculus:
  * `coeffB'` (the closed form of `B'`), `hasDerivAt_shift_rpow`, `rpow_eq_rpow_mul`,
    `rpow_shift_eqs`.
  * Derivatives: `hasDerivAt_phi`, `hasDerivAt_phi₁`, `hasDerivAt_phi₂`, `hasDerivAt_coeffA`,
    `hasDerivAt_coeffB`.
  * Coefficient identities: `coeffA_eq`, `coeffB_eq`, `coeffC_eq`.
* Private complex calculus:
  * Functions of `|f|²`: `differentiableAt_normSq`, `differentiableAt_ofReal_comp_normSq`,
    `normSq_eq_fun`, `d₁/d₂_ofReal_comp_normSq` (`∂ⱼ χ(|f|²) = χ'(|f|²) f̄ ∂ⱼf`),
    `d₁/d₂_ofReal_comp_normSq_mul`, `normSq_add_pos`.
  * The two operator computations: `Lop_G₁`, `Lop_G₂`.
  * Final identities: `complete_square`, `sq_rpow_eq`, `limit_identity`.

## Interface changes

* **No statement was changed.**
* Unused hypotheses were renamed to satisfy the `unusedVariables` linter: `hU → _hU` in
  `analyticOnNhd_d₁`, `analyticOnNhd_d₂`, `analyticOnNhd_Lop`, `analyticOnNhd_hq` and
  `analyticOnNhd_crossTerm`, and `hf → _hf` in `Lop_exp_mul_log`. Their types and positions
  are unchanged, and every downstream use is positional.
* The scaffold order is preserved. Two scaffold statements are needed before the position
  where they are declared:
  * `contDiffAt_Wk` is needed by `sixteen_Qop_eq_lap₂_Wk`;
  * `lap₁_normPow_mul_eq` is needed by `Wk_eq_paper`.

  Both are proved first as private `…_aux` lemmas, and the scaffold statements are one-line
  wrappers around them.
* **Name collision found and fixed.**
  * My first holomorphic slice lemma was called `hasDerivAt_slice₂`. It broke `Rigidity.lean`,
    another WP's file, which has a `private lemma hasDerivAt_slice₂` of a different type. Lean
    rejects a private declaration that shadows an imported public one.
  * I renamed mine to `hasDerivAt_slice₁/₂_of_differentiableAt`. A script then confirmed that
    no other name in my files collides with any declaration, private or not, in another file.
  * Other agents should not reuse the public API names listed above.

## Problems in the blueprint

1. **Scaffold order.** `contDiffAt_Wk` comes after its first consumer
   `sixteen_Qop_eq_lap₂_Wk`, and `lap₁_normPow_mul_eq` comes after its consumer `Wk_eq_paper`.
   Private auxiliary copies work around this. If the scaffold is regenerated, consider
   reordering.
2. **Lemmas missing from the review's list.** The §6 route of note 04 needs two general lemmas
   that neither the blueprint nor the review lists: `Lop_add` (additivity of `𝓛` on `C²`) and
   `Lop_mul_conj` (`𝓛(H·K̄) = (𝓛H)·K̄`). They are what makes "X and E behave as constants"
   rigorous. `Lop_mul_conj` also gives `Qop_normSq` in a few lines.
3. **Real calculus needed (04 §2).** The coefficient lemmas used are the first derivatives of
   `φ`, `φ'`, `φ''`, `A` and `B`, plus `A = xφ''+φ'`, `B = xφ'''+2φ''`, `C = xB'+B` (review
   m9). The holomorphic extension `Ψ(t) = (t+ε)^q` of 04 §3 is not needed at all.
4. **Superseded hints.** 03 §3's `iteratedFDeriv` hint is confirmed unnecessary. 04 §3 Step 2
   (the `∂̄` computations) is not used.
5. **Mathlib v4.33 naming, which differs from the blueprint text.** Useful for other WPs:
   * Lambda versions:
     * `fderiv_fun_add`, `fderiv_fun_sub` and `fderiv_fun_mul` are the lambda forms;
       `fderiv_add` and `fderiv_mul` are now stated for `f + g` and `f * g`.
     * `HasDerivAt.mul`, `DifferentiableAt.mul` and `.pow` produce Pi-form functions; the
       lambda forms are `HasDerivAt.fun_mul`, `DifferentiableAt.fun_mul` and `.fun_pow`.
   * Deprecated lemmas and their replacements:
     * `ContinuousLinearMap.smul_apply`, `add_apply`, `sub_apply`, `one_apply` are replaced by
       the root lemmas `smul_apply`, `add_apply`, `sub_apply`, `one_apply_eq_self`.
     * `ContinuousLinearMap.coe_comp'` is replaced by `ContinuousLinearMap.comp_apply`.
   * Linter behaviour: with `simp only [d₁_sub, d₁_fst_sub_snd]`, `d₁_sub` fires first on
     `x.1 - x.2`. Use `↓d₁_fst_sub_snd`.

## New observations about the paper (for the notebook)

**N30. One commutation lemma for all Wirtinger operators — Formalization / Simplification.**
* The identity `Dφ(z)v = ∂φ(z)v + ∂̄φ(z)v̄` holds for every function, since `Dφ(z)` is
  ℝ-linear (or 0).
* Hence every first-order operator used in the paper (`∂, ∂̄, ∂ⱼ, ∂̄ⱼ`) has the form
  `u ↦ (Du·a + s·Du·b)/2`. Any two such operators commute on `C²` functions by symmetry of `D²u`.
* This single statement covers the 16 ordered pairs of `∂₁, ∂̄₁, ∂₂, ∂̄₂`, as well as
  `∂∂̄ = ∂̄∂` and `Δ = 4∂∂̄` (`wop_comm`, `PW.comm`).

**N31. Bookkeeping of the fourth-order identities — Clarification.**
* All of the following need only *second-order* symmetry, applied to `u` and to its first and
  second partial Wirtinger derivatives, which are `C²` when `u ∈ C⁴`.
* `16𝒬_k u = Δ₂ W_k u` (l. 307):
  * after expanding both sides, six of the nine monomials need reordering;
  * the worst one, `∂₁∂₂∂̄₁∂̄₂u → ∂₂∂̄₂∂₁∂̄₁u`, takes three adjacent transpositions.
* `𝓛𝓛̄ = 𝓛̄𝓛` (any constants): all nine monomials need reordering. The worst one,
  `∂̄₁∂̄₂∂₁∂₂u → ∂₁∂₂∂̄₁∂̄₂u`, takes four transpositions.
* `Δ₁Δ₂ = Δ₂Δ₁` (needed only for the paper's form `16𝒬u = Δ₁Δ₂(|δ|²u)`; cf. N27) takes four
  transpositions.
* Each transposition costs one level of regularity, which is why `C⁴` is exactly enough.

**N32. "X and E behave as constants" made precise — Simplification (complements N24).**
* For `K` holomorphic and `H ∈ C²`: `𝓛_c(H·K̄) = (𝓛_c H)·K̄`, since `∂ⱼK̄ = 0`. The same holds
  for `𝓛̄_c` with antiholomorphic factors.
* Together with `𝒬u = 𝓛(conj 𝓛u)` for real `u`, `eq:quadratic` reduces to:
  * `conj 𝓛u_ε = φ'(x) f·X̄ + φ''(x) f²·Ē` (conjugated `eq:chainrule`);
  * `𝓛(φ'(x) f) = A X + B f̄ E`;
  * `𝓛(φ''(x) f²) = B f X + C E`.
* Each of the last two uses only `∂ⱼ χ(|f|²) = χ'(|f|²) f̄ ∂ⱼf`, the product rule and
  `f̄f = x`. The Lean proof of `Qop_regPow` is about 40 lines after these helpers.

**N33. Which properties of `A, B, C` are used — Clarification.**
* The computation uses only `A = xφ'' + φ'` and `B = A' = xφ''' + 2φ''` (first derivatives),
  and `C = (xB)' = xB' + B`.
* Derivatives of `φ` of order four are never needed. Everything is evaluated at `x = |f|² ≥ 0`,
  where `x + ε > 0`, so `rpow` is smooth there.
* All exponent bookkeeping reduces to a single power `(x+ε)^{q-4}` times polynomials in `x, ε`.

**N34. Completion of the square — Clarification.**
* The identity `A·(A|X|² + 2Re(fBXĒ) + C|E|²) = |AX + f̄BE|² + (AC − |f|²B²)|E|²` holds for
  *arbitrary* real `A, B, C` (`complete_square`).
* Positivity therefore needs only `A > 0` and the discriminant condition.
* The reality of `B` is essential: it is what makes `conj(f̄BE) = fBĒ`. This is another reason
  for `𝓛̄` to carry `c̄ⱼ` (N23).

**N35. Junk-value robustness — Formalization.**
* `W_k u(w,w) = 4(k−1)²u(w,w)` holds without any regularity, because the derivative terms are
  multiplied by `δ = 0`.
* `𝓛̄u = conj(𝓛(ū))` holds without any regularity (`LbarOp_eq_conj_Lop`), because the
  conjugation rule for Wirtinger derivatives is unconditional.
* `Lop_dilation` and `hq_dilation` hold for every real `r`, including `r ≤ 0`, because
  `w ↦ r w` is holomorphic.
