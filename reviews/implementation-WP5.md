# Implementation report — WP5 (rigidity: Lemmas 2.4 and 2.5)

Files: `RudinDiag/OneVar.lean` (122 lines), `RudinDiag/Rigidity.lean` (267 lines).
No helper files were created under `RudinDiag/WP5/`.

## Status

All four `sorry`s are closed. No scaffold statement was changed.

| Declaration | Status | Axioms (`#print axioms`) |
| --- | --- | --- |
| `onevar` (Lemma 2.4) | proved | `propext, Classical.choice, Quot.sound` |
| `not_isolated_zero` | proved | `propext, Classical.choice, Quot.sound` |
| `rigidity` (Lemma 2.5, analytic form) | proved | adds `sorryAx`, but only through the WP1/WP4 lemmas below |
| `rigidity_of_branches` (Lemma 2.5 as stated) | proved | same |

Checks:
* `lake build RudinDiag.OneVar`: succeeds.
* Both files were checked with `lake env lean` and the lakefile options passed explicitly
  (`-Dweak.linter.mathlibStandardSet=true`, the header-license option, `autoImplicit=false`,
  `-DwarningAsError=true`): exit 0, no warnings. I passed the options by hand because
  `scripts/check_file.sh` (plain `lake env lean`) does not apply the lakefile's `leanOptions`,
  so on its own it does not run the Mathlib linters.
* The files contain no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `set_option` or
  `nolint`, and no line is longer than 100 characters.

**External statements used**, all still `sorry` in their own files. `rigidity` and
`rigidity_of_branches` will be axiom-clean once these are proved:
* `Wirtinger` (WP1): `analyticOnNhd_d₁`, `deriv_slice₂`, `d₁_d₂_comm`.
* `Operators` (WP1): `analyticOnNhd_hq`, `hq_swap`, `Lop_exp_mul_log`. The definitions `hq`
  and `Lop` are unfolded.
* `Basic.HolLog` (WP4): `exists_analytic_log`, applied on a ball.

## Helper lemmas added (all `private`)

`OneVar.lean`
* `mul_natCast_mul_pow_pred`: `x * (n * x^(n-1)) = n * x^n`, which also holds for `n = 0`.
* `eventually_sub_mul_deriv`: if `φ = (w-w₀)^a g` near `w₀` with `g` analytic, then near `w₀`,
  `(w-w₀) φ' = (w-w₀)^a (a g + (w-w₀) g')`. This is the uniform-in-`a` form from review m2,
  so no `a-1` case split is needed.
* `onevar_local`: the pointwise step. The bracket
  `B = (b+κa) g₁g₂ + (w-w₀)(g₁g₂' + κg₁'g₂)` vanishes on `𝓝[≠] w₀` (one `linear_combination`),
  so `B(w₀) = 0`, which gives `b + κa = 0` and then `a = b = 0`.

`Rigidity.lean`
* `mem_bidisc_iff`, `mk_mem_bidisc`, `swap_mem_bidisc`, `analyticOnNhd_slice₂`.
* `gAux q f = f + q (z₁-z₂) ∂₁f` (a private `def`) and `analyticOnNhd_gAux`.
* `hasDerivAt_slice₂`: `HasDerivAt (fun v => u (z₁, v)) (d₂ u (z₁, w)) w` for analytic `u`.
* `slice_identity`: `f ∂₂g + (q-1) ∂₂f · g = 0` on the slice `v ↦ (z₁, v)`, from
  `q·h_q f = 0` and `d₁_d₂_comm`.
* `diag_fst_of_zero`: `f(z₁,z₂) = 0 ⇒ f(z₁,z₁) = 0`. It uses Lemma 2.4 with `κ = q-1` and
  `g(z₁,z₁) = f(z₁,z₁)`.
* `diag_snd_of_zero`: `f(z₁,z₂) = 0 ⇒ f(z₂,z₂) = 0`, via `hq_swap`.
* `hq_eq_zero_of_branches`: under the branch hypothesis, `h_q f = 0` at every point of
  `𝔻² ∩ {f ≠ 0}`.

## Interface changes

None.

## Problems in the blueprint (07-rigidity.md)

None blocking. Everything followed the blueprint, with these small deviations and
simplifications:

1. **§3 (`not_isolated_zero`).** The uniform-continuity step ("there is `0 < s ≤ r` with
   `|f| ≥ c/2` for `|z₁−z₁*| ≤ s`, `z₂ ∈ S`") is replaced by the tube lemma
   `IsCompact.eventually_forall_of_forall_eventually`, which gives
   `∀ᶠ z₁ in 𝓝 z₁*, ∀ w ∈ S, c/2 < |f(z₁,w)|` directly. No uniform continuity and no
   `closedBall` product decomposition are needed. The radius is taken as `R/2`, where `R` comes
   from the punctured-neighbourhood hypothesis, so the closed bidisc lies inside `U`. The
   maximum-modulus API worked as described in m3: `norm_le_of_forall_mem_frontier_norm_le`,
   `DifferentiableOn.diffContOnCl`, `closure_ball`, `frontier_ball`.
2. **§4, step 5.** The proof does not need `z₁*, z₂* ∈ Z`, nor a radius `r` with
   `D̄(z_j*, r) ∩ Z = {z_j*}`. It only needs that `Df ≠ 0` on a punctured neighbourhood of every
   point of `𝔻`, which is the `eventually_ne_zero` alternative of
   `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`. If `w` is close to `z*` and
   `f(w) = 0`, steps 2–3 give `Df(w₁) = Df(w₂) = 0`, hence `w₁ = z₁*` and `w₂ = z₂*`.
3. **m1 (iv).** I did not use `analyticOnNhd_diag₂`: it is in `Basic.HardyBergman`, which
   `Rigidity` does not import. The analyticity of `w ↦ f(w,w)` is a one-line
   `AnalyticAt.comp`. One elaboration detail: `comp` needs the inner map given explicitly
   (`(f := fun v => (v, v))`), otherwise higher-order unification picks `Prod.mk w`.
4. **§5.** As in the blueprint, the case `f ≡ 0` must be handled before calling `rigidity`.
   Otherwise one would have to prove `h_q 0 = 0`, which needs `d₁ 0 = 0` (true but extra
   work). With `exists_analytic_log` the local `Complex.log` branch alternative (M2) was not
   needed.

## New observations about the paper (for the notebook)

1. **Lemma 2.4: sharp form of the hypothesis on κ.** *Clarification / generalization.* The
   proof uses `κ > 0` in exactly one place: `b + κa = 0` with `a, b ∈ ℕ` must force
   `a = b = 0`. So the lemma holds, with the same proof, for every complex `κ` that is **not a
   nonpositive rational number**. This condition is also necessary. If `κ = −b/a` with
   `a ≥ 1` and `b ≥ 0`, then `φ = w^a`, `ψ = w^b` give `φψ' + κφ'ψ = (b + κa) w^{a+b−1} ≡ 0`,
   while `φψ = w^{a+b}` is neither `≡ 0` nor zero-free. This includes the review's
   counterexamples for `κ = 0` (`a=1, b=0`) and `κ = −1` (`a=b=1`). So Lemma 2.4 holds **iff**
   `κ ∉ ℚ_{≤0}`.
2. **Lemma 2.5: where `q > 1` is used.** *Clarification.* In the analytic form, `q` enters only
   through Lemma 2.4 with `κ = q − 1`. The identity `f∂₂g + (q−1)g∂₂f = q h_q f` holds for every
   `q`. Steps 3–5 (swap, discreteness, no isolated zeros) do not use `q` at all. So the
   analytic form of Lemma 2.5 holds for every real `q` with `q − 1 ∉ ℚ_{≤0}`: all `q > 1` and
   every irrational `q < 1`. The review's counterexample at `q = 1` (`f = z₁ + z₂`) sits at
   one of the excluded rational values. I did not check whether there are counterexamples
   for the other rational `q < 1`; observation 1 does not decide this, because in Lemma 2.5
   `ψ` is tied to `φ`. For the paper only `q = p/2 > 1` matters.
3. **Lemma 2.5, last step: the precise structure.** *Clarification.* The argument shows
   `Z(f) ⊆ Z(Df) × Z(Df)` inside `𝔻²`. If `Df ≢ 0`, the right-hand side is discrete, and that
   is the paper's "the zero set of `f` is discrete". Only isolatedness of each zero of `f` is
   then contradicted.
4. **"A nontrivial analytic function in `𝔻²` has no isolated zeros".** *Clarification.* The
   minimum-modulus proof uses much less than joint analyticity: it needs `f` jointly
   continuous near `z*` and holomorphic in `z₂` for each fixed `z₁`. It works on any open
   `U ⊆ ℂ²`. Its only compactness input is the tube lemma on `{z₁*} × {|z₂ − z₂*| = r}`.
   Mathlib has no several-variable zero-set theory, so this short self-contained argument is
   a reasonable replacement for the citation [Rudin1969, §1.2.2].
