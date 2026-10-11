# Independent review: blueprint modules 07–09 (rigidity, divided differences, $p=2$)

**Scope.** `blueprint/modules/07-rigidity.md`, `08-divided-differences.md`, `09-rudin-p2.md`;
`RudinDiag/OneVar.lean`, `Rigidity.lean`, `DividedDifference.lean`, `RudinPolydisc.lean`
(definitions in `Basic/Defs.lean`, `hq` in `Operators.lean`). Paper parts: Lemmas 2.4 and 2.5
(l. 200–228), `eq:dd` and the statements after it (l. 248–255), Theorem 2.2 (l. 143–159),
Theorem 3.1 (l. 257–276), `eq:adjoint` (l. 429–433). Paper SHA-256 `0c1139e0…5f4`.

**How the review was done.**
* Every Lean statement was read against the definitions (`divDiff`, `divDiff₂ = dslope`,
  `diagAdjoint`, `hardyNormPow`, `bergmanNormPow`, `weightedDiskMeasure`, `Lop`, `hq`, `d₁`, `d₂`).
  I looked for counterexamples, with special attention to junk values (ℕ subtraction, `1/0`,
  values outside 𝔻 or 𝔻^d, `d = 0`).
* Symbolic checks (sympy, independent of `scripts/checks`):
  * $f\partial_2g+(q-1)g\partial_2f-q\,h_qf=0$ with $g=f+q\delta\partial_1f$;
  * $\mathcal L u=\partial_1\partial_2(\delta u)$ for `Lop (-1) 1`;
  * $\mathcal L(f^q)=qf^{q-2}h_qf$ and $\partial_1(\delta f^q)=f^{q-1}g$;
  * $h_q(f\circ\sigma)=-(h_qf)\circ\sigma$;
  * the Lemma 2.4 factorization with symbolic orders $a,b$ (also exactly for $a,b\le3$).
  All residuals were 0.
* Numerical checks (numpy):
  * the contour definition `eq:dd` (with the Lean radius $\rho=(1+\|z\|_\infty)/2$) agrees with
    the series $\sum a_{n+d-1}h_n$ for $d=2,3$, with $(a(z_1)-a(z_2))/(z_1-z_2)$, and with
    $a^{(d-1)}(w)/(d-1)!$ on the diagonal;
  * symmetry, the monomial formula $(w^{n+d-1})[z]=h_n(z)$, and $h_n(w,\dots,w)=\binom{n+d-1}{n}w^n$;
  * $D^*a'=a[z_1,z_2]$ (Gauss–Legendre);
  * the variance identity;
  * the full defect identity (D) of 09 §4 for a random polynomial in $d=3$ (torus and
    $\mu_3$ quadrature, agreement to $10^{-13}$), which also checks the normalization of $\mu_d$
    and `eq:binom`;
  * the recursion $h_n(z_0,z')=\sum_k z_0^kh_{n-k}(z')$;
  * `#filter set of completeHom = C(n+d-1,n)`, including $d=0$ under ℕ subtraction.
* Lean checks (`lake env lean` on scratch files in `/tmp/claude-1000/`, no repository file
  modified):
  * every Mathlib name cited by the three notes (and the extra ones suggested below)
    elaborates;
  * `divDiff_perm`, `diagAdjoint_diag` and `sub_mul_divDiff₂` were proved outright (proofs in
    the Appendix);
  * the stars-and-bars count for `Finset.Nat.antidiagonalTuple` / `Finset.piAntidiag` was
    proved in 4 lines;
  * small instances of the `completeHom` cardinality were checked by `decide`;
  * every suggested statement in §5 elaborates.

---

## 1. Summary verdict

* **All 21 declarations in scope are true as stated, and the paper-facing ones are faithful.**
  The table in §1.1 gives the details. No counterexample exists. I checked which hypotheses
  are necessary and give counterexamples when they are dropped: $\kappa>0$, $q>1$,
  `1 ≤ d`, `z ∈ polydisc d`, `hardyNormPow d 2 f < ⊤`.
* **Module 07 is complete and correct.** This covers the order-of-vanishing proof of Lemma 2.4,
  the minimum-modulus proof of `not_isolated_zero`, the analytic form of Lemma 2.5 and its
  branch form. The identities were re-verified. The only problem is an import issue (M2), and
  a few helper lemmas are left implicit (m1).
* **Module 08 is mathematically correct.** The formal route for its key lemma `hasSum_divDiff`
  is underspecified, and the chosen encoding of `completeHom` makes it harder (M3).
* **Module 09 is correct except at one point.** In the (⇐) direction and in
  `hardyNormPow_divDiff`, the homogeneous-expansion machinery is applied to $a[\cdot]$. That
  needs $a[\cdot]$ to be analytic on 𝔻^d, which is not available for $d\ge3$ (M1). Several
  simplifications are possible (m9, m10).
* **No blocking issues.** There are three major issues (M1–M3), each with a concrete fix.

### 1.1 Statement-by-statement

| Declaration | Verdict | Remarks |
| --- | --- | --- |
| `onevar` | true, faithful | elaborates as `φ w * deriv ψ w + ↑κ * deriv φ w * ψ w = 0`. $\kappa>0$ is necessary: for $\kappa=0$ take $\varphi=w,\ \psi=1$; for $\kappa=-1$ take $\varphi=\psi=w$. |
| `not_isolated_zero` | true | `∃ᶠ w in 𝓝[≠] z, f w = 0` is exactly "z is not an isolated zero". It also covers $f\equiv0$ near $z$ (`𝓝[≠] z` is `NeBot` in ℂ×ℂ). The statement is false in one variable, so the type `ℂ × ℂ` is essential. |
| `rigidity` | true, faithful | `hq` matches the paper's $h$ (l. 342) with $\mathcal L=\mathcal L_{-1,1}$. $q>1$ is necessary: for $q=1$ take $f=z_1+z_2=a[z]$ with $a=w^2$; then $h_1f=f\mathcal Lf=0$, $f(\tfrac12,-\tfrac12)=0$ and $Df=2w\not\equiv0$. If $f\equiv0$ the first disjunct holds and the second is false, which is correct. |
| `rigidity_of_branches` | true, faithful | It quantifies over all open $V\subseteq\mathbb D^2\cap\{f\ne0\}$ and all holomorphic logarithms $\ell$ on $V$, so the branches $e^{q\ell}$ are exactly "every local branch of $f^q$". "Every" and "some near each point" are equivalent by linearity of $\mathcal L$. If $f\equiv0$ the hypothesis is vacuous and the first disjunct holds. |
| `completeHom` | correct encoding | $\alpha\mapsto(\mathrm{val}\circ\alpha)$ is a bijection onto $\{\alpha\in\mathbb N^d:|\alpha|=n\}$ because $\alpha_j\le n$. For $d=0$: $h_0=1$ and $h_n=0$, which is correct. The encoding has little API support (M3). |
| `hasSum_divDiff` | true | `hd` is necessary: for $d=0$, `divDiff a z = 0` by Cauchy's theorem, while the series sums to $a(0)$. |
| `divDiff_fin_two` | true | `dslope a z.2 z.1` equals $(a(z_1)-a(z_2))/(z_1-z_2)$ off the diagonal and $a'(z_1)$ on it. |
| `divDiff_diag` | true | ℕ subtraction is harmless given `hd`. `iteratedDeriv (d-1) a w` equals the true derivative because 𝔻 is open. Fails for $d=0$ (LHS $0$, RHS $a(w)$). |
| `divDiff_monomial` | true | `hz` is necessary: for $d=1$ and $z=2$ we get $\rho=3/2<2$, so `divDiff = 0 ≠ 2^n`. |
| `divDiff_perm` | true for **all** `a, z` | Proved, see the Appendix. |
| `analyticOnNhd_divDiff₂` | true | |
| `sub_mul_divDiff₂`, `divDiff₂_diag` | true for all `a, z` | One-line proof from `sub_smul_dslope` (Appendix). |
| `diagAdjoint_deriv` | true | `hz` is needed (convexity, analyticity along the segment). |
| `diagAdjoint_diag` | true for all `g` | `simp [diagAdjoint, ← add_mul]`. |
| `rudin_polydisc_le` | true in $[0,\infty]$ | |
| `rudin_polydisc_eq_iff` | true, faithful | See the remarks below this table. |
| `rudin_bidisc_le`, `rudin_bidisc_eq_iff` | true | They follow from $d=2$ via `hardyNormPow_fin_two`, `divDiff_fin_two` and `iteratedDeriv_one`; `diag (fun z => f (z 0, z 1)) = diag₂ f` holds by `rfl`. |
| `hardyNormPow₂_divDiff₂` | true in $[0,\infty]$ | Both sides equal $\sum_n(n+1)|a_{n+1}|^2$. |
| `hardyNormPow_divDiff` | true in $[0,\infty]$ | Both sides equal $\sum_n\binom{n+d-1}{n}|a_{n+d-1}|^2$. The blueprint proof has a gap (M1). |

**Remarks on `rudin_polydisc_eq_iff`.**
* `hH2` is necessary. For $d=2$, $f=1/(1-z_1)$ has both norms equal to $\infty$
  ($\sum1/(n+1)=\infty$), but $f$ is not symmetric, so by `divDiff_perm` it is not a divided
  difference. For any $d\ge2$, $f=\sum_n\binom{n+d-1}{n}^{1/2}z_1^n$ works the same way.
* Values of $f$ outside 𝔻^d play no role. `hardyNormPow` sees $f(r\zeta)$ with $r<1$ and
  $|\zeta_j|=1$ a.e.; `bergmanNormPow` sees $f(w,\dots,w)$ for $w\in\mathbb D$ a.e. Values of $a$
  outside 𝔻 play no role either, since the contour radius is $<1$. `EqOn … (polydisc d)` is
  therefore the right formulation.
* The (⇐) direction needs neither `hH2` nor the $A^2_d$ clause.

---

## 2. Blocking issues

None.

---

## 3. Major issues

### M1. `hardyNormPow_divDiff` and 09 §5 (⇐) rely on analyticity of $a[\cdot]$ in $d\ge3$ variables, which is not available

09 §5, "(⇐) and `hardyNormPow_divDiff`", says: "$F=a[\cdot]$ satisfies
$F(\lambda z)=\sum\lambda^na_{n+d-1}h_n(z)$, so by §2.1/§2.4 its monomial coefficients are …".
But §2 starts from "$f$ holomorphic on 𝔻^d, $p$ its Taylor series at 0
(`HasFPowerSeriesAt f p 0`)". For $d\ge3$, nothing in the scaffold gives
`AnalyticOnNhd ℂ (divDiff (d := d) a) (polydisc d)`; only `analyticOnNhd_divDiff₂` exists for
$d=2$. Mathlib has no Hartogs or Osgood theorem (I grepped for `Osgood`: nothing), so this
cannot be bridged for free. The same gap affects the measurability and continuity of
$\zeta\mapsto a[r\zeta]$ needed for any torus integral. The consumer is 12 §4 (⇐), the converse
of Theorem 3.2, which calls `hardyNormPow_divDiff`.

The paper itself asserts the missing fact: `eq:dd` "is a symmetric analytic function in 𝔻^d"
(l. 253). Symmetry and the diagonal values are formalized; analyticity is formalized only for
$d=2$.

**Fixes (either is enough).**
* **(a) Add `analyticOnNhd_divDiff` (S2).** Prove it by the $d$-variable version of 08 §3:
  * Let $T_n$ be the multi-indices with $|\alpha|=n$. For each $\alpha\in T_n$ choose
    $s_\alpha:\mathrm{Fin}\,n\to\mathrm{Fin}\,d$ with counts $\alpha$ (e.g. the sorted sequence).
  * Put $P_n=a_{n+d-1}\sum_{\alpha\in T_n}(\texttt{mkPiAlgebraFin}\ ℂ\ n\ ℂ).\texttt{compContinuousLinearMap}(l\mapsto\mathrm{proj}_{s_\alpha(l)})$.
  * Then $P_n(z,\dots,z)=a_{n+d-1}h_n(z)$ and $\|P_n\|\le\binom{n+d-1}{n}|a_{n+d-1}|\le(n+1)^{d-1}|a_{n+d-1}|$,
    so the radius is $\ge1$.
  * `hasSum_divDiff` then gives `HasFPowerSeriesOnBall (divDiff a) P 0 1`, and
    `HasFPowerSeriesOnBall.analyticAt_of_mem` finishes.
  * `analyticOnNhd_divDiff₂` becomes a corollary through `divDiff_fin_two`, so the separate
    $H_n$ of 08 §3 is no longer needed.
* **(b) Prove `hardyNormPow_divDiff` directly from `hasSum_divDiff`,** using the
  rotation/Parseval route of m9. It only needs the one-variable expansions
  $\lambda\mapsto a[\lambda r\zeta]=\sum\lambda^nr^na_{n+d-1}h_n(\zeta)$ and continuity of
  $a[\cdot]$ on 𝔻^d. Continuity is a Weierstrass M-test: `continuousOn_tsum` with bound
  $|a_{n+d-1}|\binom{n+d-1}{n}r^n$ on `closedBall 0 r` (S2′).

Independently, the (⇐) direction of `rudin_polydisc_eq_iff` does not need this. There $f$ is
analytic by `hf`, and $f(\lambda z)=\sum\lambda^nP_n(z)=\sum\lambda^na_{n+d-1}h_n(z)$ for small
$\lambda$. One-variable uniqueness gives $P_n=a_{n+d-1}h_n$ on 𝔻^d, hence everywhere by
homogeneity, and orthogonality gives $c_\alpha=a_{|\alpha|+d-1}$. The blueprint should say
this, instead of routing (⇐) through `hardyNormPow_divDiff`.

### M2. `Rigidity.lean` does not import `Basic.HolLog`, but the planned proof of `rigidity_of_branches` uses `exists_analytic_log`

07 lists `Basic.HolLog` (`exists_analytic_log`) as a dependency and §5 uses it. However,
`Rigidity.lean` imports only `RudinDiag.Operators` and `RudinDiag.OneVar`. The chain is
`Operators → Wirtinger → Basic.Defs` and `OneVar → Basic.Defs`, so `exists_analytic_log` is not
in scope and the planned proof will not compile. The README dependency graph confirms this
(no `Basic_HolLog --> Rigidity` edge).

**Fixes.**
* Add `import RudinDiag.Basic.HolLog` to `Rigidity.lean`. There is no cycle: a scratch file
  importing both elaborates. Record this as an interface change in the notebook and regenerate
  the graph.
* Or avoid `HolLog`: only a local branch near each point is needed. Near $z$ with $f(z)\ne0$,
  take $\ell=\log f(z)+\log(f/f(z))$. It is analytic where $f/f(z)\in$ `slitPlane`
  (`analyticAt_clog`), and $e^\ell=f$ (sketch in the Appendix).

### M3. The formal route to `hasSum_divDiff` is underspecified, and `completeHom`'s encoding works against it

08 §2 expands $1/\prod_j(w-z_j)$ as a product of $d$ geometric series and regroups by total
degree, "with absolute and uniform convergence on $|w|=\rho$". This lemma is the base of all of
08 (monomials, diagonal, $d=2$, analyticity) and of 09 (both directions, M1). In Lean:
* Mathlib has no lemma for a product of $d$ series indexed by `Fin d → ℕ`. Only two-factor
  products exist (`HasSum.mul`, `tsum_mul_tsum_of_summable_norm`) and the ℕ-Cauchy product
  (`hasSum_sum_range_mul_of_summable_norm`).
* Regrouping by degree into `completeHom`'s index set
  `{α : Fin d → Fin (n+1) | ∑ α = n}` needs a hand-made bijection with
  `{α : Fin d → ℕ | ∑ α = n}`. The cardinality lemma suggested in 08 §2
  ("`Finset.Nat.antidiagonalTuple`/`Sym` lemmas, or `Nat.card_sym`") does not exist under those
  names (see m4).

**Recommendations.**
* Define `completeHom` over `Finset.Nat.antidiagonalTuple d n`, with exponents in ℕ, or add a
  bridge lemma (S4). Mathlib then provides:
  * `Finset.Nat.mem_antidiagonalTuple`;
  * `Finset.Nat.sigmaAntidiagonalTupleEquivTuple : (Σ n, antidiagonalTuple d n) ≃ (Fin d → ℕ)`,
    which is exactly the regrouping needed;
  * `Finset.piAntidiag_univ_fin_eq_antidiagonalTuple`;
  * the count, via `card_finsuppAntidiag_nat_eq_choose` (proved below in 4 lines).

  `completeHom` is used only in `DividedDifference.lean` (grep), so the change is local.
* Prove `hasSum_divDiff` at kernel level by induction on $d$ through `Fin.cons`. Use
  `completeHom_cons`, $h_n(z_0,z')=\sum_{k\le n}z_0^kh_{n-k}(z')$ (numerically checked; S4),
  and `hasSum_sum_range_mul_of_summable_norm`. Carry the same statement for
  $(|z_j|)$ and $|w|=\rho$ along the induction. This gives the domination
  $\sum_nh_n(|z|)\rho^{-n-d}=\prod_j(\rho-|z_j|)^{-1}$.
* Termwise integration: `intervalIntegral.hasSum_integral_of_dominated_convergence`, using the
  proof of `hasSum_two_pi_I_cauchyPowerSeries_integral` as a template.
* Cauchy coefficients: `DifferentiableOn.hasFPowerSeriesOnBall`, `cauchyPowerSeries_apply`,
  `HasFPowerSeriesOnBall.factorial_smul` and `iteratedDeriv_eq_iteratedFDeriv`.

---

## 4. Minor issues

**m1 (07 §4, step 2).** Several technical points are implicit and deserve named helpers (S6):
* (i) $\psi=g(z_1,\cdot)$ is analytic. This needs `AnalyticOnNhd ℂ (d₁ f) bidisc`
  (`AnalyticOnNhd.fderiv`, `d₁_of_differentiableAt`, congruence on an open set).
* (ii) `deriv (fun w => u (z₁, w)) w = d₂ u (z₁, w)` for holomorphic `u` (`wirt_of_differentiableAt`).
* (iii) Differentiating $\delta\partial_1f$ in $z_2$ produces $\partial_2\partial_1f$, while
  `hq` contains `d₁ (d₂ f)`. This needs `d₁_d₂_comm`.
* (iv) $Df$ is analytic on 𝔻, for the discreteness in step 4.

**m2 (07 §2).** The proof is correct. The hint can be made uniform in $a,b\in\mathbb N$, avoiding
$b-1$: $(w-w_0)(\varphi\psi'+\kappa\varphi'\psi)=(w-w_0)^{a+b}\big[(b+\kappa a)\varphi_1\psi_1+(w-w_0)(\varphi_1\psi_1'+\kappa\varphi_1'\psi_1)\big]$
holds for all $a,b$, including $a=0$ or $b=0$. Mathlib's `analyticOrderAt` API (`analyticOrderAt_mul`,
`AnalyticAt.analyticOrderAt_deriv_add_one`) cannot replace the leading-coefficient comparison:
when $a,b\ge1$, $\varphi\psi'$ and $\varphi'\psi$ have the same order $a+b-1$, so orders alone
do not decide.

**m3 (07 §3).** Correct. API details:
* `Complex.norm_le_of_forall_mem_frontier_norm_le` needs `[Nontrivial E]`, `IsBounded U` and
  `DiffContOnCl ℂ (1/F) (ball z₂* r)`.
* The frontier of the ball is computed by `frontier_ball` (needs `r ≠ 0`).
* In the sup norm, `closedBall z* r` is $\overline D\times\overline D$; uniform continuity comes
  from `IsCompact.uniformContinuousOn_of_continuous`.
* Zero-freeness of $F=f(z_1,\cdot)$ on $\overline D(z_2^*,r)$ uses $z_1\ne z_1^*$.

**m4 (08 §1–2, naming).** The table lists a "(helper) `divDiff_hasSum`", but the Lean
declaration is the stated theorem `hasSum_divDiff`; 09 uses the correct name. `Nat.card_sym`
does not exist, and there is no card lemma for `antidiagonalTuple`. The existing lemmas are
`Finset.card_finsuppAntidiag_nat_eq_choose`, `Sym.card_sym_eq_choose` and
`Sym.natCard_sym_eq_choose`.

**m5 (08 §2, diagonal).** "Termwise derivative" can be avoided. Apply
`Complex.hasSum_taylorSeries_on_ball` to $b=$ `iteratedDeriv (d-1) a`, which is analytic by
`AnalyticOnNhd.iterated_deriv` plus `iteratedDeriv_eq_iterate`. Globally,
`iteratedDeriv n b = iteratedDeriv (n+d-1) a` by `iteratedDeriv_eq_iterate` and
`Function.iterate_add_apply`. Then use $(n+d-1)!/(n!\,(d-1)!)=\binom{n+d-1}{n}$ and
$h_n(w,\dots,w)=\binom{n+d-1}{n}w^n$ (the count from M3).

**m6 (08 §2, $d=2$).** The alternative "partial fractions … and continuity in $z$ on the
diagonal" is not straightforward with the Lean definition. The contour radius
$\rho=(1+\|z\|_\infty)/2$ depends on $z$, so continuity of the integral in $z$ is not immediate.
Keep the series route.

**m7 (08 §3).** For "radius ≥ that of $\sum(n+1)a_{n+1}w^n$", one way in Lean:
* the Taylor series of $a$ at 0 has radius $\ge1$ (`DifferentiableOn.hasFPowerSeriesOnBall`
  for each $R<1$, plus uniqueness);
* `FormalMultilinearSeries.norm_mul_pow_le_of_lt_radius` gives $|a_m|R^m\le C_R$;
* then $(n+1)|a_{n+1}|r^n\le C_R(n+1)(r/R)^n/R$ is bounded; apply `le_radius_of_bound`.

With M1(a) this section becomes the case $d=2$ of the general construction.

**m8 (09 §2.1).** "$g$ is holomorphic on $|\lambda|<1/\|z\|_\infty$" hits the junk value
$1/0=0$ at $z=0$. Phrase the lemma with `‖λ‖ * ‖z‖ < 1` (`hasSum_radial`, S7). The expansion is
also used for $D_df$ at $z=\mathbb 1=(1,\dots,1)$, which lies outside the polydisc
($\|\mathbb 1\|=1$, $|\lambda|<1$). So the helper must not assume `z ∈ polydisc d`.

**m9 (09 §§2–3, simplification).** The planned route uses $d$-variable uniform convergence,
Cauchy estimates, termwise Bochner integration of a double series, and then a conversion to
`lintegral`. A shorter route stays in $[0,\infty]$ and only uses one-variable facts.
* **Hardy side.** For $\zeta\in\mathbb T^d$, $0<r<1$, set $g_\zeta(\lambda)=f(\lambda r\zeta)$
  for $|\lambda|<1/r$. By §2.1, $g_\zeta(\lambda)=\sum\lambda^nr^nP_n(\zeta)$.
  * One-variable Parseval on $|\lambda|=1$ gives
    $\int_{\mathbb T}|g_\zeta|^2dm=\sum_nr^{2n}|P_n(\zeta)|^2$.
  * $m_d$ is invariant under $\zeta\mapsto e^{i\theta}\zeta$ (`circleMeasure_map_mul`
    coordinatewise). With Tonelli, $\int|f(r\zeta)|^2dm_d=\int_\zeta\int_\theta|f(re^{i\theta}\zeta)|^2$.
  * `lintegral_tsum` and finite orthogonality give $\sum r^{2n}S_n$.
  * No Cauchy estimates and no several-variable uniform convergence are needed.
* **Bergman side.** $D_df(w)=\sum\sigma_nw^n$ on 𝔻. `lintegral_diskMeasure_polar`, Parseval on
  each circle and $\int t^{2n}d\mu_d=1/N_n$ give $\|D_df\|^2_{A^2_d}=\sum|\sigma_n|^2/N_n$
  exactly. `bergmanNormPow_le_liminf` and `tendsto_bergman_dilation` are not needed for
  Theorem 3.1.
* **Tools.** One-variable Parseval for an absolutely convergent series on the circle is
  elementary (termwise integration). Possible shortcuts are
  `Polynomial.sum_sq_norm_coeff_eq_circleAverage` on partial sums, or `tsum_sq_fourierCoeff`.
  `UnitAddTorus.orthonormal_mFourier` / `hasSum_sq_mFourierCoeff` give multivariate Parseval,
  but transporting `UnitAddTorus d` to `torusMeasure d` costs more than the finite
  orthogonality via `integral_fintype_prod_eq_prod`.
* **Bonus.** The same lemma, applied to $F=a[\cdot]$, is fix M1(b).

**m10 (09 §5 (⇒)).** Building $a(w)=\sum b_nw^{n+d-1}$ and then identifying
`iteratedDeriv (n+d-1) a 0 / (n+d-1)!` with $b_n$ is a detour. A version of the expansion for
an arbitrary power series of $a$ (`hasSum_divDiff_of_hasFPowerSeriesOnBall`, S3), used with
`FormalMultilinearSeries.ofScalars`, gives $a[z]=\sum b_nh_n(z)$ directly.

**m11 (09 §5 and Theorem 2.2 transport).** Two steps need congruence lemmas that are not in
`Basic` (01):
* "the norms of $f$ are those of $F$ (they only see values in 𝔻^d)";
* `hardyNormPow₂_divDiff₂` from `hardyNormPow_divDiff`. `divDiff_fin_two` holds only on
  `polydisc 2`, and $D(a[\cdot])=a'$ only on 𝔻.

Add `hardyNormPow_congr`, `bergmanNormPow_congr` and `ae_torusMeasure_norm_eq_one` (S5).

**m12 (09 §2.3).** The counting map $i\mapsto\alpha(i)$ from `Fin n → Fin d` must land in the
same index set as `completeHom`, so that "$P_n=b_nh_n$" can be read off. With the current
encoding this requires `Fin.val` bookkeeping. Grouping uses `ContinuousMultilinearMap.map_sum`,
`map_smul_univ` and `Finset.sum_fiberwise_of_maps_to`. See M3.

**m13 (07 §1 / README).** The source map and dependency graph should list the extra import
(M2) and helper lemmas once added.

**m14 (notebook N15).** "Analyticity of $a[z_1,z_2]$ … is needed for Corollary 4.3." It is also
used in Theorem 1.1 (⇐): `exists_log_divDiff₂` in 11 §4 uses `analyticOnNhd_divDiff₂`.

---

## 5. Suggested statement changes (exact Lean text)

All of the following elaborate against the current scaffold (Lean v4.33.0, Mathlib v4.33.0).
Proofs are `sorry` unless shown.

**S1 — `RudinDiag/Rigidity.lean` imports (M2).**
```lean
import RudinDiag.Operators
import RudinDiag.OneVar
import RudinDiag.Basic.HolLog
```

**S2 — `DividedDifference.lean`: analyticity of `a[z]` in `d` variables (M1(a), paper l. 253).**
```lean
/-- `a[z₁,…,z_d]` is holomorphic on the polydisc (`eq:dd`). -/
theorem analyticOnNhd_divDiff {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff (d := d) a) (polydisc d) := by
  sorry
```
**S2′ — the cheaper alternative needed by M1(b).**
```lean
theorem continuousOn_divDiff {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    ContinuousOn (divDiff (d := d) a) (polydisc d) := by
  sorry
```

**S3 — coefficient-agnostic expansion (m10).**
```lean
theorem hasSum_divDiff_of_hasFPowerSeriesOnBall {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ}
    {P : FormalMultilinearSeries ℂ ℂ ℂ} (ha : HasFPowerSeriesOnBall a P 0 1)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => P.coeff (n + d - 1) * completeHom n z) (divDiff a z) := by
  sorry
```

**S4 — `completeHom` encoding, count and recursion (M3).** Either replace the definition
(it is used only in this file) or add the bridge lemma.
```lean
/-- `h_n(z) = ∑_{|α| = n} z^α`, with `α : Fin d → ℕ`. -/
def completeHom {d : ℕ} (n : ℕ) (z : Fin d → ℂ) : ℂ :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple d n, ∏ j, z j ^ α j

/-- Stars and bars (proof verified). -/
theorem card_antidiagonalTuple (d n : ℕ) :
    (Finset.Nat.antidiagonalTuple d n).card = (n + d - 1).choose n := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin d))) n
  rw [Finset.finsuppAntidiag, Finset.card_map, Finset.card_attach,
    Finset.piAntidiag_univ_fin_eq_antidiagonalTuple] at h
  rw [h, Finset.card_univ, Fintype.card_fin, add_comm]

theorem completeHom_cons {d : ℕ} (n : ℕ) (z₀ : ℂ) (z : Fin d → ℂ) :
    completeHom n (Fin.cons z₀ z : Fin (d + 1) → ℂ) =
      ∑ k ∈ Finset.range (n + 1), z₀ ^ k * completeHom (n - k) z := by
  sorry
```
If the current definition is kept, add instead the bridge
`completeHom n z = ∑ α ∈ Finset.Nat.antidiagonalTuple d n, ∏ j, z j ^ α j`.

**S5 — `Basic/HardyBergman.lean` congruence helpers (m11).**
```lean
theorem ae_torusMeasure_norm_eq_one (d : ℕ) : ∀ᵐ ζ ∂torusMeasure d, ∀ j, ‖ζ j‖ = 1 := by
  sorry

theorem hardyNormPow_congr {d : ℕ} {p : ℝ} {f g : (Fin d → ℂ) → ℂ} (h : EqOn f g (polydisc d)) :
    hardyNormPow d p f = hardyNormPow d p g := by
  sorry

theorem bergmanNormPow_congr {k : ℕ} {p : ℝ} {g₁ g₂ : ℂ → ℂ} (h : EqOn g₁ g₂ unitDisc) :
    bergmanNormPow k p g₁ = bergmanNormPow k p g₂ := by
  sorry
```

**S6 — `Rigidity.lean` helpers (m1).**
```lean
theorem analyticOnNhd_d₁ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (d₁ f) U := by
  sorry

theorem deriv_slice₂ {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) :
    deriv (fun w => u (z.1, w)) z.2 = d₂ u z := by
  sorry

theorem analyticOnNhd_diag₂ {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) :
    AnalyticOnNhd ℂ (diag₂ f) unitDisc := by
  sorry
```

**S7 — `RudinPolydisc.lean` radial expansion (09 §2.1, m8).** No `z ∈ polydisc` assumption and
no `1/‖z‖`.
```lean
theorem hasSum_radial {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d))
    {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 r)
    {z : Fin d → ℂ} {c : ℂ} (hz : ‖c‖ * ‖z‖ < 1) :
    HasSum (fun n => c ^ n * p n (fun _ => z)) (f (c • z)) := by
  sorry
```
This holds for every power series `p` of `f` at 0, symmetric or not, by one-variable uniqueness
of $\lambda\mapsto f(\lambda z)$.

**No change needed** to the statements of `onevar`, `not_isolated_zero`, `rigidity`,
`rigidity_of_branches`, `hasSum_divDiff`, `divDiff_fin_two`, `divDiff_diag`, `divDiff_monomial`,
`divDiff_perm`, `analyticOnNhd_divDiff₂`, `diagAdjoint_deriv`, `rudin_polydisc_le`,
`rudin_polydisc_eq_iff`, `rudin_bidisc_le`, `rudin_bidisc_eq_iff`, `hardyNormPow₂_divDiff₂`
or `hardyNormPow_divDiff`.

---

## 6. Notes for the source notebook

New entries suggested for Part II, all within the scope of this review.

1. **`eq:dd` (l. 250–253): choice of $\rho$.** *Formalization / Clarification.* The formalization
   fixes $\rho=(1+\|z\|_\infty)/2$. Independence of $\rho$ (Cauchy's theorem on an annulus) is
   never used, because every property is derived from the series $a[z]=\sum_na_{n+d-1}h_n(z)$.
   The formula is meaningful only for $z\in\mathbb D^d$. Because $\rho$ depends on $z$,
   continuity of $z\mapsto a[z]$ does not follow directly from the integral; all regularity
   comes from the series.
2. **`eq:dd` (l. 253): "analytic in 𝔻^d".** *Gap.* Several-variable analyticity needs an explicit
   power series of radius $\ge1$, since Mathlib has no Hartogs/Osgood theorem. It follows from
   the same series ($\|P_n\|\le\binom{n+d-1}{n}|a_{n+d-1}|$). Only $d=2$ is currently formalized
   (M1/S2). The coefficients $a_0,\dots,a_{d-2}$ do not enter $a[z]$, so in Theorems 3.1/3.2 $a$
   is determined only modulo polynomials of degree $\le d-2$.
3. **Theorem 2.2, proof (l. 156–158): the "if" direction.** *Gap.* It is not argued: one needs
   that $a'\in A^2$ implies $a[z]\in H^2(\mathbb D^2)$ with $\|a[z]\|_{H^2}=\|a'\|_{A^2}$. Along the
   paper's lines, $\mathcal L f_r\equiv0$ gives $\|f_r\|_{H^2}=\|Df_r\|_{A^2}$ by Lemma 1.2. Letting
   $r\to1$ needs $\|Df_r\|_{A^2}\to\|Df\|_{A^2}$ (cf. N10). In the formalization this is
   `hardyNormPow₂_divDiff₂`, valid in $[0,\infty]$. In the "only if" direction, "Since $Df=a'$
   and $\|f\|=\|a'\|$" is just the assumed equality $\|f\|=\|Df\|$.
4. **Theorem 3.1 (l. 273–275).** *Clarification.*
   * The "if" direction needs the monomial coefficients of an arbitrary $a[z]$
     ($c_\alpha=a_{|\alpha|+d-1}$). That is the expansion of `eq:dd` for general $a$, not only
     for monomials.
   * Analyticity of $a=\sum b_nw^{n+d-1}$ uses $\sum\binom{n+d-1}{n}|b_n|^2=\|f\|^2<\infty$, so the
     $b_n$ are bounded.
   * "Hence $f\in H^2$ iff $a^{(d-1)}\in A^2_d$" is the identity
     $\|a[\cdot]\|^2_{H^2}=\|a^{(d-1)}\|^2_{A^2_d}/((d-1)!)^2$ in $[0,\infty]$, valid for every
     analytic $a$. This is what the converse of Theorem 3.2 uses (`hardyNormPow_divDiff`).
5. **Lemmas 2.4 and 2.5: sharpness.** *Clarification.* $\kappa>0$ and $q>1$ cannot be dropped:
   * for $\kappa=0$, $\varphi=w$, $\psi=1$; for $\kappa=-1$, $\varphi=\psi=w$;
   * for $q=1$, $f=z_1+z_2=a[z]$ with $a=w^2$ has $h_1f=f\mathcal Lf\equiv0$, a zero at
     $(\tfrac12,-\tfrac12)$, and $Df=2w\not\equiv0$.

   This is exactly where $p>2$ enters the equality case of Theorem 1.1.
6. **Lemma 2.5 (l. 226–227).** *Clarification, low priority.* "$\mathcal L(f^q)$ merely changes
   sign" is used to say that $f\circ\sigma$ satisfies the hypothesis:
   $\mathcal L(F\circ\sigma)=-(\mathcal LF)\circ\sigma$, equivalently
   $h_q(f\circ\sigma)=-(h_qf)\circ\sigma$ (`hq_swap`). Lemma 2.4 is then applied to $f\circ\sigma$ at
   $(z_2,z_1)$. The step $(Df(z_1))^2=\varphi(z_1)\psi(z_1)$ uses $g(z_1,z_1)=f(z_1,z_1)$.
7. **`eq:adjoint` (l. 433).** *Not formalized.* "The restriction of $D^*$ to $A^2$ is the adjoint
   of $D$" is missing from N21's list. Add it, or formalize it as
   $\langle Df,g\rangle_{A^2}=\langle f,D^*g\rangle_{H^2}$.
8. **Theorem 3.1, alternative proof.** *Simplification.* Average over the diagonal rotation
   $\zeta\mapsto e^{i\theta}\zeta$ and apply one-variable Parseval to $\lambda\mapsto f(\lambda r\zeta)$:
   $\int_{\mathbb T^d}|f(r\zeta)|^2dm_d=\sum_nr^{2n}\int|P_n|^2dm_d$.
   * Polar coordinates give $\|D_df\|^2_{A^2_d}=\sum|\sigma_n|^2/N_n$ exactly.
   * This avoids several-variable uniform convergence, Cauchy estimates and the dilation/Fatou
     step (m9). The same computation applies to $a[\cdot]$ and needs no several-variable
     analyticity.
9. **Interface.** *Formalization.* `Rigidity.lean` must import `Basic.HolLog` for
   `rigidity_of_branches`, or use a local `Complex.log` branch (M2).
10. **Correction to N15.** Analyticity of $a[z_1,z_2]$ is also used in Theorem 1.1 (⇐), not only
    in Corollary 4.3.

No error affecting the validity of any statement in scope was found in the paper.

---

## Appendix — verified Lean snippets

```lean
-- `divDiff_perm` (true for all a, z): verified
example {d : ℕ} (a : ℂ → ℂ) (σ : Equiv.Perm (Fin d)) (z : Fin d → ℂ) :
    divDiff a (z ∘ σ) = divDiff a z := by
  have hn : ‖z ∘ σ‖ = ‖z‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm z (σ j)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      simpa using norm_le_pi_norm (z ∘ σ) (σ.symm j)
  have hp : ∀ w : ℂ, ∏ j, (w - (z ∘ σ) j) = ∏ j, (w - z j) := fun w =>
    Equiv.prod_comp σ (fun j => w - z j)
  simp only [divDiff, hn, hp]

example (g : ℂ → ℂ) (w : ℂ) : diagAdjoint g (w, w) = g w := by
  simp [diagAdjoint, ← add_mul]

example (a : ℂ → ℂ) (z : ℂ × ℂ) : (z.1 - z.2) * divDiff₂ a z = a z.1 - a z.2 := by
  simpa [divDiff₂, smul_eq_mul] using sub_smul_dslope a z.2 z.1

-- small cases of the `completeHom` index set (current encoding)
example : (Finset.univ.filter (fun α : Fin 3 → Fin 3 => ∑ j, (α j : ℕ) = 2)).card = 6 := by decide
example : (Finset.univ.filter (fun α : Fin 2 → Fin 4 => ∑ j, (α j : ℕ) = 3)).card = 4 := by decide

-- local logarithm, enough for `rigidity_of_branches` without `Basic.HolLog`
example {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    ∀ᶠ x in 𝓝 z, exp (log (f z) + log (f x / f z)) = f x := by
  have hc : ContinuousAt (fun x => f x / f z) z := hf.continuousAt.div_const _
  have h1 : (fun x => f x / f z) z = 1 := by simp [hz]
  filter_upwards [hc.eventually_ne (by simp [h1] : (fun x => f x / f z) z ≠ 0)] with x hx
  rw [exp_add, exp_log hz, exp_log hx, mul_div_cancel₀ _ hz]
```

**Mathlib API confirmed present** (Mathlib v4.33.0):
* Isolated zeros and identity theorem: `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`,
  `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`,
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` (any normed domain `E`, so it
  applies on ℂ×ℂ).
* Maximum modulus: `Complex.norm_le_of_forall_mem_frontier_norm_le`.
* One-variable power series:
  * `Complex.hasSum_taylorSeries_on_ball` (`DifferentiableOn` on a ball, any centre);
  * `HasFPowerSeriesOnBall.analyticAt_of_mem` (takes `y ∈ Metric.eball x r`);
  * `HasFPowerSeriesAt.eq_formalMultilinearSeries` (one variable only);
  * `HasFPowerSeriesOnBall.factorial_smul`, `iteratedDeriv_eq_iteratedFDeriv`,
    `iteratedDeriv_eq_iterate`, `iteratedDeriv_succ'`, `iteratedDeriv_one`;
  * `cauchyPowerSeries` with `cauchyPowerSeries_apply`, `norm_cauchyPowerSeries_le`,
    `le_radius_cauchyPowerSeries`, `hasSum_two_pi_I_cauchyPowerSeries_integral`;
  * `DifferentiableOn.hasFPowerSeriesOnBall` (closed ball, `R : ℝ≥0`).
* Multilinear maps: `ContinuousMultilinearMap.mkPiAlgebra` (needs `CommSemiring A`),
  `mkPiAlgebraFin`, `norm_mkPiAlgebraFin_le_of_pos`, `compContinuousLinearMap`,
  `norm_compContinuousLinearMap_le`, `map_sum`.
* Derivatives of analytic maps: `AnalyticOnNhd.fderiv`, `AnalyticOnNhd.iterated_deriv`.
* Integration and series: `MeasureTheory.integral_fintype_prod_eq_prod` (Bochner, `RCLike`,
  `Measure.pi`), `intervalIntegral.hasSum_integral_of_dominated_convergence`, `lintegral_tsum`,
  `hasSum_sum_range_mul_of_summable_norm`, `Finset.sum_fiberwise_of_maps_to`.
* Combinatorics: `Finset.card_finsuppAntidiag_nat_eq_choose`, `Sym.card_sym_eq_choose`,
  `Finset.Nat.antidiagonalTuple` with `sigmaAntidiagonalTupleEquivTuple`,
  `Finset.piAntidiag_univ_fin_eq_antidiagonalTuple`.
* Orders, Parseval, logarithm: `analyticOrderAt_mul`, `AnalyticAt.analyticOrderAt_deriv_add_one`,
  `Polynomial.sum_sq_norm_coeff_eq_circleAverage`, `UnitAddTorus.orthonormal_mFourier`,
  `analyticAt_clog`.

**Not in Mathlib:** Osgood/Hartogs (several-variable analyticity from separate holomorphy),
products of finitely many infinite series over `Fin d → ℕ`, `Nat.card_sym`, and a card lemma
for `Finset.Nat.antidiagonalTuple`.
