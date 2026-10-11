# Review of blueprint modules 05 (Green on the disc) and 06 (Green on the bidisc)

Reviewer scope: `blueprint/modules/05-green-disc.md`, `blueprint/modules/06-green-bidisc.md`,
`RudinDiag/GreenDisc.lean`, `RudinDiag/GreenBidisc.lean` (with `Basic/Defs.lean`,
`Operators.lean`, `Wirtinger.lean`), paper Lemma 1.2, Lemma 2.1(a)(b) and proofs, Lemma 3.3,
Lemma 3.4 and the text after it (`paper/rudinfinal.tex` l. 70–145, 289–318).

Method: I read the statements line by line against the definitions. Each formula was checked
in **exact rational arithmetic** (sympy, script in Appendix A), not by quadrature. Every
explicit derivative formula in the proofs was checked symbolically. I grepped the Mathlib API in
`.lake/packages/mathlib` and elaborated the cited lemmas with `lake env lean`. I also compiled a
few helper lemmas and proofs (Appendix B). No repository file other than this review was
modified.

---

## Summary verdict

**All 15 Lean statements in scope are true as stated and faithful to the paper.** That is the
12 statements of `GreenDisc` (8 kernel facts and 4 Green formulas) and the 3 of `GreenBidisc`.
**No blocking issue was found.**

* Normalizations agree with the paper:
  * `circleMeasure` is $m$;
  * `diskMeasure` is Lebesgue$/\pi$ on $\mathbb D$;
  * `weightedDiskMeasure (k-1)` has density $(k-2)(1-|w|^2)^{k-3}$ for $k\ge3$;
  * `chainMeasure (2-1) = circleMeasure` (by `simp`);
  * `Δ` is `InnerProductSpace.laplacian` $=\partial_{xx}+\partial_{yy}$;
  * the exponents `k - 1` and `2 * k - 2` elaborate as `ℕ` (checked with `pp.numericTypes`).
* Constants and measure placement are correct:
  * $(4(k-1))^{-1}$ in Lemma 3.3;
  * $2/(k-1)^2$ with $\mu$ on the inner variable $z_2$ and $\mu_k$ on the outer variable $z_1$
    in Lemma 3.4.

  All were verified exactly. Lemma 2.1(a) holds identically in $(|w|,\arg w)$ for a
  non-holomorphic polynomial $\varphi$. Lemmas 2.1(b) and 3.3 hold exactly for $k=2,3,4$ and
  $\zeta\in\{1,(3+4i)/5\}$. Lemmas 1.2 and 3.4 hold exactly for $k=2,\dots,5$. The check
  discriminates: with $\mu$ and $\mu_k$ swapped it fails for $k\ge3$ (residual $7/96$ at $k=3$),
  and with $2/(k-1)$ in place of $2/(k-1)^2$ it fails (residual $1/2$ at $k=3$).
* Integrability (the Bochner-integral issue) holds for every integrand in every statement. The
  justifications are listed under "Integrability audit" below.
* The hypothesis `∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)` is equivalent to "$C^2$ on a
  neighbourhood of $\overline{\mathbb D}$" by compactness. In `ℂ × ℂ` with the sup norm,
  `ball 0 R` is the polydisc of radius $R$, so the bidisc hypothesis is equivalent as well.
* The detailed proofs are correct. I found no wrong sign, constant or missing estimate:
  * Lemma G: the polar Laplacian identity and the integrability/Fubini claims;
  * the mollifier proof of 2.1(a): regularity, $\Delta K_\eta$, boundary values, $\partial_rK_\eta$,
    the dominating function, the approximate identity and the constant $2\pi$;
  * (F1)–(F3), the boundary estimates, the Cauchy–Schwarz bound and the $k=2$ / $k\ge3$ split;
  * the 5-step bidisc proof.

  The issues below concern declaration order, missing helper statements, and Mathlib routes that
  are much shorter than the blueprint's.

### Integrability audit (all hold)

| Statement | Integrand | Why integrable |
| --- | --- | --- |
| `integral_poisson`, `green_representation` (circle term) | $P(w,\cdot)$, $P\varphi$ on $\mathbb T$ | continuous on the circle, $w\in\mathbb D$ |
| `green_representation` (disc term) | $G(w,\cdot)\Delta\varphi$ | $G(w,\cdot)\in L^1(\mu)$, $\Delta\varphi$ bounded on $\overline{\mathbb D}\subset$ `ball 0 R` |
| `green_boundary` | $P(\cdot,\zeta)\Delta(\lvert v-\zeta\rvert^2\varphi)$ | $\lvert\cdot\rvert\le C\,P(\cdot,\zeta)$ and $\int P(\cdot,\zeta)\,d\mu=1$ |
| `green_boundary_weighted` | $P^{k-1}\Delta(\lvert v-\zeta\rvert^{2k-2}\varphi)$ | bounded ($\le C\lvert v-\zeta\rvert^{k-3}$); note $P^{k-1}\notin L^1$ for $k\ge3$ |
| LHS of 3.3, 3.4 | $\varphi$, $u(\cdot,\zeta)$ | continuous on `ball 0 R` and the measure lives on $\overline{\mathbb D}$, hence a.e.-strongly measurable and bounded |
| `green_bidisc_chain` | $z_1\mapsto\int G\,\mathcal Q_ku\,d\mu(z_2)$ | $\lvert\cdot\rvert\le\lVert\mathcal Q_ku\rVert_\infty(1-\lvert z_1\rvert^2)/2$; measurable via `AEStronglyMeasurable.integral_prod_right'` |
| `green_bidisc` | $G\,\mathcal Qu$ on $\mu\otimes\mu$ | `integrable_greenFn_prod` and $\mathcal Qu$ bounded on the closed bidisc |

---

## Blocking issues

None.

---

## Major issues

### M1. Declaration order in `GreenDisc.lean` conflicts with the blueprint's proof route

The blueprint (05 §3, last paragraph) proves:

* `integral_greenFn` from `green_representation` with $\varphi=|v|^2$;
* `integrable_greenFn_prod` from `integral_greenFn` (Tonelli).

In `GreenDisc.lean`, however, `integral_greenFn` (and `integrable_greenFn_prod`) are declared
*before* `integrable_greenFn` and `green_representation`. As written, the plan cannot be
compiled in file order. Two fixes:

1. **Recommended: prove `integral_greenFn` directly**, using existing Mathlib facts and no Green
   formula.
   * Polar coordinates give $\int G(w,v)\,d\mu(v)=\int_0^1 2r\,[\text{circle mean of }G(w,\cdot)\text{ on }|v|=r]\,dr$.
   * `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` (in
     `Mathlib/Analysis/SpecialFunctions/Integrals/PosLogEqCircleAverage.lean`) gives the circle
     mean of $\log|v-w|$ as $\log\max(r,|w|)$.
   * `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` together with
     `AnalyticAt.harmonicAt_log_norm` gives circle mean $0$ for $\log|1-\bar wv|$.
   * Hence $\int G\,d\mu=2\int_0^1r\log\max(r,|w|)\,dr=(|w|^2-1)/2$.
   * Use $G(w,v)=\log|v-w|-\log|1-\bar wv|$ for $v\neq w$ (a.e.).

   This removes the dependency of the kernel facts on Lemma 2.1(a) and keeps the scaffold order.
   The Bochner polar formula needed is the helper `integral_ball_eq_polar`, compiled in
   Appendix B.
2. Or move `integral_greenFn` and `integrable_greenFn_prod` below `green_representation`. The
   statements do not change, but this is an interface/order change and should be recorded in
   the notebook.

### M2. The main analytic tools of WP2 have no exact Lean statements

The blueprint fully specifies Lemma G only in prose; the approximate identity, the $L^1$ /
circle-mean facts for $P(\cdot,\zeta)$, and the identity for $\Delta V$ are likewise not stated
in Lean. The precise choices matter downstream, and inconsistent choices by different
implementers will cost time:

* the $\theta$-range: polar coordinates give $(-\pi,\pi)$, but `circleMeasure` and
  `Real.circleAverage` use $[0,2\pi]$;
* the radial derivative as `fderiv ℝ B z (circleMap 0 1 θ)`;
* the neighbourhood hypothesis.

Exact statements, all tested to elaborate, are given in "Suggested statement changes". One of
them, the polar reduction `integral_ball_eq_polar`, is already proved and compiles
(Appendix B).

---

## Minor issues

### On module 05

1. **Lemma G: avoid $1/r$.** Write the angular term as an exact $\theta$-derivative of a regular
   function:
   $$T_2=\partial_\theta g,\qquad g(r,\theta)=\Phi_A\,DB(z)(ie)-\Phi_B\,DA(z)(ie),\quad z=re^{i\theta},\ e=e^{i\theta}.$$
   I checked $\partial_\theta g=\Phi_A(rD^2B(ie,ie)-DB(z)e)-\Phi_B(rD^2A(ie,ie)-DA(z)e)=\frac1r\partial_\theta(\Phi_A\partial_\theta\Phi_B-\Phi_B\partial_\theta\Phi_A)$;
   the $\partial_\theta\Phi_A\partial_\theta\Phi_B$ terms cancel. Similarly
   $T_1=\partial_rh$ with $h=r(\Phi_A\,DB(z)e-\Phi_B\,DA(z)e)$. Then $h$, $g$, $T_1$, $T_2$ are
   continuous on $[0,\rho]\times[-\pi,\pi]$, including $r=0$, and $T_1+T_2=r(A\Delta B-B\Delta A)(z)$
   pointwise. The "bounded" claims become trivial.
   * Only first-order identities along lines are needed: the curves $r\mapsto re^{i\theta}$ and
     $\theta\mapsto re^{i\theta}$ via `HasFDerivAt.comp_hasDerivAt` and `hasDerivAt_circleMap`.
   * $D^2F(e,e)+D^2F(ie,ie)=F_{xx}+F_{yy}$ follows **by bilinearity alone**: the cross terms are
     $\pm cs(F_{xy}+F_{yx})$ and cancel, so symmetry of $D^2F$ is not needed. One can use
     `laplacian_eq_iteratedFDeriv_complexPlane` plus `iteratedFDeriv_two_apply` instead of
     building a rotated `OrthonormalBasis`. Using `laplacian_eq_iteratedFDeriv_orthonormalBasis`
     with `Complex.orthonormalBasisOneI.map (rotation a)` also works.
2. **Lemma G: route.** Two routes are available.
   * Polar route (recommended): `Complex.integral_comp_polarCoord_symm` (target
     `Ioi 0 ×ˢ Ioo (-π) π`, `Complex.polarCoord_target`), then one Fubini to $\int_r\int_\theta$,
     `integral_integral_swap` for the $T_1$ part, and `intervalIntegral.integral_eq_sub_of_hasDerivAt`
     in each variable. Periodicity is given by `periodic_circleMap`.
   * The rectangle divergence theorem `integral2_divergence_prod_of_hasFDerivAt` on
     $[0,\rho]\times[-\pi,\pi]$ also works with $f=h$, $g$ as above. Both are $C^1$ on a
     neighbourhood of the closed rectangle, since $A,B$ are $C^2$ near $\overline{B(0,\rho)}$.
     It saves the Fubini swap but needs the *joint* Fréchet derivatives `f'`, `g'` and then their
     evaluation at `(1,0)`, `(0,1)`, which again needs the one-dimensional chain rule.

   The two cost about the same; the polar route keeps every step one-dimensional.
3. **Approximate identity: Mathlib already has it.** `tendsto_integral_comp_smul_smul_of_integrable'`
   (root namespace, `Mathlib/MeasureTheory/Integral/PeakFunction.lean`) states:
   $\int c^{2}\phi_0(c(x_0-x))\,g(x)\,dx\to g(x_0)$ as $c\to\infty$, for $\phi_0\ge0$ with
   $\int\phi_0=1$, $\|x\|^2\phi_0(x)\to0$ at infinity, $g$ integrable and continuous at $x_0$.
   * Take $\phi_0(t)=\pi^{-1}(1+|t|^2)^{-2}$, $g=\mathbf 1_{\mathbb D}\psi$, $x_0=w$, $\eta=c^{-2}$.
     Then $2\eta/(|v-w|^2+\eta)^2=2\pi\,c^2\phi_0(c(w-v))$.
   * $\int\phi_0=1$ follows from `integral_fun_norm_addHaar` with `Complex.volume_ball` (gives
     $2\cdot\pi\cdot\int_0^\infty y\,\pi^{-1}(1+y^2)^{-2}dy=1$). Integrability is
     `integrable_rpow_neg_one_add_norm_sq`.
   * Suggestion: parametrize the mollifier by $c\to\infty$ (`atTop`) from the start,
     $K_c=\frac12\log(|v-w|^2+c^{-2})-\log|1-\bar wv|$. The substitution and the hand-made
     dominated convergence in 05 §3.6 then disappear.
4. **$\int_{-\pi}^{\pi}P(\rho e^{i\theta},\zeta)\,d\theta=2\pi$: use the mean-value property.**
   $P(\cdot,\zeta)$ is harmonic on `ball 0 1`, since
   $P(v,\zeta)=\Re\frac{\zeta+v}{\zeta-v}$ (`poissonKernel_eq_re_herglotzRieszKernel`,
   `AnalyticAt.harmonicAt_re`). So `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` gives circle
   mean $P(0,\zeta)=1$ directly. This replaces the symmetry argument and also yields
   $\int P(\cdot,\zeta)\,d\mu=1$ (polar coordinates), used below.
5. **(F2)/(F3) are simpler through an exact identity.** For $k\ge2$, every $v$ (including
   $v=\zeta$, with $0^0=1$) and $\varphi\in C^2$:
   $$\Delta(|v-\zeta|^{2k-2}\varphi)=|v-\zeta|^{2k-4}\,\widetilde W_k\varphi,\qquad \widetilde W_k\varphi=4\big((k-1)^2\varphi+(k-1)(\overline{(v-\zeta)}\bar\partial\varphi+(v-\zeta)\partial\varphi)+|v-\zeta|^2\partial\bar\partial\varphi\big).$$
   I checked this symbolically for $k=2,3,4$. It is the one-variable `Wk`, so it can also be
   obtained from `Wk_eq_paper` with $u(x)=\varphi(x_1)$. Hence
   $P^{k-1}\Delta V=P\,(1-|v|^2)^{k-2}\,\widetilde W_k\varphi$, which gives:
   * $|P^{k-1}\Delta V|\le\|\widetilde W_k\varphi\|_\infty\,P(\cdot,\zeta)\in L^1(\mu)$ for
     **all** $k\ge2$, so (F3) needs no local integrability of $|v-\zeta|^{-1}$ (Mathlib has no
     direct lemma for that; it would need `integrableOn_fun_norm_addHaar` plus translation);
   * the $|\Delta V|\le C|v-\zeta|^{2k-4}$ bound of (F2);
   * the same change of weight as module 06, Step 2.

   This requires `import RudinDiag.Wirtinger` in `GreenDisc`. There is no cycle, and the blueprint
   already allows it.
6. **Cauchy–Schwarz can be avoided.** Pointwise AM–GM with $t=\sqrt{1-\rho^2}$:
   $|v-\zeta|\le|v-\zeta|^2/(2t)+t/2$. Multiply by $P$, integrate, and use $P|v-\zeta|^2=1-\rho^2$
   and $\int P\,d\theta=2\pi$. This gives the same bound $2\pi\sqrt{1-\rho^2}$ without
   `integral_mul_le_Lp_mul_Lq_of_nonneg`.
7. **`integral_poisson`.** `DiffContOnCl.circleAverage_poissonKernel_smul` needs a $\mathbb C$-normed
   codomain. The real version `InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul`
   with `harmonicContOnCl_const` is more direct. Then use `circleAverage_congr_sphere`, since
   `poissonKernel 0 w ζ = poisson w ζ` for $\|\zeta\|=1$, and `integral_circleMeasure` (module 01).
8. **`integrable_greenFn`.** `integrableOn_fun_norm_addHaar` (`HaarToSphere.lean`) reduces local
   integrability of $\log\|t\|$ on a ball to $\int_0^r y\,|\log y|\,dy<\infty$; translate by
   `Integrable.comp_sub_right`. The identity $G(w,v)=\log|v-w|-\log|1-\bar wv|$ fails at $v=w$
   ($0$ versus $-\log(1-|w|^2)$): it is an a.e. identity, and the blueprint should say so.
   Harmonicity of $\log|1-\bar wv|$ is `AnalyticAt.harmonicAt_log_norm`. Real-valued kernels cast
   to $\mathbb C$: `ContDiffAt.laplacian_CLM_comp_left` with `ofRealCLM`.
9. 05 §3.1: "$C^\infty$ on $|v|<R'=\min(R,1/|w|)$". $K_\eta$ does not involve $R$; the relevant
   radius for Lemma G is $\min(R,1/|w|)>1$ for the *pair* $(K_\eta,\varphi)$. This is harmless
   wording.
10. 05 §3.6: the bound $|K_\eta|\le|\log|v-w||+\log5+|\log(1-|w|)|$ is correct (in fact
    $\frac12\log5+\log2<\log5$ suffices). Monotone convergence ($K_\eta\downarrow G$ as
    $\eta\downarrow0$) would work as well.

### On module 06

11. Step 3 / Step 5 measurability. $u$, $W_ku$ and $\mathcal Q_ku$ are defined through `fderiv` of
    slices and are not globally measurable a priori. Use `ContinuousOn.aestronglyMeasurable` on
    `ball 0 R`; all product measures involved are concentrated on
    $\overline{\mathbb D}\times\overline{\mathbb D}\subset$ `ball 0 R`. Then
    `AEStronglyMeasurable.integral_prod_right'` handles $z_1\mapsto\int G\,\mathcal Q_ku\,d\mu(z_2)$.
    Change of weight: `integral_withDensity_eq_integral_smul` (root namespace). `ENNReal.ofReal x`
    is definitionally `↑x.toNNReal`.
12. `green_bidisc`: `integral_prod` puts the *first* coordinate outside, whereas the LHS of
    `green_bidisc_chain` has $\zeta$ (the second coordinate) outside. Use `integral_prod_symm` or
    `integral_integral_swap`; $u$ is bounded continuous on $\mathbb T^2$. On the right side the
    order matches (`integral_prod`, $z_1$ outside). `weightConst 2 = 1` is `norm_num [weightConst]`
    (checked).
13. Step 2 uses `Wk_eq_paper`, which has an integer power $|\delta|^{4-2k}$. With the
    natural-exponent identity of item 5 (two-variable version) no `zpow` is needed. The
    "or `Wk_two_eq` if $k=2$" remark is unnecessary, since `Wk_eq_paper` covers $k=2$.

### On the verification scripts

14. `scripts/checks/numeric_green.py` is too coarse for 2.1(b) at $\zeta=1$: it returns
    rhs $=2.5858$ against lhs $=2.5$, a 3.4% error. The point $\zeta=1$ sits on the angular node
    $\theta=0$, where $P$ is sampled near its singularity. For Lemmas 1.2 and 3.4 the error is
    0.1–0.2%. The notebook's "No identity failed" is therefore weakly supported for 2.1(b). The
    exact script in Appendix A settles it; I suggest adding it as `scripts/checks/exact_green.py`.

---

## Suggested statement changes (exact Lean text)

**No change to any existing statement is required.** Optional changes:

### (a) Order (only if M1 is resolved by reordering)

Move `integral_greenFn` and `integrable_greenFn_prod` after `green_representation`.

### (b) Helper statements for `GreenDisc`

All of these elaborate in the project (Lean 4.33 / Mathlib as pinned); the first one is proved.

```lean
/-- Polar coordinates on a centred disc (PROVED, compiles; see Appendix B). -/
theorem integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {ρ : ℝ} :
    ∫ v in ball (0 : ℂ) ρ, f v =
      ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2)

/-- **Lemma G**: Green's second identity on the centred disc `|v| < ρ`. -/
theorem integral_ball_green_second {A B : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hA : ContDiffOn ℝ 2 A (ball 0 ρ')) (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) :
    ∫ v in ball (0 : ℂ) ρ, (A v * Δ B v - B v * Δ A v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ))

/-- Circle means of `P(·,ζ)` (mean-value property). -/
theorem circleAverage_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.circleAverage (fun v => poisson v ζ) 0 ρ = 1

theorem integrable_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Integrable (fun w => poisson w ζ) diskMeasure

theorem integral_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, poisson w ζ ∂diskMeasure = 1

/-- The approximate identity `2η/(|v-w|²+η)²`, with `η = c⁻²`, `c → ∞`. -/
theorem tendsto_integral_mollifier {ψ : ℂ → ℂ} {w : ℂ} (hw : w ∈ unitDisc)
    (hψ : ContinuousOn ψ (closedBall 0 1)) :
    Tendsto (fun c : ℝ => ∫ v in unitDisc,
        ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * ψ v)
      atTop (𝓝 (2 * π * ψ w))

/-- One-variable `W_k` (needs `import RudinDiag.Wirtinger`); valid at every point. -/
theorem laplacian_norm_sub_pow_mul {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ} {ζ v : ℂ}
    (hφ : ContDiffAt ℝ 2 φ v) :
    Δ (fun x => ((‖x - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ x) v =
      ((‖v - ζ‖ ^ (2 * k - 4) : ℝ) : ℂ) *
        (4 * (((k : ℂ) - 1) ^ 2 * φ v +
          ((k : ℂ) - 1) * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
          ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v))
```

Choosing `0..2π` in Lemma G matches `circleMeasure` and `Real.circleAverage`. The proof
converts once from the polar range $(-\pi,\pi)$ via `periodic_circleMap` and
`Function.Periodic.intervalIntegral_add_eq`.

### (c) Tested proofs for four sorries (they compile against the current scaffold)

```lean
theorem greenFn_symm (z₁ z₂ : ℂ) : greenFn z₁ z₂ = greenFn z₂ z₁ := by
  unfold greenFn
  congr 1
  rw [norm_div, norm_div, norm_sub_rev z₁ z₂]
  congr 1
  rw [← Complex.norm_conj (1 - z₁ * conj z₂)]
  simp [map_sub, mul_comm]

theorem poisson_pos {w ζ : ℂ} (hw : w ∈ unitDisc) (hζ : ‖ζ‖ = 1) : 0 < poisson w ζ := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hne : ζ - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hζ; linarith
  unfold poisson
  apply div_pos
  · nlinarith [norm_nonneg w]
  · positivity

/-- helper -/
theorem normSq_one_sub_mul_conj_sub (z₁ z₂ : ℂ) :
    ‖1 - z₁ * conj z₂‖ ^ 2 - ‖z₁ - z₂‖ ^ 2 = (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem greenFn_neg {z₁ z₂ : ℂ} (h₁ : z₁ ∈ unitDisc) (h₂ : z₂ ∈ unitDisc) (h : z₁ ≠ z₂) :
    greenFn z₁ z₂ < 0 := by
  have n₁ : ‖z₁‖ < 1 := by simpa using h₁
  have n₂ : ‖z₂‖ < 1 := by simpa using h₂
  have hpos : 0 < (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg z₁, norm_nonneg z₂]
  have key := normSq_one_sub_mul_conj_sub z₁ z₂
  have hd : 0 < ‖z₁ - z₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hlt : ‖z₁ - z₂‖ < ‖1 - z₁ * conj z₂‖ := by
    nlinarith [norm_nonneg (1 - z₁ * conj z₂)]
  unfold greenFn
  rw [norm_div]
  apply Real.log_neg (div_pos hd (hd.trans hlt))
  rw [div_lt_one (hd.trans hlt)]
  exact hlt

theorem greenFn_nonpos {z₁ z₂ : ℂ} (h₁ : z₁ ∈ unitDisc) (h₂ : z₂ ∈ unitDisc) :
    greenFn z₁ z₂ ≤ 0 := by
  rcases eq_or_ne z₁ z₂ with rfl | h
  · simp [greenFn]
  · exact (greenFn_neg h₁ h₂ h).le
```

In the file, `greenFn_neg` must precede `greenFn_nonpos` for the last proof as written.
Otherwise inline it.

---

## Mathlib API check (all verified with `#check` in the project environment)

| Cited / suggested | Status | Notes |
| --- | --- | --- |
| `Complex.integral_comp_polarCoord_symm` | exists | `∫ p in polarCoord.target, p.1 • f (Complex.polarCoord.symm p) = ∫ p, f p`; target `Ioi 0 ×ˢ Ioo (-π) π` |
| `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis` | exists | `(f) (v : OrthonormalBasis ι ℝ E) : Δ f = fun x ↦ ∑ i, iteratedFDeriv ℝ 2 f x ![v i, v i]` |
| `laplacian_eq_iteratedFDeriv_complexPlane` | exists | basis `1, I`; simpler for Lemma G (Minor 1) |
| `MeasureTheory.integral2_divergence_prod_of_hasFDerivAt` | exists | iterated interval integrals; joint `HasFDerivAt` on the open rectangle |
| `DiffContOnCl.circleAverage_poissonKernel_smul` | exists | `ℂ`-normed codomain only |
| `InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul` | exists | real-valued; better for `integral_poisson` |
| `MeasureTheory.Measure.integral_comp_smul` | exists | `|(R ^ finrank ℝ E)⁻¹| • ∫ f` |
| `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` | exists | |
| `MeasureTheory.tendsto_integral_filter_of_dominated_convergence` | exists | needs `IsCountablyGenerated` (fine for `𝓝[>] 0`, `atTop`) |
| `tendsto_integral_comp_smul_smul_of_integrable'` | exists (root ns.) | approximate identity, replaces 05 §3.6 bullet 2 |
| `integral_fun_norm_addHaar`, `integrableOn_fun_norm_addHaar` | exist | radial integrals and local integrability on balls |
| `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` | exists | circle means of `log ‖· - a‖` (M1) |
| `InnerProductSpace.HarmonicOnNhd.circleAverage_eq`, `AnalyticAt.harmonicAt_re`, `AnalyticAt.harmonicAt_log_norm` | exist | mean-value property and harmonicity |
| `integral_withDensity_eq_integral_smul` | exists (root ns.) | change of weight to `μ_k` |
| `iteratedFDeriv_two_apply`, `hasDerivAt_circleMap`, `periodic_circleMap`, `Complex.volume_ball`, `integrable_rpow_neg_one_add_norm_sq`, `ContDiffAt.laplacian_CLM_comp_left` | exist | |

There is no Green identity for discs or piecewise-smooth domains in Mathlib (grep for "Green"),
which confirms that Lemma G must be built.

---

## Notes for the source notebook

Each entry gives its proposed type.

### N-new-1. Lemma 3.3: $P^{k-1}$ is not integrable and the excision is implicit (l. 298–300) — Clarification

* For $k\ge3$, $P(\cdot,\zeta)^{k-1}\notin L^1(\mathbb D)$. Near $\zeta$, in polar coordinates
  centred at $\zeta$, $P^2\approx4\cos^2\beta/s^2$, so $\int s\,ds/s^2$ diverges.
* $P^{k-1}$ is singular at the boundary point $\zeta$. Hence "Green's second identity applied to
  $P^{k-1}$ and $|w-\zeta|^{2k-2}\varphi$" needs the same excision of $\{|w-\zeta|<\varepsilon\}$
  as Lemma 2.1(b), or the centred-disc exhaustion of N5.
* The integrand $P^{k-1}\Delta(|w-\zeta|^{2k-2}\varphi)$ is integrable (indeed bounded) only
  because $\Delta(|w-\zeta|^{2k-2}\varphi)=O(|w-\zeta|^{2k-4})$.
* "The boundary terms vanish" holds on $\mathbb T\setminus\{\zeta\}$, where both $P^{k-1}$ and its
  normal derivative vanish for $k\ge3$. On the small arc the contribution is $O(\varepsilon^{k-1})$,
  using $P\le2/\varepsilon$, $|\nabla P|=2/\varepsilon^2$, $|V|\le C\varepsilon^{2k-2}$,
  $|\nabla V|\le C\varepsilon^{2k-3}$ and arc length $\le\pi\varepsilon$.

### N-new-2. Lemmas 2.1(b)/3.3 in the form actually used by Lemmas 1.2/3.4 — Simplification

For $k\ge2$ and every $w$, $\Delta(|w-\zeta|^{2k-2}\varphi)=|w-\zeta|^{2k-4}\widetilde W_k\varphi$ with
$\widetilde W_k\varphi=4((k-1)^2\varphi+(k-1)(\overline{(w-\zeta)}\bar\partial\varphi+(w-\zeta)\partial\varphi)+|w-\zeta|^2\partial\bar\partial\varphi)$,
which is bounded. Hence $P^{k-1}\Delta(\cdots)=P\,(1-|w|^2)^{k-2}\widetilde W_k\varphi$, and Lemma 2.1(b)
and Lemma 3.3 together read
$$\int\varphi\,d\nu_{k-1}=\frac1{4(k-1)^2}\int_{\mathbb D}P(w,\zeta)\,\widetilde W_k\varphi(w)\,d\mu_k(w)\qquad(k\ge2).$$
This makes the absolute convergence evident ($|{\cdot}|\le C\,P$ and $\int P(\cdot,\zeta)\,d\mu=1$). It is
exactly what the proofs of Lemmas 1.2 and 3.4 use after "the identity
$(k-1)P^{k-1}d\mu=P|z_1-\zeta_2|^{4-2k}d\mu_k$" (l. 314). *Resolution:* blueprint 05 (F2)/(F3) and
06 Step 2 can share the helper `laplacian_norm_sub_pow_mul`.

### N-new-3. Integrability statements implicit in Lemma 2.1(b) and in the proof of Lemma 1.2 (l. 100, 139) — Clarification

* The integral in 2.1(b) converges absolutely because $P(\cdot,\zeta)\in L^1(\mu)$ with
  $\int P(\cdot,\zeta)\,d\mu=1$. This follows from the mean-value property on the circles $|w|=r$
  and polar coordinates.
* "Followed by Fubini's theorem" (l. 139) uses $|P\,\Delta_1U|\le C\,P$ on
  $\mathbb D\times\mathbb T$ and $\iint P\,dm\,d\mu=1$.
* Lemma 2.1(a) is applied to $\Delta_1U(z_1,\cdot)$, which is $C^2$ precisely because $u$ is $C^4$.

### N-new-4. Exact verification of the Green identities — Formalization / verification

The quadrature check `numeric_green.py` has a 3.4% error for Lemma 2.1(b) at $\zeta=1$. The exact
script (Appendix A) uses two devices:

* Fourier expansions of $\log|z_1-z_2|$ and $\log|1-z_1\bar z_2|$, which give the Green potential
  of a monomial in closed form;
* $\zeta$-centred polar coordinates $w=\zeta(1+se^{i\beta})$, in which $P\cdot s=-(2\cos\beta+s)$
  is a polynomial.

It verifies exactly:

* Lemma 2.1(a), identically in $(|w|,\arg w)$;
* Lemmas 2.1(b) and 3.3 for $k=2,3,4$ and $\zeta\in\{1,(3+4i)/5\}$;
* Lemmas 1.2 and 3.4 for $k=2,\dots,5$;
* $\mathcal L_k\bar{\mathcal L}_k=\bar{\mathcal L}_k\mathcal L_k$, $16\mathcal Q_k=\Delta_2W_k$ and
  $W_k(w,w)=4(k-1)^2u(w,w)$ on the test polynomial.

Swapping the roles of $\mu$ and $\mu_k$ in Lemma 3.4 gives a *different* value for $k\ge3$
($7/96$, $1/90$, $-47/1120$ for $k=3,4,5$), so the placement "$\mu$ in $z_2$, $\mu_k$ in $z_1$"
is essential. For $k=2$ it is immaterial (product measure). This upgrades N3's "confirmed
numerically" to "confirmed exactly".

### N-new-5. Mathlib already provides several "classical" steps — Formalization

These are relevant to the effort estimate of WP2:

* the Poisson formula for harmonic functions (`HarmonicContOnCl.circleAverage_poissonKernel_smul`);
* the mean-value property;
* Jensen-type circle means of $\log|v-a|$;
* peak-function approximate identities (`tendsto_integral_comp_smul_smul_of_integrable'`);
* radial integration (`integral_fun_norm_addHaar`).

With them, $\int G(w,\cdot)\,d\mu=(|w|^2-1)/2$ can be proved directly (M1), and the approximate
identity in the mollifier proof of 2.1(a) (N6) is a single citation.

### N-new-6. No errors found in the reviewed parts of the paper

* Lemma 1.2's displayed formula for $\Delta_1U$ (l. 141) is correct.
* So is the conclusion $\frac14\int\Delta_1U\,P\,dm=Du-2\int G\,\mathcal Qu\,d\mu$ (l. 143–144).
* The weight identity after Lemma 3.4 (l. 314) holds.
* The constant 4 in "this part of $\partial\mathbb D_\varepsilon$ contributes $4\int\varphi\,dm$"
  (l. 126–127) is correct with $d\mu=d\mathrm{Leb}/\pi$ and $ds=2\pi\,dm$.

---

## Appendix A — exact verification scripts

Usage: `python3 exact_green.py`, then `python3 exact_bidisc.py`, run in the same directory
(the second imports the first). Runtime is about 10 s.

`exact_green.py`:

```python
"""Exact (symbolic) verification of Lemmas 2.1(a), 2.1(b), 3.3 on polynomial test functions."""
import sympy as sp

z, zb = sp.symbols('z zb')
rho, r = sp.symbols('rho r', positive=True)
U = sp.symbols('U')   # e^{i alpha}, |U| = 1

def monomials(expr, x, xb):
    p = sp.Poly(sp.expand(expr), x, xb)
    return [(m[0], m[1], c) for m, c in p.terms()]

def jcd_radial(c, d):
    """J_{c,d}(rho e^{i alpha}) := int_D G(z1,z2) z2^c zb2^d dmu(z2) = e^{i m alpha} f(rho), m=c-d."""
    m = c - d
    if m == 0:
        A = 2*(sp.log(rho)*rho**(2*c+2)/(2*c+2) + sp.integrate(r**(2*c+1)*sp.log(r), (r, rho, 1)))
        B = 0
    else:
        am = abs(m)
        A = -sp.Rational(1, am)*(sp.integrate(r**(c+d+1)*(r/rho)**am, (r, 0, rho))
                                 + sp.integrate(r**(c+d+1)*(rho/r)**am, (r, rho, 1)))
        B = -rho**am/(2*am*(max(c, d)+1))
    return sp.simplify(A - B)

def lap(e, x, xb):
    return 4*sp.diff(e, x, xb)

# Lemma 2.1(a), symbolic in rho = |w| and U = e^{i arg w}
phi = 1 + 2*z*zb**2 - 3*zb + z**2*zb**2/2 + sp.I*z**3 + z*zb + 5*z**3*zb - 7*zb**4*z
w, wb = rho*U, rho/U
lhs = phi.subs({z: w, zb: wb})
poiss = sum(cf*(w**(c-d) if c >= d else wb**(d-c)) for c, d, cf in monomials(phi, z, zb))
gpart = sum(cf*U**(c-d)*jcd_radial(c, d) for c, d, cf in monomials(lap(phi, z, zb), z, zb))
print('Lemma 2.1(a) residual:', sp.simplify(sp.expand(lhs - poiss - gpart/2)))

# Lemmas 2.1(b), 3.3 via w = zeta(1 + s e^{ib}), b in (pi/2, 3pi/2), 0 < s < -2 cos b
s, b = sp.symbols('s b', real=True)
E = sp.symbols('E')    # e^{ib}
def P_weighted_integral(F, zeta, k):
    zetab = sp.conjugate(zeta)
    Fw = sp.expand(F.subs({z: zeta*(1 + s*E), zb: zetab*(1 + s/E)}))
    cosb = (E + 1/E)/2
    integrand = sp.expand(sp.cancel((-(2*cosb + s))**(k-1) * Fw / s**(k-2)))   # P^(k-1) F * s
    inner = sp.expand(sp.integrate(integrand, (s, 0, -2*cosb)))
    val = sp.integrate(sp.expand(inner.subs(E, sp.exp(sp.I*b))), (b, sp.pi/2, 3*sp.pi/2))
    return sp.nsimplify(sp.simplify(val/sp.pi))

def circle_mean(F):
    return sum(cf for c, d, cf in monomials(F, z, zb) if c == d)

def mu_weight_mean(F, j):   # int F dmu_j, j >= 2 (eq:binom)
    return sum(cf/sp.binomial(c + j - 1, c) for c, d, cf in monomials(F, z, zb) if c == d)

phi2 = 1 + 2*z*zb**2 - 3*zb + z**2*zb**2/2 + sp.I*z**3 + z*zb
for zeta in [sp.Integer(1), sp.Rational(3, 5) + sp.Rational(4, 5)*sp.I]:
    zetab = sp.conjugate(zeta)
    for k in [2, 3, 4]:
        V = ((z - zeta)*(zb - zetab))**(k-1)*phi2
        rhs = P_weighted_integral(lap(V, z, zb), zeta, k)/(4*(k-1))
        lhsv = circle_mean(phi2) if k == 2 else mu_weight_mean(phi2, k-1)
        print('k=%d zeta=%s: lhs=%s rhs=%s' % (k, zeta, lhsv, sp.simplify(rhs)))
```

`exact_bidisc.py`:

```python
import sympy as sp
from exact_green import jcd_radial, rho
z1, z1b, z2, z2b = sp.symbols('z1 z1b z2 z2b')
d1 = lambda e: sp.diff(e, z1); d2 = lambda e: sp.diff(e, z2)
db1 = lambda e: sp.diff(e, z1b); db2 = lambda e: sp.diff(e, z2b)
dl, dlb = z1 - z2, z1b - z2b
def Lop(v, c1, c2): return dl*d1(d2(v)) + c1*d1(v) + c2*d2(v)
def Lbar(v, c1, c2): return dlb*db1(db2(v)) + sp.conjugate(c1)*db1(v) + sp.conjugate(c2)*db2(v)
def terms4(e): return list(sp.Poly(sp.expand(e), z1, z1b, z2, z2b).terms())

def GQ_integral(Q, k, swap=False):
    """int int G(z1,z2) Q dmu(z2) dmu_k(z1); swap=True puts mu_k on z2 instead."""
    tot = 0
    for (a, bb, c, d), cf in terms4(Q):
        if swap: a, bb, c, d = c, d, a, bb
        if a - bb + (c - d) != 0: continue
        tot += cf*sp.integrate(2*(k-1)*rho**(a+bb+1)*(1-rho**2)**(k-2)*jcd_radial(c, d), (rho, 0, 1))
    return sp.nsimplify(sp.simplify(tot))

def lhs_val(u, k):   # int_T int u(w,zeta) dnu_{k-1}(w) dm(zeta)
    return sum(cf*(1 if k == 2 else sp.Rational(1, sp.binomial(a + k - 2, a)))
               for (a, bb, c, d), cf in terms4(u) if c == d and a == bb)

def diag_val(u, k):  # int u(w,w) dmu_k
    return sum(cf/sp.binomial(a + c + k - 1, a + c) for (a, bb, c, d), cf in terms4(u) if a + c == bb + d)

u = 1 + z1*z2b + 2*z1**2*z1b*z2b**2 - sp.I*z2*z1b**2 + z1*z1b*z2*z2b + 3*z2**2*z2b \
    + 5*z1**3*z2b**2*z1b - 2*z2**2*z1b**3*z2b + z1**2*z1b**2*z2*z2b**2
for k in [2, 3, 4, 5]:
    Q = sp.expand(Lop(Lbar(u, -1, k-1), -1, k-1))
    gq, gq_sw = GQ_integral(Q, k), GQ_integral(Q, k, swap=True)
    lhs, dg = lhs_val(u, k), diag_val(u, k)
    print(k, 'diff', sp.simplify(lhs - (dg - sp.Rational(2, (k-1)**2)*gq)),
          '| swapped', sp.simplify(lhs - (dg - sp.Rational(2, (k-1)**2)*gq_sw)),
          '| 2/(k-1)', sp.simplify(lhs - (dg - sp.Rational(2, k-1)*gq)))
```

Output:

* `exact_green.py`: residual `0`; lhs = rhs (5/2, 5/3, 17/12) for both $\zeta$;
* `exact_bidisc.py`: `diff 0` for all $k$; swapped `0, 7/96, 1/90, -47/1120`; `2/(k-1)` gives
  `0, 1/2, 8/15, 67/140`.

## Appendix B — compiled Lean helper (polar coordinates on a centred disc)

Checked with `lake env lean` (imports `Mathlib` only):

```lean
open MeasureTheory Complex Metric Set Filter Topology
open scoped Real

theorem integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {ρ : ℝ} :
    ∫ v in ball (0 : ℂ) ρ, f v =
      ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2) := by
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm, ht,
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
  congr 1
  ext ⟨r, θ⟩
  have hc : (Complex.polarCoord.symm (r, θ)) = circleMap 0 r θ := by
    simp [circleMap, Complex.exp_mul_I]
  have hn : ‖circleMap 0 r θ‖ = |r| := by simp
  simp only [indicator, mem_prod, mem_Ioi, mem_Ioo, mem_ball, dist_zero_right, hc, hn]
  by_cases h1 : 0 < r
  · rw [abs_of_pos h1]
    by_cases h2 : r < ρ <;> by_cases h3 : -π < θ ∧ θ < π <;> simp [h1, h2, h3]
  · simp [h1]
```
