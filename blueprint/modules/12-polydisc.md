# 12 — Theorem 3.2: the polydisc

**Lean module:** `RudinDiag.Polydisc`.

**Source:** Theorem 3.2, the discussion before Lemma 3.3 ("restricting one variable at a time"),
the proof of Theorem 3.2 (`eq:chain`, the claim $I_k\le I_{k-1}$, the equality argument with
boundary slices $f_\zeta$, the function $h$, the propagation over pairs of variables).

**Depends on:** `Defect` (`step_le`, `defect_lower_bound`), `MainBidisc`/`Rigidity`
(`rigidity`), `Operators` (`hq`, `hq_dilation`), `RudinPolydisc` (`rudin_polydisc_eq_iff`,
`hardyNormPow_divDiff`), `Basic.HardyBergman` (`torus_mean_mono`, `norm_rpow_le_poisson`,
`tendsto_bergman_dilation`, `bergmanNormPow_le_liminf`, `eqOn_zero_of_hardyNormPow_eq_zero`),
`Basic.Measures` (`lintegral_torusMeasure_succ`), `Basic.HolLog`.
**Used by:** `Applications.Khinchin`.

## 1. Statements

| Lean | Statement |
| --- | --- |
| `chainIntegral k n p g` | $J^{(n)}_k(g)=\int_{\mathbb T^n}\int|g(w,\zeta)|^pd\nu_k(w)\,dm_n(\zeta)$ for $g:\mathbb C\times\mathbb C^n\to\mathbb C$ |
| `chainIntegral_merge_le` | $J^{(n)}_{k+1}\big(g(w,\mathrm{cons}\,w\,\zeta)\big)\le J^{(n+1)}_k(g)$, $k\ge1$, $p\ge2$ |
| `polydisc_bergman_le_hardy` | **(eq:maindbound)**, $d\ge2$, $p\ge2$ |
| `ne_zero_of_polydisc_eq` | extremals ($p>2$, $f\not\equiv0$) are zero-free |
| `polydisc_bergman_eq_hardy_iff` | **equality cases** |

The paper's $I_k=\int_{\mathbb T^{d-k}}\int_{\mathbb D}|f_r(w,\dots,w,\zeta)|^pd\mu_k\,dm_{d-k}$ is $J^{(d-k)}_k$ of the function
obtained from $f_r$ after $k-1$ merges, and $I_1=J^{(d-1)}_1=\|f_r\|^p$ uses $\nu_1=m$.

## 2. The chain

**Merge step (`chainIntegral_merge_le`).** Let $g$ be holomorphic on $\{\|(w,\zeta)\|_\infty<R\}$, $R>1$.
Splitting $\mathbb T^{n+1}\ni\zeta=\mathrm{cons}\,\zeta_1\,\zeta'$ (`lintegral_torusMeasure_succ`) and Tonelli,
$J^{(n+1)}_k(g)=\int_{\mathbb T^n}\Big(\int_{\mathbb T}\int|g(w,\mathrm{cons}\,\zeta_1\zeta')|^pd\nu_k(w)\,dm(\zeta_1)\Big)dm_n(\zeta')$.
For $m_n$-a.e. $\zeta'$ ($\|\zeta'\|\le1$; for $n=0$, $\zeta'$ is the empty tuple), $G(z_1,z_2)=g(z_1,\mathrm{cons}\,z_2\,\zeta')$ is holomorphic on the
bidisc of radius $R$, and `step_le` with index $k+1\ge2$ (so $\nu_{(k+1)-1}=\nu_k$) bounds the inner
double integral from below by $\int|G(w,w)|^pd\mu_{k+1}=\int|g(w,\mathrm{cons}\,w\,\zeta')|^pd\nu_{k+1}$.

**Full chain.** By induction on $n$: for every $k\ge1$ and every $g$ holomorphic on a ball of
radius $R>1$ in $\mathbb C\times\mathbb C^n$,
$$\int|g(w,(w,\dots,w))|^p\,d\nu_{k+n}(w)\le J^{(n)}_k(g).$$
($n=0$: equality, `torusMeasure 0` is a Dirac mass. $n\to n+1$: apply the induction hypothesis to the
merged function with $k+1$, then the merge step; note $\mathrm{cons}\,w\,(w,\dots,w)=(w,\dots,w)$.)
For $f$ holomorphic on $\mathbb D^d$, $d=n+1$, $0<r<1$, apply it with $k=1$ to
$g_1(w,\zeta)=f(r\,\mathrm{cons}\,w\,\zeta)$ (holomorphic for $\|\cdot\|<1/r$):
$$\int_{\mathbb D}|f(rw,\dots,rw)|^pd\mu_d\le\int_{\mathbb T^d}|f(r\zeta)|^pdm_d\le\|f\|^p_{H^p}. \tag{eq:chain}$$

**Inequality (`polydisc_bergman_le_hardy`).** Fatou in $r$ (`bergmanNormPow_le_liminf`), as for $d=2$.

## 3. Extremals have no zeros

Let $p>2$, $q=p/2$, $\|f\|_{H^p}<\infty$, equality, $f\not\equiv0$. Write $z=(z_1,z_2,\xi)$, $\xi\in\mathbb C^{d-2}$, and let
$h(z)=h_q\big(f(\cdot,\cdot,\xi)\big)(z_1,z_2)$, holomorphic on $\mathbb D^d$ (partial derivatives of $f$).

**Step A (the first step has vanishing defect).** For $0<r<1$ let
$A(r)=\int_{\mathbb T^d}|f(r\zeta)|^p\le\|f\|^p$, $B(r)=\int_{\mathbb T^{d-2}}\int_{\mathbb D}|f(rw,rw,r\xi)|^pd\mu\,dm_{d-2}$,
$C(r)=\int|D_df(rw)|^pd\mu_d$. The chain from the second step on gives $C(r)\le B(r)$. For
$\xi\in\mathbb T^{d-2}$, `defect_lower_bound` for $G_{r,\xi}(z_1,z_2)=f(rz_1,rz_2,r\xi)$, integrated over $\xi$, gives
$$B(r)+\varepsilon(r)\le A(r),\qquad\varepsilon(r)=2q^2\int_{\mathbb T^{d-2}}\iint(-G)\,\Phi_{G_{r,\xi}}\,d\mu\,d\mu\,dm_{d-2}(\xi),$$
with $\Phi_{G_{r,\xi}}(z)=r^2|f(rz,r\xi)|^{2q-4}|h(rz,r\xi)|^2\mathbf 1_{\{f\ne0\}}$ (`hq_dilation` on the slice). Since
$C(r)\to\|D_df\|^p=\|f\|^p$ (`tendsto_bergman_dilation`), $\varepsilon(r)\le\|f\|^p-C(r)\to0$.

**Step B (from the boundary torus to the interior, by Cauchy–Schwarz and monotone means).**
This replaces the paper's boundary slices $f_\zeta$ ("understood in terms of boundary values")
and "subharmonicity, first in $\zeta$ and then in $w$", which would require the boundary theory of
$H^p(\mathbb D^{d-2})$.
* Fix the compact $K=\{(z_1,z_2):|z_j|\le\frac12,\ |z_1-z_2|\ge\frac14\}$, which has nonempty interior and on
  which $-G\ge c_K>0$.
* Let $N=\lfloor p-2\rfloor\in\mathbb N$ and $s=2N-2q+4$; then $q-2\le N\le2q-2$, i.e. $0<s\le p$. Put
  $H=h\,f^N$ (holomorphic). On $\{f\ne0\}$, $|H|=\big(|h||f|^{q-2}\big)\,|f|^{s/2}$.
  **At zeros of $f$**: if $N\ge1$ then $H=0$ there; if $N=0$ (i.e. $2<p<3$) then $H=h$ need *not* vanish at
  zeros of $f$ (e.g. $f=z_1+2z_2-1$ at $(\frac12,\frac14)$, where $h=(q-1)/2$). In that case one uses that
  $\{F=0,\ h_qF\ne0\}$ is $\mu\otimes\mu$-null for every holomorphic $F$ on $\mathbb D^2$
  (`ae_hq_eq_zero_of_eq_zero`: on a $z_2$-slice where $F(z_1,\cdot)\equiv0$ also $\partial_2F(z_1,\cdot)\equiv0$, so
  $h_qF=F\mathcal LF+(q-1)\delta\partial_1F\partial_2F=0$ there; otherwise the zeros of the slice are discrete, hence
  $\mu$-null; then Tonelli). Applied to $F=G_{r,\xi}$ (with `hq_dilation`), the pointwise bound
  $r|H(rz,r\xi)|\le\Phi_{G_{r,\xi}}(z)^{1/2}|f(rz,r\xi)|^{s/2}$ holds for $\mu\otimes\mu$-a.e. $z$, for every $\xi$, which is
  all that the integrated inequality needs (`lintegral_mono_ae`).
* Cauchy–Schwarz on $K\times\mathbb T^{d-2}$ (measure $\mu\otimes\mu\otimes m_{d-2}$):
  $$r\iint_{K\times\mathbb T^{d-2}}|H(rz,r\xi)|\le\Big(\iint\Phi_{G_{r,\xi}}\Big)^{1/2}\Big(\iint|f(rz,r\xi)|^{s}\Big)^{1/2}
  \le\Big(\frac{\varepsilon(r)}{2q^2c_K}\Big)^{1/2}M^{1/2},$$
  where $c_K=\log\frac54$ (for $|z_j|\le\frac12$: $1-\rho^2\ge\frac9{25}$ for $\rho=|z_1-z_2|/|1-z_1\bar z_2|$, so $\rho\le\frac45$; the
  condition $|z_1-z_2|\ge\frac14$ only avoids Lean's `greenFn z z = 0`) and
  $M=\sup_{r<1}\iint_{K\times\mathbb T^{d-2}}\max(1,|f(rz,r\xi)|^p)<\infty$: by Poisson majorization in $z_1$ and
  $z_2$ (`norm_rpow_le_poisson`; $P(z_j,\cdot)\le3$ for $|z_j|\le\frac12$) the inner integral is at most
  $9A(r)\le9\|f\|^p$. Hence $L(r)=\iint_{K\times\mathbb T^{d-2}}|H(rz,r\xi)|\to0$ as $r\to1^-$.
* For fixed $0<\sigma\le r<1$ and $z\in K$, `torus_mean_mono` ($p=1$, radii $\sigma\le r$, applied to
  $\xi\mapsto H(rz,\xi)$) gives $\int_{\mathbb T^{d-2}}|H(rz,\sigma\xi)|\le\int_{\mathbb T^{d-2}}|H(rz,r\xi)|$. Thus
  $\iint_{K\times\mathbb T^{d-2}}|H(rz,\sigma\xi)|\le L(r)$, and letting $r\to1$ with $\sigma$ fixed, Fatou's lemma
  ($H(rz,\sigma\xi)\to H(z,\sigma\xi)$ pointwise) gives $\iint_{K\times\mathbb T^{d-2}}|H(z,\sigma\xi)|=0$.
* Hence, by continuity of $z\mapsto\int_{\mathbb T^{d-2}}|H(z,\sigma\xi)|\,dm$ and full support of $\mu\otimes\mu$ on the bidisc
  (`diskMeasure_prod_pos_of_isOpen`), $\int_{\mathbb T^{d-2}}|H(z,\sigma\xi)|\,dm_{d-2}(\xi)=0$ for all $z\in\operatorname{int}K$ and
  $\sigma\in(0,1)$, i.e. `hardyNormPow (d-2) 1 (fun ξ => H (z, ξ)) = 0`, and
  `eqOn_zero_of_hardyNormPow_eq_zero` gives $H(z,\cdot)\equiv0$ on $\mathbb D^{d-2}$. So $H=0$ on the nonempty open set $\operatorname{int}K\times\mathbb D^{d-2}$,
  hence on $\mathbb D^d$ (identity theorem). On the nonempty open set $\{f\ne0\}$ this forces $h=0$, so
  $h\equiv0$ on $\mathbb D^d$.

(For $d=2$ there is no $\xi$ and this reduces to module 11, §3; one may also transport
Theorem 1.1 via `hardyNormPow_fin_two`.)

**Step C (all pairs).** For a permutation $\sigma$ of the coordinates, $f\circ\sigma$ has the same Hardy and
Bergman norms (`Measure.pi` is invariant under `MeasurableEquiv.piCongrLeft`, and the diagonal is
fixed), so it is again extremal; applying Steps A–B to $f\circ\sigma$ shows that the function $h$
built from any pair of variables $(z_i,z_j)$ vanishes identically.

(In Lean, Steps A–B are `hPair_eq_zero_of_eq`, with `hPair` the function $h$ built from $z_0,z_1$ and
`analyticOnNhd_hPair` its joint analyticity, obtained from `hq_eq_fderiv`.)

**Step D (rigidity in slices and propagation).** For fixed values of the other variables, the slice
in $(z_i,z_j)$ satisfies the hypothesis of `rigidity`. Hence if $f(z)=0$, then $f$ vanishes at every point
obtained from $z$ by setting $z_i=z_j=w$, $w\in\mathbb D$ arbitrary. Starting from a zero $z^*$ and applying this
successively to the pairs $(0,1),(0,2),\dots,(0,d-1)$ (only transpositions `Equiv.swap 1 j` of the
$(0,1)$ result are needed; the paper's adjacent pairs work equally well), each time with the same $w$, we reach
$(w,\dots,w)$: so $D_df\equiv0$, hence $\|f\|_{H^p}=\|D_df\|_{A^p_d}=0$ and $f\equiv0$
(`eqOn_zero_of_hardyNormPow_eq_zero`), a contradiction.

## 4. Equality cases

($\Rightarrow$) As for $d=2$: a holomorphic $\lambda$ with $e^\lambda=f$ (polydisc convex), $F=e^{q\lambda}$,
$|F|^2=|f|^p$, so $F\in H^2(\mathbb D^d)$ is extremal for $p=2$; `rudin_polydisc_eq_iff` gives $a$ with
$a^{(d-1)}\in A^2_d$ and $F=a[z]$; $a[z]=F\ne0$; $\ell=q\lambda$.

($\Leftarrow$) $F=e^\ell=a[z]$ on $\mathbb D^d$ is holomorphic; `hardyNormPow_divDiff` (with `divDiff_diag`)
gives $\|F\|^2_{H^2}=\|D_dF\|^2_{A^2_d}=\|a^{(d-1)}\|^2/((d-1)!)^2<\infty$, and $|f|^p=|F|^2$.

## 5. Revisions after review (reviews/blueprint-review-10-12-main.md)

* **Correction (M1):** the original Step B claimed $H=0$ at zeros of $f$; this is false for $2<p<3$
  ($N=0$). Repaired with the null-set lemma `ae_hq_eq_zero_of_eq_zero` (above).
* Tonelli/splitting lemmas now take `AEMeasurable` hypotheses (functions holomorphic only on a ball
  are arbitrary outside it); finite-measure instances for `weightedDiskMeasure`/`chainMeasure` added.
* New interface declarations: `chainIntegral_full_le`, `hardyNormPow_comp_perm`, `hPair`,
  `analyticOnNhd_hPair`, `hPair_eq_zero_of_eq`, `ae_hq_eq_zero_of_eq_zero`.
* $d=2$ is covered by the general argument with $n=0$; the redundant nonvanishing clause of
  `polydisc_bergman_eq_hardy_iff` is documented as such.

## 6. Remarks for the source

* The paper's equality argument evaluates $f$ on boundary slices $\zeta\in\mathbb T^{d-2}$ and uses that
  "$h_\zeta$ is given by the boundary values of $h$ in the last $d-2$ variables". This needs
  Fatou-type boundary value theorems for $H^p$ of polydiscs. Step B above stays inside the
  polydisc: Cauchy–Schwarz turns the vanishing defect into the vanishing of torus integrals of
  the holomorphic function $|h f^N|$, whose integral means are monotone.
* The paper's "the norms in Theorem 3.2 are invariant under permutations of the variables, so the
  same holds with $z_1,z_2$ replaced by any two of the variables" requires re-running the whole
  equality argument for $f\circ\sigma$ (Step C), not only the rigidity lemma.

## Exact Lean declarations

<!-- lean-source: RudinDiag/Polydisc.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.MainBidisc
public import RudinDiag.WP8.Box

/-!
# Theorem 3.2: contractivity of `D_d : H^p(𝔻^d) → A^p_d(𝔻)` for `p ≥ 2`, and its extremals

The variables are restricted to the diagonal one at a time.  With `ν₁ = m` and `ν_k = μ_k`
we use the chain integrals `J_k^{(n)}(g) = ∫_{𝕋^n} ∫ |g(w,ζ)|^p dν_k(w) dm_n(ζ)` and the
merging step `J_{k+1}^{(n)}(g(w, w, ζ)) ≤ J_k^{(n+1)}(g)`.

Structure of the proofs:

* the chain (`chainIntegral_merge_le`, `chainIntegral_full_le`) and the inequality
  `polydisc_bergman_le_hardy` (Fatou in `r`);
* `hPair` through complex derivatives of `f` (`WP8.hPair_eq_fderiv`), hence analytic;
* the null-set lemma `ae_hq_eq_zero_of_eq_zero`;
* Step A: the integrated defect `ε(r)` of the first restriction step tends to `0`
  (`WP8.tendsto_defectInt`);
* Step B: Cauchy–Schwarz on `𝕋ⁿ × K` for `H = h f^N` (`WP8.tendsto_lintegral_hPow`), monotone
  torus means and Fatou (`WP8.lintegral_hPow_eq_zero`), positivity of the measure on open boxes,
  `‖H(z,·)‖_{H¹} = 0`, and the identity theorem (`WP8.hPow_eqOn_zero`);
* Steps C–D: permutations, rigidity in the slices and propagation of zeros to the diagonal;
* the equality cases via a holomorphic logarithm and Theorem 3.1.

Auxiliary declarations live in the namespace `RudinDiag.WP8` (also used by the helper files
`RudinDiag/WP8/Slices.lean` and `RudinDiag/WP8/Box.lean`) and are always referred to with the
`WP8.` prefix, so that they cannot clash with lemmas of other modules.

Blueprint: `blueprint/modules/12-polydisc.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The chain integrals `J_k^{(n)}(g) = ∫_{𝕋^n} ∫ |g(w,ζ)|^p dν_k(w) dm_n(ζ)`. -/
def chainIntegral (k n : ℕ) (p : ℝ) (g : ℂ × (Fin n → ℂ) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure k ∂torusMeasure n

/-! ## Measure-theoretic helpers -/

/-- `ν_k` is concentrated on the closed unit disc. -/
theorem WP8.ae_chainMeasure_norm_le (k : ℕ) : ∀ᵐ w ∂chainMeasure k, ‖w‖ ≤ 1 := by
  unfold chainMeasure
  split_ifs
  · exact ae_circleMeasure_norm_eq_one.mono fun w hw => hw.le
  · exact ae_weightedDiskMeasure_mem.mono fun w hw => (mem_ball_zero_iff.1 hw).le

/-- `m_n` is concentrated on the closed unit polydisc. -/
theorem WP8.ae_torusMeasure_norm_le (n : ℕ) : ∀ᵐ ζ ∂torusMeasure n, ‖ζ‖ ≤ 1 :=
  (ae_torusMeasure_norm_eq_one n).mono fun _ hζ =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hζ j).le

/-- Two a.e. properties of the factors give an a.e. property of a product measure. -/
theorem WP8.ae_prod_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite ν] {P : α → Prop} {Q : β → Prop} (hP : ∀ᵐ a ∂μ, P a)
    (hQ : ∀ᵐ b ∂ν, Q b) : ∀ᵐ x ∂μ.prod ν, P x.1 ∧ Q x.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP,
    Measure.quasiMeasurePreserving_snd.ae hQ] with x h₁ h₂ using ⟨h₁, h₂⟩

theorem WP8.continuousOn_enorm_rpow {X : Type*} [TopologicalSpace X] {F : X → ℂ} {U : Set X}
    (hF : ContinuousOn F U) (p : ℝ) : ContinuousOn (fun x => ‖F x‖ₑ ^ p) U :=
  (ENNReal.continuous_rpow_const.comp continuous_eNorm).comp_continuousOn hF

/-! ## The restriction chain -/

/-- The slice `(z₁, z₂) ↦ g(z₁, (z₂, ζ))` of a function holomorphic on a ball. -/
theorem WP8.analyticOnNhd_merge_slice {n : ℕ} {R : ℝ} {g : ℂ × (Fin (n + 1) → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) {ζ : Fin n → ℂ} (hζ : ‖ζ‖ < R) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ => g (z.1, Fin.cons z.2 ζ)) (ball 0 R) := by
  refine WP8.analyticOnNhd_comp_of_mapsTo hg (fun e => analyticAt_fst.prod
    (WP8.analyticAt_finCons analyticAt_snd analyticAt_const)) fun z hz => ?_
  rw [mem_ball_zero_iff, Prod.norm_def] at hz ⊢
  rw [WP8.norm_finCons]
  exact max_lt (le_max_left _ _ |>.trans_lt hz) (max_lt (le_max_right _ _ |>.trans_lt hz) hζ)

/-- One merging step of the chain `(eq:chain)`. -/
theorem chainIntegral_merge_le {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p)
    {g : ℂ × (Fin (n + 1) → ℂ) → ℂ} (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    chainIntegral (k + 1) n p (fun x => g (x.1, Fin.cons x.1 x.2)) ≤
      chainIntegral k (n + 1) p g := by
  obtain ⟨R, hR, hgR⟩ := hg
  have hU : IsOpen {y : (Fin (n + 1) → ℂ) × ℂ | (y.2, y.1) ∈ ball (0 : ℂ × _) R} :=
    isOpen_ball.preimage continuous_swap
  have hcont : ContinuousOn (fun y : (Fin (n + 1) → ℂ) × ℂ => ‖g (y.2, y.1)‖ₑ ^ p)
      {y | (y.2, y.1) ∈ ball (0 : ℂ × _) R} :=
    WP8.continuousOn_enorm_rpow (hgR.continuousOn.comp continuous_swap.continuousOn
      fun _ hy => hy) p
  have hsupp : ∀ᵐ y ∂(torusMeasure (n + 1)).prod (chainMeasure k),
      y ∈ {y : (Fin (n + 1) → ℂ) × ℂ | (y.2, y.1) ∈ ball (0 : ℂ × _) R} := by
    filter_upwards [WP8.ae_prod_of_ae (WP8.ae_torusMeasure_norm_le (n + 1))
      (WP8.ae_chainMeasure_norm_le k)] with y hy
    simp only [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (hy.2.trans_lt hR) (hy.1.trans_lt hR)
  have hae : AEMeasurable (fun ζ => ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure k)
      (torusMeasure (n + 1)) :=
    (WP8.aemeasurable_of_continuousOn_of_ae hU hcont hsupp).lintegral_prod_right'
  rw [chainIntegral, chainIntegral, lintegral_torusMeasure_succ hae]
  refine lintegral_mono_ae ?_
  filter_upwards [WP8.ae_torusMeasure_norm_le n] with ζ hζ
  have h := step_le (k := k + 1) (by omega) hp
    ⟨R, hR, WP8.analyticOnNhd_merge_slice hgR (hζ.trans_lt hR)⟩
  rw [chainMeasure_of_two_le (by omega : 2 ≤ k + 1)]
  simpa using h

theorem WP8.finCons_const {n : ℕ} (w : ℂ) : (Fin.cons w (fun _ : Fin n => w) : Fin (n + 1) → ℂ) =
    fun _ => w := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The full restriction chain `(eq:chain)` from level `k`. -/
theorem chainIntegral_full_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p) (n : ℕ)
    {g : ℂ × (Fin n → ℂ) → ℂ} (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, fun _ => w)‖ₑ ^ p ∂chainMeasure (k + n) ≤ chainIntegral k n p g := by
  induction n generalizing k with
  | zero =>
    rw [chainIntegral, torusMeasure, Measure.pi_of_empty, lintegral_dirac, Nat.add_zero]
    have e : ∀ w : ℂ, (fun _ : Fin 0 => w) = isEmptyElim := fun _ => Subsingleton.elim _ _
    simp only [e, le_refl]
  | succ n ih =>
    obtain ⟨R, hR, hgR⟩ := hg
    have hg' : AnalyticOnNhd ℂ (fun x : ℂ × (Fin n → ℂ) => g (x.1, Fin.cons x.1 x.2))
        (ball 0 R) := by
      refine WP8.analyticOnNhd_comp_of_mapsTo hgR (fun e => analyticAt_fst.prod
        (WP8.analyticAt_finCons analyticAt_fst analyticAt_snd)) fun x hx => ?_
      rw [mem_ball_zero_iff, Prod.norm_def] at hx ⊢
      rw [WP8.norm_finCons]
      exact max_lt (le_max_left _ _ |>.trans_lt hx) (max_lt (le_max_left _ _ |>.trans_lt hx)
        (le_max_right _ _ |>.trans_lt hx))
    have h₁ := ih (k := k + 1) (by omega) ⟨R, hR, hg'⟩
    simp only [WP8.finCons_const] at h₁
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact h₁.trans (chainIntegral_merge_le hk hp ⟨R, hR, hgR⟩)

/-- Permutation invariance of the Hardy norm (the diagonal is invariant by `rfl`). -/
theorem hardyNormPow_comp_perm {d : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin d)) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => f (z ∘ σ)) = hardyNormPow d p f := by
  have hemb : MeasurableEmbedding (fun z : Fin d → ℂ => z ∘ σ) := by
    have e : (fun z : Fin d → ℂ => z ∘ σ) =
        MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℂ) := by
      ext z i
      simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
    rw [e]
    exact MeasurableEquiv.measurableEmbedding _
  unfold hardyNormPow
  refine iSup_congr fun r => iSup_congr fun _ => ?_
  exact (measurePreserving_torusMeasure_perm d σ).lintegral_comp_emb hemb
    (fun z => ‖f (r • z)‖ₑ ^ p)

/-- For `0 < r < 1`, `z ↦ |f(r z)|^p` is a.e.-measurable on the torus. -/
theorem WP8.aemeasurable_dilate {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℝ) :
    AEMeasurable (fun z => ‖f (r • z)‖ₑ ^ p) (torusMeasure d) := by
  have h1r : 1 < 1 / r := by
    rw [lt_div_iff₀ hr.1]
    linarith [hr.2]
  have hU : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) → z ∈ ball (0 : Fin d → ℂ) (1 / r) :=
    fun z hz => by
      rw [mem_ball_zero_iff]
      exact ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hz j).le).trans_lt h1r
  have hcont : ContinuousOn (fun z : Fin d → ℂ => ‖f (r • z)‖ₑ ^ p) (ball 0 (1 / r)) :=
    WP8.continuousOn_enorm_rpow (WP8.analyticOnNhd_comp_smul hf hr.1 (fun _ => analyticAt_id)
      fun _ hz => mem_ball_zero_iff.1 hz).continuousOn p
  exact aemeasurable_torusMeasure_of_continuousOn isOpen_ball hU hcont

/-- **Theorem 3.2**, inequality `(eq:maindbound)`; valid for all `2 ≤ p`. -/
theorem polydisc_bergman_le_hardy {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    bergmanNormPow d p (diag f) ≤ hardyNormPow d p f := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have key : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ w, ‖diag f (r * w)‖ₑ ^ p ∂weightedDiskMeasure (n + 1) ≤ hardyNormPow (n + 1) p f := by
    intro r hr
    have hg₁ : AnalyticOnNhd ℂ (fun x : ℂ × (Fin n → ℂ) => f (r • Fin.cons x.1 x.2))
        (ball 0 (1 / r)) := by
      refine WP8.analyticOnNhd_comp_of_mapsTo hf (fun e => ?_) fun x hx => ?_
      · have h : AnalyticAt ℂ (fun x : ℂ × (Fin n → ℂ) => (Fin.cons x.1 x.2 : Fin (n + 1) → ℂ))
            e := WP8.analyticAt_finCons analyticAt_fst analyticAt_snd
        fun_prop
      · rw [mem_ball_zero_iff, Prod.norm_def] at hx
        rw [mem_ball_zero_iff, norm_smul, WP8.norm_finCons, Real.norm_eq_abs, abs_of_pos hr.1]
        calc r * max ‖x.1‖ ‖x.2‖ < r * (1 / r) := mul_lt_mul_of_pos_left hx hr.1
          _ = 1 := mul_one_div_cancel hr.1.ne'
    have h1r : 1 < 1 / r := by
      rw [lt_div_iff₀ hr.1]
      linarith [hr.2]
    have h₁ := chainIntegral_full_le le_rfl hp n ⟨1 / r, h1r, hg₁⟩
    rw [chainMeasure_of_two_le (by omega : 2 ≤ 1 + n), add_comm 1 n] at h₁
    have e₁ : ∀ w : ℂ, f (r • (Fin.cons w (fun _ : Fin n => w) : Fin (n + 1) → ℂ)) =
        diag f (r * w) := by
      intro w
      rw [WP8.finCons_const]
      rfl
    simp only [e₁] at h₁
    refine h₁.trans ?_
    rw [chainIntegral, chainMeasure_one,
      ← lintegral_torusMeasure_succ (WP8.aemeasurable_dilate hf hr p)]
    exact lintegral_le_hardyNormPow f hr
  calc bergmanNormPow (n + 1) p (diag f)
      ≤ liminf (fun r : ℝ => ∫⁻ w, ‖diag f (r * w)‖ₑ ^ p ∂weightedDiskMeasure (n + 1))
          (𝓝[<] 1) :=
        bergmanNormPow_le_liminf (analyticOnNhd_diag hf).continuousOn (by linarith)
    _ ≤ hardyNormPow (n + 1) p f := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr using key r hr

/-- The function `h` of the proof of Theorem 3.2, built from the variables `z₀, z₁`. -/
def hPair (q : ℝ) {n : ℕ} (f : (Fin (n + 2) → ℂ) → ℂ) (z : Fin (n + 2) → ℂ) : ℂ :=
  hq q (fun x : ℂ × ℂ => f (Fin.cons x.1 (Fin.cons x.2 (Fin.tail (Fin.tail z))))) (z 0, z 1)

theorem WP8.hPair_ins (q : ℝ) {n : ℕ} (f : (Fin (n + 2) → ℂ) → ℂ) (x : ℂ × ℂ) (ξ : Fin n → ℂ) :
    hPair q f (WP8.ins x ξ) = hq q (fun x' => f (WP8.ins x' ξ)) x := rfl

/-- `hPair` through the complex derivatives of `f` in the directions `e₀ = ins (1,0) 0` and
`e₁ = ins (0,1) 0`. -/
theorem WP8.hPair_eq_fderiv (q : ℝ) {n : ℕ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {z : Fin (n + 2) → ℂ}
    (hz : z ∈ polydisc (n + 2)) :
    hPair q f z = f z * ((z 0 - z 1) *
        fderiv ℂ (fun y => fderiv ℂ f y (WP8.ins (0, 1) 0)) z (WP8.ins (1, 0) 0)
        - fderiv ℂ f z (WP8.ins (1, 0) 0) + fderiv ℂ f z (WP8.ins (0, 1) 0)) +
      ((q : ℂ) - 1) * (z 0 - z 1) * fderiv ℂ f z (WP8.ins (1, 0) 0) *
        fderiv ℂ f z (WP8.ins (0, 1) 0) := by
  set ξ := Fin.tail (Fin.tail z)
  have hz' : WP8.ins (z 0, z 1) ξ = z := WP8.ins_eta z
  have hV : IsOpen {x : ℂ × ℂ | WP8.ins x ξ ∈ polydisc (n + 2)} :=
    isOpen_ball.preimage (WP8.continuous_ins.comp (continuous_id.prodMk continuous_const))
  have hzV : (z 0, z 1) ∈ {x : ℂ × ℂ | WP8.ins x ξ ∈ polydisc (n + 2)} := by
    simp only [mem_ofPred_eq, hz', hz]
  have hS : ∀ x ∈ {x : ℂ × ℂ | WP8.ins x ξ ∈ polydisc (n + 2)},
      HasFDerivAt (fun x => f (WP8.ins x ξ)) ((fderiv ℂ f (WP8.ins x ξ)).comp (WP8.insL n)) x :=
    fun x hx => (hf _ hx).differentiableAt.hasFDerivAt.comp x (WP8.hasFDerivAt_ins ξ x)
  have hφ : AnalyticAt ℂ (fun x : ℂ × ℂ => WP8.ins x ξ) (z 0, z 1) :=
    WP8.analyticAt_ins analyticAt_id analyticAt_const
  have hSan : AnalyticAt ℂ (fun x => f (WP8.ins x ξ)) (z 0, z 1) := (hf _ hzV).comp_of_eq hφ rfl
  have hD2 : AnalyticOnNhd ℂ (fun y => fderiv ℂ f y (WP8.ins (0, 1) 0)) (polydisc (n + 2)) :=
    fun y hy => ((ContinuousLinearMap.apply ℂ ℂ (WP8.ins (0, 1) 0)).analyticAt _).comp
      (hf.fderiv y hy)
  have h2 : (fun x => fderiv ℂ (fun x => f (WP8.ins x ξ)) x (0, 1)) =ᶠ[𝓝 (z 0, z 1)]
      fun x => fderiv ℂ f (WP8.ins x ξ) (WP8.ins (0, 1) 0) := by
    filter_upwards [hV.mem_nhds hzV] with x hx
    rw [(hS x hx).fderiv, ContinuousLinearMap.comp_apply, WP8.insL_apply]
  have h3 : HasFDerivAt (fun x => fderiv ℂ f (WP8.ins x ξ) (WP8.ins (0, 1) 0))
      ((fderiv ℂ (fun y => fderiv ℂ f y (WP8.ins (0, 1) 0)) (WP8.ins (z 0, z 1) ξ)).comp
        (WP8.insL n))
      (z 0, z 1) := by
    have h := (hD2 _ hzV).differentiableAt.hasFDerivAt
    exact h.comp (z 0, z 1) (WP8.hasFDerivAt_ins ξ (z 0, z 1))
  have e : hPair q f z = hq q (fun x => f (WP8.ins x ξ)) (z 0, z 1) := rfl
  rw [e, hq_eq_fderiv hSan, h2.fderiv_eq, h3.fderiv, (hS _ hzV).fderiv]
  simp only [ContinuousLinearMap.comp_apply, WP8.insL_apply, hz']

theorem analyticOnNhd_hPair (q : ℝ) {n : ℕ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) :
    AnalyticOnNhd ℂ (hPair q f) (polydisc (n + 2)) := by
  have hD : ∀ v, AnalyticOnNhd ℂ (fun y => fderiv ℂ f y v) (polydisc (n + 2)) :=
    fun v y hy => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf.fderiv y hy)
  have hDD : AnalyticOnNhd ℂ
      (fun y => fderiv ℂ (fun y' => fderiv ℂ f y' (WP8.ins (0, 1) 0)) y (WP8.ins (1, 0) 0))
      (polydisc (n + 2)) := fun y hy =>
    ((ContinuousLinearMap.apply ℂ ℂ (WP8.ins (1, 0) 0)).analyticAt _).comp
      ((hD (WP8.ins (0, 1) 0)).fderiv y hy)
  intro z hz
  have h₀ := hf z hz
  have h₁ := hD (WP8.ins (1, 0) 0) z hz
  have h₂ := hD (WP8.ins (0, 1) 0) z hz
  have h₃ := hDD z hz
  have hform : AnalyticAt ℂ (fun y : Fin (n + 2) → ℂ => f y * ((y 0 - y 1) *
        fderiv ℂ (fun y' => fderiv ℂ f y' (WP8.ins (0, 1) 0)) y (WP8.ins (1, 0) 0)
        - fderiv ℂ f y (WP8.ins (1, 0) 0) + fderiv ℂ f y (WP8.ins (0, 1) 0)) +
      ((q : ℂ) - 1) * (y 0 - y 1) * fderiv ℂ f y (WP8.ins (1, 0) 0) *
        fderiv ℂ f y (WP8.ins (0, 1) 0)) z := by
    have hc : AnalyticAt ℂ (fun y : Fin (n + 2) → ℂ => y 0 - y 1) z :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) => ℂ) 0).analyticAt z).sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) => ℂ) 1).analyticAt z)
    exact (h₀.mul (((hc.mul h₃).sub h₁).add h₂)).add
      (((analyticAt_const.mul hc).mul h₁).mul h₂)
  refine hform.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact (WP8.hPair_eq_fderiv q hf hy).symm

/-- Zeros of `F` at which `h_q F ≠ 0` form a `μ ⊗ μ`-null set.  (On a slice where
`F(z₁,·) ≡ 0` also `∂₂F(z₁,·) ≡ 0`, so `h_q F = 0`; otherwise the zeros of the slice are
`μ`-null.)  Needed in Step B of Theorem 3.2 when `⌊p - 2⌋ = 0`, i.e. `2 < p < 3`. -/
theorem ae_hq_eq_zero_of_eq_zero (q : ℝ) {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F bidisc) :
    ∀ᵐ z ∂(diskMeasure.prod diskMeasure), F z = 0 → hq q F z = 0 := by
  have hF' : Measurable (bidisc.indicator F) :=
    WP8.measurable_indicator_of_continuousOn isOpen_ball hF.continuousOn
  have hH' : Measurable (bidisc.indicator (hq q F)) :=
    WP8.measurable_indicator_of_continuousOn isOpen_ball
      (analyticOnNhd_hq isOpen_ball hF).continuousOn
  have hset : {z : ℂ × ℂ | z ∈ bidisc → bidisc.indicator F z = 0 →
      bidisc.indicator (hq q F) z = 0} =
      bidiscᶜ ∪ ((bidisc.indicator F) ⁻¹' {0}ᶜ ∪ (bidisc.indicator (hq q F)) ⁻¹' {0}) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
    tauto
  have hmeas : MeasurableSet {z : ℂ × ℂ | z ∈ bidisc → bidisc.indicator F z = 0 →
      bidisc.indicator (hq q F) z = 0} := by
    rw [hset]
    exact measurableSet_ball.compl.union
      ((hF' (measurableSet_singleton 0).compl).union (hH' (measurableSet_singleton 0)))
  have key : ∀ᵐ z ∂(diskMeasure.prod diskMeasure), z ∈ bidisc → bidisc.indicator F z = 0 →
      bidisc.indicator (hq q F) z = 0 := by
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [ae_diskMeasure_mem] with x hx
    have hxn : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have hmaps : MapsTo (fun y : ℂ => (x, y)) unitDisc bidisc := fun y hy => by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hxn (mem_ball_zero_iff.1 hy)
    by_cases h0 : ∀ y ∈ unitDisc, F (x, y) = 0
    · refine Eventually.of_forall fun y hxy _ => ?_
      have hy : y ∈ unitDisc := by
        rw [mem_ball_zero_iff] at hxy ⊢
        exact (le_max_right _ _).trans_lt (by rwa [Prod.norm_def] at hxy)
      have hφ0 : (fun w => F (x, w)) =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) h0
      have hd₂ : d₂ F (x, y) = 0 := by
        simp only [d₂, wirt, hφ0.fderiv_eq, fderiv_fun_const, Pi.zero_apply,
          zero_apply, mul_zero, sub_self, zero_div]
      rw [indicator_of_mem hxy]
      simp only [hq, h0 y hy, hd₂, zero_mul, mul_zero, add_zero]
    · push Not at h0
      obtain ⟨y₀, hy₀, hne⟩ := h0
      have hφ : AnalyticOnNhd ℂ (fun y => F (x, y)) unitDisc :=
        WP8.analyticOnNhd_comp_of_mapsTo hF (fun _ => analyticAt_const.prod analyticAt_id) hmaps
      have h1 := hφ.preimage_zero_mem_codiscreteWithin hne hy₀ (isConnected_ball (by norm_num))
      have h2 := ae_restrict_le_codiscreteWithin (μ := volume) measurableSet_ball h1
      have h3 : ∀ᵐ y ∂diskMeasure, F (x, y) ≠ 0 := by
        unfold diskMeasure
        exact (Measure.ae_smul_measure_le _) h2
      filter_upwards [h3] with y hy hxy hF0
      rw [indicator_of_mem hxy] at hF0
      exact absurd hF0 hy
  filter_upwards [key, WP8.ae_prod_of_ae ae_diskMeasure_mem ae_diskMeasure_mem] with z hz hzm hFz
  have hzb : z ∈ bidisc := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.1 hzm.1) (mem_ball_zero_iff.1 hzm.2)
  have h := hz hzb (by rw [indicator_of_mem hzb]; exact hFz)
  rwa [indicator_of_mem hzb] at h

/-! ## Step A: the first restriction step has vanishing defect -/

/-- The dilated slice `G_{r,ξ}(x) = f(r • (x, ξ))`. -/
def WP8.dilSlice {n : ℕ} (f : (Fin (n + 2) → ℂ) → ℂ) (r : ℝ) (ξ : Fin n → ℂ) (x : ℂ × ℂ) : ℂ :=
  f (r • WP8.ins x ξ)

/-- The integrated defect `ε(r)` of the first restriction step. -/
def WP8.defectInt (n : ℕ) (p : ℝ) (f : (Fin (n + 2) → ℂ) → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) *
    defectDensity (p / 2) (WP8.dilSlice f r ξ) z) ∂(diskMeasure.prod diskMeasure) ∂torusMeasure n

theorem WP8.one_lt_one_div {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 1 < 1 / r := by
  rw [lt_div_iff₀ hr.1]
  linarith [hr.2]

theorem WP8.analyticOnNhd_dilSlice {n : ℕ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {ξ : Fin n → ℂ} (hξ : ‖ξ‖ ≤ 1) : AnalyticOnNhd ℂ (WP8.dilSlice f r ξ) (ball 0 (1 / r)) :=
  WP8.analyticOnNhd_comp_smul hf hr.1 (fun _ => WP8.analyticAt_ins analyticAt_id analyticAt_const)
    fun x hx => by
      rw [WP8.norm_ins]
      exact max_lt (mem_ball_zero_iff.1 hx) (hξ.trans_lt (WP8.one_lt_one_div hr))

/-- Step A: `C(r) + ε(r) ≤ A(r) ≤ ‖f‖^p`, where `C(r) = ∫ |D_d f(r w)|^p dμ_d`. -/
theorem WP8.stepA_le {n : ℕ} {p : ℝ} (hp : 2 ≤ p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ w, ‖diag f (r * w)‖ₑ ^ p ∂weightedDiskMeasure (n + 2) + WP8.defectInt n p f r ≤
      hardyNormPow (n + 2) p f := by
  have h1r := WP8.one_lt_one_div hr
  have hg₂ : AnalyticOnNhd ℂ (fun x : ℂ × (Fin n → ℂ) => f (r • WP8.ins (x.1, x.1) x.2))
      (ball 0 (1 / r)) :=
    WP8.analyticOnNhd_comp_smul hf hr.1
      (fun _ => WP8.analyticAt_ins (analyticAt_fst.prod analyticAt_fst) analyticAt_snd)
      fun x hx => by
        rw [mem_ball_zero_iff, Prod.norm_def] at hx
        rw [WP8.norm_ins, Prod.norm_def, max_self]
        exact hx
  have hC := chainIntegral_full_le (k := 2) (by norm_num) hp n ⟨1 / r, h1r, hg₂⟩
  rw [chainMeasure_of_two_le (by omega : 2 ≤ 2 + n), add_comm 2 n, chainIntegral,
    chainMeasure_of_two_le le_rfl, weightedDiskMeasure_two] at hC
  have e₁ : ∀ w : ℂ, f (r • WP8.ins (w, w) (fun _ : Fin n => w)) = diag f (r * w) := fun w => by
    rw [WP8.ins_const]
    rfl
  simp only [e₁] at hC
  have hA : ∀ᵐ ξ ∂torusMeasure n, ∫⁻ w, ‖f (r • WP8.ins (w, w) ξ)‖ₑ ^ p ∂diskMeasure +
      ∫⁻ z, ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) *
        defectDensity (p / 2) (WP8.dilSlice f r ξ) z) ∂(diskMeasure.prod diskMeasure) ≤
      ∫⁻ x, ‖f (r • WP8.ins x ξ)‖ₑ ^ p ∂torusMeasure₂ := by
    filter_upwards [WP8.ae_torusMeasure_norm_le n] with ξ hξ
    exact defect_lower_bound (g := WP8.dilSlice f r ξ) hp
      ⟨1 / r, h1r, WP8.analyticOnNhd_dilSlice hf hr hξ⟩
  have hsplit : ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure (n + 2) =
      ∫⁻ ξ, ∫⁻ x, ‖f (r • WP8.ins x ξ)‖ₑ ^ p ∂torusMeasure₂ ∂torusMeasure n :=
    WP8.lintegral_pi_ins circleMeasure (WP8.aemeasurable_dilate hf hr p)
  calc _ ≤ ∫⁻ ξ, ∫⁻ w, ‖f (r • WP8.ins (w, w) ξ)‖ₑ ^ p ∂diskMeasure ∂torusMeasure n +
        WP8.defectInt n p f r := add_le_add_left hC _
    _ ≤ _ := le_lintegral_add _ _
    _ ≤ _ := lintegral_mono_ae hA
    _ = ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure (n + 2) := hsplit.symm
    _ ≤ hardyNormPow (n + 2) p f := lintegral_le_hardyNormPow f hr

/-- Step A: for an extremal, the integrated defect `ε(r)` tends to `0` as `r → 1⁻`. -/
theorem WP8.tendsto_defectInt {n : ℕ} {p : ℝ} (hp : 2 ≤ p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) :
    Tendsto (WP8.defectInt n p f) (𝓝[<] 1) (𝓝 0) := by
  have hC : Tendsto (fun r : ℝ => ∫⁻ w, ‖diag f (r * w)‖ₑ ^ p ∂weightedDiskMeasure (n + 2))
      (𝓝[<] 1) (𝓝 (hardyNormPow (n + 2) p f)) :=
    heq ▸ tendsto_bergman_dilation (by omega) (analyticOnNhd_diag hf).continuousOn (by linarith)
  have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hC (Or.inl hHp.ne)
  rw [tsub_self] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have h := WP8.stepA_le hp hf hr
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hHp.ne (le_self_add.trans h)) h

/-! ## Step B: from the vanishing defect to `h ≡ 0` -/

/-- The holomorphic function `H = h f^N`, `N = ⌊p - 2⌋`, of Step B. -/
def WP8.hPow {n : ℕ} (p : ℝ) (f : (Fin (n + 2) → ℂ) → ℂ) (y : Fin (n + 2) → ℂ) : ℂ :=
  hPair (p / 2) f y * f y ^ ⌊p - 2⌋₊

theorem WP8.analyticOnNhd_hPow {n : ℕ} (p : ℝ) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) :
    AnalyticOnNhd ℂ (WP8.hPow p f) (polydisc (n + 2)) :=
  fun y hy => (analyticOnNhd_hPair _ hf y hy).mul ((hf y hy).pow _)

theorem WP8.dilSlice_apply {n : ℕ} (f : (Fin (n + 2) → ℂ) → ℂ) (r : ℝ) (ξ : Fin n → ℂ)
    (z : ℂ × ℂ) : WP8.dilSlice f r ξ z = f (WP8.ins (r • z) (r • ξ)) := by
  rw [WP8.dilSlice, WP8.smul_ins]

/-- `h_q(G_{r,ξ})(z) = r · h(r z, r ξ)` (`hq_dilation` on the slice). -/
theorem WP8.hq_dilSlice {n : ℕ} (q : ℝ) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} {ξ : Fin n → ℂ} {z : ℂ × ℂ}
    (hy : WP8.ins (r • z) (r • ξ) ∈ polydisc (n + 2)) :
    hq q (WP8.dilSlice f r ξ) z = r * hPair q f (WP8.ins (r • z) (r • ξ)) := by
  have e : WP8.dilSlice f r ξ = fun x => (fun x' => f (WP8.ins x' (r • ξ))) (r • x) :=
    funext fun x => WP8.dilSlice_apply f r ξ x
  have han : AnalyticAt ℂ (fun x' => f (WP8.ins x' (r • ξ))) (r • z) :=
    (hf _ hy).comp_of_eq (WP8.analyticAt_ins analyticAt_id analyticAt_const) rfl
  rw [e, hq_dilation han, WP8.hPair_ins]

theorem WP8.ins_smul_mem_polydisc {n : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {z : ℂ × ℂ} (hz : z ∈ WP8.boxK) {ξ : Fin n → ℂ} (hξ : ‖ξ‖ ≤ 1) :
    WP8.ins (a • z) (b • ξ) ∈ polydisc (n + 2) := by
  refine WP8.ins_mem_ball ?_ ?_
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    nlinarith [WP8.norm_le_of_mem_boxK hz, norm_nonneg z]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
    nlinarith [norm_nonneg ξ]

/-- The measure `m_n ⊗ (μ ⊗ μ)|_K` of Step B. -/
def WP8.measNu (n : ℕ) : Measure ((Fin n → ℂ) × (ℂ × ℂ)) :=
  (torusMeasure n).prod ((diskMeasure.prod diskMeasure).restrict WP8.boxK)

theorem WP8.ae_measNu (n : ℕ) : ∀ᵐ x ∂WP8.measNu n, (∀ j, ‖x.1 j‖ = 1) ∧ x.2 ∈ WP8.boxK :=
  WP8.ae_prod_of_ae (ae_torusMeasure_norm_eq_one n) (ae_restrict_mem WP8.measurableSet_boxK)

theorem WP8.norm_le_one_of_forall {n : ℕ} {ξ : Fin n → ℂ} (h : ∀ j, ‖ξ j‖ = 1) : ‖ξ‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (h j).le

theorem WP8.continuous_insSmul {n : ℕ} (a b : ℝ) :
    Continuous fun x : (Fin n → ℂ) × (ℂ × ℂ) => WP8.ins (a • x.2) (b • x.1) :=
  WP8.continuous_ins.comp (((continuous_const_smul a).comp continuous_snd).prodMk
    ((continuous_const_smul b).comp continuous_fst))

theorem WP8.measurable_indicator_insSmul {n : ℕ} {F : (Fin (n + 2) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc (n + 2))) (a b : ℝ) :
    Measurable fun x : (Fin n → ℂ) × (ℂ × ℂ) =>
      (polydisc (n + 2)).indicator F (WP8.ins (a • x.2) (b • x.1)) :=
  (WP8.measurable_indicator_of_continuousOn isOpen_ball hF.continuousOn).comp
    (WP8.continuous_insSmul a b).measurable

/-- Poisson majorization `|g(w)|^p ≤ 3 ∫_𝕋 |g|^p` for `|w| ≤ 3/8`. -/
theorem WP8.enorm_rpow_le_three_lintegral {p : ℝ} (hp : 1 ≤ p) {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) {w : ℂ} (hw : ‖w‖ ≤ 3 / 8) :
    ‖g w‖ₑ ^ p ≤ 3 * ∫⁻ ζ, ‖g ζ‖ₑ ^ p ∂circleMeasure := by
  refine (norm_rpow_le_poisson one_pos hR hg hp (by linarith)).trans ?_
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
  rw [Complex.ofReal_one, div_one, one_mul]
  gcongr
  calc ENNReal.ofReal (poisson w ζ) ≤ ENNReal.ofReal 3 :=
        ENNReal.ofReal_le_ofReal (WP8.poisson_le_three hw hζ)
    _ = 3 := ENNReal.ofReal_ofNat 3

/-- Poisson majorization in both slice variables: on `K`, `|G_{r,ξ}|^p ≤ 9 ∫_{𝕋²} |G_{r,ξ}|^p`. -/
theorem WP8.enorm_rpow_le_nine_lintegral {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {ξ : Fin n → ℂ} (hξ : ‖ξ‖ ≤ 1) {z : ℂ × ℂ} (hz : z ∈ WP8.boxK) :
    ‖WP8.dilSlice f r ξ z‖ₑ ^ p ≤ 9 * ∫⁻ x, ‖WP8.dilSlice f r ξ x‖ₑ ^ p ∂torusMeasure₂ := by
  have h1r := WP8.one_lt_one_div hr
  have hG := WP8.analyticOnNhd_dilSlice hf hr hξ
  have hs₁ : ∀ b : ℂ, ‖b‖ ≤ 1 →
      AnalyticOnNhd ℂ (fun w => WP8.dilSlice f r ξ (w, b)) (ball 0 (1 / r)) := fun b hb =>
    WP8.analyticOnNhd_comp_of_mapsTo hG (fun _ => analyticAt_id.prod analyticAt_const)
      fun w hw => by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt (mem_ball_zero_iff.1 hw) (hb.trans_lt h1r)
  have hs₂ : ∀ a : ℂ, ‖a‖ ≤ 1 →
      AnalyticOnNhd ℂ (fun w => WP8.dilSlice f r ξ (a, w)) (ball 0 (1 / r)) := fun a ha =>
    WP8.analyticOnNhd_comp_of_mapsTo hG (fun _ => analyticAt_const.prod analyticAt_id)
      fun w hw => by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt (ha.trans_lt h1r) (mem_ball_zero_iff.1 hw)
  have hmeas : AEMeasurable (fun x => ‖WP8.dilSlice f r ξ x‖ₑ ^ p) torusMeasure₂ :=
    aemeasurable_torusMeasure₂_of_continuousOn isOpen_ball
      (fun x h₁ h₂ => by
        rw [mem_ball_zero_iff, Prod.norm_def, h₁, h₂, max_self]
        exact h1r)
      (WP8.continuousOn_enorm_rpow hG.continuousOn p)
  have hz₂ : ‖z.2‖ ≤ 1 := by linarith [WP8.norm_snd_le_of_mem_boxK hz]
  calc ‖WP8.dilSlice f r ξ z‖ₑ ^ p
      ≤ 3 * ∫⁻ ζ₁, ‖WP8.dilSlice f r ξ (ζ₁, z.2)‖ₑ ^ p ∂circleMeasure :=
        WP8.enorm_rpow_le_three_lintegral hp h1r (hs₁ z.2 hz₂) (WP8.norm_fst_le_of_mem_boxK hz)
    _ ≤ 3 * ∫⁻ ζ₁, 3 * ∫⁻ ζ₂, ‖WP8.dilSlice f r ξ (ζ₁, ζ₂)‖ₑ ^ p ∂circleMeasure ∂circleMeasure := by
        gcongr 3 * ?_
        refine lintegral_mono_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with ζ₁ hζ₁
        exact WP8.enorm_rpow_le_three_lintegral hp h1r (hs₂ ζ₁ hζ₁.le)
          (WP8.norm_snd_le_of_mem_boxK hz)
    _ = 9 * ∫⁻ x, ‖WP8.dilSlice f r ξ x‖ₑ ^ p ∂torusMeasure₂ := by
        rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc, torusMeasure₂,
          lintegral_prod _ hmeas]
        norm_num

/-- The first Cauchy–Schwarz factor `|h| |f|^{q-2} 1_{f ≠ 0}` at `y = r • (z, ξ)` (measurable
version, through the extensions by zero). -/
def WP8.aFun {n : ℕ} (p : ℝ) (f : (Fin (n + 2) → ℂ) → ℂ) (r : ℝ)
    (x : (Fin n → ℂ) × (ℂ × ℂ)) : ℝ≥0∞ :=
  ENNReal.ofReal (if (polydisc (n + 2)).indicator f (WP8.ins (r • x.2) (r • x.1)) = 0 then 0
    else ‖(polydisc (n + 2)).indicator (hPair (p / 2) f) (WP8.ins (r • x.2) (r • x.1))‖ *
      ‖(polydisc (n + 2)).indicator f (WP8.ins (r • x.2) (r • x.1))‖ ^ (p / 2 - 2))

/-- The second Cauchy–Schwarz factor `|f|^{s/2}`, `s = 2N - p + 4`. -/
def WP8.bFun {n : ℕ} (p : ℝ) (f : (Fin (n + 2) → ℂ) → ℂ) (r : ℝ)
    (x : (Fin n → ℂ) × (ℂ × ℂ)) : ℝ≥0∞ :=
  ‖(polydisc (n + 2)).indicator f (WP8.ins (r • x.2) (r • x.1))‖ₑ ^
    ((2 * (⌊p - 2⌋₊ : ℝ) - p + 4) / 2)

theorem WP8.measurable_aFun {n : ℕ} (p : ℝ) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (r : ℝ) : Measurable (WP8.aFun p f r) := by
  have h₁ := WP8.measurable_indicator_insSmul hf r r
  have h₂ := WP8.measurable_indicator_insSmul (analyticOnNhd_hPair (p / 2) hf) r r
  refine ENNReal.measurable_ofReal.comp (Measurable.ite (h₁ (measurableSet_singleton 0))
    measurable_const ?_)
  fun_prop

theorem WP8.measurable_bFun {n : ℕ} (p : ℝ) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (r : ℝ) : Measurable (WP8.bFun p f r) := by
  have h₁ := WP8.measurable_indicator_insSmul hf r r
  unfold WP8.bFun
  fun_prop

theorem WP8.exponent_bounds {p : ℝ} (hp : 2 < p) :
    0 < 2 * (⌊p - 2⌋₊ : ℝ) - p + 4 ∧ 2 * (⌊p - 2⌋₊ : ℝ) - p + 4 ≤ p := by
  have h₁ := Nat.floor_le (show 0 ≤ p - 2 by linarith)
  have h₂ := Nat.lt_floor_add_one (p - 2)
  constructor <;> linarith

/-- The pointwise bound `|H| ≤ |h| |f|^{q-2} 1_{f≠0} · |f|^{s/2}` (on the set where
`f = 0 ⇒ h = 0`). -/
theorem WP8.enorm_hPow_le {n : ℕ} {p : ℝ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {x : (Fin n → ℂ) × (ℂ × ℂ)} (hx₁ : ‖x.1‖ ≤ 1) (hx₂ : x.2 ∈ WP8.boxK)
    (hgood : WP8.dilSlice f r x.1 x.2 = 0 → hq (p / 2) (WP8.dilSlice f r x.1) x.2 = 0) :
    ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins (r • x.2) (r • x.1))‖ₑ ≤
      WP8.aFun p f r x * WP8.bFun p f r x := by
  have hy := WP8.ins_smul_mem_polydisc hr.1.le hr.2.le hr.1.le hr.2 hx₂ hx₁
  simp only [WP8.aFun, WP8.bFun, indicator_of_mem hy]
  by_cases h0 : f (WP8.ins (r • x.2) (r • x.1)) = 0
  · have hh : hPair (p / 2) f (WP8.ins (r • x.2) (r • x.1)) = 0 := by
      have h := hgood (by rw [WP8.dilSlice_apply]; exact h0)
      rw [WP8.hq_dilSlice _ hf hy] at h
      exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hr.1.ne')
    simp [WP8.hPow, hh]
  · have hpos : 0 < ‖f (WP8.ins (r • x.2) (r • x.1))‖ := norm_pos_iff.2 h0
    rw [ite_eq_right h0, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm, mul_assoc, ← ENNReal.rpow_add _ _
        (eNorm_ne_zero.2 h0) eNorm_ne_top,
      show p / 2 - 2 + (2 * (⌊p - 2⌋₊ : ℝ) - p + 4) / 2 = (⌊p - 2⌋₊ : ℝ) by ring,
      ENNReal.rpow_natCast, WP8.hPow, eNorm_mul, eNorm_pow]

/-- The pointwise comparison of `aFun²` with the defect density, on `𝕋ⁿ × K`. -/
theorem WP8.aFun_sq_le {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1)
    {x : (Fin n → ℂ) × (ℂ × ℂ)} (hx₁ : ‖x.1‖ ≤ 1) (hx₂ : x.2 ∈ WP8.boxK) :
    WP8.aFun p f r x ^ (2 : ℝ) ≤ ENNReal.ofReal (2 / ((p / 2) ^ 2 * Real.log (10 / 9))) *
      ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn x.2.1 x.2.2) *
        defectDensity (p / 2) (WP8.dilSlice f r x.1) x.2) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hy := WP8.ins_smul_mem_polydisc hr0.le hr.2.le hr0.le hr.2 hx₂ hx₁
  have hL := WP8.log_ten_ninths_pos
  have hG := WP8.log_le_neg_greenFn hx₂
  simp only [WP8.aFun, indicator_of_mem hy]
  by_cases h0 : f (WP8.ins (r • x.2) (r • x.1)) = 0
  · rw [ite_eq_left h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos two_pos]
    exact zero_le
  rw [ite_eq_right h0, ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [defectDensity, WP8.dilSlice_apply, ite_eq_right h0, WP8.hq_dilSlice _ hf hy, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  set F := ‖f (WP8.ins (r • x.2) (r • x.1))‖
  set A := ‖hPair (p / 2) f (WP8.ins (r • x.2) (r • x.1))‖
  have hF : (F ^ (p / 2 - 2)) ^ 2 = F ^ (2 * (p / 2) - 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hX : 0 ≤ F ^ (2 * (p / 2) - 4) * A ^ 2 := by positivity
  have hq0 : 0 < (p / 2) ^ 2 := by positivity
  have e : 2 / ((p / 2) ^ 2 * Real.log (10 / 9)) *
      (2 * (p / 2) ^ 2 * (-greenFn x.2.1 x.2.2) * (F ^ (2 * (p / 2) - 4) * (r * A) ^ 2)) =
      (-greenFn x.2.1 x.2.2 / Real.log (10 / 9)) * (4 * r ^ 2) *
        (F ^ (2 * (p / 2) - 4) * A ^ 2) := by
    field_simp
    ring
  rw [e, Real.rpow_two, mul_pow, hF, mul_comm (A ^ 2)]
  have h₁ : 1 ≤ -greenFn x.2.1 x.2.2 / Real.log (10 / 9) := (one_le_div hL).2 hG
  have h₂ : 1 ≤ 4 * r ^ 2 := by nlinarith [hr.1]
  calc F ^ (2 * (p / 2) - 4) * A ^ 2 = 1 * 1 * (F ^ (2 * (p / 2) - 4) * A ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- `∫ aFun² dν ≤ c · ε(r)`. -/
theorem WP8.lintegral_aFun_le {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1) :
    ∫⁻ x, WP8.aFun p f r x ^ (2 : ℝ) ∂WP8.measNu n ≤
      ENNReal.ofReal (2 / ((p / 2) ^ 2 * Real.log (10 / 9))) * WP8.defectInt n p f r := by
  set c := ENNReal.ofReal (2 / ((p / 2) ^ 2 * Real.log (10 / 9)))
  rw [WP8.measNu, lintegral_prod _ ((WP8.measurable_aFun p hf r).pow_const _).aemeasurable,
    WP8.defectInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_torusMeasure_norm_eq_one n] with ξ hξ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ z, WP8.aFun p f r (ξ, z) ^ (2 : ℝ) ∂(diskMeasure.prod diskMeasure).restrict WP8.boxK
      ≤ ∫⁻ z, c * ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) *
          defectDensity (p / 2) (WP8.dilSlice f r ξ) z)
          ∂(diskMeasure.prod diskMeasure).restrict WP8.boxK := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem WP8.measurableSet_boxK] with z hz
        exact WP8.aFun_sq_le hp hf hr (x := (ξ, z)) (WP8.norm_le_one_of_forall hξ) hz
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

theorem WP8.rpow_le_one_add_rpow {t : ℝ≥0∞} {s p : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) :
    t ^ s ≤ 1 + t ^ p := by
  rcases le_or_gt t 1 with ht | ht
  · exact (ENNReal.rpow_le_one ht hs).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le ht.le hsp).trans le_add_self

/-- `∫ bFun² dν ≤ 1 + 9 ‖f‖^p` (Poisson majorization). -/
theorem WP8.lintegral_bFun_le {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x, WP8.bFun p f r x ^ (2 : ℝ) ∂WP8.measNu n ≤ 1 + 9 * hardyNormPow (n + 2) p f := by
  obtain ⟨hs0, hsp⟩ := WP8.exponent_bounds hp
  have hρ : ((diskMeasure.prod diskMeasure).restrict WP8.boxK) univ ≤ 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact prob_le_one
  rw [WP8.measNu, lintegral_prod _ ((WP8.measurable_bFun p hf r).pow_const _).aemeasurable]
  calc ∫⁻ ξ, ∫⁻ z, WP8.bFun p f r (ξ, z) ^ (2 : ℝ)
        ∂(diskMeasure.prod diskMeasure).restrict WP8.boxK ∂torusMeasure n
      ≤ ∫⁻ ξ, 1 + 9 * ∫⁻ x, ‖WP8.dilSlice f r ξ x‖ₑ ^ p ∂torusMeasure₂ ∂torusMeasure n := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_torusMeasure_norm_eq_one n] with ξ hξ
        have hξ' := WP8.norm_le_one_of_forall hξ
        calc ∫⁻ z, WP8.bFun p f r (ξ, z) ^ (2 : ℝ)
              ∂(diskMeasure.prod diskMeasure).restrict WP8.boxK
            ≤ ∫⁻ _, 1 + 9 * ∫⁻ x, ‖WP8.dilSlice f r ξ x‖ₑ ^ p ∂torusMeasure₂
              ∂(diskMeasure.prod diskMeasure).restrict WP8.boxK := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem WP8.measurableSet_boxK] with z hz
              have hy := WP8.ins_smul_mem_polydisc hr.1.le hr.2.le hr.1.le hr.2 hz hξ'
              rw [WP8.bFun, indicator_of_mem hy, ← ENNReal.rpow_mul,
                div_mul_cancel₀ _ two_ne_zero, ← WP8.dilSlice_apply f r ξ z]
              refine (WP8.rpow_le_one_add_rpow hs0.le hsp).trans ?_
              gcongr
              exact WP8.enorm_rpow_le_nine_lintegral (by linarith) hf hr hξ' hz
          _ ≤ _ := by
              rw [lintegral_const]
              calc _ ≤ (1 + 9 * ∫⁻ x, ‖WP8.dilSlice f r ξ x‖ₑ ^ p ∂torusMeasure₂) * 1 := by
                    gcongr
                _ = _ := mul_one _
    _ = 1 + 9 * ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure (n + 2) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (by norm_num)]
        congr 2
        exact (WP8.lintegral_pi_ins circleMeasure (WP8.aemeasurable_dilate hf hr p)).symm
    _ ≤ 1 + 9 * hardyNormPow (n + 2) p f := by
        gcongr
        exact lintegral_le_hardyNormPow f hr

/-- Cauchy–Schwarz: `L(r) ≤ (∫ aFun²)^{1/2} (∫ bFun²)^{1/2}`. -/
theorem WP8.lintegral_hPow_le {n : ℕ} {p : ℝ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x, ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins (r • x.2) (r • x.1))‖ₑ
        ∂WP8.measNu n ≤
      (∫⁻ x, WP8.aFun p f r x ^ (2 : ℝ) ∂WP8.measNu n) ^ (1 / 2 : ℝ) *
        (∫⁻ x, WP8.bFun p f r x ^ (2 : ℝ) ∂WP8.measNu n) ^ (1 / 2 : ℝ) := by
  have hmH := (WP8.measurable_indicator_insSmul (n := n) (WP8.analyticOnNhd_hPow p hf) r r).eNorm
  have hmab := (WP8.measurable_aFun p hf r).mul (WP8.measurable_bFun p hf r)
  have h1r := WP8.one_lt_one_div hr
  calc _ ≤ ∫⁻ x, WP8.aFun p f r x * WP8.bFun p f r x ∂WP8.measNu n := by
        rw [WP8.measNu, lintegral_prod _ hmH.aemeasurable,
          lintegral_prod (fun x => WP8.aFun p f r x * WP8.bFun p f r x) hmab.aemeasurable]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_torusMeasure_norm_eq_one n] with ξ hξ
        have hξ' := WP8.norm_le_one_of_forall hξ
        have hG : AnalyticOnNhd ℂ (WP8.dilSlice f r ξ) bidisc :=
          (WP8.analyticOnNhd_dilSlice hf hr hξ').mono (ball_subset_ball h1r.le)
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem WP8.measurableSet_boxK,
          ae_restrict_of_ae (ae_hq_eq_zero_of_eq_zero (p / 2) hG)] with z hz hgood
        exact WP8.enorm_hPow_le hf hr (x := (ξ, z)) hξ' hz hgood
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        (WP8.measurable_aFun p hf r).aemeasurable (WP8.measurable_bFun p hf r).aemeasurable

/-- Step B: `L(r) = ∫_{𝕋ⁿ × K} |H(r z, r ξ)| → 0` as `r → 1⁻`. -/
theorem WP8.tendsto_lintegral_hPow {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) :
    Tendsto (fun r : ℝ => ∫⁻ x, ‖(polydisc (n + 2)).indicator (WP8.hPow p f)
      (WP8.ins (r • x.2) (r • x.1))‖ₑ ∂WP8.measNu n) (𝓝[<] 1) (𝓝 0) := by
  set c := ENNReal.ofReal (2 / ((p / 2) ^ 2 * Real.log (10 / 9)))
  set M := 1 + 9 * hardyNormPow (n + 2) p f
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (by norm_num) hHp.ne⟩
  have hlim : Tendsto (fun r => (c * WP8.defectInt n p f r) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ))
      (𝓝[<] 1) (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.const_mul (a := c) (WP8.tendsto_defectInt hp.le hf hHp heq)
      (Or.inr ENNReal.ofReal_ne_top)
    have h₂ := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _).comp h₁
    have h₃ := ENNReal.Tendsto.mul_const (b := M ^ (1 / 2 : ℝ)) h₂
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM))
    rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h₃
    exact h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  refine (WP8.lintegral_hPow_le hf hr').trans ?_
  gcongr
  · exact WP8.lintegral_aFun_le hp hf hr
  · exact WP8.lintegral_bFun_le hp hf hr'

/-- Monotone torus means of `ξ ↦ H(r z, ξ)`: `∫ |H(r z, σ ξ)| ≤ ∫ |H(r z, r ξ)|` for `σ ≤ r`. -/
theorem WP8.lintegral_hPow_mono {n : ℕ} (p : ℝ) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) {σ r : ℝ} (hσ : 0 ≤ σ) (hσr : σ ≤ r)
    (hr : r < 1) :
    ∫⁻ x, ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins (r • x.2) (σ • x.1))‖ₑ
        ∂WP8.measNu n ≤
      ∫⁻ x, ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins (r • x.2) (r • x.1))‖ₑ
        ∂WP8.measNu n := by
  have hr0 : 0 ≤ r := hσ.trans hσr
  rw [WP8.measNu,
    lintegral_prod_symm _ (WP8.measurable_indicator_insSmul (WP8.analyticOnNhd_hPow p hf) r σ
      |>.eNorm.aemeasurable),
    lintegral_prod_symm _ (WP8.measurable_indicator_insSmul (WP8.analyticOnNhd_hPow p hf) r r
      |>.eNorm.aemeasurable)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem WP8.measurableSet_boxK] with z hz
  have hrz : r • z ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    nlinarith [WP8.norm_le_of_mem_boxK hz, norm_nonneg z]
  have han : AnalyticOnNhd ℂ (fun η => WP8.hPow p f (WP8.ins (r • z) η)) (ball 0 1) :=
    WP8.analyticOnNhd_comp_of_mapsTo (WP8.analyticOnNhd_hPow p hf)
      (fun _ => WP8.analyticAt_ins analyticAt_const analyticAt_id)
      fun η hη => WP8.ins_mem_ball hrz (mem_ball_zero_iff.1 hη)
  have hmono := torus_mean_mono han le_rfl (s := fun _ => σ) (t := fun _ => r) (fun _ => hσ)
    (fun _ => hσr) (fun _ => hr)
  have e : ∀ (a : ℝ), a < 1 → 0 ≤ a →
      ∫⁻ ξ, ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins (r • (ξ, z).2) (a • (ξ, z).1))‖ₑ
        ∂torusMeasure n =
      ∫⁻ ξ, ‖WP8.hPow p f (WP8.ins (r • z) fun j => (a : ℂ) * ξ j)‖ₑ ^ (1 : ℝ) ∂torusMeasure n := by
    intro a ha1 ha0
    refine lintegral_congr_ae ?_
    filter_upwards [ae_torusMeasure_norm_eq_one n] with ξ hξ
    rw [indicator_of_mem (WP8.ins_smul_mem_polydisc hr0 hr.le ha0 ha1 hz
      (WP8.norm_le_one_of_forall hξ)), ENNReal.rpow_one]
    rfl
  rw [e σ (hσr.trans_lt hr) hσ, e r hr hr0]
  exact hmono

/-- Fatou: `∫_{𝕋ⁿ × K} |H(z, σ ξ)| = 0` for every `0 ≤ σ < 1`. -/
theorem WP8.lintegral_hPow_eq_zero {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x, ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins x.2 (σ • x.1))‖ₑ
      ∂WP8.measNu n = 0 := by
  set F : ℝ → (Fin n → ℂ) × (ℂ × ℂ) → ℝ≥0∞ := fun r x =>
    ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins (r • x.2) (σ • x.1))‖ₑ
  have hlim : ∀ᵐ x ∂WP8.measNu n, Tendsto (fun r => F r x) (𝓝[<] 1)
      (𝓝 ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins x.2 (σ • x.1))‖ₑ) := by
    filter_upwards [WP8.ae_measNu n] with x hx
    have hy : WP8.ins ((1 : ℝ) • x.2) (σ • x.1) ∈ polydisc (n + 2) :=
      WP8.ins_smul_mem_polydisc zero_le_one le_rfl hσ.1.le hσ.2 hx.2
        (WP8.norm_le_one_of_forall hx.1)
    rw [one_smul] at hy
    have hc : ContinuousAt ((polydisc (n + 2)).indicator (WP8.hPow p f))
        (WP8.ins x.2 (σ • x.1)) := by
      refine (WP8.analyticOnNhd_hPow p hf _ hy).continuousAt.congr ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with y hy' using (indicator_of_mem hy' _).symm
    have hcφ : Continuous fun r : ℝ => WP8.ins (r • x.2) (σ • x.1) :=
      WP8.continuous_ins.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    have hφ : Tendsto (fun r : ℝ => WP8.ins (r • x.2) (σ • x.1)) (𝓝 1)
        (𝓝 (WP8.ins x.2 (σ • x.1))) := by
      simpa only [one_smul] using hcφ.tendsto 1
    exact ((continuous_eNorm.tendsto _).comp (hc.tendsto.comp hφ)).mono_left nhdsWithin_le_nhds
  have hL := WP8.tendsto_lintegral_hPow hp hf hHp heq
  refine le_antisymm ?_ zero_le
  calc ∫⁻ x, ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins x.2 (σ • x.1))‖ₑ
        ∂WP8.measNu n
      = ∫⁻ x, liminf (fun r => F r x) (𝓝[<] 1) ∂WP8.measNu n :=
        lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun r => ∫⁻ x, F r x ∂WP8.measNu n) (𝓝[<] 1) :=
        lintegral_liminf_le' fun r =>
          (WP8.measurable_indicator_insSmul (WP8.analyticOnNhd_hPow p hf) r σ).eNorm.aemeasurable
    _ ≤ liminf (fun r : ℝ => ∫⁻ x, ‖(polydisc (n + 2)).indicator (WP8.hPow p f)
          (WP8.ins (r • x.2) (r • x.1))‖ₑ ∂WP8.measNu n) (𝓝[<] 1) := by
        refine liminf_le_liminf ?_
        filter_upwards [Ioo_mem_nhdsLT hσ.2] with r hr
        exact WP8.lintegral_hPow_mono p hf hσ.1.le hr.1.le hr.2
    _ = 0 := hL.liminf_eq

/-- The box argument: `H(z, σ ξ) = 0` for `z ∈ U`, `ξ ∈ 𝕋ⁿ`, `0 < σ < 1`. -/
theorem WP8.hPow_ins_smul_eq_zero {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) {z : ℂ × ℂ} (hz : z ∈ WP8.boxU) {ξ : Fin n → ℂ}
    (hξ : ∀ j, ‖ξ j‖ = 1) : WP8.hPow p f (WP8.ins z (σ • ξ)) = 0 := by
  by_contra hne
  have hH := WP8.analyticOnNhd_hPow p hf
  have hmeas : Measurable fun x : (Fin n → ℂ) × (ℂ × ℂ) =>
      ‖(polydisc (n + 2)).indicator (WP8.hPow p f) (WP8.ins x.2 (σ • x.1))‖ₑ := by
    simpa using (WP8.measurable_indicator_insSmul (n := n) hH 1 σ).eNorm
  have hae := (lintegral_eq_zero_iff hmeas).1 (WP8.lintegral_hPow_eq_zero hp hf hHp heq hσ)
  have hcont : Continuous fun x : (Fin n → ℂ) × (ℂ × ℂ) => WP8.ins x.2 (σ • x.1) := by
    simpa using WP8.continuous_insSmul (n := n) 1 σ
  set O : Set ((Fin n → ℂ) × (ℂ × ℂ)) :=
    ((fun x => WP8.ins x.2 (σ • x.1)) ⁻¹' (polydisc (n + 2) ∩ WP8.hPow p f ⁻¹' {0}ᶜ)) ∩
      (univ ×ˢ WP8.boxU)
  have hO : IsOpen O := ((hH.continuousOn.isOpen_inter_preimage isOpen_ball
    isOpen_compl_singleton).preimage hcont).inter (isOpen_univ.prod WP8.isOpen_boxU)
  have hy : WP8.ins z (σ • ξ) ∈ polydisc (n + 2) := by
    simpa using WP8.ins_smul_mem_polydisc zero_le_one le_rfl hσ.1.le hσ.2
      (WP8.boxU_subset_boxK hz) (WP8.norm_le_one_of_forall hξ)
  obtain ⟨u, v, hu, hv, hξu, hzv, huv⟩ := isOpen_prod_iff.1 hO ξ z ⟨⟨hy, hne⟩, mem_univ _, hz⟩
  have hvU : v ⊆ WP8.boxU := fun w hw => (huv (show (ξ, w) ∈ u ×ˢ v from ⟨hξu, hw⟩)).2.2
  have hpos : 0 < WP8.measNu n (u ×ˢ v) := by
    rw [WP8.measNu, Measure.prod_prod, Measure.restrict_apply hv.measurableSet,
      inter_eq_left.2 (hvU.trans WP8.boxU_subset_boxK)]
    exact ENNReal.mul_pos (torusMeasure_pos_of_isOpen hu ⟨ξ, hξu, hξ⟩).ne'
      (diskMeasure_prod_pos_of_isOpen hv (hvU.trans WP8.boxU_subset_bidisc) ⟨z, hzv⟩).ne'
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 hae))
  have hxO := huv hx
  simp only [mem_ofPred_eq, Pi.zero_apply, eNorm_eq_zero]
  rw [indicator_of_mem hxO.1.1]
  exact hxO.1.2

/-- `H(z, ·) ≡ 0` on `𝔻ⁿ` for `z ∈ U` (`‖H(z,·)‖_{H¹} = 0`). -/
theorem WP8.hPow_ins_eq_zero {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) {z : ℂ × ℂ}
    (hz : z ∈ WP8.boxU) : ∀ ξ ∈ polydisc n, WP8.hPow p f (WP8.ins z ξ) = 0 := by
  have han : AnalyticOnNhd ℂ (fun ξ => WP8.hPow p f (WP8.ins z ξ)) (polydisc n) :=
    WP8.analyticOnNhd_comp_of_mapsTo (WP8.analyticOnNhd_hPow p hf)
      (fun _ => WP8.analyticAt_ins analyticAt_const analyticAt_id)
      fun ξ hξ => WP8.ins_mem_ball (WP8.boxU_subset_bidisc hz) (mem_ball_zero_iff.1 hξ)
  have h0 : hardyNormPow n 1 (fun ξ => WP8.hPow p f (WP8.ins z ξ)) = 0 := by
    refine le_antisymm (iSup₂_le fun σ hσ => ?_) zero_le
    refine le_of_eq ((lintegral_congr_ae ?_).trans lintegral_zero)
    filter_upwards [ae_torusMeasure_norm_eq_one n] with ξ hξ
    rw [WP8.hPow_ins_smul_eq_zero hp hf hHp heq hσ hz hξ, eNorm_zero,
      ENNReal.zero_rpow_of_pos one_pos]
  exact fun ξ hξ => eqOn_zero_of_hardyNormPow_eq_zero han one_pos h0 hξ

/-- Step B: `H = h f^N ≡ 0` on the polydisc (identity theorem). -/
theorem WP8.hPow_eqOn_zero {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) :
    EqOn (WP8.hPow p f) 0 (polydisc (n + 2)) := by
  set y₀ : Fin (n + 2) → ℂ := WP8.ins ((1 / 4 : ℂ), (-1 / 4 : ℂ)) 0
  have hy₀ : y₀ ∈ polydisc (n + 2) :=
    WP8.ins_mem_ball (WP8.boxU_subset_bidisc WP8.center_mem_boxU) (by simp)
  have hc : Continuous fun y : Fin (n + 2) → ℂ => ((y 0, y 1), Fin.tail (Fin.tail y)) :=
    ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk
      (continuous_pi fun i => continuous_apply _)
  have hW : IsOpen ((fun y : Fin (n + 2) → ℂ => ((y 0, y 1), Fin.tail (Fin.tail y))) ⁻¹'
      (WP8.boxU ×ˢ polydisc n)) := (WP8.isOpen_boxU.prod isOpen_ball).preimage hc
  have hev : WP8.hPow p f =ᶠ[𝓝 y₀] 0 := by
    filter_upwards [hW.mem_nhds ⟨WP8.center_mem_boxU, by simp [y₀]⟩] with y hy
    rw [← WP8.ins_eta y]
    exact WP8.hPow_ins_eq_zero hp hf hHp heq hy.1 _ hy.2
  exact (WP8.analyticOnNhd_hPow p hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hy₀ hev

/-- Steps A–B: for an extremal, `h` (built from `z₀, z₁`) vanishes identically. -/
theorem hPair_eq_zero_of_eq {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) :
    ∀ z ∈ polydisc (n + 2), hPair (p / 2) f z = 0 := by
  intro z hz
  have hH := WP8.hPow_eqOn_zero hp hf hHp heq
  by_cases hfz : ∃ y₀ ∈ polydisc (n + 2), f y₀ ≠ 0
  · obtain ⟨y₀, hy₀, hne⟩ := hfz
    have hev : hPair (p / 2) f =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [(hf.continuousOn.isOpen_inter_preimage isOpen_ball
        isOpen_compl_singleton).mem_nhds ⟨hy₀, hne⟩] with y hy
      have h := hH hy.1
      simp only [WP8.hPow, Pi.zero_apply, mul_eq_zero] at h
      exact h.resolve_right (pow_ne_zero _ hy.2)
    exact (analyticOnNhd_hPair _ hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hy₀ hev hz
  · push Not at hfz
    have hf0 : f =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hfz
    rw [WP8.hPair_eq_fderiv _ hf hz, hf0.fderiv_eq, hfz z hz]
    simp

/-! ## Steps C–D: permutations, rigidity in slices and propagation of zeros -/

theorem WP8.ins_tail_tail_eq_update {n : ℕ} (a b : ℂ) (v : Fin (n + 2) → ℂ) :
    WP8.ins (a, b) (Fin.tail (Fin.tail v)) = Function.update (Function.update v 0 a) 1 b := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [WP8.ins]
  · simp [WP8.ins]
  · have h1 : (k.succ.succ : Fin (n + 2)) ≠ 1 := by
      rw [Ne, Fin.ext_iff]
      simp
    simp [WP8.ins, Fin.tail, h1]

/-- Rigidity (Lemma 2.5) in the slices `(z₀, z₁)`: if `hPair q g ≡ 0`, zeros of `g` propagate
along the diagonal of the slice through them. -/
theorem WP8.zero_propagate {n : ℕ} {q : ℝ} (hq1 : 1 < q) {g : (Fin (n + 2) → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g (polydisc (n + 2)))
    (hh : ∀ z ∈ polydisc (n + 2), hPair q g z = 0) {z : Fin (n + 2) → ℂ}
    (hz : z ∈ polydisc (n + 2)) (h0 : g z = 0) {w : ℂ} (hw : w ∈ unitDisc) :
    g (Function.update (Function.update z 0 w) 1 w) = 0 := by
  set ξ := Fin.tail (Fin.tail z)
  have hz' : WP8.ins (z 0, z 1) ξ ∈ polydisc (n + 2) := by rwa [WP8.ins_eta z]
  have hξ : ‖ξ‖ < 1 := mem_ball_zero_iff.1 (WP8.mem_ball_of_ins_mem_ball hz').2
  have hS : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => g (WP8.ins x ξ)) bidisc :=
    WP8.analyticOnNhd_comp_of_mapsTo hg (fun _ => WP8.analyticAt_ins analyticAt_id analyticAt_const)
      fun x hx => WP8.ins_mem_ball hx hξ
  have hhS : ∀ x ∈ bidisc, hq q (fun x => g (WP8.ins x ξ)) x = 0 := fun x hx => by
    rw [← WP8.hPair_ins]
    exact hh _ (WP8.ins_mem_ball hx hξ)
  rcases rigidity hq1 hS hhS with hdiag | hnz
  · rw [← WP8.ins_tail_tail_eq_update]
    exact hdiag w hw
  · exact absurd (by rw [WP8.ins_eta z]; exact h0) (hnz _ (WP8.mem_ball_of_ins_mem_ball hz').1)

theorem WP8.comp_perm_mem_polydisc {d : ℕ} (σ : Equiv.Perm (Fin d)) {z : Fin d → ℂ}
    (hz : z ∈ polydisc d) : z ∘ σ ∈ polydisc d := by
  rw [mem_ball_zero_iff] at hz ⊢
  exact (pi_norm_lt_iff zero_lt_one).2 fun i => (norm_le_pi_norm z (σ i)).trans_lt hz

theorem WP8.analyticOnNhd_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    AnalyticOnNhd ℂ (fun z => f (z ∘ σ)) (polydisc d) :=
  WP8.analyticOnNhd_comp_of_mapsTo hf (fun e => AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (σ i)).analyticAt e)
    fun _ hz => WP8.comp_perm_mem_polydisc σ hz

/-- Step C: the propagation of zeros along the pair of variables `(0, j)`. -/
theorem WP8.zero_propagate_pair {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) {j : Fin (n + 2)}
    (hj : j ≠ 0) {y : Fin (n + 2) → ℂ} (hy : y ∈ polydisc (n + 2)) (h0 : f y = 0) {w : ℂ}
    (hw : w ∈ unitDisc) : f (Function.update (Function.update y 0 w) j w) = 0 := by
  set σ := Equiv.swap (1 : Fin (n + 2)) j
  have hσσ : ∀ i, σ (σ i) = i := Equiv.swap_apply_self _ _
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) hj.symm
  have hg := WP8.analyticOnNhd_comp_perm σ hf
  have hgH : hardyNormPow (n + 2) p (fun z => f (z ∘ σ)) < ⊤ := by
    rwa [hardyNormPow_comp_perm]
  have hgeq : bergmanNormPow (n + 2) p (diag fun z => f (z ∘ σ)) =
      hardyNormPow (n + 2) p (fun z => f (z ∘ σ)) := by
    rw [hardyNormPow_comp_perm]
    exact heq
  have hh := hPair_eq_zero_of_eq hp hg hgH hgeq
  have h0' : f ((y ∘ σ) ∘ σ) = 0 := by
    have e : (y ∘ σ) ∘ σ = y := funext fun i => congrArg y (hσσ i)
    rw [e, h0]
  have h := WP8.zero_propagate (by linarith : 1 < p / 2) hg hh
    (WP8.comp_perm_mem_polydisc σ hy) h0' hw
  convert h using 2
  funext i
  simp only [Function.comp_apply, Function.update_apply]
  by_cases hi0 : i = 0
  · subst hi0
    simp [hσ0, hj.symm]
  · by_cases hij : i = j
    · subst hij
      simp [σ]
    · have h1 : σ i ≠ 1 := fun h => hij (by rw [← hσσ i, h]; exact Equiv.swap_apply_left _ _)
      have h2 : σ i ≠ 0 := fun h => hi0 (by rw [← hσσ i, h, hσ0])
      simp [hi0, hij, h1, h2, hσσ]

/-- Step D: propagation of a zero to the diagonal. -/
theorem WP8.diag_eq_zero_of_eq_zero {n : ℕ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hprop : ∀ j : Fin (n + 2), j ≠ 0 → ∀ y ∈ polydisc (n + 2), f y = 0 → ∀ w ∈ unitDisc,
      f (Function.update (Function.update y 0 w) j w) = 0)
    {y : Fin (n + 2) → ℂ} (hy : y ∈ polydisc (n + 2)) (h0 : f y = 0) {w : ℂ}
    (hw : w ∈ unitDisc) : f (fun _ => w) = 0 := by
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hyn : ∀ i, ‖y i‖ < 1 := fun i => (norm_le_pi_norm y i).trans_lt (mem_ball_zero_iff.1 hy)
  set Y : ℕ → Fin (n + 2) → ℂ := fun m i => if (i : ℕ) ≤ m then w else y i
  have hY : ∀ m, Y m ∈ polydisc (n + 2) := fun m => by
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff zero_lt_one).2 fun i => ?_
    simp only [Y]
    split_ifs
    · exact hwn
    · exact hyn i
  have key : ∀ m, 1 ≤ m → m ≤ n + 1 → f (Y m) = 0 := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _
      have e : Y 1 = Function.update (Function.update y 0 w) 1 w := by
        funext i
        simp only [Y, Function.update_apply, Fin.ext_iff, Fin.val_one, Fin.val_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [e]
      exact hprop 1 (by simp) y hy h0 w hw
    | succ m hm ih =>
      intro hmn
      have e : Y (m + 1) = Function.update (Function.update (Y m) 0 w) ⟨m + 1, by omega⟩ w := by
        funext i
        simp only [Y, Function.update_apply, Fin.ext_iff, Fin.val_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [e]
      exact hprop _ (by rw [Ne, Fin.ext_iff]; simp) _ (hY m) (ih (by omega)) w hw
  have e : Y (n + 1) = fun _ => w := by
    funext i
    simp only [Y, ite_eq_left (Nat.lt_succ_iff.1 i.isLt)]
  rw [← e]
  exact key (n + 1) (by omega) le_rfl

/-- Extremals for `p > 2` have no zeros in the polydisc. -/
theorem ne_zero_of_polydisc_eq {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) (hHp : hardyNormPow d p f < ⊤)
    (heq : bergmanNormPow d p (diag f) = hardyNormPow d p f) (hne : ¬ EqOn f 0 (polydisc d)) :
    ∀ z ∈ polydisc d, f z ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  intro y hy h0
  have hdiag : ∀ w ∈ unitDisc, diag f w = 0 := fun w hw =>
    WP8.diag_eq_zero_of_eq_zero (fun _ hj _ hy' h0' _ hw' =>
      WP8.zero_propagate_pair hp hf hHp heq hj hy' h0' hw') hy h0 hw
  have hB : bergmanNormPow (n + 2) p (diag f) = 0 := by
    rw [bergmanNormPow]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    rw [hdiag w hw, eNorm_zero, ENNReal.zero_rpow_of_pos (by linarith)]
  exact hne (eqOn_zero_of_hardyNormPow_eq_zero hf (by linarith) (heq ▸ hB))

/-! ## The equality cases -/

theorem WP8.enorm_exp_ofReal_mul_rpow (c : ℝ) (u : ℂ) (s : ℝ) :
    ‖exp ((c : ℂ) * u)‖ₑ ^ s = ‖exp u‖ₑ ^ (c * s) := by
  rw [← ofReal_norm, ← ofReal_norm, norm_exp, norm_exp, re_ofReal_mul,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul, ← Real.exp_mul]
  ring_nf

theorem WP8.smul_mem_polydisc {d : ℕ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : Fin d → ℂ}
    (hz : ‖z‖ ≤ 1) : r • z ∈ polydisc d := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
  calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.1.le
    _ < 1 := by linarith [hr.2]

theorem WP8.const_mem_polydisc {d : ℕ} {w : ℂ} (hw : w ∈ unitDisc) :
    (fun _ : Fin d => w) ∈ polydisc d := by
  rw [mem_ball_zero_iff] at hw ⊢
  exact (pi_norm_lt_iff zero_lt_one).2 fun _ => hw

/-- Hardy norms only depend on `|f|^p` on the polydisc. -/
theorem WP8.hardyNormPow_eq_of_enorm_rpow_eq {d : ℕ} {p s : ℝ} {f g : (Fin d → ℂ) → ℂ}
    (h : ∀ z ∈ polydisc d, ‖f z‖ₑ ^ p = ‖g z‖ₑ ^ s) : hardyNormPow d p f = hardyNormPow d s g := by
  unfold hardyNormPow
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [WP8.ae_torusMeasure_norm_le d] with z hz
  exact h _ (WP8.smul_mem_polydisc hr hz)

theorem WP8.bergmanNormPow_eq_of_enorm_rpow_eq {k : ℕ} {p s : ℝ} {g₁ g₂ : ℂ → ℂ}
    (h : ∀ w ∈ unitDisc, ‖g₁ w‖ₑ ^ p = ‖g₂ w‖ₑ ^ s) :
    bergmanNormPow k p g₁ = bergmanNormPow k s g₂ := by
  unfold bergmanNormPow
  refine lintegral_congr_ae ?_
  filter_upwards [ae_weightedDiskMeasure_mem] with w hw using h w hw

/-- **Theorem 3.2**, equality cases (`2 < p`).  The nonvanishing clause is implied by the
logarithm clause; it is kept for fidelity with the paper. -/
theorem polydisc_bergman_eq_hardy_iff {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) (hHp : hardyNormPow d p f < ⊤) :
    bergmanNormPow d p (diag f) = hardyNormPow d p f ↔
      EqOn f 0 (polydisc d) ∨
        ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧
          bergmanNormPow d 2 (iteratedDeriv (d - 1) a) < ⊤ ∧
          (∀ z ∈ polydisc d, divDiff a z ≠ 0) ∧
          ∃ ℓ : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ ℓ (polydisc d) ∧
            (∀ z ∈ polydisc d, exp (ℓ z) = divDiff a z) ∧
            ∀ z ∈ polydisc d, f z = exp (((2 / p : ℝ) : ℂ) * ℓ z) := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro heq
    by_cases h0 : EqOn f 0 (polydisc d)
    · exact Or.inl h0
    right
    have hnz := ne_zero_of_polydisc_eq hd hp hf hHp heq h0
    obtain ⟨lam, hlam, hexp⟩ := exists_analytic_log isOpen_ball (convex_ball 0 1) hf hnz
    set F : (Fin d → ℂ) → ℂ := fun z => exp (((p / 2 : ℝ) : ℂ) * lam z)
    have hF : AnalyticOnNhd ℂ F (polydisc d) := fun z hz =>
      analyticAt_cexp.comp (analyticAt_const.mul (hlam z hz))
    have hFf : ∀ z ∈ polydisc d, ‖F z‖ₑ ^ (2 : ℝ) = ‖f z‖ₑ ^ p := fun z hz => by
      rw [WP8.enorm_exp_ofReal_mul_rpow, hexp z hz]
      ring_nf
    have hH : hardyNormPow d 2 F = hardyNormPow d p f := WP8.hardyNormPow_eq_of_enorm_rpow_eq hFf
    have hB : bergmanNormPow d 2 (diag F) = bergmanNormPow d p (diag f) :=
      WP8.bergmanNormPow_eq_of_enorm_rpow_eq fun w hw => hFf _ (WP8.const_mem_polydisc hw)
    obtain ⟨a, ha, haB, hFa⟩ := (rudin_polydisc_eq_iff hd hF (hH ▸ hHp)).1 (by rw [hB, hH, heq])
    refine ⟨a, ha, haB, fun z hz => ?_, fun z => ((p / 2 : ℝ) : ℂ) * lam z,
      fun z hz => analyticAt_const.mul (hlam z hz), fun z hz => (hFa hz).symm ▸ rfl,
      fun z hz => ?_⟩
    · rw [← hFa hz]
      exact exp_ne_zero _
    · rw [← mul_assoc, ← ofReal_mul, show 2 / p * (p / 2) = 1 by field_simp, ofReal_one, one_mul,
        hexp z hz]
  · rintro (h0 | ⟨a, ha, -, -, ℓ, -, hexp, hfeq⟩)
    · have hfz : ∀ z ∈ polydisc d, ‖f z‖ₑ ^ p = ‖(0 : ℂ)‖ₑ ^ p := fun z hz => by
        rw [h0 hz, Pi.zero_apply]
      rw [WP8.hardyNormPow_eq_of_enorm_rpow_eq (g := fun _ => 0) hfz,
        WP8.bergmanNormPow_eq_of_enorm_rpow_eq (g₁ := diag f) (g₂ := fun _ => 0) fun w hw =>
          hfz _ (WP8.const_mem_polydisc hw)]
      simp [hardyNormPow, bergmanNormPow, ENNReal.zero_rpow_of_pos hp0]
    · have hfa : ∀ z ∈ polydisc d, ‖f z‖ₑ ^ p = ‖divDiff a z‖ₑ ^ (2 : ℝ) := fun z hz => by
        rw [hfeq z hz, WP8.enorm_exp_ofReal_mul_rpow, hexp z hz, div_mul_cancel₀ _ hp0.ne']
      rw [WP8.hardyNormPow_eq_of_enorm_rpow_eq hfa,
        WP8.bergmanNormPow_eq_of_enorm_rpow_eq (g₁ := diag f) (g₂ := diag (divDiff a)) fun w hw =>
          hfa _ (WP8.const_mem_polydisc hw)]
      exact (hardyNormPow_divDiff hd ha).symm

end RudinDiag
```
<!-- /lean-source -->

### Helper modules of this work package

<!-- lean-source: RudinDiag/WP8/Slices.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# Helpers for Theorem 3.2: inserting two coordinates

For `x = (x₁, x₂) ∈ ℂ²` and `ξ ∈ ℂⁿ` we write `ins x ξ = (x₁, x₂, ξ) ∈ ℂ^{n+2}`.  This file
collects the elementary facts about this map used in the proof of Theorem 3.2:
norms, scalar multiplication, analyticity of compositions, and the splitting of a product
measure `μ^{n+2} = (μ × μ) × μⁿ` along `ins`.  It also contains two general measurability
helpers (a measurable extension of a function continuous on an open set, and a.e.
measurability of such a function for a measure concentrated on the open set).

All declarations are in the namespace `RudinDiag.WP8` (work package 8, Theorem 3.2).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace RudinDiag.WP8

/-! ## Norms of `Fin.cons` -/

theorem norm_finCons {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} (a : E) (ζ : Fin n → E) :
    ‖(Fin.cons a ζ : Fin (n + 1) → E)‖ = max ‖a‖ ‖ζ‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using (norm_le_pi_norm ζ j).trans (le_max_right _ _)
  · refine max_le (by simpa using norm_le_pi_norm (Fin.cons a ζ : Fin (n + 1) → E) 0) ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    simpa using norm_le_pi_norm (Fin.cons a ζ : Fin (n + 1) → E) j.succ

/-! ## The insertion map -/

/-- `ins x ξ = (x₁, x₂, ξ₁, …, ξₙ)`. -/
def ins {n : ℕ} (x : ℂ × ℂ) (ξ : Fin n → ℂ) : Fin (n + 2) → ℂ :=
  Fin.cons x.1 (Fin.cons x.2 ξ)

variable {n : ℕ}

@[simp] theorem ins_zero (x : ℂ × ℂ) (ξ : Fin n → ℂ) : ins x ξ 0 = x.1 := rfl

@[simp] theorem ins_one (x : ℂ × ℂ) (ξ : Fin n → ℂ) : ins x ξ 1 = x.2 := rfl

@[simp] theorem tail_tail_ins (x : ℂ × ℂ) (ξ : Fin n → ℂ) :
    Fin.tail (Fin.tail (ins x ξ)) = ξ := rfl

theorem ins_eta (z : Fin (n + 2) → ℂ) : ins (z 0, z 1) (Fin.tail (Fin.tail z)) = z := by
  simp only [ins]
  conv_rhs => rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail (Fin.tail z)]
  rfl

theorem ins_const (w : ℂ) : ins (w, w) (fun _ : Fin n => w) = fun _ => w := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

theorem smul_ins {𝕜 : Type*} [SMul 𝕜 ℂ] (c : 𝕜) (x : ℂ × ℂ) (ξ : Fin n → ℂ) :
    c • ins x ξ = ins (c • x) (c • ξ) := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

theorem norm_ins (x : ℂ × ℂ) (ξ : Fin n → ℂ) : ‖ins x ξ‖ = max ‖x‖ ‖ξ‖ := by
  rw [ins, norm_finCons, norm_finCons, Prod.norm_def, max_assoc]

theorem ins_mem_ball {x : ℂ × ℂ} {ξ : Fin n → ℂ} {R : ℝ} (hx : x ∈ ball (0 : ℂ × ℂ) R)
    (hξ : ‖ξ‖ < R) : ins x ξ ∈ ball (0 : Fin (n + 2) → ℂ) R := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_ins]
  exact max_lt hx hξ

theorem mem_ball_of_ins_mem_ball {x : ℂ × ℂ} {ξ : Fin n → ℂ} {R : ℝ}
    (h : ins x ξ ∈ ball (0 : Fin (n + 2) → ℂ) R) :
    x ∈ ball (0 : ℂ × ℂ) R ∧ ξ ∈ ball (0 : Fin n → ℂ) R := by
  rw [mem_ball_zero_iff, norm_ins] at h
  simp only [mem_ball_zero_iff]
  exact ⟨(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩

theorem continuous_ins : Continuous fun y : (ℂ × ℂ) × (Fin n → ℂ) => ins y.1 y.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact (continuous_apply k).comp continuous_snd

/-- The linear part `x ↦ ins x 0` of `x ↦ ins x ξ`. -/
def insL (n : ℕ) : ℂ × ℂ →L[ℂ] (Fin (n + 2) → ℂ) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℂ ℂ ℂ)
    (Fin.cons (ContinuousLinearMap.snd ℂ ℂ ℂ) 0))

theorem insL_apply (x : ℂ × ℂ) : insL n x = ins x 0 := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

theorem ins_eq_insL_add (x : ℂ × ℂ) (ξ : Fin n → ℂ) : ins x ξ = insL n x + ins 0 ξ := by
  rw [insL_apply]
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i <;> simp [ins]

theorem hasFDerivAt_ins (ξ : Fin n → ℂ) (x : ℂ × ℂ) :
    HasFDerivAt (fun x' => ins x' ξ) (insL n) x := by
  have e : (fun x' => ins x' ξ) = fun x' => insL n x' + ins 0 ξ :=
    funext fun x' => ins_eq_insL_add x' ξ
  rw [e]
  exact (insL n).hasFDerivAt.add_const (ins 0 ξ)

/-! ## Analyticity -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analyticAt_finCons {m : ℕ} {a : E → ℂ} {b : E → Fin m → ℂ} {e : E}
    (ha : AnalyticAt ℂ a e) (hb : AnalyticAt ℂ b e) :
    AnalyticAt ℂ (fun y => (Fin.cons (a y) (b y) : Fin (m + 1) → ℂ)) e := by
  have hb' : ∀ j, AnalyticAt ℂ (fun y => b y j) e := fun j => analyticAt_pi_iff.1 hb j
  refine AnalyticAt.pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using hb' j

theorem analyticAt_ins {a : E → ℂ × ℂ} {b : E → Fin n → ℂ} {e : E} (ha : AnalyticAt ℂ a e)
    (hb : AnalyticAt ℂ b e) : AnalyticAt ℂ (fun y => ins (a y) (b y)) e :=
  analyticAt_finCons (analyticAt_fst.comp ha) (analyticAt_finCons (analyticAt_snd.comp ha) hb)

/-- Analyticity of a composition with a map that is analytic everywhere. -/
theorem analyticOnNhd_comp_of_mapsTo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : F → ℂ} {U : Set F} (hf : AnalyticOnNhd ℂ f U) {φ : E → F} (hφ : ∀ e, AnalyticAt ℂ φ e)
    {V : Set E} (hV : MapsTo φ V U) : AnalyticOnNhd ℂ (fun e => f (φ e)) V :=
  fun e he => (hf (φ e) (hV he)).comp (hφ e)

/-- Dilations: `e ↦ f(r • φ(e))` is analytic where `‖φ e‖ < 1/r`. -/
theorem analyticOnNhd_comp_smul {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc m)) {r : ℝ} (hr : 0 < r) {φ : E → Fin m → ℂ}
    (hφ : ∀ e, AnalyticAt ℂ φ e) {V : Set E} (hV : ∀ e ∈ V, ‖φ e‖ < 1 / r) :
    AnalyticOnNhd ℂ (fun e => f (r • φ e)) V := by
  refine analyticOnNhd_comp_of_mapsTo hf (fun e => ?_) fun e he => ?_
  · have h := hφ e
    fun_prop
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc r * ‖φ e‖ < r * (1 / r) := mul_lt_mul_of_pos_left (hV e he) hr
      _ = 1 := mul_one_div_cancel hr.ne'

end Analytic

/-! ## Splitting product measures along `ins` -/

/-- The measurable equivalence `(ξ, x) ↦ ins x ξ`. -/
def insEquiv (n : ℕ) : (Fin n → ℂ) × (ℂ × ℂ) ≃ᵐ (Fin (n + 2) → ℂ) :=
  (((MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℂ)
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm)

theorem insEquiv_apply (y : (Fin n → ℂ) × (ℂ × ℂ)) : insEquiv n y = ins y.2 y.1 := by
  simp only [insEquiv, MeasurableEquiv.prodComm, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.prodCongr, MeasurableEquiv.refl_toEquiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_mk, Equiv.prodComm_apply, Equiv.prodAssoc_apply, Prod.fst_swap,
    Prod.snd_swap, Equiv.prodCongr_apply, Equiv.coe_refl, MeasurableEquiv.coe_toEquiv,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Prod.map_apply, id_eq,
    ins]
  rfl

theorem measurePreserving_insEquiv (μ : Measure ℂ) [SigmaFinite μ] :
    MeasurePreserving (insEquiv n) ((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ))
      (Measure.pi fun _ : Fin (n + 2) => μ) := by
  have e₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have e₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0
  have h₁ : MeasurePreserving (MeasurableEquiv.prodComm (α := Fin n → ℂ) (β := ℂ × ℂ))
      ((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ))
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ)) := Measure.measurePreserving_swap
  have h₂ := measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin n => μ)
  have h₃ := (MeasurePreserving.id μ).prod e₁.symm
  exact ((h₁.trans h₂).trans h₃).trans e₂.symm

/-- Tonelli along `ins`: `∫_{μ^{n+2}} F = ∫_{μⁿ} ∫_{μ×μ} F(ins x ξ)`. -/
theorem lintegral_pi_ins (μ : Measure ℂ) [SigmaFinite μ] {F : (Fin (n + 2) → ℂ) → ℝ≥0∞}
    (hF : AEMeasurable F (Measure.pi fun _ : Fin (n + 2) => μ)) :
    ∫⁻ z, F z ∂(Measure.pi fun _ : Fin (n + 2) => μ) =
      ∫⁻ ξ, ∫⁻ x, F (ins x ξ) ∂(μ.prod μ) ∂(Measure.pi fun _ : Fin n => μ) := by
  have hmp := measurePreserving_insEquiv (n := n) μ
  rw [hmp.lintegral_map_equiv F (insEquiv n), lintegral_prod (fun y => F (insEquiv n y))
    (hF.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)]
  simp only [insEquiv_apply]

/-! ## Measurability helpers -/

section Measurability

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A function continuous on an open set `U` is a.e.-measurable for a measure concentrated
on `U`. -/
theorem aemeasurable_of_continuousOn_of_ae {μ : Measure X} {F : X → Y} {U : Set X}
    (hU : IsOpen U) (hF : ContinuousOn F U) (hμ : ∀ᵐ x ∂μ, x ∈ U) : AEMeasurable F μ := by
  have h := hF.aemeasurable (μ := μ) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- The extension by zero of a function continuous on an open set is measurable. -/
theorem measurable_indicator_of_continuousOn [Zero Y] {F : X → Y} {U : Set X} (hU : IsOpen U)
    (hF : ContinuousOn F U) : Measurable (U.indicator F) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hF.measurable_piecewise continuousOn_const hU.measurableSet

end Measurability

end RudinDiag.WP8
```
<!-- /lean-source -->

<!-- lean-source: RudinDiag/WP8/Box.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.WP8.Slices

/-!
# Helpers for Theorem 3.2: the compact `K` of Step B

Step B of the equality case works on `K = D̄(1/4, 1/8) × D̄(-1/4, 1/8)`.  On `K` both
coordinates have modulus at most `3/8`, `|z₁ - z₂| ≥ 1/4`, the Green function satisfies
`-G(z₁, z₂) ≥ log(10/9) > 0`, and the Poisson kernel is bounded by `3`.  The open box
`U = D(1/4, 1/8) × D(-1/4, 1/8) ⊆ K` is a nonempty open subset of the bidisc.

All declarations are in the namespace `RudinDiag.WP8` (work package 8, Theorem 3.2).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate

namespace RudinDiag.WP8

/-- The compact `K = D̄(1/4, 1/8) × D̄(-1/4, 1/8)`. -/
def boxK : Set (ℂ × ℂ) := closedBall (1 / 4 : ℂ) (1 / 8) ×ˢ closedBall (-1 / 4 : ℂ) (1 / 8)

/-- The open box `U = D(1/4, 1/8) × D(-1/4, 1/8) ⊆ K`. -/
def boxU : Set (ℂ × ℂ) := ball (1 / 4 : ℂ) (1 / 8) ×ˢ ball (-1 / 4 : ℂ) (1 / 8)

theorem measurableSet_boxK : MeasurableSet boxK :=
  (isClosed_closedBall.prod isClosed_closedBall).measurableSet

theorem isOpen_boxU : IsOpen boxU := isOpen_ball.prod isOpen_ball

theorem boxU_subset_boxK : boxU ⊆ boxK := prod_mono ball_subset_closedBall ball_subset_closedBall

theorem center_mem_boxU : ((1 / 4 : ℂ), (-1 / 4 : ℂ)) ∈ boxU :=
  ⟨mem_ball_self (by norm_num), mem_ball_self (by norm_num)⟩

theorem norm_le_of_mem_closedBall' {c w : ℂ} {δ : ℝ} (hw : w ∈ closedBall c δ) :
    ‖w‖ ≤ ‖c‖ + δ := by
  rw [mem_closedBall, dist_eq_norm] at hw
  calc ‖w‖ = ‖c + (w - c)‖ := by rw [add_sub_cancel]
    _ ≤ ‖c‖ + ‖w - c‖ := norm_add_le _ _
    _ ≤ ‖c‖ + δ := by linarith

theorem norm_fst_le_of_mem_boxK {z : ℂ × ℂ} (hz : z ∈ boxK) : ‖z.1‖ ≤ 3 / 8 := by
  have h := norm_le_of_mem_closedBall' hz.1
  have hc : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  linarith

theorem norm_snd_le_of_mem_boxK {z : ℂ × ℂ} (hz : z ∈ boxK) : ‖z.2‖ ≤ 3 / 8 := by
  have h := norm_le_of_mem_closedBall' hz.2
  have hc : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  linarith

theorem norm_le_of_mem_boxK {z : ℂ × ℂ} (hz : z ∈ boxK) : ‖z‖ ≤ 3 / 8 := by
  rw [Prod.norm_def]
  exact max_le (norm_fst_le_of_mem_boxK hz) (norm_snd_le_of_mem_boxK hz)

theorem boxK_subset_bidisc : boxK ⊆ bidisc := fun _ hz => by
  rw [mem_ball_zero_iff]
  linarith [norm_le_of_mem_boxK hz]

theorem boxU_subset_bidisc : boxU ⊆ bidisc := boxU_subset_boxK.trans boxK_subset_bidisc

theorem quarter_le_norm_sub_of_mem_boxK {z : ℂ × ℂ} (hz : z ∈ boxK) :
    1 / 4 ≤ ‖z.1 - z.2‖ := by
  have h₁ := hz.1
  have h₂ := hz.2
  rw [mem_closedBall, dist_eq_norm] at h₁ h₂
  have e : (1 / 2 : ℂ) = (z.1 - z.2) - (z.1 - 1 / 4) + (z.2 - (-1 / 4)) := by ring
  have h : ‖(1 / 2 : ℂ)‖ ≤ ‖z.1 - z.2‖ + ‖z.1 - 1 / 4‖ + ‖z.2 - (-1 / 4)‖ := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have hc : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  linarith

/-- On `K`, `-G(z₁, z₂) ≥ log (10/9)`. -/
theorem log_le_neg_greenFn {z : ℂ × ℂ} (hz : z ∈ boxK) : Real.log (10 / 9) ≤ -greenFn z.1 z.2 := by
  have h₁ := norm_fst_le_of_mem_boxK hz
  have h₂ := norm_snd_le_of_mem_boxK hz
  have hd := quarter_le_norm_sub_of_mem_boxK hz
  have hnum : ‖z.1 - z.2‖ ≤ 3 / 4 := by
    linarith [norm_sub_le z.1 z.2]
  have hden : 55 / 64 ≤ ‖1 - z.1 * conj z.2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z.1 * conj z.2)
    rw [norm_mul, Complex.norm_conj, norm_one] at h
    nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have hpos : 0 < ‖(z.1 - z.2) / (1 - z.1 * conj z.2)‖ := by
    rw [norm_div]
    exact div_pos (by linarith) (by linarith)
  have hle : ‖(z.1 - z.2) / (1 - z.1 * conj z.2)‖ ≤ 9 / 10 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    linarith
  have h := Real.log_le_log hpos hle
  have e : Real.log (9 / 10) = -Real.log (10 / 9) := by
    rw [← Real.log_inv]
    norm_num
  unfold greenFn
  linarith

theorem log_ten_ninths_pos : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)

/-- `P(w, ζ) ≤ 3` for `|w| ≤ 3/8` and `|ζ| = 1`. -/
theorem poisson_le_three {w ζ : ℂ} (hw : ‖w‖ ≤ 3 / 8) (hζ : ‖ζ‖ = 1) : poisson w ζ ≤ 3 := by
  have h1 : 5 / 8 ≤ ‖ζ - w‖ := by
    have := norm_sub_norm_le ζ w
    linarith
  unfold poisson
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [norm_nonneg w]

end RudinDiag.WP8
```
<!-- /lean-source -->
