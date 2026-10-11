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
import RudinDiag.MainBidisc

/-!
# Theorem 3.2: contractivity of `D_d : H^p(𝔻^d) → A^p_d(𝔻)` for `p ≥ 2`, and its extremals

The variables are restricted to the diagonal one at a time.  With `ν₁ = m` and `ν_k = μ_k`
we use the chain integrals `J_k^{(n)}(g) = ∫_{𝕋^n} ∫ |g(w,ζ)|^p dν_k(w) dm_n(ζ)` and the
merging step `J_{k+1}^{(n)}(g(w, w, ζ)) ≤ J_k^{(n+1)}(g)`.

Blueprint: `blueprint/modules/12-polydisc.md`.
-/

noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The chain integrals `J_k^{(n)}(g) = ∫_{𝕋^n} ∫ |g(w,ζ)|^p dν_k(w) dm_n(ζ)`. -/
def chainIntegral (k n : ℕ) (p : ℝ) (g : ℂ × (Fin n → ℂ) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure k ∂torusMeasure n

/-- One merging step of the chain `(eq:chain)`. -/
theorem chainIntegral_merge_le {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p)
    {g : ℂ × (Fin (n + 1) → ℂ) → ℂ} (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    chainIntegral (k + 1) n p (fun x => g (x.1, Fin.cons x.1 x.2)) ≤
      chainIntegral k (n + 1) p g := by
  sorry

/-- The full restriction chain `(eq:chain)` from level `k`. -/
theorem chainIntegral_full_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 2 ≤ p) (n : ℕ)
    {g : ℂ × (Fin n → ℂ) → ℂ} (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, fun _ => w)‖ₑ ^ p ∂chainMeasure (k + n) ≤ chainIntegral k n p g := by
  sorry

/-- Permutation invariance of the Hardy norm (the diagonal is invariant by `rfl`). -/
theorem hardyNormPow_comp_perm {d : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin d)) (f : (Fin d → ℂ) → ℂ) :
    hardyNormPow d p (fun z => f (z ∘ σ)) = hardyNormPow d p f := by
  sorry

/-- The function `h` of the proof of Theorem 3.2, built from the variables `z₀, z₁`. -/
def hPair (q : ℝ) {n : ℕ} (f : (Fin (n + 2) → ℂ) → ℂ) (z : Fin (n + 2) → ℂ) : ℂ :=
  hq q (fun x : ℂ × ℂ => f (Fin.cons x.1 (Fin.cons x.2 (Fin.tail (Fin.tail z))))) (z 0, z 1)

theorem analyticOnNhd_hPair (q : ℝ) {n : ℕ} {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) :
    AnalyticOnNhd ℂ (hPair q f) (polydisc (n + 2)) := by
  sorry

/-- Zeros of `F` at which `h_q F ≠ 0` form a `μ ⊗ μ`-null set.  (On a slice where
`F(z₁,·) ≡ 0` also `∂₂F(z₁,·) ≡ 0`, so `h_q F = 0`; otherwise the zeros of the slice are
`μ`-null.)  Needed in Step B of Theorem 3.2 when `⌊p - 2⌋ = 0`, i.e. `2 < p < 3`. -/
theorem ae_hq_eq_zero_of_eq_zero (q : ℝ) {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F bidisc) :
    ∀ᵐ z ∂(diskMeasure.prod diskMeasure), F z = 0 → hq q F z = 0 := by
  sorry

/-- Steps A–B: for an extremal, `h` (built from `z₀, z₁`) vanishes identically. -/
theorem hPair_eq_zero_of_eq {n : ℕ} {p : ℝ} (hp : 2 < p) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc (n + 2))) (hHp : hardyNormPow (n + 2) p f < ⊤)
    (heq : bergmanNormPow (n + 2) p (diag f) = hardyNormPow (n + 2) p f) :
    ∀ z ∈ polydisc (n + 2), hPair (p / 2) f z = 0 := by
  sorry

/-- **Theorem 3.2**, inequality `(eq:maindbound)`; valid for all `2 ≤ p`. -/
theorem polydisc_bergman_le_hardy {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    bergmanNormPow d p (diag f) ≤ hardyNormPow d p f := by
  sorry

/-- Extremals for `p > 2` have no zeros in the polydisc. -/
theorem ne_zero_of_polydisc_eq {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) (hHp : hardyNormPow d p f < ⊤)
    (heq : bergmanNormPow d p (diag f) = hardyNormPow d p f) (hne : ¬ EqOn f 0 (polydisc d)) :
    ∀ z ∈ polydisc d, f z ≠ 0 := by
  sorry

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
  sorry

end RudinDiag
```
<!-- /lean-source -->
