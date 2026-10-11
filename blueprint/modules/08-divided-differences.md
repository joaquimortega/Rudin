# 08 — Divided differences

**Lean module:** `RudinDiag.DividedDifference`.

**Source:** §3 (`eq:dd`, "It is a symmetric analytic function in $\mathbb D^d$ that satisfies
$a[w,\dots,w]=a^{(d-1)}(w)/(d-1)!$, and for $d=2$ we have $a[z_1,z_2]=\frac{a(z_1)-a(z_2)}{z_1-z_2}$";
the proof of Theorem 3.1: "$\sum_{|\alpha|=n}z^\alpha$ is the divided difference of $w\mapsto w^{n+d-1}$"),
§4.3 (`eq:adjoint`, $D^*a'=a[z_1,z_2]$, $DD^*=\mathrm{id}$).

**Depends on:** `Basic.Defs`, Mathlib (circle integrals, Cauchy coefficient formula,
`cauchyPowerSeries`, `HasFPowerSeriesOnBall.analyticAt_of_mem`, `dslope`).
**Used by:** `RudinPolydisc`, `MainBidisc`, `Polydisc`, `Applications.Douglas`.

## 1. Statements and dependencies

| Lean | Statement | Uses |
| --- | --- | --- |
| `completeHom n z` | $h_n(z)=\sum_{|\alpha|=n}z^\alpha$ | — |
| `hasSum_divDiff` | $a[z]=\sum_n a_{n+d-1}h_n(z)$, $a_m$ the Taylor coefficients of $a$ at $0$ | geometric series, Cauchy coefficients |
| `divDiff_monomial` | $(w^{n+d-1})[z]=h_n(z)$ | `divDiff_hasSum` |
| `divDiff_diag` | $a[w,\dots,w]=a^{(d-1)}(w)/(d-1)!$ | `divDiff_hasSum`, $h_n(w,\dots,w)=\binom{n+d-1}{n}w^n$ |
| `divDiff_fin_two` | contour definition $=$ `divDiff₂` for $d=2$ | `divDiff_hasSum` or residues |
| `divDiff_perm` | symmetry | $\prod_j(w-z_{\sigma j})=\prod_j(w-z_j)$, $\|z\circ\sigma\|=\|z\|$ |
| `analyticOnNhd_divDiff₂` | $a[z_1,z_2]$ holomorphic on $\mathbb D^2$ | explicit power series of radius $1$ |
| `sub_mul_divDiff₂`, `divDiff₂_diag` | $(z_1-z_2)a[z]=a(z_1)-a(z_2)$; $a[w,w]=a'(w)$ | `sub_smul_dslope`, `dslope_same` |
| `diagAdjoint_deriv`, `diagAdjoint_diag` | $D^*a'=a[z_1,z_2]$, $DD^*g=g$ | FTC on segments |

## 2. The series expansion (key helper)

Let $a$ be holomorphic on $\mathbb D$ with $a(w)=\sum_m a_mw^m$, $z\in\mathbb D^d$, $\rho=(1+\|z\|_\infty)/2$.
For $|w|=\rho>|z_j|$,
$$\frac1{\prod_j(w-z_j)}=\prod_{j}\sum_{\alpha_j\ge0}\frac{z_j^{\alpha_j}}{w^{\alpha_j+1}}=\sum_{n\ge0}\frac{h_n(z)}{w^{n+d}},$$
with absolute and uniform convergence on $|w|=\rho$: $\sum_nh_n(|z_1|,\dots)\rho^{-n-d}=\prod_j(\rho-|z_j|)^{-1}$.
Integrating termwise against $a(w)\,dw/(2\pi i)$ and using the Cauchy coefficient formula
$\frac1{2\pi i}\oint_{|w|=\rho}a(w)w^{-(n+d)}dw=a_{n+d-1}$ (`cauchyPowerSeries` and
`hasFPowerSeriesOnBall_of_differentiable_off_countable`, or `taylorSeries` lemmas):
$$a[z_1,\dots,z_d]=\sum_{n\ge0}a_{n+d-1}\,h_n(z).$$
Consequences:
* *Monomials.* For $a(w)=w^{n+d-1}$ only one coefficient is nonzero: $(w^{n+d-1})[z]=h_n(z)$.
* *Diagonal.* $h_n(w,\dots,w)=\#\{|\alpha|=n\}\,w^n=\binom{n+d-1}{n}w^n$, and the termwise derivative
  $a^{(d-1)}(w)/(d-1)!=\sum_{m\ge d-1}\binom{m}{d-1}a_mw^{m-d+1}=\sum_n\binom{n+d-1}{n}a_{n+d-1}w^n$.
* *$d=2$.* $h_n(z_1,z_2)=\sum_{i+j=n}z_1^iz_2^j$ equals $(z_1^{n+1}-z_2^{n+1})/(z_1-z_2)$ off the diagonal and
  $(n+1)z_1^n$ on it; summing, $a[z_1,z_2]=(a(z_1)-a(z_2))/(z_1-z_2)$ resp. $a'(z_1)$. (Alternatively:
  partial fractions plus the Cauchy integral formula off the diagonal, and continuity in $z$
  on the diagonal.)

The cardinality $\#\{\alpha\in\mathbb N_0^d:|\alpha|=n\}=\binom{n+d-1}{n}$ is stars and bars
(`Finset.card` of `Finset.Nat.antidiagonalTuple`/`Sym` lemmas, or `Nat.card_sym`, transported to the
filter over `Fin d → Fin (n+1)` used in `completeHom`).

## 3. Analyticity of $a[z_1,z_2]$ (`analyticOnNhd_divDiff₂`)

Mathlib does not prove that complex-differentiable functions of several variables are
analytic, so we exhibit a power series at $0$ with radius $\ge1$. For $n\ge0$ let
$H_n(v_1,\dots,v_n)=\sum_{i=0}^{n}\prod_{l<i}(v_l)_1\prod_{l\ge i}(v_l)_2$, a continuous multilinear map on
$(\mathbb C^2)^n$ (sum of `mkPiAlgebra` composed with the coordinate projections), with
$\|H_n\|\le n+1$ and $H_n(z,\dots,z)=h_n(z_1,z_2)$. The formal series $P_n=a_{n+1}H_n$ has
$\|P_n\|\le(n+1)|a_{n+1}|$, so its radius is at least that of $\sum(n+1)a_{n+1}w^n=a'(w)$, i.e. $\ge1$, and
$\sum_nP_n(z,\dots,z)=\sum_na_{n+1}h_n(z)=a[z_1,z_2]$ on $\mathbb D^2$ (§2). Thus
`HasFPowerSeriesOnBall (divDiff₂ a) P 0 1`, and `HasFPowerSeriesOnBall.analyticAt_of_mem` gives
analyticity at every point of $\mathbb D^2$.

## 4. The operator $D^*$

For $z\in\mathbb D^2$ the segment $\gamma(t)=(1-t)z_1+tz_2$ lies in $\mathbb D$ (convexity) and
$\frac d{dt}a(\gamma(t))=a'(\gamma(t))(z_2-z_1)$, so for $z_1\ne z_2$,
$\int_0^1a'(\gamma(t))\,dt=\frac{a(z_2)-a(z_1)}{z_2-z_1}=a[z_1,z_2]$ (FTC,
`intervalIntegral.integral_eq_sub_of_hasDerivAt`); for $z_1=z_2$ the integrand is the constant
$a'(z_1)$. On the diagonal $(1-t)w+tw=w$, so $DD^*g=g$.

## 5. Remarks for the source

* The paper asserts without proof that `eq:dd` is symmetric, analytic, and has the stated
  diagonal values; §2 gives a uniform proof via the expansion $a[z]=\sum_na_{n+d-1}h_n(z)$,
  which is also exactly what the proof of Theorem 3.1 needs.

## 6. Revisions after review (reviews/blueprint-review-07-09-rigidity-p2.md)

* `completeHom` is now defined over `Finset.Nat.antidiagonalTuple d n` (exponents in `ℕ`), which
  brings `sigmaAntidiagonalTupleEquivTuple` for regrouping; `card_antidiagonalTuple` (stars and
  bars) is proved; `completeHom_cons` and `completeHom_const` are stated.
* `hasSum_divDiff`: prove by induction on `d` through `Fin.cons`, using `completeHom_cons` and the
  ℕ-Cauchy product `hasSum_sum_range_mul_of_summable_norm`, carrying the domination
  `∑ h_n(|z|) ρ^{-n-d} = ∏ (ρ − |z_j|)⁻¹`; termwise integration with
  `intervalIntegral.hasSum_integral_of_dominated_convergence`. The coefficient-agnostic form
  `hasSum_divDiff_of_hasFPowerSeriesOnBall` is stated.
* **New:** `analyticOnNhd_divDiff` for every `d` (needed for the converse of Theorem 3.2 through
  `hardyNormPow_divDiff`): explicit power series `P_n = a_{n+d-1} ∑_{α∈T_n} mkPiAlgebraFin ∘ proj_{s_α}`,
  `‖P_n‖ ≤ binom(n+d-1,n)|a_{n+d-1}|`, radius `≥ 1`; `analyticOnNhd_divDiff₂` follows via
  `divDiff_fin_two`.
* Diagonal: apply `Complex.hasSum_taylorSeries_on_ball` to `iteratedDeriv (d-1) a`.
* `d = 2` via partial fractions is awkward (the contour radius depends on `z`); keep the series route.

## Exact Lean declarations

<!-- lean-source: RudinDiag/DividedDifference.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Divided differences

Properties of `a[z₁,…,z_d]` (`eq:dd`): agreement with `(a(z₁)-a(z₂))/(z₁-z₂)` for `d = 2`,
the diagonal value `a^{(d-1)}/(d-1)!`, the divided differences of monomials
(complete homogeneous symmetric polynomials), analyticity of `a[z₁,z₂]` on the bidisc, and
`D* a' = a[z₁,z₂]`.

Blueprint: `blueprint/modules/08-divided-differences.md`.
-/

noncomputable section

open Complex Set Filter Topology Metric
open scoped BigOperators Nat

namespace RudinDiag

/-- The complete homogeneous symmetric polynomial `h_n(z) = ∑_{|α| = n} z^α`. -/
def completeHom {d : ℕ} (n : ℕ) (z : Fin d → ℂ) : ℂ :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple d n, ∏ j, z j ^ α j

/-- Stars and bars: `#{α ∈ ℕ^d : |α| = n} = binom(n+d-1, n)`. -/
theorem card_antidiagonalTuple (d n : ℕ) :
    (Finset.Nat.antidiagonalTuple d n).card = (n + d - 1).choose n := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin d))) n
  rw [Finset.finsuppAntidiag, Finset.card_map, Finset.card_attach,
    Finset.piAntidiag_univ_fin_eq_antidiagonalTuple] at h
  rw [h, Finset.card_univ, Fintype.card_fin, add_comm]

/-- The recursion `h_n(z₀, z') = ∑_{k ≤ n} z₀^k h_{n-k}(z')`. -/
theorem completeHom_cons {d : ℕ} (n : ℕ) (z₀ : ℂ) (z : Fin d → ℂ) :
    completeHom n (Fin.cons z₀ z : Fin (d + 1) → ℂ) =
      ∑ k ∈ Finset.range (n + 1), z₀ ^ k * completeHom (n - k) z := by
  sorry

/-- `h_n(w,…,w) = binom(n+d-1, n) wⁿ`. -/
theorem completeHom_const {d : ℕ} (n : ℕ) (w : ℂ) :
    completeHom n (fun _ : Fin d => w) = ((n + d - 1).choose n : ℂ) * w ^ n := by
  sorry

/-- The expansion `a[z] = ∑ₙ a_{n+d-1} hₙ(z)`, where `a_m = a^{(m)}(0)/m!` are the Taylor
coefficients of `a` at `0`. -/
theorem hasSum_divDiff {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => iteratedDeriv (n + d - 1) a 0 / ((n + d - 1)! : ℂ) * completeHom n z)
      (divDiff a z) := by
  sorry

/-- The expansion for an arbitrary power series of `a` at `0` with radius `≥ 1`. -/
theorem hasSum_divDiff_of_hasFPowerSeriesOnBall {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ}
    {P : FormalMultilinearSeries ℂ ℂ ℂ} (ha : HasFPowerSeriesOnBall a P 0 1)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => P.coeff (n + d - 1) * completeHom n z) (divDiff a z) := by
  sorry

/-- `a[z₁,…,z_d]` is holomorphic on the polydisc (paper, l. 253). -/
theorem analyticOnNhd_divDiff {d : ℕ} {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff (d := d) a) (polydisc d) := by
  sorry

/-- For `d = 2` the contour definition agrees with the difference quotient. -/
theorem divDiff_fin_two {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : Fin 2 → ℂ}
    (hz : z ∈ polydisc 2) : divDiff a z = divDiff₂ a (z 0, z 1) := by
  sorry

/-- `a[w,…,w] = a^{(d-1)}(w)/(d-1)!`. -/
theorem divDiff_diag {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {w : ℂ} (hw : w ∈ unitDisc) :
    divDiff a (fun _ : Fin d => w) = iteratedDeriv (d - 1) a w / ((d - 1)! : ℂ) := by
  sorry

/-- The divided difference of the monomial `w^{n+d-1}` is `h_n`. -/
theorem divDiff_monomial {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    divDiff (fun w => w ^ (n + d - 1)) z = completeHom n z := by
  sorry

/-- Divided differences are symmetric. -/
theorem divDiff_perm {d : ℕ} (a : ℂ → ℂ) (σ : Equiv.Perm (Fin d)) (z : Fin d → ℂ) :
    divDiff a (z ∘ σ) = divDiff a z := by
  sorry

/-- `a[z₁,z₂]` is holomorphic on the bidisc. -/
theorem analyticOnNhd_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff₂ a) bidisc := by
  sorry

/-- `(z₁ - z₂) a[z₁,z₂] = a(z₁) - a(z₂)`. -/
theorem sub_mul_divDiff₂ (a : ℂ → ℂ) (z : ℂ × ℂ) :
    (z.1 - z.2) * divDiff₂ a z = a z.1 - a z.2 := by
  simpa [divDiff₂, smul_eq_mul] using sub_smul_dslope a z.2 z.1

theorem divDiff₂_diag (a : ℂ → ℂ) (w : ℂ) : divDiff₂ a (w, w) = deriv a w := by
  simp [divDiff₂]

/-- `D* a' = a[z₁,z₂]` on the bidisc (`eq:adjoint`). -/
theorem diagAdjoint_deriv {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : diagAdjoint (deriv a) z = divDiff₂ a z := by
  sorry

/-- `D D* g = g`. -/
theorem diagAdjoint_diag (g : ℂ → ℂ) (w : ℂ) : diagAdjoint g (w, w) = g w := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
