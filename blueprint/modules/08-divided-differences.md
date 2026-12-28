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
module

public import RudinDiag.Basic.Defs

/-!
# Divided differences

Properties of `a[z₁,…,z_d]` (`eq:dd`): agreement with `(a(z₁)-a(z₂))/(z₁-z₂)` for `d = 2`,
the diagonal value `a^{(d-1)}/(d-1)!`, the divided differences of monomials
(complete homogeneous symmetric polynomials), analyticity of `a[z₁,…,z_d]` on the polydisc and
of `a[z₁,z₂]` on the bidisc, and `D* a' = a[z₁,z₂]`.

Everything is derived from the expansion `a[z] = ∑ₙ a_{n+d-1} hₙ(z)` (`hasSum_divDiff`):
* the kernel `1/∏ⱼ(w - zⱼ) = ∑ₙ hₙ(z) w^{-(n+d)}` is expanded by induction on `d` with the
  recursion `completeHom_cons` and the Cauchy product of absolutely convergent series;
* it is integrated termwise against `a(w) dw/(2πi)` on `|w| = (1 + ‖z‖)/2` and the Cauchy
  coefficient formula (`cauchyPowerSeries`) identifies the coefficients;
* analyticity in `d` variables comes from an explicit `FormalMultilinearSeries`
  `Pₙ = a_{n+d-1} Hₙ` with `Hₙ(z,…,z) = hₙ(z)` and `‖Hₙ‖ ≤ binom(n+d-1,n)`, of radius `≥ 1`.

Blueprint: `blueprint/modules/08-divided-differences.md`.
-/

@[expose] public noncomputable section

open Complex Set Filter Topology Metric
open scoped BigOperators Nat NNReal ENNReal Real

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
  simp only [completeHom, Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun α _ => (⟨α 0, Fin.tail α⟩ : Σ _ : ℕ, Fin d → ℕ))
    (fun x _ => (Fin.cons x.1 x.2 : Fin (d + 1) → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hα
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨by omega, by simp only [Fin.tail]; omega⟩
  · rintro ⟨k, β⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hx
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro α _
    simp
  · rintro ⟨k, β⟩ _
    simp
  · intro α _
    rw [Fin.prod_univ_succ]
    simp [Fin.tail]

/-- `h_n(w,…,w) = binom(n+d-1, n) wⁿ`. -/
theorem completeHom_const {d : ℕ} (n : ℕ) (w : ℂ) :
    completeHom n (fun _ : Fin d => w) = ((n + d - 1).choose n : ℂ) * w ^ n := by
  unfold completeHom
  rw [Finset.sum_congr rfl fun α hα => by
    rw [Finset.prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.1 hα],
    Finset.sum_const, card_antidiagonalTuple, nsmul_eq_mul]

/-- `h_n` in zero variables. -/
private theorem completeHom_fin_zero (n : ℕ) (z : Fin 0 → ℂ) :
    completeHom n z = if n = 0 then 1 else 0 := by
  cases n <;> simp [completeHom]

/-- `h_n` in one variable. -/
private theorem completeHom_fin_one (n : ℕ) (z : Fin 1 → ℂ) : completeHom n z = z 0 ^ n := by
  simp [completeHom]

/-- `h_n(z₀, z₁) = ∑_{k ≤ n} z₀^k z₁^{n-k}`. -/
private theorem completeHom_fin_two (n : ℕ) (z : Fin 2 → ℂ) :
    completeHom n z = ∑ k ∈ Finset.range (n + 1), z 0 ^ k * z 1 ^ (n - k) := by
  rw [← Fin.cons_self_tail z, completeHom_cons]
  simp [completeHom_fin_one, Fin.tail]

/-- `(z₀ - z₁) h_n(z₀, z₁) = z₀^{n+1} - z₁^{n+1}`. -/
private theorem sub_mul_completeHom_fin_two (n : ℕ) (z : Fin 2 → ℂ) :
    (z 0 - z 1) * completeHom n z = z 0 ^ (n + 1) - z 1 ^ (n + 1) := by
  rw [completeHom_fin_two, mul_comm, ← geom_sum₂_mul]
  rfl

/-! ### The kernel expansion -/

/-- The geometric expansion `(w - z₀)⁻¹ = ∑ z₀^k w^{-(k+1)}`. -/
private theorem hasSum_inv_sub {z₀ w : ℂ} (h : ‖z₀‖ < ‖w‖) :
    HasSum (fun k => z₀ ^ k * w⁻¹ ^ (k + 1)) (w - z₀)⁻¹ ∧
      Summable (fun k => ‖z₀ ^ k * w⁻¹ ^ (k + 1)‖) := by
  have hw : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hξ : ‖z₀ * w⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 hw)]
    exact h
  have e : ∀ k : ℕ, z₀ ^ k * w⁻¹ ^ (k + 1) = (z₀ * w⁻¹) ^ k * w⁻¹ := fun k => by ring
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    have := (hasSum_geometric_of_norm_lt_one hξ).mul_right w⁻¹
    rwa [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one] at this
  · simp_rw [e, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hξ).mul_right _

/-- The kernel expansion `1/∏ⱼ (w - zⱼ) = ∑ₙ hₙ(z) w^{-(n+d)}` for `|zⱼ| < |w|`, with absolute
convergence. -/
private theorem hasSum_inv_prod_sub {d : ℕ} {z : Fin d → ℂ} {w : ℂ} (hz : ∀ j, ‖z j‖ < ‖w‖) :
    HasSum (fun n => completeHom n z * w⁻¹ ^ (n + d)) (∏ j, (w - z j))⁻¹ ∧
      Summable (fun n => ‖completeHom n z * w⁻¹ ^ (n + d)‖) := by
  induction d with
  | zero =>
    have e : (fun n => completeHom n z * w⁻¹ ^ (n + 0)) = fun n => if n = 0 then 1 else 0 := by
      funext n; rw [completeHom_fin_zero]; split_ifs with h <;> simp [h]
    rw [e]
    refine ⟨by simpa using hasSum_ite_eq 0 (1 : ℂ), ?_⟩
    exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      rw [Finset.mem_singleton] at hn; simp [completeHom_fin_zero, hn]
  | succ d ih =>
    obtain ⟨h1, h1'⟩ := ih (z := Fin.tail z) fun j => hz j.succ
    obtain ⟨h0, h0'⟩ := hasSum_inv_sub (hz 0)
    have key := hasSum_sum_range_mul_of_summable_norm h0' h1'
    rw [h0.tsum_eq, h1.tsum_eq] at key
    have e : ∀ n, ∑ k ∈ Finset.range (n + 1), z 0 ^ k * w⁻¹ ^ (k + 1) *
        (completeHom (n - k) (Fin.tail z) * w⁻¹ ^ (n - k + d)) =
        completeHom n z * w⁻¹ ^ (n + (d + 1)) := fun n => by
      conv_rhs => rw [← Fin.cons_self_tail z, completeHom_cons, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [show n + (d + 1) = (k + 1) + (n - k + d) by omega, pow_add]
      ring
    have hprod : (∏ j, (w - z j))⁻¹ = (w - z 0)⁻¹ * (∏ j, (w - Fin.tail z j))⁻¹ := by
      rw [Fin.prod_univ_succ, mul_inv]
      rfl
    simp_rw [e] at key
    refine ⟨hprod ▸ key, ?_⟩
    have := summable_norm_sum_mul_range_of_summable_norm h0' h1'
    simpa only [e] using this

/-! ### Cauchy coefficients and termwise integration -/

/-- The Cauchy coefficient formula `(2πi)⁻¹ ∮_{|w|=ρ} a(w) w^{-(k+1)} dw = a^{(k)}(0)/k!`. -/
private theorem two_pi_I_inv_smul_circleIntegral {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    (2 * π * I)⁻¹ • ∮ w in C(0, ρ), a w * w⁻¹ ^ (k + 1) = iteratedDeriv k a 0 / (k ! : ℂ) := by
  lift ρ to ℝ≥0 using hρ0.le
  have hd : DifferentiableOn ℂ a (closedBall 0 ρ) :=
    ha.differentiableOn.mono (closedBall_subset_ball (by exact_mod_cast hρ1))
  have hP := hd.hasFPowerSeriesOnBall (by exact_mod_cast hρ0)
  have h := hP.factorial_smul (1 : ℂ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv, cauchyPowerSeries_apply] at h
  rw [eq_div_iff (by exact_mod_cast k.factorial_ne_zero), ← h, nsmul_eq_mul, mul_comm]
  congr 2
  refine circleIntegral.integral_congr (NNReal.coe_nonneg _) fun w _ => ?_
  simp only [sub_zero, smul_eq_mul, one_div, inv_pow, pow_succ]
  ring

/-- Termwise integration of the kernel expansion over the circle `|w| = (1 + ‖z‖)/2`. -/
private theorem hasSum_circleIntegral_completeHom {d : ℕ} {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => completeHom n z * ∮ w in C(0, (1 + ‖z‖) / 2), a w * w⁻¹ ^ (n + d))
      (∮ w in C(0, (1 + ‖z‖) / 2), a w / ∏ j, (w - z j)) := by
  set ρ : ℝ := (1 + ‖z‖) / 2 with hρ
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hρ0 : 0 < ρ := by positivity
  have hzρ : ∀ j, ‖z j‖ < ρ := fun j => (norm_le_pi_norm z j).trans_lt (by linarith)
  have hρ1 : ρ < 1 := by linarith
  have hsph : sphere (0 : ℂ) ρ ⊆ unitDisc := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw; simpa [hw] using hρ1
  have hac : ContinuousOn a (sphere 0 ρ) := ha.continuousOn.mono hsph
  have hai : CircleIntegrable a 0 ρ := hac.circleIntegrable hρ0.le
  obtain ⟨-, hK⟩ := hasSum_inv_prod_sub (w := (ρ : ℂ)) (z := z)
    (by simpa [abs_of_pos hρ0] using hzρ)
  have e : (fun n => completeHom n z * ∮ w in C(0, ρ), a w * w⁻¹ ^ (n + d)) =
      fun n => ∮ w in C(0, ρ), completeHom n z * (a w * w⁻¹ ^ (n + d)) := by
    funext n
    rw [← smul_eq_mul, ← circleIntegral.integral_smul]
    simp only [smul_eq_mul]
  rw [e]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n θ => ρ * ‖a (circleMap 0 ρ θ)‖ * ‖completeHom n z * (ρ : ℂ)⁻¹ ^ (n + d)‖)
    (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · have hc : Continuous fun θ => a (circleMap 0 ρ θ) :=
      hac.comp_continuous (continuous_circleMap 0 ρ) fun θ => circleMap_mem_sphere 0 hρ0.le θ
    have hinv : Continuous fun θ => (circleMap 0 ρ θ)⁻¹ :=
      (continuous_circleMap 0 ρ).inv₀ fun θ => circleMap_ne_center hρ0.ne'
    simp only [deriv_circleMap]
    exact (((continuous_circleMap 0 ρ).mul continuous_const).smul
      (continuous_const.mul (hc.mul (hinv.pow _)))).aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ => le_of_eq ?_
    have hw : ‖circleMap 0 ρ θ‖ = ρ := by simp [abs_of_pos hρ0]
    simp only [deriv_circleMap, norm_smul, norm_mul, norm_I, mul_one, hw, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    ring
  · exact Eventually.of_forall fun _ _ => hK.mul_left _
  · simp_rw [tsum_mul_left]
    exact (hai.norm.const_mul ρ).mul_const _
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    have hw : ‖circleMap 0 ρ θ‖ = ρ := by simp [abs_of_pos hρ0]
    obtain ⟨h, -⟩ := hasSum_inv_prod_sub (w := circleMap 0 ρ θ) (z := z) (by rw [hw]; exact hzρ)
    have h2 := h.mul_left (a (circleMap 0 ρ θ))
    rw [← div_eq_mul_inv] at h2
    exact h2.congr_fun fun n => by ring

/-- The expansion `a[z] = ∑ₙ a_{n+d-1} hₙ(z)`, where `a_m = a^{(m)}(0)/m!` are the Taylor
coefficients of `a` at `0`. -/
theorem hasSum_divDiff {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => iteratedDeriv (n + d - 1) a 0 / ((n + d - 1)! : ℂ) * completeHom n z)
      (divDiff a z) := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have h := (hasSum_circleIntegral_completeHom ha hz).const_smul (2 * π * I)⁻¹
  refine h.congr_fun fun n => ?_
  have e := two_pi_I_inv_smul_circleIntegral ha (ρ := (1 + ‖z‖) / 2) (by positivity)
    (by linarith) (n + d - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n + d)] at e
  rw [← e]
  simp only [smul_eq_mul]
  ring

/-- The coefficients of a power series of `a` at `0` are the Taylor coefficients. -/
private theorem coeff_eq_iteratedDeriv_div {a : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ}
    {r : ℝ≥0∞} (ha : HasFPowerSeriesOnBall a P 0 r) (k : ℕ) :
    P.coeff k = iteratedDeriv k a 0 / (k ! : ℂ) := by
  have h := ha.factorial_smul (1 : ℂ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h
  rw [eq_div_iff (by exact_mod_cast k.factorial_ne_zero), ← h, nsmul_eq_mul, mul_comm]
  rfl

/-- The expansion for an arbitrary power series of `a` at `0` with radius `≥ 1`. -/
theorem hasSum_divDiff_of_hasFPowerSeriesOnBall {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ}
    {P : FormalMultilinearSeries ℂ ℂ ℂ} (ha : HasFPowerSeriesOnBall a P 0 1)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun n => P.coeff (n + d - 1) * completeHom n z) (divDiff a z) := by
  have ha' : AnalyticOnNhd ℂ a unitDisc := fun x hx =>
    ha.analyticAt_of_mem (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hx)
  refine (hasSum_divDiff hd ha' hz).congr_fun fun n => ?_
  rw [coeff_eq_iteratedDeriv_div ha]

/-! ### Analyticity in `d` variables -/

/-- The multilinear monomial `(v₁,…,vₙ) ↦ ∏ₗ (vₗ)_{s(l)}`. -/
private def monomialML {d n : ℕ} (s : Fin n → Fin d) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    fun l => ContinuousLinearMap.proj (s l)

private theorem monomialML_apply {d n : ℕ} (s : Fin n → Fin d) (v : Fin n → Fin d → ℂ) :
    monomialML s v = ∏ l, v l (s l) := by
  simp [monomialML]

private theorem norm_monomialML_le {d n : ℕ} (s : Fin n → Fin d) : ‖monomialML s‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [monomialML_apply, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => norm_le_pi_norm (v l) (s l)

/-- Every multi-index `α` with `|α| = n` is the counting function of some `s : Fin n → Fin d`. -/
private theorem exists_tuple_of_mem_antidiagonalTuple {d n : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ Finset.Nat.antidiagonalTuple d n) :
    ∃ s : Fin n → Fin d, ∀ z : Fin d → ℂ, ∏ l, z (s l) = ∏ j, z j ^ α j := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hα
  subst hα
  refine ⟨fun l => (finSigmaFinEquiv.symm l).1, fun z => ?_⟩
  rw [← Fintype.prod_equiv finSigmaFinEquiv (fun x => z x.1) _ fun x => by simp,
    Fintype.prod_sigma]
  simp

/-- A multilinear map `H_n` on `(ℂ^d)^n` with `H_n(z,…,z) = h_n(z)` and `‖H_n‖ ≤ binom(n+d-1,n)`. -/
private def completeHomML (d n : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ :=
  ∑ α ∈ (Finset.Nat.antidiagonalTuple d n).attach,
    monomialML (Classical.choose (exists_tuple_of_mem_antidiagonalTuple α.property))

private theorem completeHomML_apply_diag (d n : ℕ) (z : Fin d → ℂ) :
    completeHomML d n (fun _ => z) = completeHom n z := by
  rw [completeHomML, sum_apply]
  conv_rhs => rw [completeHom, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [monomialML_apply]
  exact Classical.choose_spec (exists_tuple_of_mem_antidiagonalTuple α.property) z

private theorem norm_completeHomML_le (d n : ℕ) : ‖completeHomML d n‖ ≤ (n + d - 1).choose n := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun α _ => norm_monomialML_le _).trans ?_
  simp [card_antidiagonalTuple]

/-- The power series of `a[·]` at `0`: `Pₙ = a_{n+d-1} Hₙ`. -/
private def divDiffSeries (d : ℕ) (a : ℂ → ℂ) : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ :=
  fun n => (iteratedDeriv (n + d - 1) a 0 / ((n + d - 1)! : ℂ)) • completeHomML d n

/-- Cauchy estimates for the Taylor coefficients of `a` at `0`. -/
private theorem norm_iteratedDeriv_div_le {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ‖iteratedDeriv k a 0 / (k ! : ℂ)‖ ≤
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a (circleMap 0 ρ θ)‖) * ρ⁻¹ ^ k := by
  lift ρ to ℝ≥0 using hρ0.le
  have hd : DifferentiableOn ℂ a (closedBall 0 ρ) :=
    ha.differentiableOn.mono (closedBall_subset_ball (by exact_mod_cast hρ1))
  have hP := hd.hasFPowerSeriesOnBall (by exact_mod_cast hρ0)
  rw [← coeff_eq_iteratedDeriv_div hP, ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have := norm_cauchyPowerSeries_le a 0 ρ k
  rwa [abs_of_pos hρ0] at this

/-- The series `divDiffSeries d a` has radius `≥ 1`, by Cauchy estimates for `a` and the
kernel expansion at `z = (r,…,r)`, `w = ρ`. -/
private theorem le_radius_divDiffSeries {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) : 1 ≤ (divDiffSeries d a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  set ρ : ℝ := (1 + r) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hrρ : (r : ℝ) < ρ := by linarith
  set M := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a (circleMap 0 ρ θ)‖
  obtain ⟨-, hK⟩ := hasSum_inv_prod_sub (w := (ρ : ℂ)) (z := fun _ : Fin d => ((r : ℝ) : ℂ))
    (fun _ => by simpa [abs_of_pos hρ0] using hrρ)
  refine (divDiffSeries d a).le_radius_of_summable ((hK.mul_left (M * ρ)).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_)
  have hc := norm_iteratedDeriv_div_le ha hρ0 hρ1 (n + d - 1)
  have hM : 0 ≤ M := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by positivity) fun θ _ => norm_nonneg _)
  have hRHS : ‖completeHom n (fun _ : Fin d => ((r : ℝ) : ℂ)) * (ρ : ℂ)⁻¹ ^ (n + d)‖ =
      ((n + d - 1).choose n : ℝ) * (r : ℝ) ^ n * ρ⁻¹ ^ (n + d) := by
    rw [completeHom_const, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_real,
      Complex.norm_real, Complex.norm_natCast, NNReal.norm_eq, Real.norm_of_nonneg hρ0.le]
  rw [hRHS]
  have hP : ‖divDiffSeries d a n‖ ≤ M * ρ⁻¹ ^ (n + d - 1) * ((n + d - 1).choose n) := by
    rw [divDiffSeries, norm_smul]
    exact mul_le_mul hc (norm_completeHomML_le d n) (norm_nonneg _) (by positivity)
  have hpow : ρ⁻¹ ^ (n + d - 1) = ρ * ρ⁻¹ ^ (n + d) := by
    rw [show n + d = (n + d - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
    field_simp
  calc ‖divDiffSeries d a n‖ * r ^ n
      ≤ M * ρ⁻¹ ^ (n + d - 1) * ((n + d - 1).choose n) * r ^ n :=
        mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [hpow]; ring

/-- `a[·]` has the power series `divDiffSeries d a` on the unit polydisc. -/
private theorem hasFPowerSeriesOnBall_divDiff {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) :
    HasFPowerSeriesOnBall (divDiff (d := d) a) (divDiffSeries d a) 0 1 := by
  refine ⟨le_radius_divDiffSeries hd ha, zero_lt_one, fun {y} hy => ?_⟩
  have hy' : y ∈ polydisc d := by simpa [← ENNReal.coe_one, Metric.eball_coe] using hy
  rw [zero_add]
  refine (hasSum_divDiff hd ha hy').congr_fun fun n => ?_
  simp [divDiffSeries, completeHomML_apply_diag]

/-- `a[z₁,…,z_d]` is holomorphic on the polydisc (paper, l. 253). -/
theorem analyticOnNhd_divDiff {d : ℕ} {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff (d := d) a) (polydisc d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro z _
    have : divDiff (d := 0) a = fun _ => divDiff a z :=
      funext fun y => by rw [Subsingleton.elim y z]
    rw [this]
    exact analyticAt_const
  · intro z hz
    exact (hasFPowerSeriesOnBall_divDiff hd ha).analyticAt_of_mem
      (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz)

/-- Iterated derivatives of iterated derivatives. -/
private theorem iteratedDeriv_iteratedDeriv (m k : ℕ) (a : ℂ → ℂ) :
    iteratedDeriv m (iteratedDeriv k a) = iteratedDeriv (m + k) a := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- The diagonal value, proved here so that it is available for `divDiff_fin_two`. -/
private theorem divDiff_const {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {w : ℂ} (hw : w ∈ unitDisc) :
    divDiff a (fun _ : Fin d => w) = iteratedDeriv (d - 1) a w / ((d - 1)! : ℂ) := by
  have hz : (fun _ : Fin d => w) ∈ polydisc d := by
    have : ‖w‖ < 1 := by simpa using hw
    exact mem_ball_zero_iff.2 ((pi_norm_lt_iff zero_lt_one).2 fun _ => this)
  have hb : DifferentiableOn ℂ (iteratedDeriv (d - 1) a) unitDisc := by
    rw [iteratedDeriv_eq_iterate]
    exact (ha.iterated_deriv (d - 1)).differentiableOn
  have hT := (hasSum_taylorSeries_on_ball hb hw).div_const ((d - 1)! : ℂ)
  refine (hasSum_divDiff hd ha hz).unique (hT.congr_fun fun n => ?_)
  rw [completeHom_const, iteratedDeriv_iteratedDeriv, sub_zero, smul_eq_mul, smul_eq_mul,
    show n + (d - 1) = n + d - 1 by omega]
  have hc : ((n + d - 1).choose n : ℂ) * (n ! : ℂ) * ((d - 1)! : ℂ) = ((n + d - 1)! : ℂ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + d - 1 by omega)
    rw [show n + d - 1 - n = d - 1 by omega] at this
    exact_mod_cast this
  have h1 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((d - 1)! : ℂ) ≠ 0 := by exact_mod_cast (d - 1).factorial_ne_zero
  have h3 : ((n + d - 1).choose n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n ≤ n + d - 1 by omega)).ne'
  rw [← hc]
  field_simp

/-- For `d = 2` the contour definition agrees with the difference quotient. -/
theorem divDiff_fin_two {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : Fin 2 → ℂ}
    (hz : z ∈ polydisc 2) : divDiff a z = divDiff₂ a (z 0, z 1) := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  by_cases h01 : z 0 = z 1
  · have hzc : z = fun _ => z 0 := by
      funext j
      fin_cases j
      · rfl
      · exact h01.symm
    have hw : z 0 ∈ unitDisc := by simpa using (norm_le_pi_norm z 0).trans_lt hz1
    rw [hzc, divDiff_const (by norm_num) ha hw]
    simp [divDiff₂]
  · -- Taylor coefficients `c m` of `a` at `0` and the shifted Taylor series
    set c : ℕ → ℂ := fun m => iteratedDeriv m a 0 / (m ! : ℂ) with hc
    have hT : ∀ x ∈ unitDisc, HasSum (fun n => c (n + 1) * x ^ (n + 1)) (a x - c 0) := by
      intro x hx
      have h := hasSum_taylorSeries_on_ball ha.differentiableOn hx
      have h' : HasSum (fun m => c m * x ^ m) (a x) := h.congr_fun fun m => by
        simp only [hc, sub_zero, smul_eq_mul]
        ring
      have := (hasSum_nat_add_iff' 1).2 h'
      simpa using this
    have hw0 : z 0 ∈ unitDisc := by simpa using (norm_le_pi_norm z 0).trans_lt hz1
    have hw1 : z 1 ∈ unitDisc := by simpa using (norm_le_pi_norm z 1).trans_lt hz1
    have hD := (hasSum_divDiff (by norm_num) ha hz).mul_left (z 0 - z 1)
    have hS := (hT _ hw0).sub (hT _ hw1)
    rw [sub_sub_sub_cancel_right] at hS
    have key : (z 0 - z 1) * divDiff a z = a (z 0) - a (z 1) := by
      refine hD.unique (hS.congr_fun fun n => ?_)
      simp only [show n + 2 - 1 = n + 1 by omega]
      rw [mul_left_comm, sub_mul_completeHom_fin_two]
      ring
    have hne : z 0 - z 1 ≠ 0 := sub_ne_zero.2 h01
    simp only [divDiff₂]
    rw [dslope_of_ne _ h01, slope_def_field, ← key]
    field_simp

/-- `a[w,…,w] = a^{(d-1)}(w)/(d-1)!`. -/
theorem divDiff_diag {d : ℕ} (hd : 1 ≤ d) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {w : ℂ} (hw : w ∈ unitDisc) :
    divDiff a (fun _ : Fin d => w) = iteratedDeriv (d - 1) a w / ((d - 1)! : ℂ) :=
  divDiff_const hd ha hw

/-- The divided difference of the monomial `w^{n+d-1}` is `h_n`. -/
theorem divDiff_monomial {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    divDiff (fun w => w ^ (n + d - 1)) z = completeHom n z := by
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (n + d - 1)) unitDisc := fun x _ =>
    analyticAt_id.pow _
  refine (hasSum_divDiff hd ha hz).unique ?_
  convert hasSum_ite_eq n (completeHom n z) using 1
  funext m
  rw [iteratedDeriv_fun_pow_zero]
  by_cases hm : m = n
  · subst hm
    simp [(Nat.factorial_pos _).ne']
  · simp [hm, show m + d - 1 ≠ n + d - 1 by omega]

/-- Divided differences are symmetric. -/
theorem divDiff_perm {d : ℕ} (a : ℂ → ℂ) (σ : Equiv.Perm (Fin d)) (z : Fin d → ℂ) :
    divDiff a (z ∘ σ) = divDiff a z := by
  have hn : ‖z ∘ σ‖ = ‖z‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm z (σ j)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      simpa using norm_le_pi_norm (z ∘ σ) (σ.symm j)
  have hp : ∀ w : ℂ, ∏ j, (w - (z ∘ σ) j) = ∏ j, (w - z j) := fun w =>
    Equiv.prod_comp σ (fun j => w - z j)
  simp only [divDiff, hn, hp]

/-- `a[z₁,z₂]` is holomorphic on the bidisc. -/
theorem analyticOnNhd_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    AnalyticOnNhd ℂ (divDiff₂ a) bidisc := by
  intro z hz
  set L : ℂ × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm.toContinuousLinearMap with hL
  have hL0 : ∀ w, L w 0 = w.1 := fun w => rfl
  have hL1 : ∀ w, L w 1 = w.2 := fun w => rfl
  have hLmem : ∀ w ∈ bidisc, L w ∈ polydisc 2 := by
    intro w hw
    have hw' : ‖w.1‖ < 1 ∧ ‖w.2‖ < 1 := by
      have : ‖w‖ < 1 := by simpa using hw
      exact ⟨(norm_fst_le w).trans_lt this, (norm_snd_le w).trans_lt this⟩
    refine mem_ball_zero_iff.2 ((pi_norm_lt_iff zero_lt_one).2 fun j => ?_)
    fin_cases j
    · simpa [hL0] using hw'.1
    · simpa [hL1] using hw'.2
  have hA : AnalyticAt ℂ (divDiff a ∘ L) z :=
    (analyticOnNhd_divDiff ha (L z) (hLmem z hz)).comp (L.analyticAt z)
  refine hA.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [Function.comp_apply, divDiff_fin_two ha (hLmem w hw), hL0, hL1]

/-- `(z₁ - z₂) a[z₁,z₂] = a(z₁) - a(z₂)`. -/
theorem sub_mul_divDiff₂ (a : ℂ → ℂ) (z : ℂ × ℂ) :
    (z.1 - z.2) * divDiff₂ a z = a z.1 - a z.2 := by
  simpa [divDiff₂, smul_eq_mul] using sub_smul_dslope a z.2 z.1

theorem divDiff₂_diag (a : ℂ → ℂ) (w : ℂ) : divDiff₂ a (w, w) = deriv a w := by
  simp [divDiff₂]

/-- `D* a' = a[z₁,z₂]` on the bidisc (`eq:adjoint`). -/
theorem diagAdjoint_deriv {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : diagAdjoint (deriv a) z = divDiff₂ a z := by
  have hz' : ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 := by
    have : ‖z‖ < 1 := by simpa using hz
    exact ⟨(norm_fst_le z).trans_lt this, (norm_snd_le z).trans_lt this⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℂ, γ = fun t : ℝ => (1 - (t : ℂ)) * z.1 + t * z.2 :=
    ⟨_, rfl⟩
  have hγD : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ unitDisc := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : ‖γ t‖ ≤ (1 - t) * ‖z.1‖ + t * ‖z.2‖ := by
      rw [hγ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
        Real.norm_of_nonneg ht.1]
    have h2 : (1 - t) * ‖z.1‖ + t * ‖z.2‖ < 1 := by
      calc (1 - t) * ‖z.1‖ + t * ‖z.2‖
          ≤ (1 - t) * max ‖z.1‖ ‖z.2‖ + t * max ‖z.1‖ ‖z.2‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
        _ = max ‖z.1‖ ‖z.2‖ := by ring
        _ < 1 := max_lt hz'.1 hz'.2
    simpa using h1.trans_lt h2
  have hda : AnalyticOnNhd ℂ (deriv a) unitDisc := ha.deriv_of_isOpen isOpen_ball
  have hγc : Continuous γ := by rw [hγ]; fun_prop
  have hint : IntervalIntegrable (fun t => deriv a (γ t)) MeasureTheory.volume 0 1 :=
    (hda.continuousOn.comp hγc.continuousOn fun t ht => hγD t ht).intervalIntegrable
  have hdiag : diagAdjoint (deriv a) z = ∫ t in (0 : ℝ)..1, deriv a (γ t) := by
    simp only [diagAdjoint, hγ]
  rw [hdiag]
  by_cases h : z.1 = z.2
  · have hc : ∀ t, γ t = z.1 := fun t => by rw [hγ, ← h]; ring
    simp only [hc, intervalIntegral.integral_const, sub_zero, one_smul, divDiff₂, h,
      dslope_same]
  · have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => a (γ t)) (deriv a (γ t) * (z.2 - z.1)) t := by
      intro t ht
      have hγ' : HasDerivAt γ (z.2 - z.1) t := by
        have H := ((hasDerivAt_id t).ofReal_comp.mul_const (z.2 - z.1)).const_add z.1
        have e : γ = fun y : ℝ => z.1 + ((id y : ℝ) : ℂ) * (z.2 - z.1) := by
          rw [hγ]
          funext y
          simp only [id]
          ring
        rw [e]
        simpa using H
      exact (ha (γ t) (hγD t ht)).differentiableAt.hasDerivAt.comp t hγ'
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint.mul_const _)
    rw [intervalIntegral.integral_mul_const] at hF
    have hne : z.2 - z.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have e0 : γ 0 = z.1 := by simp [hγ]
    have e1 : γ 1 = z.2 := by simp [hγ]
    rw [e0, e1] at hF
    rw [divDiff₂, dslope_of_ne _ h, slope_def_field, ← neg_sub (a z.2), ← neg_sub z.2,
      neg_div_neg_eq, ← hF]
    field_simp

/-- `D D* g = g`. -/
theorem diagAdjoint_diag (g : ℂ → ℂ) (w : ℂ) : diagAdjoint g (w, w) = g w := by
  simp [diagAdjoint, ← add_mul]

end RudinDiag
```
<!-- /lean-source -->
