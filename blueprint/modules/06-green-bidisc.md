# 06 — The defect formulas on the bidisc (Lemmas 1.2 and 3.4)

**Lean module:** `RudinDiag.GreenBidisc`.

**Source:** Lemma 1.2 and its proof (§2); Lemma 3.4 ("Following the proof of Lemma 1.2 …
We omit the details") together with the two "new ingredients" listed after it.

**Depends on:** `GreenDisc` (`green_boundary_chain`, `green_representation`, `greenFn_*`,
`integral_poisson`), `Operators` (`Wk`, `Wk_eq_paper`, `Wk_two_eq`, `Wk_diag`,
`sixteen_Qop_eq_lap₂_Wk`), `Basic.Measures` (Fubini/Tonelli, probability measures).
**Used by:** `Defect`.

## 1. Statements

For $k\ge2$, $u$ of class $C^4$ on $\{\|z\|_\infty<R\}$ for some $R>1$, with $\nu_1=m$, $\nu_k=\mu_k$:
$$\int_{\mathbb T}\int u(w,\zeta)\,d\nu_{k-1}(w)\,dm(\zeta)=\int_{\mathbb D}Du\,d\mu_k-\frac{2}{(k-1)^2}\int_{\mathbb D}\int_{\mathbb D}G(z_1,z_2)\,\mathcal Q_ku(z)\,d\mu(z_2)\,d\mu_k(z_1).$$

| Lean | Statement | Uses |
| --- | --- | --- |
| `green_bidisc_chain` | uniform formula, $k\ge2$ | §2 |
| `green_bidisc` | **Lemma 1.2** ($k=2$, product measures) | `green_bidisc_chain`, Fubini |
| `green_bidisc_weighted` | **Lemma 3.4** ($k\ge3$) | `green_bidisc_chain`, `chainMeasure_of_two_le` |

## 2. Proof of `green_bidisc_chain`

Write $\delta=z_1-z_2$ and $W=W_ku$ (module 03). Since $u$ is $C^4$ on a neighbourhood of the
compact closed bidisc, $u$, its Wirtinger derivatives up to order 4, $W$ and $\mathcal Q_ku$ are
continuous and bounded on $\overline{\mathbb D}^2$.

**Step 1 (boundary variable $\zeta_2$ frozen; first application of Green).** Fix $\zeta_2\in\mathbb T$.
The slice $\varphi=u(\cdot,\zeta_2)$ is $C^2$ on $|v|<R$. By `green_boundary_chain`,
$$\int u(w,\zeta_2)\,d\nu_{k-1}(w)=\frac{1}{4(k-1)}\int_{\mathbb D}P(z_1,\zeta_2)^{k-1}\,\Delta_{z_1}\big(|z_1-\zeta_2|^{2k-2}u(z_1,\zeta_2)\big)\,d\mu(z_1).$$

**Step 2 (change of weight).** For $z_1\in\mathbb D$ we have $z_1\ne\zeta_2$, so by `Wk_eq_paper`
(or `Wk_two_eq` if $k=2$)
$\Delta_{z_1}\big(|z_1-\zeta_2|^{2k-2}u(z_1,\zeta_2)\big)=|z_1-\zeta_2|^{2k-4}\,W(z_1,\zeta_2)$. Moreover
$$P(z_1,\zeta_2)^{k-1}|z_1-\zeta_2|^{2k-4}=P(z_1,\zeta_2)(1-|z_1|^2)^{k-2}=\frac{P(z_1,\zeta_2)\,w_k(z_1)}{k-1},$$
$w_k=(k-1)(1-|z_1|^2)^{k-2}$ the density of $\mu_k$. This is the paper's identity
$(k-1)P^{k-1}d\mu=P|z_1-\zeta_2|^{4-2k}d\mu_k$. Hence
$$\int u(w,\zeta_2)\,d\nu_{k-1}(w)=\frac{1}{4(k-1)^2}\int_{\mathbb D}P(z_1,\zeta_2)\,W(z_1,\zeta_2)\,d\mu_k(z_1).$$

**Step 3 (Fubini).** $|P\,W|\le\|W\|_\infty P$ and $\iint P(z_1,\zeta_2)\,dm(\zeta_2)\,d\mu_k(z_1)=1$
(`integral_poisson`), so the integrand is integrable for $m\otimes\mu_k$ and
$$\int_{\mathbb T}\int u(w,\zeta)\,d\nu_{k-1}\,dm(\zeta)=\frac{1}{4(k-1)^2}\int_{\mathbb D}\Big(\int_{\mathbb T}P(z_1,\zeta_2)W(z_1,\zeta_2)\,dm(\zeta_2)\Big)d\mu_k(z_1).$$

**Step 4 (second application of Green, in $z_2$ at the point $z_1$).** Fix $z_1\in\mathbb D$. The
slice $\psi=W(z_1,\cdot)$ is $C^2$ on $|z_2|<R$ (it involves derivatives of $u$ of order $\le2$).
By `green_representation` at $w=z_1$, `Wk_diag` and `sixteen_Qop_eq_lap₂_Wk`
($\Delta\psi(z_2)=$ `lap₂ (Wk k u) (z₁,z₂)` $=16\,\mathcal Q_ku(z_1,z_2)$),
$$\int_{\mathbb T}P(z_1,\zeta_2)W(z_1,\zeta_2)\,dm(\zeta_2)=4(k-1)^2u(z_1,z_1)-8\int_{\mathbb D}G(z_1,z_2)\,\mathcal Q_ku(z_1,z_2)\,d\mu(z_2).$$

**Step 5 (combine).** Both terms on the right are $\mu_k$-integrable in $z_1$
($u$ bounded; $|G\,\mathcal Q_ku|\le\|\mathcal Q_ku\|_\infty|G|$ and `integrable_greenFn_prod`,
$\mu_k\le(k-1)\mu$), so Step 3 gives
$$\frac{1}{4(k-1)^2}\int_{\mathbb D}\Big(4(k-1)^2Du(z_1)-8\int G\,\mathcal Q_ku\,d\mu(z_2)\Big)d\mu_k(z_1)
=\int Du\,d\mu_k-\frac{2}{(k-1)^2}\iint G\,\mathcal Q_ku\,d\mu(z_2)\,d\mu_k(z_1).$$

**Specializations.** For $k=2$: $\nu_1=m$, $\mu_2=\mu$, `weightConst 2 = 1`,
$2/(2-1)^2=2$, and the iterated integrals are the product-measure integrals by Fubini
($u$ is bounded continuous on $\mathbb T^2$; $G\,\mathcal Qu\in L^1(\mu\otimes\mu)$). For $k\ge3$,
$\nu_{k-1}=\mu_{k-1}$.

## 3. Remarks

* The paper's proof of Lemma 1.2 writes $16\mathcal Qu=\Delta_1\Delta_2U$ with $U=|\delta|^2u$ and uses the
  formula for $\Delta_1U$; this is `Wk_two_eq`. The uniform proof above with $W_k$ treats
  Lemmas 1.2 and 3.4 simultaneously and supplies the details omitted for Lemma 3.4.
* Lemma 3.4 is stated in the paper only for $k\ge3$; for $k=2$ the same formula is Lemma 1.2
  once $\mu_1$ is interpreted as $m$ (our $\nu_1$).

## 4. Revisions after review (reviews/blueprint-review-05-06-green.md)

* Step 2 should use `lap₁_normPow_mul_eq` (natural exponents, valid everywhere) rather than the
  `zpow` form `Wk_eq_paper`.
* Measurability: `u`, `W_k u`, `𝒬_k u` are defined via `fderiv` of slices; use
  `ContinuousOn.aestronglyMeasurable` on `ball 0 R` (all measures live on the closed bidisc), and
  `AEStronglyMeasurable.integral_prod_right'`; change of weight by
  `integral_withDensity_eq_integral_smul`. Finite-measure instances now exist for `μ_k`.
* `green_bidisc`: `integral_prod` puts the first coordinate outside, the chain form has `ζ` (second
  coordinate) outside: use `integral_prod_symm`.

## Exact Lean declarations

<!-- lean-source: RudinDiag/GreenBidisc.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Operators
public import RudinDiag.GreenDisc

/-!
# The defect formulas on the bidisc (Lemmas 1.2 and 3.4)

For `u` of class `C⁴` on a neighbourhood of the closed bidisc,
`∫_𝕋 ∫ u(w,ζ) dν_{k-1}(w) dm(ζ) = ∫_𝔻 Du dμ_k - 2/(k-1)² ∫_𝔻 ∫_𝔻 G 𝒬_k u dμ(z₂) dμ_k(z₁)`,
for every `k ≥ 2`; `k = 2` is Lemma 1.2 and `k ≥ 3` is Lemma 3.4.

Blueprint: `blueprint/modules/06-green-bidisc.md`.

## Implementation notes

The proof follows the blueprint in five steps:

1. `green_boundary_chain` in the first variable, the second one `ζ ∈ 𝕋` frozen;
2. the change of weight `P^{k-1} Δ₁(|z₁-ζ|^{2k-2} u) = (k-1)⁻¹ w_k P W_k u`
   (`lap₁_normPow_mul_eq`), turning `μ` into `μ_k` (`inner_integral_eq`);
3. Fubini on `μ_k ⊗ m`, using `|P W_k u| ≤ ‖W_k u‖_∞ P` and `∫ P dm = 1`
   (`integrable_poisson_mul`);
4. `green_representation` in the second variable at the point `z₁`, with
   `W_k u(z₁,z₁) = 4(k-1)² u(z₁,z₁)` and `Δ₂ W_k u = 16 𝒬_k u` (`poisson_Wk_integral_eq`);
5. integrate in `z₁` against `μ_k`.

All functions involved are only continuous on `ball 0 R`; since every measure lives on the
closed unit (bi)disc, they are a.e.-strongly measurable and bounded there. The helpers of the
namespace `RudinDiag.WP3` record these facts and are reused in `RudinDiag.Defect`.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate ENNReal Real Laplacian

namespace RudinDiag

namespace WP3

/-! ## Measure-theoretic helpers -/

theorem ae_circleMeasure_norm_le : ∀ᵐ w ∂circleMeasure, ‖w‖ ≤ 1 :=
  ae_circleMeasure_norm_eq_one.mono fun _ hw => hw.le

theorem ae_weightedDiskMeasure_norm_le (k : ℕ) : ∀ᵐ w ∂weightedDiskMeasure k, ‖w‖ ≤ 1 :=
  ae_weightedDiskMeasure_mem.mono fun _ hw => (mem_ball_zero_iff.1 hw).le

theorem ae_diskMeasure_norm_le : ∀ᵐ w ∂diskMeasure, ‖w‖ ≤ 1 :=
  ae_diskMeasure_mem.mono fun _ hw => (mem_ball_zero_iff.1 hw).le

theorem ae_chainMeasure_norm_le (j : ℕ) : ∀ᵐ w ∂chainMeasure j, ‖w‖ ≤ 1 := by
  unfold chainMeasure
  split_ifs
  · exact ae_circleMeasure_norm_le
  · exact ae_weightedDiskMeasure_norm_le j

/-- If both factors live on the closed unit disc, so does the product measure. -/
theorem ae_prod_norm_le {ν₁ ν₂ : Measure ℂ} (h₁ : ∀ᵐ w ∂ν₁, ‖w‖ ≤ 1)
    (h₂ : ∀ᵐ w ∂ν₂, ‖w‖ ≤ 1) : ∀ᵐ z ∂ν₁.prod ν₂, ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 :=
  (Measure.quasiMeasurePreserving_fst.ae h₁).and (Measure.quasiMeasurePreserving_snd.ae h₂)

theorem mem_ball_of_norm_le {z : ℂ × ℂ} (h₁ : ‖z.1‖ ≤ 1) (h₂ : ‖z.2‖ ≤ 1) {R : ℝ}
    (hR : 1 < R) : z ∈ ball (0 : ℂ × ℂ) R := by
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt (h₁.trans_lt hR) (h₂.trans_lt hR)

theorem mk_mem_ball {w ζ : ℂ} {R : ℝ} (hw : ‖w‖ < R) (hζ : ‖ζ‖ < R) :
    (w, ζ) ∈ ball (0 : ℂ × ℂ) R := by
  rw [mem_ball_zero_iff, Prod.norm_mk]
  exact max_lt hw hζ

theorem ae_prod_mem_ball {ν₁ ν₂ : Measure ℂ} (h₁ : ∀ᵐ w ∂ν₁, ‖w‖ ≤ 1)
    (h₂ : ∀ᵐ w ∂ν₂, ‖w‖ ≤ 1) {R : ℝ} (hR : 1 < R) :
    ∀ᵐ z ∂ν₁.prod ν₂, z ∈ ball (0 : ℂ × ℂ) R :=
  (ae_prod_norm_le h₁ h₂).mono fun _ hz => mem_ball_of_norm_le hz.1 hz.2 hR

theorem ae_mem_ball {ν : Measure ℂ} (h : ∀ᵐ w ∂ν, ‖w‖ ≤ 1) {R : ℝ} (hR : 1 < R) :
    ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) R :=
  h.mono fun _ hw => mem_ball_zero_iff.2 (hw.trans_lt hR)

/-- A function continuous on an open set of full measure is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_of_continuousOn {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] {ν : Measure X} {f : X → E} {U : Set X} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hν : ∀ᵐ x ∂ν, x ∈ U) : AEStronglyMeasurable f ν := by
  have h := hf.aestronglyMeasurable (μ := ν) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hν] at h

/-- A function continuous on `ball 0 R`, `R > 1`, is bounded on the closed unit bidisc. -/
theorem exists_bound_of_continuousOn {E : Type*} [NormedAddCommGroup E] {f : ℂ × ℂ → E}
    {R : ℝ} (hR : 1 < R) (hf : ContinuousOn f (ball 0 R)) :
    ∃ M, 0 ≤ M ∧ ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 → ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_bound_of_continuousOn
    (hf.mono (closedBall_subset_ball hR))
  refine ⟨max M 0, le_max_right _ _, fun z h₁ h₂ => (hM z ?_).trans (le_max_left _ _)⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le h₁ h₂

theorem aestronglyMeasurable_prod {E : Type*} [NormedAddCommGroup E] {ν₁ ν₂ : Measure ℂ}
    (h₁ : ∀ᵐ w ∂ν₁, ‖w‖ ≤ 1) (h₂ : ∀ᵐ w ∂ν₂, ‖w‖ ≤ 1) {f : ℂ × ℂ → E} {R : ℝ} (hR : 1 < R)
    (hf : ContinuousOn f (ball 0 R)) : AEStronglyMeasurable f (ν₁.prod ν₂) :=
  aestronglyMeasurable_of_continuousOn isOpen_ball hf (ae_prod_mem_ball h₁ h₂ hR)

theorem integrable_prod_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {ν₁ ν₂ : Measure ℂ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h₁ : ∀ᵐ w ∂ν₁, ‖w‖ ≤ 1) (h₂ : ∀ᵐ w ∂ν₂, ‖w‖ ≤ 1) {f : ℂ × ℂ → E} {R : ℝ} (hR : 1 < R)
    (hf : ContinuousOn f (ball 0 R)) : Integrable f (ν₁.prod ν₂) := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_continuousOn hR hf
  exact Integrable.of_bound (aestronglyMeasurable_prod h₁ h₂ hR hf) M
    ((ae_prod_norm_le h₁ h₂).mono fun z hz => hM z hz.1 hz.2)

/-- The slice `w ↦ f(w, ζ)` of a function continuous on `ball 0 R`. -/
theorem continuousOn_slice₁ {E : Type*} [TopologicalSpace E] {f : ℂ × ℂ → E} {R : ℝ}
    (hf : ContinuousOn f (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    ContinuousOn (fun w => f (w, ζ)) (ball 0 R) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hw => mk_mem_ball (mem_ball_zero_iff.1 hw) hζ

/-- The slice `v ↦ f(w, v)` of a function continuous on `ball 0 R`. -/
theorem continuousOn_slice₂ {E : Type*} [TopologicalSpace E] {f : ℂ × ℂ → E} {R : ℝ}
    (hf : ContinuousOn f (ball 0 R)) {w : ℂ} (hw : ‖w‖ < R) :
    ContinuousOn (fun v => f (w, v)) (ball 0 R) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hv => mk_mem_ball hw (mem_ball_zero_iff.1 hv)

/-- The restriction `w ↦ f(w, w)` of a function continuous on `ball 0 R`. -/
theorem continuousOn_diag {E : Type*} [TopologicalSpace E] {f : ℂ × ℂ → E} {R : ℝ}
    (hf : ContinuousOn f (ball 0 R)) : ContinuousOn (fun w => f (w, w)) (ball 0 R) :=
  hf.comp (continuous_id.prodMk continuous_id).continuousOn
    fun _ hw => mk_mem_ball (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hw)

theorem integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E] {ν : Measure ℂ}
    [IsFiniteMeasure ν] (hν : ∀ᵐ w ∂ν, ‖w‖ ≤ 1) {f : ℂ → E} {R : ℝ} (hR : 1 < R)
    (hf : ContinuousOn f (ball 0 R)) : Integrable f ν := by
  have hf' : ContinuousOn (fun z : ℂ × ℂ => f z.1) (ball 0 R) :=
    hf.comp continuous_fst.continuousOn fun z hz =>
      mem_ball_zero_iff.2 ((norm_fst_le z).trans_lt (mem_ball_zero_iff.1 hz))
  obtain ⟨M, -, hM⟩ := exists_bound_of_continuousOn hR hf'
  exact Integrable.of_bound (aestronglyMeasurable_of_continuousOn isOpen_ball hf
    (ae_mem_ball hν hR)) M (hν.mono fun w hw => hM (w, 0) hw (by simp))

theorem measurable_greenFn : Measurable fun z : ℂ × ℂ => greenFn z.1 z.2 := by
  unfold greenFn; fun_prop

theorem measurable_poisson : Measurable fun z : ℂ × ℂ => poisson z.1 z.2 := by
  unfold poisson; fun_prop

/-! ## The weight of `μ_k` -/

theorem diskWeight_nonneg {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 ≤ diskWeight k w := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact mul_nonneg (by linarith) (pow_nonneg h2 _)

/-- Integrals against `μ_k` as integrals against `μ` with the density `w_k`. -/
theorem integral_weightedDiskMeasure_eq {k : ℕ} (hk : 1 ≤ k) (f : ℂ → ℂ) :
    ∫ w, f w ∂weightedDiskMeasure k = ∫ w, ((diskWeight k w : ℝ) : ℂ) * f w ∂diskMeasure := by
  have hmeas : Measurable fun w => ENNReal.ofReal (diskWeight k w) :=
    ENNReal.measurable_ofReal.comp (by unfold diskWeight; fun_prop)
  rw [weightedDiskMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_diskMeasure_norm_le.mono fun w hw => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (diskWeight_nonneg hk hw), Complex.real_smul]

/-! ## Steps 1 and 2: the boundary formula in the first variable -/

/-- The identity `P^{k-1} |w-ζ|^{2k-4} = (1-|w|²)^{k-2} P` behind
`(k-1)P^{k-1} dμ = P |z₁-ζ₂|^{4-2k} dμ_k`. -/
theorem poisson_pow_mul_norm_pow {k : ℕ} (hk : 2 ≤ k) {w ζ : ℂ} (hw : ‖w‖ < 1)
    (hζ : ‖ζ‖ = 1) :
    poisson w ζ ^ (k - 1) * ‖w - ζ‖ ^ (2 * k - 4) = (1 - ‖w‖ ^ 2) ^ (k - 2) * poisson w ζ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hd : ‖w - ζ‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    linarith
  have e1 : j + 2 - 1 = j + 1 := by omega
  have e2 : 2 * (j + 2) - 4 = 2 * j := by omega
  have e3 : j + 2 - 2 = j := by omega
  rw [e1, e2, e3, poisson, norm_sub_rev ζ w, div_pow, pow_mul]
  field_simp
  ring

theorem natCast_sub_one_ne_zero {k : ℕ} (hk : 2 ≤ k) : (k : ℂ) - 1 ≠ 0 := by
  intro h
  have : (k : ℂ) = (1 : ℕ) := by rw [Nat.cast_one]; linear_combination h
  have := Nat.cast_injective this
  omega

variable {u : ℂ × ℂ → ℂ} {R : ℝ}

theorem contDiffAt_of_mem_ball (hu : ContDiffOn ℝ 4 u (ball 0 R)) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) R) : ContDiffAt ℝ 4 u z :=
  hu.contDiffAt (isOpen_ball.mem_nhds hz)

/-- Step 2, pointwise: the integrand of `green_boundary_chain` for `φ = u(·,ζ)`. -/
theorem green_boundary_integrand_eq {k : ℕ} (hk : 2 ≤ k) {w ζ : ℂ} (hw : ‖w‖ < 1)
    (hζ : ‖ζ‖ = 1) (hu : ContDiffAt ℝ 2 u (w, ζ)) :
    ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * u (v, ζ)) w =
      ((k : ℂ) - 1)⁻¹ *
        (((diskWeight k w : ℝ) : ℂ) * (((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ))) := by
  have hΔ : Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * u (v, ζ)) w =
      lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) (w, ζ) := rfl
  have key := poisson_pow_mul_norm_pow hk hw hζ
  have hk1 := natCast_sub_one_ne_zero hk
  rw [hΔ, lap₁_normPow_mul_eq hk hu, ← mul_assoc, ← Complex.ofReal_mul, key, diskWeight]
  push_cast
  field_simp

/-- Steps 1 and 2: `∫ u(w,ζ) dν_{k-1}(w) = (4(k-1)²)⁻¹ ∫ P(w,ζ) W_k u(w,ζ) dμ_k(w)`. -/
theorem inner_integral_eq {k : ℕ} (hk : 2 ≤ k) (hR : 1 < R) (hu : ContDiffOn ℝ 4 u (ball 0 R))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, u (w, ζ) ∂chainMeasure (k - 1) =
      (4 * ((k : ℂ) - 1) ^ 2)⁻¹ *
        ∫ w, ((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ) ∂weightedDiskMeasure k := by
  have hslice : ContDiffOn ℝ 2 (fun w => u (w, ζ)) (ball 0 R) :=
    (hu.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ hw => mk_mem_ball (mem_ball_zero_iff.1 hw) (by rw [hζ]; exact hR)
  have hae : ∀ᵐ w ∂diskMeasure,
      ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
          Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * u (v, ζ)) w =
        ((k : ℂ) - 1)⁻¹ *
          (((diskWeight k w : ℝ) : ℂ) * (((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ))) := by
    filter_upwards [ae_diskMeasure_mem] with w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    exact green_boundary_integrand_eq hk hw' hζ
      ((contDiffAt_of_mem_ball hu (mk_mem_ball (hw'.trans hR) (by rw [hζ]; exact hR))).of_le
        (by norm_num))
  have hk1 := natCast_sub_one_ne_zero hk
  rw [green_boundary_chain hk ⟨R, hR, hslice⟩ hζ, integral_weightedDiskMeasure_eq (by omega),
    integral_congr_ae hae, integral_const_mul]
  field_simp

/-! ## Step 3: Fubini -/

/-- `P(z₁,ζ) W(z₁,ζ)` is integrable for `μ_k ⊗ m` when `W` is continuous near the closed
bidisc. -/
theorem integrable_poisson_mul {k : ℕ} {W : ℂ × ℂ → ℂ} (hR : 1 < R)
    (hW : ContinuousOn W (ball 0 R)) :
    Integrable (fun z : ℂ × ℂ => ((poisson z.1 z.2 : ℝ) : ℂ) * W z)
      ((weightedDiskMeasure k).prod circleMeasure) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_continuousOn hR hW
  have hae : AEStronglyMeasurable (fun z : ℂ × ℂ => ((poisson z.1 z.2 : ℝ) : ℂ) * W z)
      ((weightedDiskMeasure k).prod circleMeasure) :=
    (Complex.measurable_ofReal.comp measurable_poisson).aestronglyMeasurable.mul
      (aestronglyMeasurable_prod (ae_weightedDiskMeasure_norm_le k) ae_circleMeasure_norm_le
        hR hW)
  have hbound : ∀ w : ℂ, ‖w‖ < 1 → ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ‖((poisson w ζ : ℝ) : ℂ) * W (w, ζ)‖ ≤ M * poisson w ζ := by
    intro w hw ζ hζ
    have hpos := poisson_pos (mem_ball_zero_iff.2 hw) hζ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ hw.le hζ.le) hpos.le
  have hPi : ∀ w ∈ unitDisc, Integrable (fun ζ => M * poisson w ζ) circleMeasure := fun w hw =>
    (Integrable.of_integral_ne_zero (by rw [integral_poisson hw]; exact one_ne_zero)).const_mul M
  rw [integrable_prod_iff hae]
  constructor
  · filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    refine (hPi w hw).mono' ?_ ?_
    · exact (Complex.measurable_ofReal.comp
        (measurable_poisson.comp measurable_prodMk_left)).aestronglyMeasurable.mul
        (aestronglyMeasurable_of_continuousOn isOpen_ball
          (continuousOn_slice₂ hW ((mem_ball_zero_iff.1 hw).trans hR))
          (ae_mem_ball ae_circleMeasure_norm_le hR))
    · filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
      exact hbound w (mem_ball_zero_iff.1 hw) ζ hζ
  · refine Integrable.of_bound hae.norm.integral_prod_right' M ?_
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    refine (norm_integral_le_of_norm_le (hPi w hw) ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
      rw [norm_norm]
      exact hbound w (mem_ball_zero_iff.1 hw) ζ hζ
    · rw [integral_const_mul, integral_poisson hw, mul_one]

/-! ## Step 4: the Green representation in the second variable -/

/-- Step 4: `∫_𝕋 P(z₁,ζ) W_k u(z₁,ζ) dm(ζ) = 4(k-1)² u(z₁,z₁) - 8 ∫ G(z₁,·) 𝒬_k u(z₁,·) dμ`. -/
theorem poisson_Wk_integral_eq {k : ℕ} (hR : 1 < R) (hu : ContDiffOn ℝ 4 u (ball 0 R))
    {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ ζ, ((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ) ∂circleMeasure =
      4 * ((k : ℂ) - 1) ^ 2 * u (w, w) -
        8 * ∫ v, (greenFn w v : ℂ) * Qop (-1) (weightConst k) u (w, v) ∂diskMeasure := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hWk : ContDiffOn ℝ 2 (Wk k u) (ball 0 R) := fun z hz =>
    (contDiffAt_Wk k (n := 2) (contDiffAt_of_mem_ball hu hz)).contDiffWithinAt
  have hslice : ContDiffOn ℝ 2 (fun v => Wk k u (w, v)) (ball 0 R) :=
    hWk.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hv => mk_mem_ball (hw'.trans hR) (mem_ball_zero_iff.1 hv)
  have h := green_representation ⟨R, hR, hslice⟩ hw
  have hΔ : ∫ v, (greenFn w v : ℂ) * Δ (fun v => Wk k u (w, v)) v ∂diskMeasure =
      16 * ∫ v, (greenFn w v : ℂ) * Qop (-1) (weightConst k) u (w, v) ∂diskMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_diskMeasure_mem.mono fun v hv => ?_)
    have hl : Δ (fun v => Wk k u (w, v)) v = lap₂ (Wk k u) (w, v) := rfl
    beta_reduce
    rw [hl, ← sixteen_Qop_eq_lap₂_Wk
      (contDiffAt_of_mem_ball hu (mk_mem_ball (hw'.trans hR)
        ((mem_ball_zero_iff.1 hv).trans hR)))]
    ring
  rw [hΔ, Wk_diag] at h
  linear_combination -h

/-! ## Step 5: integrability in the outer variable -/

/-- `z₁ ↦ ∫ G(z₁,z₂) Q(z₁,z₂) dμ(z₂)` is bounded, hence `μ_k`-integrable, for `Q` continuous
near the closed bidisc. -/
theorem integrable_integral_greenFn_mul {k : ℕ} {Q : ℂ × ℂ → ℂ} (hR : 1 < R)
    (hQ : ContinuousOn Q (ball 0 R)) :
    Integrable (fun z₁ => ∫ z₂, (greenFn z₁ z₂ : ℂ) * Q (z₁, z₂) ∂diskMeasure)
      (weightedDiskMeasure k) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_continuousOn hR hQ
  have hae : AEStronglyMeasurable (fun z : ℂ × ℂ => (greenFn z.1 z.2 : ℂ) * Q z)
      ((weightedDiskMeasure k).prod diskMeasure) :=
    (Complex.measurable_ofReal.comp measurable_greenFn).aestronglyMeasurable.mul
      (aestronglyMeasurable_prod (ae_weightedDiskMeasure_norm_le k) ae_diskMeasure_norm_le hR hQ)
  refine Integrable.of_bound hae.integral_prod_right' M ?_
  filter_upwards [ae_weightedDiskMeasure_mem] with z₁ hz₁
  have hGi : Integrable (fun v => M * -greenFn z₁ v) diskMeasure :=
    (integrable_greenFn hz₁).neg.const_mul M
  refine (norm_integral_le_of_norm_le hGi ?_).trans ?_
  · filter_upwards [ae_diskMeasure_mem] with z₂ hz₂
    have hG := greenFn_nonpos hz₁ hz₂
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos hG, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM _ (mem_ball_zero_iff.1 hz₁).le (mem_ball_zero_iff.1 hz₂).le) (neg_nonneg.2 hG)
  · rw [integral_const_mul, integral_neg, integral_greenFn hz₁]
    nlinarith [mul_nonneg hM0 (sq_nonneg ‖z₁‖)]

end WP3

open WP3

/-- Uniform statement of Lemmas 1.2 and 3.4 (`k ≥ 2`, `ν₁ = m`, `ν_k = μ_k`). -/
theorem green_bidisc_chain {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ}
    (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ ζ, ∫ w, u (w, ζ) ∂chainMeasure (k - 1) ∂circleMeasure =
      ∫ w, u (w, w) ∂weightedDiskMeasure k -
        (2 / ((k : ℂ) - 1) ^ 2) * ∫ z₁, ∫ z₂, (greenFn z₁ z₂ : ℂ) *
          Qop (-1) (weightConst k) u (z₁, z₂) ∂diskMeasure ∂weightedDiskMeasure k := by
  obtain ⟨R, hR, hu⟩ := hu
  have hk1 := natCast_sub_one_ne_zero hk
  have hW : ContinuousOn (Wk k u) (ball 0 R) := fun z hz =>
    (contDiffAt_Wk k (n := 0) ((contDiffAt_of_mem_ball hu hz).of_le (by norm_num))).continuousAt
      |>.continuousWithinAt
  have hQ : ContinuousOn (Qop (-1) (weightConst k) u) (ball 0 R) := fun z hz =>
    (continuousAt_Qop _ _ (contDiffAt_of_mem_ball hu hz)).continuousWithinAt
  have hint := integrable_poisson_mul (k := k) hR hW
  -- Steps 1 and 2
  have h1 : ∫ ζ, ∫ w, u (w, ζ) ∂chainMeasure (k - 1) ∂circleMeasure =
      (4 * ((k : ℂ) - 1) ^ 2)⁻¹ * ∫ ζ, ∫ w, ((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ)
        ∂weightedDiskMeasure k ∂circleMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae
      (ae_circleMeasure_norm_eq_one.mono fun ζ hζ => inner_integral_eq hk hR hu hζ)
  -- Step 3
  have h2 : ∫ ζ, ∫ w, ((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ)
        ∂weightedDiskMeasure k ∂circleMeasure =
      ∫ w, ∫ ζ, ((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ)
        ∂circleMeasure ∂weightedDiskMeasure k := by
    rw [← integral_prod_symm _ hint, integral_prod _ hint]
  -- Step 4
  have h3 : ∫ w, ∫ ζ, ((poisson w ζ : ℝ) : ℂ) * Wk k u (w, ζ)
        ∂circleMeasure ∂weightedDiskMeasure k =
      ∫ w, (4 * ((k : ℂ) - 1) ^ 2 * u (w, w) -
        8 * ∫ v, (greenFn w v : ℂ) * Qop (-1) (weightConst k) u (w, v) ∂diskMeasure)
          ∂weightedDiskMeasure k :=
    integral_congr_ae (ae_weightedDiskMeasure_mem.mono fun w hw => poisson_Wk_integral_eq hR hu hw)
  -- Step 5
  rw [h1, h2, h3, integral_sub
    ((integrable_of_continuousOn (ae_weightedDiskMeasure_norm_le k) hR
      (continuousOn_diag hu.continuousOn)).const_mul _)
    ((integrable_integral_greenFn_mul hR hQ).const_mul _), integral_const_mul, integral_const_mul]
  field_simp
  ring

/-- **Lemma 1.2.** -/
theorem green_bidisc {u : ℂ × ℂ → ℂ} (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ z, u z ∂torusMeasure₂ =
      ∫ w, u (w, w) ∂diskMeasure -
        2 * ∫ z, (greenFn z.1 z.2 : ℂ) * Qop (-1) 1 u z ∂(diskMeasure.prod diskMeasure) := by
  have h := green_bidisc_chain le_rfl hu
  obtain ⟨R, hR, hu⟩ := hu
  have hc : weightConst 2 = 1 := by norm_num [weightConst]
  have h21 : chainMeasure (2 - 1) = circleMeasure := chainMeasure_one
  rw [h21, weightedDiskMeasure_two, hc] at h
  have hU : Integrable u (circleMeasure.prod circleMeasure) :=
    integrable_prod_of_continuousOn ae_circleMeasure_norm_le ae_circleMeasure_norm_le hR
      hu.continuousOn
  have hQ : ContinuousOn (Qop (-1) 1 u) (ball 0 R) := fun z hz =>
    (continuousAt_Qop _ _ (contDiffAt_of_mem_ball hu hz)).continuousWithinAt
  obtain ⟨M, -, hM⟩ := exists_bound_of_continuousOn hR hQ
  have hGQ : Integrable (fun z : ℂ × ℂ => (greenFn z.1 z.2 : ℂ) * Qop (-1) 1 u z)
      (diskMeasure.prod diskMeasure) :=
    (integrable_greenFn_prod.ofReal (𝕜 := ℂ)).mul_bdd
      (aestronglyMeasurable_prod ae_diskMeasure_norm_le ae_diskMeasure_norm_le hR hQ)
      ((ae_prod_norm_le ae_diskMeasure_norm_le ae_diskMeasure_norm_le).mono
        fun z hz => hM z hz.1 hz.2)
  rw [torusMeasure₂, integral_prod_symm _ hU, integral_prod _ hGQ, h]
  norm_num

/-- **Lemma 3.4** (`k ≥ 3`). -/
theorem green_bidisc_weighted {k : ℕ} (hk : 3 ≤ k) {u : ℂ × ℂ → ℂ}
    (hu : ∃ R > 1, ContDiffOn ℝ 4 u (ball 0 R)) :
    ∫ ζ, ∫ w, u (w, ζ) ∂weightedDiskMeasure (k - 1) ∂circleMeasure =
      ∫ w, u (w, w) ∂weightedDiskMeasure k -
        (2 / ((k : ℂ) - 1) ^ 2) * ∫ z₁, ∫ z₂, (greenFn z₁ z₂ : ℂ) *
          Qop (-1) (weightConst k) u (z₁, z₂) ∂diskMeasure ∂weightedDiskMeasure k := by
  have h := green_bidisc_chain (by omega : 2 ≤ k) hu
  rwa [chainMeasure_of_two_le (by omega : 2 ≤ k - 1)] at h

end RudinDiag
```
<!-- /lean-source -->
