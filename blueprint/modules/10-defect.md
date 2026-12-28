# 10 — The restriction step and its defect

**Lean module:** `RudinDiag.Defect`.

**Source:** proof of Theorem 1.1 (first paragraph: "Using Lemmas 1.2 and 2.3 and letting
$\varepsilon\to0^+$, we get $\|f_r\|_{H^p}\ge\|Df_r\|_{A^p}$"; second paragraph: the limit of the Green
term and "two applications of Fatou's lemma"); proof of Theorem 3.2 (the claim $I_k\le I_{k-1}$).

**Depends on:** `GreenBidisc` (`green_bidisc_chain`, `green_bidisc`), `Positivity`
(`Qop_regPow_nonneg`, `tendsto_Qop_regPow`, `hqc_neg_one_one`), `GreenDisc` (`greenFn_nonpos`,
`integrable_greenFn_prod`), `Basic.Measures`.
**Used by:** `MainBidisc`, `Polydisc`.

## 1. Statements

Let $g$ be holomorphic on $\{\|z\|_\infty<R\}$, $R>1$, $p\ge2$, $q=p/2$, and
$\Phi_g=|g|^{2q-4}|h_qg|^2\mathbf 1_{\{g\ne0\}}$ (`defectDensity`).

| Lean | Statement |
| --- | --- |
| `step_le` | $\int_{\mathbb D}|g(w,w)|^pd\mu_k\le\int_{\mathbb T}\int|g(w,\zeta)|^pd\nu_{k-1}(w)\,dm(\zeta)$, $k\ge2$ |
| `defect_lower_bound` | $\int_{\mathbb D}|Dg|^pd\mu+2q^2\iint(-G)\,\Phi_g\,d\mu\,d\mu\le\int_{\mathbb T^2}|g|^pdm_2$ |

## 2. Proof of `step_le`

For $0<\varepsilon\le1$ let $u_\varepsilon=(|g|^2+\varepsilon)^q$ (`regPow q ε g`). It is $C^\infty$ on
$\{\|z\|<R\}$ (composition of the smooth map $t\mapsto(t+\varepsilon)^q$ on $(0,\infty)$ with
$|g|^2=g\bar g$), in particular $C^4$, and real-valued. By `green_bidisc_chain`,
$$\int_{\mathbb T}\int u_\varepsilon(w,\zeta)\,d\nu_{k-1}\,dm=\int u_\varepsilon(w,w)\,d\mu_k+\frac{2}{(k-1)^2}\int\!\!\int(-G)\,\mathcal Q_ku_\varepsilon\,d\mu\,d\mu_k .$$
On $\mathbb D\times\mathbb D$, $-G\ge0$ (`greenFn_nonpos`) and $\mathcal Q_ku_\varepsilon\ge0$ (`Qop_regPow_nonneg`), so the last
term is a nonnegative real number and
$\int u_\varepsilon(w,w)\,d\mu_k\le\int_{\mathbb T}\int u_\varepsilon(w,\zeta)\,d\nu_{k-1}\,dm$.
As $\varepsilon\downarrow0$, $u_\varepsilon\downarrow|g|^p$ pointwise with $0\le u_\varepsilon\le(\|g\|_\infty^2+1)^q$ on the closed bidisc,
and all measures are finite: dominated convergence on both sides. Finally pass to `lintegral`
(`ofReal_integral_eq_lintegral_ofReal`, `ENNReal.ofReal_rpow_of_nonneg`).

## 3. Proof of `defect_lower_bound`

Take $k=2$ (`green_bidisc`): with
$T_\varepsilon=\iint(-G)\,\mathcal Qu_\varepsilon\,d(\mu\otimes\mu)\ge0$,
$$2T_\varepsilon=\int_{\mathbb T^2}u_\varepsilon\,dm_2-\int_{\mathbb D}u_\varepsilon(w,w)\,d\mu\ \xrightarrow[\varepsilon\to0]{}\ \int_{\mathbb T^2}|g|^pdm_2-\int_{\mathbb D}|Dg|^pd\mu$$
(dominated convergence as in §2). Fix $z\in\mathbb D^2$:
* if $g(z)\ne0$, `tendsto_Qop_regPow` (with `hqc_neg_one_one`) gives
  $\mathcal Qu_\varepsilon(z)\to q^2|g(z)|^{2q-4}|h_qg(z)|^2=q^2\Phi_g(z)$;
* if $g(z)=0$, $\Phi_g(z)=0\le\liminf_\varepsilon\mathcal Qu_\varepsilon(z)$.

Fatou's lemma (`lintegral_liminf_le'` along `𝓝[>] 0`, a countably generated filter;
measurability: the integrands are continuous off the diagonal) applied to
$\mathrm{ofReal}((-G)\mathcal Qu_\varepsilon)$:
$$\iint\mathrm{ofReal}\big(q^2(-G)\Phi_g\big)\le\liminf_{\varepsilon\to0}T_\varepsilon=\tfrac12\Big(\int_{\mathbb T^2}|g|^p-\int_{\mathbb D}|Dg|^p\Big).$$
Multiply by $2$ and rearrange in `ℝ≥0∞` (all quantities are finite: $g$ is bounded on the
closed bidisc).

## 4. Remarks for the source

* The paper takes $u=(|f_r|^2+\varepsilon)^{p/2}$ with $f\in H^p$ and $0<r<1$; here this is $g=f_r$, which is
  holomorphic on the polydisc of radius $1/r>1$ (module 11).
* The pointwise limit of $\mathcal Qu_\varepsilon$ is computed from the explicit formula (module 04) instead
  of "$(|f_r|^2+\varepsilon)^{p/2}$ depends smoothly on $\varepsilon\ge0$ near $z$" and branches $F_r$ of $f_r^{p/2}$.
* For the inequality alone ($k=2$ or $k\ge3$) Fatou is not needed; it is needed for the defect
  bound used in the equality cases.

## 5. Revisions after review

* `u_ε` is `C⁴` on `ball 0 R` by `contDiffOn_regPow` (module 04).
* Measurability for Fatou/dominated convergence: `greenFn` is globally measurable; `𝒬 u_ε` is
  continuous on `ball 0 R` (`continuousAt_Qop`).
* The constant `2(p/2)²` was confirmed numerically by a reviewer (`g = 3+z₁+z₂`, `p = 3`: relative
  error `10⁻⁵` between the defect and `2q²∬(−G)Φ`).

## Exact Lean declarations

<!-- lean-source: RudinDiag/Defect.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.GreenBidisc
public import RudinDiag.Positivity
public import RudinDiag.Basic.Measures

/-!
# The restriction step and its defect

For `g` holomorphic near the closed bidisc and `p ≥ 2` (`q = p/2`):

* `step_le` — `∫_𝔻 |g(w,w)|^p dμ_k ≤ ∫_𝕋 ∫ |g(w,ζ)|^p dν_{k-1}(w) dm(ζ)` for `k ≥ 2`;
* `defect_lower_bound` — for `k = 2`, the defect
  `∫_{𝕋²}|g|^p - ∫_𝔻 |Dg|^p dμ` dominates `2q² ∫∫ (-G) |g|^{2q-4} |h_q g|² 1_{g≠0}`.

Both follow from Lemma 1.2 / 3.4 applied to `u_ε = (|g|²+ε)^q`, the positivity of
`𝒬_k u_ε` (Lemma 2.3 / 3.5), `G ≤ 0`, and `ε → 0⁺` (dominated convergence for the two
boundary terms, Fatou for the Green term).

Blueprint: `blueprint/modules/10-defect.md`.

## Implementation notes

We let `ε → 0⁺` along the sequence `ε_n = 1/(n+1)` (`WP3.epsSeq`), so that every function
in the argument is defined with `ε > 0` (this avoids measurability questions for `ε ≤ 0`).
The identities of Lemmas 1.2 and 3.4 for `u_ε` are first turned into real identities
(`WP3.step_le_eps`, `WP3.defect_eq_eps`): `u_ε` is real-valued and `𝒬_k u_ε` is a nonnegative
real number on the bidisc. The `p`-th power integrals are converted to `lintegral`s at the
very end (`WP3.lintegral_enorm_rpow_eq`); `g` is bounded on the closed bidisc, so all of them
are finite.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-- The defect density `|g|^{2q-4} |h_q g|²` on `{g ≠ 0}`, extended by `0`. -/
def defectDensity (q : ℝ) (g : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ :=
  if g z = 0 then 0 else ‖g z‖ ^ (2 * q - 4) * ‖hq q g z‖ ^ 2

namespace WP3

/-! ## The regularization parameter `ε_n = 1/(n+1)` -/

/-- The sequence `ε_n = 1/(n+1)`, which tends to `0⁺`. -/
def epsSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem epsSeq_pos (n : ℕ) : 0 < epsSeq n := by
  unfold epsSeq
  positivity

theorem epsSeq_le_one (n : ℕ) : epsSeq n ≤ 1 := by
  unfold epsSeq
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

theorem tendsto_epsSeq_zero : Tendsto epsSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_epsSeq : Tendsto epsSeq atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_epsSeq_zero, Eventually.of_forall epsSeq_pos⟩

/-- `(t²)^{p/2} = t^p` for `t ≥ 0`. -/
theorem sq_rpow_half {t : ℝ} (ht : 0 ≤ t) (p : ℝ) : (t ^ 2) ^ (p / 2) = t ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1
  push_cast
  ring

theorem tendsto_rpow_epsSeq {p : ℝ} (hp : 0 < p) (a : ℂ) :
    Tendsto (fun n => (‖a‖ ^ 2 + epsSeq n) ^ (p / 2)) atTop (𝓝 (‖a‖ ^ p)) := by
  have hc : ContinuousAt (fun t : ℝ => (‖a‖ ^ 2 + t) ^ (p / 2)) 0 :=
    (continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr (by positivity))
  have h := hc.tendsto.comp tendsto_epsSeq_zero
  rwa [add_zero, sq_rpow_half (norm_nonneg a)] at h

theorem rpow_epsSeq_le {p : ℝ} (hp : 0 < p) {a : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (n : ℕ) :
    ‖(‖a‖ ^ 2 + epsSeq n) ^ (p / 2)‖ ≤ (M ^ 2 + 1) ^ (p / 2) := by
  have hε := epsSeq_pos n
  rw [Real.norm_of_nonneg (by positivity)]
  have hM : ‖a‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha 2
  exact Real.rpow_le_rpow (by positivity) (by linarith [epsSeq_le_one n]) (by positivity)

theorem continuous_rpow_add {p : ℝ} (hp : 0 < p) (ε : ℝ) :
    Continuous fun a : ℂ => (‖a‖ ^ 2 + ε) ^ (p / 2) :=
  (Real.continuous_rpow_const (by positivity)).comp ((continuous_norm.pow 2).add continuous_const)

/-! ## Dominated convergence and conversion to `lintegral` -/

section Generic

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {h : X → ℂ}

/-- Dominated convergence for `∫ (|h|² + ε_n)^{p/2} dν → ∫ |h|^p dν`, `h` bounded. -/
theorem tendsto_integral_rpow_epsSeq (hh : AEStronglyMeasurable h ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, ‖h x‖ ≤ M) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => ∫ x, (‖h x‖ ^ 2 + epsSeq n) ^ (p / 2) ∂ν) atTop
      (𝓝 (∫ x, ‖h x‖ ^ p ∂ν)) :=
  tendsto_integral_of_dominated_convergence (fun _ => (M ^ 2 + 1) ^ (p / 2))
    (fun _ => (continuous_rpow_add hp _).comp_aestronglyMeasurable hh) (integrable_const _)
    (fun n => hM.mono fun _ hx => rpow_epsSeq_le hp hx n)
    (Eventually.of_forall fun x => tendsto_rpow_epsSeq hp (h x))

theorem integrable_norm_rpow (hh : AEStronglyMeasurable h ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, ‖h x‖ ≤ M) {p : ℝ} (hp : 0 ≤ p) : Integrable (fun x => ‖h x‖ ^ p) ν :=
  Integrable.of_bound ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable hh.norm) (M ^ p)
    (hM.mono fun x hx => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) hx hp)

/-- For bounded `h`, `∫⁻ |h|^p = ofReal (∫ |h|^p)`. -/
theorem lintegral_enorm_rpow_eq (hh : AEStronglyMeasurable h ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, ‖h x‖ ≤ M) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x, ‖h x‖ₑ ^ p ∂ν = ENNReal.ofReal (∫ x, ‖h x‖ ^ p ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow hh hM hp)
    (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) p)]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

end Generic

/-! ## Measurability and boundedness on the closed bidisc -/

theorem mapsTo_swap_ball {R : ℝ} : MapsTo Prod.swap (ball (0 : ℂ × ℂ) R) (ball 0 R) := by
  intro z hz
  rw [mem_ball_zero_iff, Prod.norm_def] at hz ⊢
  rwa [Prod.fst_swap, Prod.snd_swap, max_comm]

theorem continuousOn_comp_swap {E : Type*} [TopologicalSpace E] {f : ℂ × ℂ → E} {R : ℝ}
    (hf : ContinuousOn f (ball 0 R)) : ContinuousOn (fun z : ℂ × ℂ => f z.swap) (ball 0 R) :=
  hf.comp continuous_swap.continuousOn mapsTo_swap_ball

/-- `ζ ↦ ∫ f(w,ζ) dν(w)` is `m`-a.e.-strongly measurable for `f` continuous near the closed
bidisc. -/
theorem aestronglyMeasurable_integral_slice {ν : Measure ℂ} [SFinite ν]
    (hν : ∀ᵐ w ∂ν, ‖w‖ ≤ 1) {f : ℂ × ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hf : ContinuousOn f (ball 0 R)) :
    AEStronglyMeasurable (fun ζ => ∫ w, f (w, ζ) ∂ν) circleMeasure :=
  (aestronglyMeasurable_prod ae_circleMeasure_norm_le hν hR (f := fun z : ℂ × ℂ => f z.swap)
    (continuousOn_comp_swap hf)).integral_prod_right'

theorem ae_bidisc : ∀ᵐ z ∂(diskMeasure.prod diskMeasure), z.1 ∈ unitDisc ∧ z.2 ∈ unitDisc :=
  (Measure.quasiMeasurePreserving_fst.ae ae_diskMeasure_mem).and
    (Measure.quasiMeasurePreserving_snd.ae ae_diskMeasure_mem)

variable {g : ℂ × ℂ → ℂ} {R : ℝ}

theorem mem_ball_of_mem_unitDisc {z₁ z₂ : ℂ} (h₁ : z₁ ∈ unitDisc) (h₂ : z₂ ∈ unitDisc)
    (hR : 1 < R) : (z₁, z₂) ∈ ball (0 : ℂ × ℂ) R :=
  mk_mem_ball ((mem_ball_zero_iff.1 h₁).trans hR) ((mem_ball_zero_iff.1 h₂).trans hR)

/-- `𝒬_{c₁,c₂} u_ε` is a nonnegative real number where `g` is holomorphic. -/
theorem Qop_regPow_eq_re {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (c₁ c₂ : ℂ) {z : ℂ × ℂ}
    (hg : AnalyticAt ℂ g z) :
    Qop c₁ c₂ (regPow (p / 2) ε g) z = ((Qop c₁ c₂ (regPow (p / 2) ε g) z).re : ℂ) ∧
      0 ≤ (Qop c₁ c₂ (regPow (p / 2) ε g) z).re := by
  have h := Complex.nonneg_iff.1 (Qop_regPow_nonneg hp hε c₁ c₂ hg)
  exact ⟨Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im, ← h.2]), h.1⟩

theorem continuousOn_Qop_regPow {q ε : ℝ} (hε : 0 < ε) (c₁ c₂ : ℂ)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) :
    ContinuousOn (Qop c₁ c₂ (regPow q ε g)) (ball 0 R) := fun z hz =>
  (continuousAt_Qop c₁ c₂ (contDiffAt_regPow hε (hg z hz))).continuousWithinAt

/-! ## The identities for fixed `ε > 0` -/

/-- Lemmas 1.2 / 3.4 for `u_ε`, in real form, give the inequality at level `ε`. -/
theorem step_le_eps {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 2 ≤ p) (hR : 1 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) {ε : ℝ} (hε : 0 < ε) :
    ∫ w, (‖g (w, w)‖ ^ 2 + ε) ^ (p / 2) ∂weightedDiskMeasure k ≤
      ∫ ζ, ∫ w, (‖g (w, ζ)‖ ^ 2 + ε) ^ (p / 2) ∂chainMeasure (k - 1) ∂circleMeasure := by
  have h := green_bidisc_chain hk ⟨R, hR, contDiffOn_regPow (n := 4) (q := p / 2) hε hg⟩
  have e1 : ∫ ζ, ∫ w, regPow (p / 2) ε g (w, ζ) ∂chainMeasure (k - 1) ∂circleMeasure =
      ((∫ ζ, ∫ w, (‖g (w, ζ)‖ ^ 2 + ε) ^ (p / 2) ∂chainMeasure (k - 1) ∂circleMeasure : ℝ) :
        ℂ) := by
    simp only [regPow, integral_complex_ofReal]
  have e2 : ∫ w, regPow (p / 2) ε g (w, w) ∂weightedDiskMeasure k =
      ((∫ w, (‖g (w, w)‖ ^ 2 + ε) ^ (p / 2) ∂weightedDiskMeasure k : ℝ) : ℂ) := by
    simp only [regPow, integral_complex_ofReal]
  have e3 : ∫ z₁, ∫ z₂, (greenFn z₁ z₂ : ℂ) *
        Qop (-1) (weightConst k) (regPow (p / 2) ε g) (z₁, z₂) ∂diskMeasure
          ∂weightedDiskMeasure k =
      ((∫ z₁, ∫ z₂, greenFn z₁ z₂ *
        (Qop (-1) (weightConst k) (regPow (p / 2) ε g) (z₁, z₂)).re ∂diskMeasure
          ∂weightedDiskMeasure k : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_weightedDiskMeasure_mem.mono fun z₁ hz₁ => ?_)
    beta_reduce
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_diskMeasure_mem.mono fun z₂ hz₂ => ?_)
    beta_reduce
    conv_lhs => rw [(Qop_regPow_eq_re hp hε _ _ (hg _ (mem_ball_of_mem_unitDisc hz₁ hz₂ hR))).1]
    push_cast
    ring
  have hT : ∫ z₁, ∫ z₂, greenFn z₁ z₂ *
      (Qop (-1) (weightConst k) (regPow (p / 2) ε g) (z₁, z₂)).re ∂diskMeasure
        ∂weightedDiskMeasure k ≤ 0 := by
    refine integral_nonpos_of_ae (ae_weightedDiskMeasure_mem.mono fun z₁ hz₁ => ?_)
    refine integral_nonpos_of_ae (ae_diskMeasure_mem.mono fun z₂ hz₂ => ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (greenFn_nonpos hz₁ hz₂)
      (Qop_regPow_eq_re hp hε _ _ (hg _ (mem_ball_of_mem_unitDisc hz₁ hz₂ hR))).2
  have hc : (2 / ((k : ℂ) - 1) ^ 2) = ((2 / ((k : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, hc, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h
  have hc0 : (0 : ℝ) ≤ 2 / ((k : ℝ) - 1) ^ 2 := by positivity
  rw [Complex.ofReal_injective h]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hc0 hT]

/-- Lemma 1.2 for `u_ε`, in real form:
`∫_{𝕋²} u_ε = ∫_𝔻 u_ε(w,w) dμ + 2 ∫∫ (-G) 𝒬u_ε d(μ⊗μ)`. -/
theorem defect_eq_eps {p : ℝ} (hp : 2 ≤ p) (hR : 1 < R) (hg : AnalyticOnNhd ℂ g (ball 0 R))
    {ε : ℝ} (hε : 0 < ε) :
    ∫ z, (‖g z‖ ^ 2 + ε) ^ (p / 2) ∂torusMeasure₂ =
      ∫ w, (‖g (w, w)‖ ^ 2 + ε) ^ (p / 2) ∂diskMeasure +
        2 * ∫ z, -greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) ε g) z).re
          ∂(diskMeasure.prod diskMeasure) := by
  have h := green_bidisc ⟨R, hR, contDiffOn_regPow (n := 4) (q := p / 2) hε hg⟩
  have e1 : ∫ z, regPow (p / 2) ε g z ∂torusMeasure₂ =
      ((∫ z, (‖g z‖ ^ 2 + ε) ^ (p / 2) ∂torusMeasure₂ : ℝ) : ℂ) := by
    simp only [regPow, integral_complex_ofReal]
  have e2 : ∫ w, regPow (p / 2) ε g (w, w) ∂diskMeasure =
      ((∫ w, (‖g (w, w)‖ ^ 2 + ε) ^ (p / 2) ∂diskMeasure : ℝ) : ℂ) := by
    simp only [regPow, integral_complex_ofReal]
  have e3 : ∫ z, (greenFn z.1 z.2 : ℂ) * Qop (-1) 1 (regPow (p / 2) ε g) z
        ∂(diskMeasure.prod diskMeasure) =
      ((-∫ z, -greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) ε g) z).re
        ∂(diskMeasure.prod diskMeasure) : ℝ) : ℂ) := by
    rw [← integral_neg, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_bidisc.mono fun z hz => ?_)
    beta_reduce
    conv_lhs => rw [(Qop_regPow_eq_re hp hε _ _ (hg _ (mem_ball_of_mem_unitDisc hz.1 hz.2 hR))).1]
    push_cast
    ring
  rw [e1, e2, e3] at h
  have h' : ((∫ z, (‖g z‖ ^ 2 + ε) ^ (p / 2) ∂torusMeasure₂ : ℝ) : ℂ) =
      ((∫ w, (‖g (w, w)‖ ^ 2 + ε) ^ (p / 2) ∂diskMeasure +
        2 * ∫ z, -greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) ε g) z).re
          ∂(diskMeasure.prod diskMeasure) : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact Complex.ofReal_injective h'

/-- Fatou's pointwise bound: `q² (-G) Φ_g ≤ liminf_n (-G) 𝒬u_{ε_n}` on the bidisc. -/
theorem defect_le_liminf {p : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 R)) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) R) :
    ENNReal.ofReal ((p / 2) ^ 2 * (-greenFn z.1 z.2) * defectDensity (p / 2) g z) ≤
      liminf (fun n => ENNReal.ofReal
        (-greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re)) atTop := by
  by_cases hgz : g z = 0
  · simp [defectDensity, hgz]
  · have h1 := tendsto_Qop_regPow (p / 2) (-1) 1 (hg z hz) hgz
    rw [hqc_neg_one_one] at h1
    have h2 : Tendsto (fun n => ENNReal.ofReal
        (-greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re)) atTop
        (𝓝 (ENNReal.ofReal (-greenFn z.1 z.2 *
          ((p / 2) ^ 2 * ‖g z‖ ^ (2 * (p / 2) - 4) * ‖hq (p / 2) g z‖ ^ 2)))) :=
      ENNReal.tendsto_ofReal
        ((((Complex.continuous_re.tendsto _).comp h1).comp tendsto_epsSeq).const_mul _)
    rw [h2.liminf_eq, defectDensity, ite_eq_right hgz]
    apply le_of_eq
    congr 1
    ring

end WP3

open WP3

/-- The restriction step (`I_k ≤ I_{k-1}` in the proof of Theorem 3.2; `k = 2` gives the
inequality of Theorem 1.1 for functions holomorphic near the closed bidisc). -/
theorem step_le {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 2 ≤ p) {g : ℂ × ℂ → ℂ}
    (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, w)‖ₑ ^ p ∂weightedDiskMeasure k ≤
      ∫⁻ ζ, ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure (k - 1) ∂circleMeasure := by
  obtain ⟨R, hR, hg⟩ := hg
  have hp0 : 0 < p := by linarith
  have hgc : ContinuousOn g (ball 0 R) := hg.continuousOn
  obtain ⟨M, -, hM⟩ := exists_bound_of_continuousOn hR hgc
  have hν := ae_chainMeasure_norm_le (k - 1)
  -- the diagonal term
  have hdm : AEStronglyMeasurable (fun w => g (w, w)) (weightedDiskMeasure k) :=
    aestronglyMeasurable_of_continuousOn isOpen_ball (continuousOn_diag hgc)
      (ae_mem_ball (ae_weightedDiskMeasure_norm_le k) hR)
  have hdb : ∀ᵐ w ∂weightedDiskMeasure k, ‖g (w, w)‖ ≤ M :=
    (ae_weightedDiskMeasure_norm_le k).mono fun w hw => hM (w, w) hw hw
  -- the slices `w ↦ g(w,ζ)`, `‖ζ‖ ≤ 1`
  have hsm : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      AEStronglyMeasurable (fun w => g (w, ζ)) (chainMeasure (k - 1)) := fun ζ hζ =>
    aestronglyMeasurable_of_continuousOn isOpen_ball (continuousOn_slice₁ hgc (hζ.trans_lt hR))
      (ae_mem_ball hν hR)
  have hsb : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ᵐ w ∂chainMeasure (k - 1), ‖g (w, ζ)‖ ≤ M := fun ζ hζ =>
    hν.mono fun w hw => hM (w, ζ) hw hζ
  -- `ε → 0` in the boundary term, by dominated convergence twice
  have hB : Tendsto (fun n => ∫ ζ, ∫ w, (‖g (w, ζ)‖ ^ 2 + epsSeq n) ^ (p / 2)
      ∂chainMeasure (k - 1) ∂circleMeasure) atTop
      (𝓝 (∫ ζ, ∫ w, ‖g (w, ζ)‖ ^ p ∂chainMeasure (k - 1) ∂circleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (M ^ 2 + 1) ^ (p / 2) * (chainMeasure (k - 1)).real univ) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · exact aestronglyMeasurable_integral_slice hν hR
        (((continuous_rpow_add hp0 _).comp_continuousOn hgc))
    · exact ae_circleMeasure_norm_le.mono fun ζ hζ =>
        norm_integral_le_of_norm_le_const ((hsb ζ hζ).mono fun w hw => rpow_epsSeq_le hp0 hw n)
    · exact ae_circleMeasure_norm_le.mono fun ζ hζ =>
        tendsto_integral_rpow_epsSeq (hsm ζ hζ) (hsb ζ hζ) hp0
  have hA := tendsto_integral_rpow_epsSeq hdm hdb hp0
  have hle := le_of_tendsto_of_tendsto' hA hB fun n => step_le_eps hk hp hR hg (epsSeq_pos n)
  -- back to `lintegral`s
  have hinner : ∀ᵐ ζ ∂circleMeasure, ∫⁻ w, ‖g (w, ζ)‖ₑ ^ p ∂chainMeasure (k - 1) =
      ENNReal.ofReal (∫ w, ‖g (w, ζ)‖ ^ p ∂chainMeasure (k - 1)) :=
    ae_circleMeasure_norm_le.mono fun ζ hζ => lintegral_enorm_rpow_eq (hsm ζ hζ) (hsb ζ hζ) hp0.le
  have hint : Integrable (fun ζ => ∫ w, ‖g (w, ζ)‖ ^ p ∂chainMeasure (k - 1)) circleMeasure :=
    Integrable.of_bound (aestronglyMeasurable_integral_slice hν hR
        ((Real.continuous_rpow_const hp0.le).comp_continuousOn hgc.norm))
      (M ^ p * (chainMeasure (k - 1)).real univ)
      (ae_circleMeasure_norm_le.mono fun ζ hζ => norm_integral_le_of_norm_le_const
        ((hsb ζ hζ).mono fun w hw => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (norm_nonneg _) hw hp0.le))
  rw [lintegral_enorm_rpow_eq hdm hdb hp0.le, lintegral_congr_ae hinner,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ζ => integral_nonneg fun w => Real.rpow_nonneg (norm_nonneg _) p)]
  exact ENNReal.ofReal_le_ofReal hle

/-- The defect bound for the first restriction step. -/
theorem defect_lower_bound {p : ℝ} (hp : 2 ≤ p) {g : ℂ × ℂ → ℂ}
    (hg : ∃ R > 1, AnalyticOnNhd ℂ g (ball 0 R)) :
    ∫⁻ w, ‖g (w, w)‖ₑ ^ p ∂diskMeasure +
        ∫⁻ z, ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) * defectDensity (p / 2) g z)
          ∂(diskMeasure.prod diskMeasure) ≤
      ∫⁻ z, ‖g z‖ₑ ^ p ∂torusMeasure₂ := by
  obtain ⟨R, hR, hg⟩ := hg
  have hp0 : 0 < p := by linarith
  have hgc : ContinuousOn g (ball 0 R) := hg.continuousOn
  obtain ⟨M, -, hM⟩ := exists_bound_of_continuousOn hR hgc
  -- the diagonal term and the torus term
  have hdm : AEStronglyMeasurable (fun w => g (w, w)) diskMeasure :=
    aestronglyMeasurable_of_continuousOn isOpen_ball (continuousOn_diag hgc)
      (ae_mem_ball ae_diskMeasure_norm_le hR)
  have hdb : ∀ᵐ w ∂diskMeasure, ‖g (w, w)‖ ≤ M :=
    ae_diskMeasure_norm_le.mono fun w hw => hM (w, w) hw hw
  have htm : AEStronglyMeasurable g torusMeasure₂ :=
    aestronglyMeasurable_prod ae_circleMeasure_norm_le ae_circleMeasure_norm_le hR hgc
  have htb : ∀ᵐ z ∂torusMeasure₂, ‖g z‖ ≤ M :=
    (ae_prod_norm_le ae_circleMeasure_norm_le ae_circleMeasure_norm_le).mono
      fun z hz => hM z hz.1 hz.2
  -- the Green term `T_n = ∫∫ (-G) 𝒬u_{ε_n}`
  have hfm : ∀ n, AEStronglyMeasurable (fun z : ℂ × ℂ =>
      -greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re)
      (diskMeasure.prod diskMeasure) := fun n =>
    measurable_greenFn.neg.aestronglyMeasurable.mul
      (Complex.continuous_re.comp_aestronglyMeasurable
        (aestronglyMeasurable_prod ae_diskMeasure_norm_le ae_diskMeasure_norm_le hR
          (continuousOn_Qop_regPow (epsSeq_pos n) _ _ hg)))
  have hfi : ∀ n, Integrable (fun z : ℂ × ℂ =>
      -greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re)
      (diskMeasure.prod diskMeasure) := by
    intro n
    obtain ⟨C, -, hC⟩ := exists_bound_of_continuousOn hR
      (continuousOn_Qop_regPow (q := p / 2) (epsSeq_pos n) (-1) 1 hg)
    exact integrable_greenFn_prod.neg.mul_bdd
      (Complex.continuous_re.comp_aestronglyMeasurable
        (aestronglyMeasurable_prod ae_diskMeasure_norm_le ae_diskMeasure_norm_le hR
          (continuousOn_Qop_regPow (epsSeq_pos n) _ _ hg)))
      ((ae_prod_norm_le ae_diskMeasure_norm_le ae_diskMeasure_norm_le).mono fun z hz =>
        (Complex.abs_re_le_norm _).trans (hC z hz.1 hz.2))
  have hfn : ∀ n, 0 ≤ᵐ[diskMeasure.prod diskMeasure] fun z : ℂ × ℂ =>
      -greenFn z.1 z.2 * (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re := fun n =>
    ae_bidisc.mono fun z hz => mul_nonneg (neg_nonneg.2 (greenFn_nonpos hz.1 hz.2))
      (Qop_regPow_eq_re hp (epsSeq_pos n) _ _ (hg _ (mem_ball_of_mem_unitDisc hz.1 hz.2 hR))).2
  -- limits as `ε → 0`
  have hA := tendsto_integral_rpow_epsSeq hdm hdb hp0
  have hB := tendsto_integral_rpow_epsSeq htm htb hp0
  have hT : Tendsto (fun n => ∫ z, -greenFn z.1 z.2 *
      (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re ∂(diskMeasure.prod diskMeasure)) atTop
      (𝓝 ((∫ z, ‖g z‖ ^ p ∂torusMeasure₂ - ∫ w, ‖g (w, w)‖ ^ p ∂diskMeasure) / 2)) := by
    refine ((hB.sub hA).div_const 2).congr fun n => ?_
    rw [defect_eq_eps hp hR hg (epsSeq_pos n)]
    ring
  have hab : ∫ w, ‖g (w, w)‖ ^ p ∂diskMeasure ≤ ∫ z, ‖g z‖ ^ p ∂torusMeasure₂ := by
    have := ge_of_tendsto hT (Eventually.of_forall fun n => integral_nonneg_of_ae (hfn n))
    linarith
  -- Fatou
  have hfatou : ∫⁻ z, ENNReal.ofReal ((p / 2) ^ 2 * (-greenFn z.1 z.2) *
      defectDensity (p / 2) g z) ∂(diskMeasure.prod diskMeasure) ≤
      ENNReal.ofReal ((∫ z, ‖g z‖ ^ p ∂torusMeasure₂ - ∫ w, ‖g (w, w)‖ ^ p ∂diskMeasure) / 2) :=
    calc _ ≤ ∫⁻ z, liminf (fun n => ENNReal.ofReal (-greenFn z.1 z.2 *
          (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re)) atTop
            ∂(diskMeasure.prod diskMeasure) :=
          lintegral_mono_ae (ae_bidisc.mono fun z hz =>
            defect_le_liminf hg (mem_ball_of_mem_unitDisc hz.1 hz.2 hR))
      _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (-greenFn z.1 z.2 *
          (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re)
            ∂(diskMeasure.prod diskMeasure)) atTop :=
          lintegral_liminf_le' fun n => (hfm n).aemeasurable.ennreal_ofReal
      _ = liminf (fun n => ENNReal.ofReal (∫ z, -greenFn z.1 z.2 *
          (Qop (-1) 1 (regPow (p / 2) (epsSeq n) g) z).re
            ∂(diskMeasure.prod diskMeasure))) atTop := by
          congr 1
          funext n
          rw [ofReal_integral_eq_lintegral_ofReal (hfi n) (hfn n)]
      _ = _ := (ENNReal.tendsto_ofReal hT).liminf_eq
  -- conclusion
  have h2 : ∫⁻ z, ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) *
      defectDensity (p / 2) g z) ∂(diskMeasure.prod diskMeasure) =
      2 * ∫⁻ z, ENNReal.ofReal ((p / 2) ^ 2 * (-greenFn z.1 z.2) *
        defectDensity (p / 2) g z) ∂(diskMeasure.prod diskMeasure) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_congr fun z => ?_
    have e : 2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) * defectDensity (p / 2) g z =
        2 * ((p / 2) ^ 2 * (-greenFn z.1 z.2) * defectDensity (p / 2) g z) := by ring
    rw [e, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have ha0 : 0 ≤ ∫ w, ‖g (w, w)‖ ^ p ∂diskMeasure :=
    integral_nonneg fun w => Real.rpow_nonneg (norm_nonneg _) p
  rw [lintegral_enorm_rpow_eq hdm hdb hp0.le, lintegral_enorm_rpow_eq htm htb hp0.le, h2]
  calc _ ≤ ENNReal.ofReal (∫ w, ‖g (w, w)‖ ^ p ∂diskMeasure) + 2 * ENNReal.ofReal
        ((∫ z, ‖g z‖ ^ p ∂torusMeasure₂ - ∫ w, ‖g (w, w)‖ ^ p ∂diskMeasure) / 2) := by
        gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add ha0 (by linarith)]
      congr 1
      ring

end RudinDiag
```
<!-- /lean-source -->
