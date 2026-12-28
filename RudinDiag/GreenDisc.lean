/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Measures
public import RudinDiag.Wirtinger
public import RudinDiag.WP2.LemmaG
public import RudinDiag.WP2.Mollifier
public import RudinDiag.WP2.Kernels
public import RudinDiag.WP2.Radial
public import RudinDiag.WP2.Boundary

/-!
# Green's formulas on the unit disc (Lemmas 2.1 and 3.3)

* `green_representation` — Lemma 2.1(a), the Green representation formula
  `φ(w) = ∫_𝕋 φ P(w,·) dm + ½ ∫_𝔻 G(w,·) Δφ dμ`;
* `green_boundary` — Lemma 2.1(b), the local Douglas formula
  `∫_𝕋 φ dm = ¼ ∫_𝔻 P(w,ζ) Δ(|w-ζ|² φ(w)) dμ(w)`;
* `green_boundary_weighted` — Lemma 3.3, its weighted analogue for `k ≥ 3`;
* `green_boundary_chain` — the uniform statement for `k ≥ 2` with `ν_{k-1}`.

The proofs (blueprint) use Green's second identity on centred discs `|w| < ρ`, proved in
polar coordinates, together with explicit limits `ρ → 1⁻` and a mollification of the
logarithmic singularity.

Blueprint: `blueprint/modules/05-green-disc.md`.  The analytic tools (Lemma G, the approximate
identity, circle means of the kernels, radial derivatives and boundary estimates) live in the
helper files `RudinDiag/WP2/*.lean`; this file adds the measure-theoretic glue (polar
coordinates for `μ`, the link between `m` and circle averages) and the Wirtinger computations of
the Laplacians involved.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian ENNReal Real

namespace RudinDiag

/-! ## Measure-theoretic glue -/

namespace WP2

theorem aestronglyMeasurable_circleMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℂ → E} (hf : ContinuousOn f (sphere 0 1)) :
    AEStronglyMeasurable f circleMeasure := by
  have h := hf.aestronglyMeasurable (μ := circleMeasure) isClosed_sphere.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_circleMeasure_norm_eq_one.mono fun z hz => by simpa using hz)] at h

theorem aestronglyMeasurable_diskMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℂ → E} (hf : ContinuousOn f unitDisc) :
    AEStronglyMeasurable f diskMeasure :=
  (hf.aestronglyMeasurable measurableSet_ball).smul_measure _

theorem integral_diskMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ v, f v ∂diskMeasure = π⁻¹ • ∫ v in unitDisc, f v := by
  rw [diskMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]

theorem integrable_diskMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} :
    Integrable f diskMeasure ↔ IntegrableOn f unitDisc := by
  rw [diskMeasure, integrable_smul_measure (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne'), IntegrableOn]

theorem circleAverage_neg' (g : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage (fun v => -g v) 0 r = -Real.circleAverage g 0 r := by
  simp [Real.circleAverage_def, intervalIntegral.integral_neg]

/-- Polar coordinates for `μ`, for nonnegative functions given by their circle means. -/
theorem lintegral_diskMeasure_ofReal {g : ℂ → ℝ} (hg : Measurable g)
    (hpos : ∀ v : ℂ, ‖v‖ < 1 → 0 ≤ g v)
    (hci : ∀ r ∈ Ioo (0 : ℝ) 1, CircleIntegrable g 0 r) :
    ∫⁻ v, ENNReal.ofReal (g v) ∂diskMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * Real.circleAverage g 0 r) := by
  have hm0 : Measurable fun v => ENNReal.ofReal (g v) := ENNReal.measurable_ofReal.comp hg
  rw [lintegral_diskMeasure_polar hm0]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
  have hm : Measurable fun ζ : ℂ => ENNReal.ofReal (g ((r : ℂ) * ζ)) :=
    ENNReal.measurable_ofReal.comp (hg.comp (measurable_const_mul _))
  rw [lintegral_circleMeasure hm.aemeasurable]
  have hint : IntegrableOn (fun θ => g (circleMap 0 r θ)) (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 (hci r hr)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * π))] fun θ => g (circleMap 0 r θ) :=
    Eventually.of_forall fun θ => hpos _ (by
      rw [norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2)
  have e1 : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (g ((r : ℂ) * circleMap 0 1 θ)) =
      ENNReal.ofReal (∫ θ in Ioc (0 : ℝ) (2 * π), g (circleMap 0 r θ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    simp only [← circleMap_zero_eq_mul]
  have e2 : ∫ θ in Ioc (0 : ℝ) (2 * π), g (circleMap 0 r θ) =
      2 * π * Real.circleAverage g 0 r := by
    rw [Real.circleAverage_def, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul]
    field_simp
  rw [e1, e2, ENNReal.ofReal_mul Real.two_pi_pos.le, ← mul_assoc (ENNReal.ofReal (2 * π))⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ENNReal.ofReal_mul (by linarith [hr.1])]

theorem measurable_poisson_left (ζ : ℂ) : Measurable fun w => poisson w ζ := by
  unfold poisson
  fun_prop

theorem measurable_poisson_right (w : ℂ) : Measurable fun ζ => poisson w ζ := by
  unfold poisson
  fun_prop

theorem measurable_greenFn_right (w : ℂ) : Measurable fun v => greenFn w v := by
  unfold greenFn
  fun_prop

theorem poisson_nonneg_of_norm_le {w ζ : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ poisson w ζ := by
  unfold poisson
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [norm_nonneg w]

theorem integral_Ioo_two_mul : ∫ r in Ioo (0 : ℝ) 1, 2 * r = 1 := by
  rw [setIntegral_Ioo_eq_intervalIntegral zero_le_one, intervalIntegral.integral_const_mul,
    integral_id]
  norm_num

end WP2

/-! ## The kernels -/

theorem poisson_pos {w ζ : ℂ} (hw : w ∈ unitDisc) (hζ : ‖ζ‖ = 1) : 0 < poisson w ζ := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hne : ζ - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hζ; linarith
  unfold poisson
  apply div_pos
  · nlinarith [norm_nonneg w]
  · positivity

theorem integral_poisson {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ ζ, poisson w ζ ∂circleMeasure = 1 := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  rw [integral_circleMeasure (WP2.measurable_poisson_right w).aestronglyMeasurable]
  exact WP2.circleAverage_poisson_right hw'

theorem greenFn_symm (z₁ z₂ : ℂ) : greenFn z₁ z₂ = greenFn z₂ z₁ := by
  unfold greenFn
  congr 1
  rw [norm_div, norm_div, norm_sub_rev z₁ z₂]
  congr 1
  rw [← Complex.norm_conj (1 - z₁ * conj z₂)]
  simp [map_sub, mul_comm]

/-- `|1 - z₁ z̄₂|² - |z₁ - z₂|² = (1 - |z₁|²)(1 - |z₂|²)`. -/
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

theorem WP2.circleIntegrable_greenFn (w : ℂ) (r : ℝ) :
    CircleIntegrable (fun v => greenFn w v) 0 r := by
  have e : (fun v => greenFn w v) = fun v => Real.log ‖(v - w) / (1 - v * conj w)‖ :=
    funext fun v => by rw [greenFn_symm]; rfl
  rw [e]
  exact MeromorphicOn.circleIntegrable_log_norm (fun z _ => by fun_prop)

/-- `P(·,ζ)` has circle means `1` on circles `|v| = ρ < 1` (mean-value property). -/
theorem circleAverage_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.circleAverage (fun v => poisson v ζ) 0 ρ = 1 :=
  WP2.circleAverage_poisson_left' hζ hρ

theorem WP2.lintegral_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫⁻ w, ENNReal.ofReal (poisson w ζ) ∂diskMeasure = 1 := by
  rw [WP2.lintegral_diskMeasure_ofReal (WP2.measurable_poisson_left ζ)
    (fun v hv => WP2.poisson_nonneg_of_norm_le hv.le)]
  · rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun r => ENNReal.ofReal (2 * r))
      (fun r hr => by
        rw [circleAverage_poisson_left hζ (by rw [abs_of_pos hr.1]; exact hr.2), mul_one]),
      ← ofReal_integral_eq_lintegral_ofReal, WP2.integral_Ioo_two_mul, ENNReal.ofReal_one]
    · exact ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg zero_le_two hr.1.le
  · intro r hr
    refine ContinuousOn.circleIntegrable' ((WP2.continuous_poisson_left_on ζ).mono ?_)
    intro v hv h
    rw [mem_sphere, dist_zero_right, abs_of_pos hr.1, h, hζ] at hv
    exact hr.2.ne' hv

theorem WP2.ae_poisson_nonneg (ζ : ℂ) : 0 ≤ᵐ[diskMeasure] fun w => poisson w ζ :=
  ae_diskMeasure_mem.mono fun v hv =>
    WP2.poisson_nonneg_of_norm_le (by simpa using (mem_ball_zero_iff.1 hv).le)

theorem integrable_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Integrable (fun w => poisson w ζ) diskMeasure := by
  refine ⟨(WP2.measurable_poisson_left ζ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (WP2.ae_poisson_nonneg ζ), WP2.lintegral_poisson_left hζ]
  exact ENNReal.one_lt_top

theorem integral_poisson_left {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, poisson w ζ ∂diskMeasure = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (WP2.ae_poisson_nonneg ζ)
    (WP2.measurable_poisson_left ζ).aestronglyMeasurable, WP2.lintegral_poisson_left hζ,
    ENNReal.toReal_one]

theorem WP2.lintegral_neg_greenFn {w : ℂ} (hw : ‖w‖ < 1) :
    ∫⁻ v, ENNReal.ofReal (-greenFn w v) ∂diskMeasure = ENNReal.ofReal ((1 - ‖w‖ ^ 2) / 2) := by
  have hw' : w ∈ unitDisc := by simpa using hw
  rw [WP2.lintegral_diskMeasure_ofReal (g := fun v => -greenFn w v)
    (WP2.measurable_greenFn_right w).neg
    (fun v hv => neg_nonneg.2 (greenFn_nonpos hw' (by simpa using hv)))
    (fun r _ => (WP2.circleIntegrable_greenFn w r).neg)]
  have hint : IntegrableOn (fun r : ℝ => -(2 * r * Real.log (max r ‖w‖))) (Ioo 0 1) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (WP2.intervalIntegrable_two_mul_log_max (norm_nonneg w) hw.le)).neg).mono_set
      Ioo_subset_Ioc_self
  rw [setLIntegral_congr_fun measurableSet_Ioo
      (g := fun r => ENNReal.ofReal (-(2 * r * Real.log (max r ‖w‖))))
      (fun r hr => by
        rw [WP2.circleAverage_neg', WP2.circleAverage_greenFn hw hr.1 hr.2.le, mul_neg]),
    ← ofReal_integral_eq_lintegral_ofReal hint, integral_neg,
    setIntegral_Ioo_eq_intervalIntegral zero_le_one,
    WP2.integral_two_mul_log_max (norm_nonneg w) hw.le]
  · ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1 : Real.log (max r ‖w‖) ≤ 0 :=
      Real.log_nonpos (le_max_of_le_left hr.1.le) (max_le hr.2.le hw.le)
    rw [Pi.zero_apply]
    nlinarith [hr.1]

theorem integrable_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    Integrable (fun v => greenFn w v) diskMeasure := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hnn : 0 ≤ᵐ[diskMeasure] fun v => -greenFn w v :=
    ae_diskMeasure_mem.mono fun v hv => neg_nonneg.2 (greenFn_nonpos hw hv)
  have h : Integrable (fun v => -greenFn w v) diskMeasure := by
    refine ⟨(WP2.measurable_greenFn_right w).neg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, WP2.lintegral_neg_greenFn hw']
    exact ENNReal.ofReal_lt_top
  simpa using h.neg

/-! ## Tools -/

/-- Polar coordinates on a centred disc. -/
theorem integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {ρ : ℝ} :
    ∫ v in ball (0 : ℂ) ρ, f v =
      ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2) :=
  WP2.integral_ball_eq_polar' f

/-- **Lemma G**: Green's second identity on the centred disc `|v| < ρ`. -/
theorem integral_ball_green_second {A B : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hA : ContDiffOn ℝ 2 A (ball 0 ρ')) (hB : ContDiffOn ℝ 2 B (ball 0 ρ')) :
    ∫ v in ball (0 : ℂ) ρ, (A v * Δ B v - B v * Δ A v) =
      (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (A (circleMap 0 ρ θ) * fderiv ℝ B (circleMap 0 ρ θ) (circleMap 0 1 θ) -
          B (circleMap 0 ρ θ) * fderiv ℝ A (circleMap 0 ρ θ) (circleMap 0 1 θ)) :=
  WP2.integral_ball_green_second' hρ hρρ' hA hB

/-- The approximate identity `2η/(|v-w|²+η)²`, with `η = c⁻²`, `c → ∞`. -/
theorem tendsto_integral_mollifier {ψ : ℂ → ℂ} {w : ℂ} (hw : w ∈ unitDisc)
    (hψ : ContinuousOn ψ (closedBall 0 1)) :
    Tendsto (fun c : ℝ => ∫ v in unitDisc,
        ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * ψ v)
      atTop (𝓝 (2 * π * ψ w)) :=
  WP2.tendsto_integral_mollifier' hw hψ

/-! ### Wirtinger computations of Laplacians -/

namespace WP2

theorem differentiableAt_sub_const' (c z : ℂ) : DifferentiableAt ℝ (fun x : ℂ => x - c) z :=
  differentiableAt_id.sub_const c

theorem differentiableAt_conj_sub_const (c z : ℂ) :
    DifferentiableAt ℝ (fun x : ℂ => conj (x - c)) z :=
  (differentiableAt_id.sub_const c).star

theorem wirt_sub_const' (c z : ℂ) : wirt (fun x => x - c) z = 1 := by
  have h : DifferentiableAt ℂ (fun x : ℂ => x - c) z := differentiableAt_id.sub_const c
  rw [wirt_of_differentiableAt h]
  simp

theorem wirtBar_sub_const' (c z : ℂ) : wirtBar (fun x => x - c) z = 0 :=
  wirtBar_of_differentiableAt (differentiableAt_id.sub_const c : DifferentiableAt ℂ _ z)

theorem wirt_conj_sub_const (c z : ℂ) : wirt (fun x => conj (x - c)) z = 0 := by
  rw [wirt_conj, wirtBar_sub_const', map_zero]

theorem wirtBar_conj_sub_const (c z : ℂ) : wirtBar (fun x => conj (x - c)) z = 1 := by
  rw [wirtBar_conj, wirt_sub_const', map_one]

/-- `N(x) = |x - c|²` as a complex polynomial in `x, x̄`. -/
def normSqSub (c x : ℂ) : ℂ := (x - c) * conj (x - c)

theorem normSqSub_eq (c x : ℂ) : normSqSub c x = ((‖x - c‖ ^ 2 : ℝ) : ℂ) := by
  rw [normSqSub, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem differentiableAt_normSqSub (c z : ℂ) : DifferentiableAt ℝ (normSqSub c) z :=
  (differentiableAt_sub_const' c z).mul (differentiableAt_conj_sub_const c z)

theorem contDiff_normSqSub (c : ℂ) : ContDiff ℝ 2 (normSqSub c) := by
  have h1 : ContDiff ℝ 2 (fun x : ℂ => x - c) := contDiff_id.sub contDiff_const
  exact h1.mul (Complex.conjCLE.contDiff.comp h1)

theorem wirt_normSqSub (c z : ℂ) : wirt (normSqSub c) z = conj (z - c) := by
  change wirt (fun x => (x - c) * conj (x - c)) z = _
  rw [wirt_mul (differentiableAt_sub_const' c z) (differentiableAt_conj_sub_const c z),
    wirt_sub_const', wirt_conj_sub_const]
  ring

theorem wirtBar_normSqSub (c z : ℂ) : wirtBar (normSqSub c) z = z - c := by
  change wirtBar (fun x => (x - c) * conj (x - c)) z = _
  rw [wirtBar_mul (differentiableAt_sub_const' c z) (differentiableAt_conj_sub_const c z),
    wirtBar_sub_const', wirtBar_conj_sub_const]
  ring

theorem wirt_normSqSub_pow (c z : ℂ) (n : ℕ) :
    wirt (fun x => normSqSub c x ^ n) z = n * normSqSub c z ^ (n - 1) * conj (z - c) := by
  have := wirt_comp (F := fun y : ℂ => y ^ n) (differentiableAt_pow n)
    (differentiableAt_normSqSub c z)
  rw [deriv_pow_field, wirt_normSqSub] at this
  exact this

theorem wirtBar_normSqSub_pow (c z : ℂ) (n : ℕ) :
    wirtBar (fun x => normSqSub c x ^ n) z = n * normSqSub c z ^ (n - 1) * (z - c) := by
  have := wirtBar_comp (F := fun y : ℂ => y ^ n) (differentiableAt_pow n)
    (differentiableAt_normSqSub c z)
  rw [deriv_pow_field, wirtBar_normSqSub] at this
  exact this

theorem wirt_wirtBar_normSqSub_pow (c z : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    wirt (fun x => (m : ℂ) * normSqSub c x ^ (m - 1) * (x - c)) z =
      (m : ℂ) ^ 2 * normSqSub c z ^ (m - 1) := by
  have hd0 : DifferentiableAt ℝ (fun x => normSqSub c x ^ (m - 1)) z :=
    (differentiableAt_normSqSub c z).pow _
  have hd1 : DifferentiableAt ℝ (fun x => (m : ℂ) * normSqSub c x ^ (m - 1)) z :=
    hd0.const_mul _
  rw [wirt_mul hd1 (differentiableAt_sub_const' c z), wirt_const_mul _ hd0,
    wirt_normSqSub_pow, wirt_sub_const']
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases n with _ | n
  · simp
  · have h : conj (z - c) * (z - c) = normSqSub c z := by rw [normSqSub]; ring
    simp only [Nat.add_sub_cancel]
    rw [show n + 1 = n + 1 from rfl, pow_succ (normSqSub c z) n, ← h]
    push_cast
    ring

theorem contDiffAt_two_wirtBar_one {φ : ℂ → ℂ} {v : ℂ} (hφ : ContDiffAt ℝ 2 φ v) :
    ContDiffAt ℝ 1 (wirtBar φ) v :=
  contDiffAt_wirtBar (n := 1) (by exact_mod_cast hφ)

theorem contDiffAt_two_wirt_one {φ : ℂ → ℂ} {v : ℂ} (hφ : ContDiffAt ℝ 2 φ v) :
    ContDiffAt ℝ 1 (wirt φ) v :=
  contDiffAt_wirt (n := 1) (by exact_mod_cast hφ)

/-- `Δ(|v-ζ|^{2k-2} φ) = |v-ζ|^{2k-4} W̃_k φ` (one-variable `W_k`), valid at every point. -/
theorem laplacian_norm_sub_pow_mul' {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ} {ζ v : ℂ}
    (hφ : ContDiffAt ℝ 2 φ v) :
    Δ (fun x => ((‖x - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ x) v =
      ((‖v - ζ‖ ^ (2 * k - 4) : ℝ) : ℂ) *
        (4 * (((k : ℂ) - 1) ^ 2 * φ v +
          ((k : ℂ) - 1) * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
          ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hF : (fun x => ((‖x - ζ‖ ^ (2 * (m + 1) - 2) : ℝ) : ℂ) * φ x) =
      fun x => normSqSub ζ x ^ m * φ x := by
    funext x
    rw [show 2 * (m + 1) - 2 = 2 * m by omega, pow_mul, ofReal_pow, normSqSub_eq]
  have hN : ContDiff ℝ 2 (fun x => normSqSub ζ x ^ m) := (contDiff_normSqSub ζ).pow m
  rw [hF, laplacian_eq_four_wirt_wirtBar (hN.contDiffAt.mul hφ)]
  have hev : ∀ᶠ x in 𝓝 v, DifferentiableAt ℝ φ x :=
    (hφ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have h1 : wirtBar (fun x => normSqSub ζ x ^ m * φ x) =ᶠ[𝓝 v]
      fun x => ((m : ℂ) * normSqSub ζ x ^ (m - 1) * (x - ζ)) * φ x +
        normSqSub ζ x ^ m * wirtBar φ x := by
    filter_upwards [hev] with x hx
    have hdN : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ m) x :=
      (differentiableAt_normSqSub ζ x).pow m
    rw [wirtBar_mul hdN hx, wirtBar_normSqSub_pow]
  have hdφ : DifferentiableAt ℝ φ v := hφ.differentiableAt (by simp)
  have hdφ' : DifferentiableAt ℝ (wirtBar φ) v :=
    (contDiffAt_two_wirtBar_one hφ).differentiableAt (by simp)
  have hd0 : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ (m - 1)) v :=
    (differentiableAt_normSqSub ζ v).pow _
  have hd2 : DifferentiableAt ℝ (fun x => (m : ℂ) * normSqSub ζ x ^ (m - 1) * (x - ζ)) v :=
    (hd0.const_mul _).mul (differentiableAt_sub_const' ζ v)
  have hd3 : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ m) v :=
    (differentiableAt_normSqSub ζ v).pow _
  have hp1 : DifferentiableAt ℝ
      (fun x => (m : ℂ) * normSqSub ζ x ^ (m - 1) * (x - ζ) * φ x) v := hd2.mul hdφ
  have hp2 : DifferentiableAt ℝ (fun x => normSqSub ζ x ^ m * wirtBar φ x) v := hd3.mul hdφ'
  rw [wirt_congr h1, wirt_add hp1 hp2, wirt_mul hd2 hdφ, wirt_mul hd3 hdφ',
    wirt_wirtBar_normSqSub_pow ζ v hm, wirt_normSqSub_pow]
  rw [show 2 * (m + 1) - 4 = 2 * (m - 1) by omega, pow_mul, ofReal_pow, ← normSqSub_eq]
  have hpow : normSqSub ζ v ^ m = normSqSub ζ v ^ (m - 1) * normSqSub ζ v := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hpow]
  push_cast
  ring

/-! ### `Δ (P^m)` -/

/-- The Herglotz kernel `H(u) = (ζ+u)/(ζ-u)` and its derivative. -/
theorem hasDerivAt_herglotz {ζ u : ℂ} (hu : u ≠ ζ) :
    HasDerivAt (fun x => (ζ + x) / (ζ - x)) (2 * ζ / (ζ - u) ^ 2) u := by
  have hne : ζ - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  refine (((hasDerivAt_id u).const_add ζ).div ((hasDerivAt_id u).const_sub ζ) hne).congr_deriv ?_
  simp only [id]
  congr 1
  ring

theorem poisson_ofReal_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (u : ℂ) :
    ((poisson u ζ : ℝ) : ℂ) = (2 : ℂ)⁻¹ * ((ζ + u) / (ζ - u) + conj ((ζ + u) / (ζ - u))) := by
  rw [poisson_eq_re hζ, Complex.re_eq_add_conj]
  ring

theorem wirtBar_poisson {ζ u : ℂ} (hζ : ‖ζ‖ = 1) (hu : u ≠ ζ) :
    wirtBar (fun x => ((poisson x ζ : ℝ) : ℂ)) u = (2 : ℂ)⁻¹ * conj (2 * ζ / (ζ - u) ^ 2) := by
  have hH := hasDerivAt_herglotz (ζ := ζ) hu
  have hdH : DifferentiableAt ℂ (fun x => (ζ + x) / (ζ - x)) u := hH.differentiableAt
  have hdHr : DifferentiableAt ℝ (fun x => (ζ + x) / (ζ - x)) u := hdH.restrictScalars ℝ
  have hdHc : DifferentiableAt ℝ (fun x => conj ((ζ + x) / (ζ - x))) u := hdHr.star
  have e : (fun x => ((poisson x ζ : ℝ) : ℂ)) =
      fun x => (2 : ℂ)⁻¹ * ((ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) :=
    funext (poisson_ofReal_eq hζ)
  have hsum : DifferentiableAt ℝ
      (fun x => (ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) u := hdHr.add hdHc
  rw [e, wirtBar_const_mul _ hsum, wirtBar_add hdHr hdHc,
    wirtBar_of_differentiableAt hdH, wirtBar_conj, wirt_of_differentiableAt hdH, hH.deriv,
    zero_add]

theorem wirt_poisson {ζ u : ℂ} (hζ : ‖ζ‖ = 1) (hu : u ≠ ζ) :
    wirt (fun x => ((poisson x ζ : ℝ) : ℂ)) u = (2 : ℂ)⁻¹ * (2 * ζ / (ζ - u) ^ 2) := by
  have hH := hasDerivAt_herglotz (ζ := ζ) hu
  have hdH : DifferentiableAt ℂ (fun x => (ζ + x) / (ζ - x)) u := hH.differentiableAt
  have hdHr : DifferentiableAt ℝ (fun x => (ζ + x) / (ζ - x)) u := hdH.restrictScalars ℝ
  have hdHc : DifferentiableAt ℝ (fun x => conj ((ζ + x) / (ζ - x))) u := hdHr.star
  have e : (fun x => ((poisson x ζ : ℝ) : ℂ)) =
      fun x => (2 : ℂ)⁻¹ * ((ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) :=
    funext (poisson_ofReal_eq hζ)
  have hsum : DifferentiableAt ℝ
      (fun x => (ζ + x) / (ζ - x) + conj ((ζ + x) / (ζ - x))) u := hdHr.add hdHc
  rw [e, wirt_const_mul _ hsum, wirt_add hdHr hdHc, wirt_conj, wirtBar_of_differentiableAt hdH,
    wirt_of_differentiableAt hdH, hH.deriv, map_zero, add_zero]

/-- `Δ(P(·,ζ)^m) = m(m-1) P^{m-2} |H'|²` off `ζ`. -/
theorem laplacian_poisson_pow {ζ v : ℂ} (hζ : ‖ζ‖ = 1) (hv : v ≠ ζ) {m : ℕ} (hm : 1 ≤ m) :
    Δ (fun x => ((poisson x ζ ^ m : ℝ) : ℂ)) v =
      (m : ℂ) * ((m : ℂ) - 1) * ((poisson v ζ : ℝ) : ℂ) ^ (m - 2) *
        ((4 / ‖ζ - v‖ ^ 4 : ℝ) : ℂ) := by
  set Pc : ℂ → ℂ := fun x => ((poisson x ζ : ℝ) : ℂ) with hPc
  have e : (fun x => ((poisson x ζ ^ m : ℝ) : ℂ)) = fun x => Pc x ^ m := by
    funext x; simp [hPc]
  have hPcd : ∀ {u : ℂ}, u ≠ ζ → ContDiffAt ℝ 2 Pc u := fun hu =>
    contDiffAt_ofReal_comp (contDiffAt_poisson_left hu)
  rw [e, laplacian_eq_four_wirt_wirtBar ((hPcd hv).pow m)]
  have hopen : ∀ᶠ u in 𝓝 v, u ≠ ζ := isOpen_ne.mem_nhds hv
  set H' : ℂ → ℂ := fun u => 2 * ζ / (ζ - u) ^ 2 with hH'
  have h1 : wirtBar (fun x => Pc x ^ m) =ᶠ[𝓝 v]
      fun u => ((m : ℂ) * Pc u ^ (m - 1)) * ((2 : ℂ)⁻¹ * conj (H' u)) := by
    filter_upwards [hopen] with u hu
    have := wirtBar_comp (F := fun y : ℂ => y ^ m) (differentiableAt_pow m)
      ((hPcd hu).differentiableAt (by simp))
    rw [deriv_pow_field, wirtBar_poisson hζ hu] at this
    exact this
  have hdP : DifferentiableAt ℝ Pc v := (hPcd hv).differentiableAt (by simp)
  have hdP1 : DifferentiableAt ℝ (fun u => Pc u ^ (m - 1)) v := hdP.pow _
  have hH'd : DifferentiableAt ℂ H' v := by
    have hne : (ζ - v) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hv))
    have hden : DifferentiableAt ℂ (fun u : ℂ => (ζ - u) ^ 2) v := by fun_prop
    exact (differentiableAt_const (2 * ζ)).div hden hne
  have hH'c : DifferentiableAt ℝ (fun u => conj (H' u)) v := (hH'd.restrictScalars ℝ).star
  rw [wirt_congr h1, wirt_mul ((hdP1.const_mul _)) (hH'c.const_mul _),
    wirt_const_mul _ hdP1, wirt_const_mul _ hH'c, wirt_conj, wirtBar_of_differentiableAt hH'd]
  have := wirt_comp (F := fun y : ℂ => y ^ (m - 1)) (differentiableAt_pow (m - 1)) hdP
  rw [deriv_pow_field, wirt_poisson hζ hv] at this
  rw [this]
  have hnorm : H' v * conj (H' v) = ((4 / ‖ζ - v‖ ^ 4 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hH']
    simp only [norm_div, norm_mul, norm_pow, hζ, Complex.norm_ofNat]
    push_cast
    ring
  rw [← hnorm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, show n + 1 + 1 - 2 = n by omega, map_zero, mul_zero, add_zero]
    push_cast
    ring

/-! ### `Δ K_η` -/

theorem ofReal_molKernel (w : ℂ) {η : ℝ} (hη : 0 < η) (x : ℂ) :
    ((molKernel w η x : ℝ) : ℂ) = (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η) -
      ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ) := by
  have hpos : 0 ≤ ‖x - w‖ ^ 2 + η := by positivity
  rw [molKernel, ofReal_sub, ofReal_mul, Complex.ofReal_log hpos, normSqSub_eq]
  push_cast
  ring

theorem slitPlane_normSqSub_add (w x : ℂ) {η : ℝ} (hη : 0 < η) :
    normSqSub w x + η ∈ slitPlane := by
  rw [normSqSub_eq, ← ofReal_add]
  exact Complex.ofReal_mem_slitPlane.2 (by positivity)

theorem wirtBar_log_normSqSub_add (w u : ℂ) {η : ℝ} (hη : 0 < η) :
    wirtBar (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) u =
      (2 : ℂ)⁻¹ * ((normSqSub w u + η)⁻¹ * (u - w)) := by
  have hN : DifferentiableAt ℝ (fun x => normSqSub w x + η) u :=
    (differentiableAt_normSqSub w u).add_const _
  have hlog : DifferentiableAt ℂ Complex.log (normSqSub w u + η) :=
    (Complex.hasDerivAt_log (slitPlane_normSqSub_add w u hη)).differentiableAt
  have hlogR : DifferentiableAt ℝ Complex.log (normSqSub w u + η) := hlog.restrictScalars ℝ
  have hcomp : DifferentiableAt ℝ (fun x => Complex.log (normSqSub w x + η)) u := by
    have := hlogR.comp u hN
    exact this
  rw [wirtBar_const_mul _ hcomp, wirtBar_comp (φ := fun x => normSqSub w x + η) hlog hN,
    (Complex.hasDerivAt_log (slitPlane_normSqSub_add w u hη)).deriv,
    wirtBar_add (differentiableAt_normSqSub w u) (differentiableAt_const _),
    wirtBar_normSqSub, wirtBar_of_differentiableAt (differentiableAt_const _), add_zero]

theorem laplacian_log_normSqSub_add (w v : ℂ) {η : ℝ} (hη : 0 < η) :
    Δ (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) v =
      ((2 * η / (‖v - w‖ ^ 2 + η) ^ 2 : ℝ) : ℂ) := by
  have hreal : (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) =
      fun x => ((2⁻¹ * Real.log (‖x - w‖ ^ 2 + η) : ℝ) : ℂ) := by
    funext x
    have hpos : 0 ≤ ‖x - w‖ ^ 2 + η := by positivity
    rw [ofReal_mul, Complex.ofReal_log hpos, normSqSub_eq]
    push_cast
    ring
  have hcd : ContDiffAt ℝ 2 (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) v := by
    rw [hreal]
    refine contDiffAt_ofReal_comp (contDiffAt_const.mul (ContDiffAt.log ?_ (by positivity)))
    exact ((contDiff_norm_sq ℝ).contDiffAt.comp v (contDiffAt_id.sub contDiffAt_const)).add
      contDiffAt_const
  rw [laplacian_eq_four_wirt_wirtBar hcd]
  have e : wirtBar (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) =
      fun u => (2 : ℂ)⁻¹ * ((normSqSub w u + η)⁻¹ * (u - w)) :=
    funext fun u => wirtBar_log_normSqSub_add w u hη
  have hne : normSqSub w v + η ≠ 0 := slitPlane_ne_zero (slitPlane_normSqSub_add w v hη)
  have hN : DifferentiableAt ℝ (fun x => normSqSub w x + η) v :=
    (differentiableAt_normSqSub w v).add_const _
  have hinv : DifferentiableAt ℝ (fun x => (normSqSub w x + η)⁻¹) v := by
    have := (differentiableAt_inv (𝕜 := ℝ) hne).comp v hN
    exact this
  have hprod : DifferentiableAt ℝ (fun x => (normSqSub w x + η)⁻¹ * (x - w)) v :=
    hinv.mul (differentiableAt_sub_const' w v)
  rw [e, wirt_const_mul _ hprod, wirt_mul hinv (differentiableAt_sub_const' w v),
    wirt_sub_const', wirt_comp (F := fun y : ℂ => y⁻¹) (φ := fun x => normSqSub w x + η)
      (differentiableAt_inv (𝕜 := ℂ) hne) hN,
    deriv_inv,
    wirt_add (differentiableAt_normSqSub w v) (differentiableAt_const _), wirt_normSqSub,
    wirt_of_differentiableAt (differentiableAt_const _), deriv_const, add_zero]
  have hc : conj (v - w) * (v - w) = normSqSub w v := by rw [normSqSub, mul_comm]
  rw [mul_assoc _ (conj (v - w)), hc]
  rw [normSqSub_eq] at hne ⊢
  push_cast at hne ⊢
  field_simp
  ring

/-- `Δ K_η = 2η/(|v-w|²+η)²` where `K_η` is smooth. -/
theorem laplacian_molKernel {w v : ℂ} {η : ℝ} (hη : 0 < η) (hv : 1 - conj w * v ≠ 0) :
    Δ (fun x => ((molKernel w η x : ℝ) : ℂ)) v = ((2 * η / (‖v - w‖ ^ 2 + η) ^ 2 : ℝ) : ℂ) := by
  have e : (fun x => ((molKernel w η x : ℝ) : ℂ)) =
      (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) -
        fun x => ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ) :=
    funext fun x => ofReal_molKernel w hη x
  have hH := (harmonicAt_log_norm_one_sub hv).comp_CLM ofRealCLM
  have h2 : ContDiffAt ℝ 2 (fun x => ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ)) v := hH.1
  have h1 : ContDiffAt ℝ 2 (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) v := by
    have : (fun x => (2 : ℂ)⁻¹ * Complex.log (normSqSub w x + η)) =
        fun x => ((molKernel w η x : ℝ) : ℂ) + ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ) := by
      funext x
      rw [ofReal_molKernel w hη x]
      ring
    rw [this]
    exact (contDiffAt_ofReal_comp (contDiffAt_molKernel hη hv)).add h2
  rw [e, ContDiffAt.laplacian_sub h1 h2, laplacian_log_normSqSub_add w v hη]
  have h0 : Δ (fun x => ((Real.log ‖1 - conj w * x‖ : ℝ) : ℂ)) v = 0 := hH.2.eq_of_nhds
  rw [h0, sub_zero]

end WP2

/-- `Δ(|v-ζ|^{2k-2} φ) = |v-ζ|^{2k-4} W̃_k φ` (one-variable `W_k`), valid at every point. -/
theorem laplacian_norm_sub_pow_mul {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ} {ζ v : ℂ}
    (hφ : ContDiffAt ℝ 2 φ v) :
    Δ (fun x => ((‖x - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ x) v =
      ((‖v - ζ‖ ^ (2 * k - 4) : ℝ) : ℂ) *
        (4 * (((k : ℂ) - 1) ^ 2 * φ v +
          ((k : ℂ) - 1) * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
          ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)) :=
  WP2.laplacian_norm_sub_pow_mul' hk hφ

/-! ## Green's formulas -/

namespace WP2

/-! ### The mollified Green identity and its limit -/

theorem exists_radius {w : ℂ} (hw : ‖w‖ < 1) {R : ℝ} (hR : 1 < R) :
    ∃ ρ', 1 < ρ' ∧ ρ' ≤ R ∧ ρ' * ‖w‖ < 1 := by
  refine ⟨min R (2 / (1 + ‖w‖)), lt_min hR ?_, min_le_left _ _, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · calc min R (2 / (1 + ‖w‖)) * ‖w‖ ≤ 2 / (1 + ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)
      _ < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
          linarith

theorem one_sub_conj_mul_ne_zero_of_lt {w v : ℂ} {ρ' : ℝ} (hρ'w : ρ' * ‖w‖ < 1)
    (hv : ‖v‖ < ρ') : 1 - conj w * v ≠ 0 := by
  intro h
  have : ‖conj w * v‖ = 1 := by
    rw [sub_eq_zero] at h
    rw [← h, norm_one]
  rw [norm_mul, Complex.norm_conj] at this
  nlinarith [norm_nonneg w, norm_nonneg v]

theorem contDiffOn_molA {w : ℂ} {ρ' : ℝ} (hρ'w : ρ' * ‖w‖ < 1) {c : ℝ} (hc : c ≠ 0) :
    ContDiffOn ℝ 2 (fun v => ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ)) (ball 0 ρ') := fun v hv =>
  (contDiffAt_ofReal_comp (contDiffAt_molKernel (by positivity)
    (one_sub_conj_mul_ne_zero_of_lt hρ'w (by simpa using hv)))).contDiffWithinAt

theorem integrableOn_unitDisc_of_continuousOn {f : ℂ → ℂ} {ρ' : ℝ} (h1 : 1 < ρ')
    (hf : ContinuousOn f (ball 0 ρ')) : IntegrableOn f unitDisc :=
  ((hf.mono (closedBall_subset_ball h1)).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

/-- Lemma G for `K_η` and `φ` on the unit disc. -/
theorem green_repr_identity {φ : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) {ρ' : ℝ} (h1 : 1 < ρ')
    (hρ'w : ρ' * ‖w‖ < 1) (hφ : ContDiffOn ℝ 2 φ (ball 0 ρ')) {c : ℝ} (hc : c ≠ 0) :
    (∫ v in unitDisc, ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ) * Δ φ v) -
        ∫ v in unitDisc, ((2 * (c ^ 2)⁻¹ / (‖v - w‖ ^ 2 + (c ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) * φ v =
      ∫ θ in (0 : ℝ)..2 * π, (((molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ) : ℝ) : ℂ) *
          fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) -
        φ (circleMap 0 1 θ) * (molRay w (c ^ 2)⁻¹ θ : ℂ)) := by
  have hη : 0 < (c ^ 2)⁻¹ := by positivity
  have hA := contDiffOn_molA hρ'w hc
  have hG := integral_ball_green_second' one_pos h1 hA hφ
  have hmem : ∀ θ : ℝ, circleMap 0 1 θ ∈ ball (0 : ℂ) ρ' := fun θ => by
    simpa using h1
  have hrad : ∀ θ : ℝ, fderiv ℝ (fun v => ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ))
      (circleMap 0 1 θ) (circleMap 0 1 θ) = (molRay w (c ^ 2)⁻¹ θ : ℂ) := fun θ =>
    fderiv_radial_eq ((hA.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hmem θ))) ((hasDerivAt_molKernel_ray hw hη.le θ).ofReal_comp)
  simp only [hrad, ofReal_one, one_mul] at hG
  rw [← hG, ← integral_sub]
  · refine setIntegral_congr_fun measurableSet_ball (fun v hv => ?_)
    have hv' : ‖v‖ < ρ' := by
      have : ‖v‖ < 1 := by simpa using hv
      linarith
    rw [laplacian_molKernel hη (one_sub_conj_mul_ne_zero_of_lt hρ'w hv'), mul_comm (φ v)]
  · exact integrableOn_unitDisc_of_continuousOn h1
      (hA.continuousOn.mul (continuousOn_laplacian_of_contDiffOn_ball hφ))
  · refine integrableOn_unitDisc_of_continuousOn h1 (ContinuousOn.mul ?_ hφ.continuousOn)
    refine (continuous_ofReal.comp (Continuous.div continuous_const (by fun_prop)
      (fun v => by positivity))).continuousOn

theorem eventually_inv_sq_le_one : ∀ᶠ c : ℝ in atTop, 0 < (c ^ 2)⁻¹ ∧ (c ^ 2)⁻¹ ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1] with c hc
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hc)⟩

theorem ae_ne_restrict (w : ℂ) (s : Set ℂ) : ∀ᵐ v ∂(volume.restrict s), v ≠ w :=
  ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton w))

/-- The interior term: `∫_𝔻 K_η Δφ → ∫_𝔻 G(w,·) Δφ` (dominated convergence). -/
theorem tendsto_green_repr_interior {φ : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) {ρ' : ℝ} (h1 : 1 < ρ')
    (hρ'w : ρ' * ‖w‖ < 1) (hφ : ContDiffOn ℝ 2 φ (ball 0 ρ')) :
    Tendsto (fun c : ℝ => ∫ v in unitDisc, ((molKernel w (c ^ 2)⁻¹ v : ℝ) : ℂ) * Δ φ v) atTop
      (𝓝 (∫ v in unitDisc, (greenFn w v : ℂ) * Δ φ v)) := by
  have hΔ := continuousOn_laplacian_of_contDiffOn_ball hφ
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hΔ.mono (closedBall_subset_ball h1))
  set Cm := |2⁻¹ * Real.log 5 - Real.log (1 - ‖w‖)|
  have : IsFiniteMeasure (volume.restrict unitDisc) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hGi : Integrable (fun v => greenFn w v) (volume.restrict unitDisc) :=
    integrable_diskMeasure_iff.1 (integrable_greenFn (by simpa using hw))
  refine tendsto_integral_filter_of_dominated_convergence (fun v => (|greenFn w v| + Cm) * C₂)
    ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with c hc
    exact (((contDiffOn_molA hρ'w hc).continuousOn.mul hΔ).mono
      (ball_subset_ball h1.le)).aestronglyMeasurable measurableSet_ball
  · filter_upwards [eventually_inv_sq_le_one] with c hc
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_restrict w unitDisc] with v hv hvw
    have hv' : ‖v‖ < 1 := by simpa using hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_molKernel_le hw hv' hvw hc.1 hc.2)
      (hC₂ v (ball_subset_closedBall hv)) (norm_nonneg _) (by positivity)
  · exact (hGi.abs.add (integrable_const Cm)).mul_const C₂
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_restrict w unitDisc] with v hv hvw
    have hv' : ‖v‖ < 1 := by simpa using hv
    exact (((continuous_ofReal.tendsto _).comp
      (tendsto_molKernel hvw (one_sub_conj_mul_ne_zero hw hv'.le))).mul_const (Δ φ v))

theorem continuous_molRay {w : ℂ} (hw : ‖w‖ < 1) {η : ℝ} (hη : 0 ≤ η) :
    Continuous fun θ => molRay w η θ := by
  have hpos : ∀ θ : ℝ, 0 < ‖circleMap 0 1 θ - w‖ := fun θ => by
    have h := norm_sub_norm_le (circleMap 0 1 θ) w
    rw [norm_circleMap_one] at h
    linarith
  unfold molRay
  have hnum₁ : Continuous fun θ => 1 - (w * conj (circleMap 0 1 θ)).re := by fun_prop
  have hden₁ : Continuous fun θ => ‖circleMap 0 1 θ - w‖ ^ 2 + η := by fun_prop
  have hnum₂ : Continuous fun θ => ‖w‖ ^ 2 - (w * conj (circleMap 0 1 θ)).re := by fun_prop
  have hden₂ : Continuous fun θ => ‖circleMap 0 1 θ - w‖ ^ 2 := by fun_prop
  refine Continuous.sub (hnum₁.div hden₁ fun θ => ?_) (hnum₂.div hden₂ fun θ => ?_)
  · exact (add_pos_of_pos_of_nonneg (pow_pos (hpos θ) 2) hη).ne'
  · exact (pow_pos (hpos θ) 2).ne'


/-- The boundary term converges to `-∫ P(w,·) φ`. -/
theorem tendsto_green_repr_boundary {φ : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) {ρ' : ℝ} (h1 : 1 < ρ')
    (hρ'w : ρ' * ‖w‖ < 1) (hφ : ContDiffOn ℝ 2 φ (ball 0 ρ')) :
    Tendsto (fun c : ℝ => ∫ θ in (0 : ℝ)..2 * π,
        (((molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ) : ℝ) : ℂ) *
          fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) -
        φ (circleMap 0 1 θ) * (molRay w (c ^ 2)⁻¹ θ : ℂ))) atTop
      (𝓝 (∫ θ in (0 : ℝ)..2 * π,
        -((poisson w (circleMap 0 1 θ) : ℂ) * φ (circleMap 0 1 θ)))) := by
  have hmem : ∀ θ : ℝ, circleMap 0 1 θ ∈ ball (0 : ℂ) ρ' := fun θ => by
    simpa using h1
  have hφc : Continuous fun θ => φ (circleMap 0 1 θ) :=
    hφ.continuousOn.comp_continuous (continuous_circleMap 0 1) hmem
  have hDc : Continuous fun θ => fderiv ℝ φ (circleMap 0 1 θ) :=
    (hφ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous
      (continuous_circleMap 0 1) hmem
  have hDc' : Continuous fun θ => fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) :=
    hDc.clm_apply (continuous_circleMap 0 1)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφc.continuousOn (s := Icc 0 (2 * π)))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hDc.continuousOn (s := Icc 0 (2 * π)))
  set MK := 2⁻¹ * (|Real.log ((1 - ‖w‖) ^ 2)| + |Real.log 5|) +
    (|Real.log (1 - ‖w‖)| + |Real.log 2|)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => MK * C₁ + C₀ * (4 / (1 - ‖w‖) ^ 2)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_ne_atTop 0] with c hc
    have hA : Continuous fun θ => ((molKernel w (c ^ 2)⁻¹ (circleMap 0 1 θ) : ℝ) : ℂ) :=
      (contDiffOn_molA hρ'w hc).continuousOn.comp_continuous (continuous_circleMap 0 1) hmem
    have hR : Continuous fun θ => (molRay w (c ^ 2)⁻¹ θ : ℂ) :=
      continuous_ofReal.comp (continuous_molRay hw (by positivity))
    exact ((hA.mul hDc').sub (hφc.mul hR)).aestronglyMeasurable
  · filter_upwards [eventually_inv_sq_le_one] with c hc
    refine Eventually.of_forall fun θ hθ => ?_
    have hθ' : θ ∈ Icc 0 (2 * π) := by
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact ⟨hθ.1.le, hθ.2⟩
    have hD : ‖fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ)‖ ≤ C₁ := by
      refine ((fderiv ℝ φ (circleMap 0 1 θ)).le_opNorm _).trans ?_
      rw [norm_circleMap_one, mul_one]
      exact hC₁ θ hθ'
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_molKernel_circle_le hw hc.1.le hc.2 θ) hD (norm_nonneg _)
        (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hC₀ θ hθ') (abs_molRay_le hw hc.1.le θ) (abs_nonneg _)
        ((norm_nonneg _).trans (hC₀ θ hθ'))
  · refine Eventually.of_forall fun θ _ => ?_
    have h1' := ((continuous_ofReal.tendsto _).comp (tendsto_molKernel_circle hw θ)).mul_const
      (fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ))
    have h2' := ((continuous_ofReal.tendsto _).comp (tendsto_molRay hw θ)).const_mul
      (φ (circleMap 0 1 θ))
    have := h1'.sub h2'
    simp only [ofReal_zero, zero_mul, zero_sub] at this
    rwa [mul_comm] at this

end WP2

/-- **Lemma 2.1(a)** (Green representation formula). -/
theorem green_representation {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {w : ℂ} (hw : w ∈ unitDisc) :
    φ w = ∫ ζ, (poisson w ζ : ℂ) * φ ζ ∂circleMeasure +
      (1 / 2 : ℂ) * ∫ v, (greenFn w v : ℂ) * Δ φ v ∂diskMeasure := by
  obtain ⟨R, hR, hφR⟩ := hφ
  have hw' : ‖w‖ < 1 := by simpa using hw
  obtain ⟨ρ', h1, hρ'R, hρ'w⟩ := WP2.exists_radius hw' hR
  have hφ' : ContDiffOn ℝ 2 φ (ball 0 ρ') := hφR.mono (ball_subset_ball hρ'R)
  have hψ : ContinuousOn φ (closedBall 0 1) := hφ'.continuousOn.mono (closedBall_subset_ball h1)
  have hlim := (WP2.tendsto_green_repr_interior hw' h1 hρ'w hφ').sub
    (tendsto_integral_mollifier hw hψ)
  have heq := (eventually_ne_atTop (0 : ℝ)).mono fun c hc =>
    WP2.green_repr_identity (φ := φ) hw' h1 hρ'w hφ' hc
  have key := tendsto_nhds_unique (hlim.congr' heq)
    (WP2.tendsto_green_repr_boundary hw' h1 hρ'w hφ')
  rw [intervalIntegral.integral_neg] at key
  have hP0 : ContinuousOn (fun ζ => poisson w ζ) (sphere 0 1) := by
    unfold poisson
    have hden : Continuous fun ζ : ℂ => ‖ζ - w‖ ^ 2 := by fun_prop
    refine continuousOn_const.div hden.continuousOn (fun ζ hζ => ?_)
    have hζ' : ‖ζ‖ = 1 := by simpa using hζ
    have : ζ - w ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      rw [h] at hζ'
      linarith
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 this)
  have hP : ContinuousOn (fun ζ => (poisson w ζ : ℂ) * φ ζ) (sphere 0 1) :=
    (continuous_ofReal.comp_continuousOn hP0).mul (hψ.mono sphere_subset_closedBall)
  rw [integral_circleMeasure (WP2.aestronglyMeasurable_circleMeasure_of_continuousOn hP),
    Real.circleAverage_def, WP2.integral_diskMeasure_eq, Complex.real_smul, Complex.real_smul]
  have hI : ∫ v in unitDisc, (greenFn w v : ℂ) * Δ φ v = 2 * π * φ w -
      ∫ θ in (0 : ℝ)..2 * π, (poisson w (circleMap 0 1 θ) : ℂ) * φ (circleMap 0 1 θ) := by
    linear_combination key
  rw [hI]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  push_cast
  field_simp
  ring

/-- `∫_𝔻 G(w,v) dμ(v) = (|w|²-1)/2`. -/
theorem integral_greenFn {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ v, greenFn w v ∂diskMeasure = (‖w‖ ^ 2 - 1) / 2 := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hnn : 0 ≤ᵐ[diskMeasure] fun v => -greenFn w v :=
    ae_diskMeasure_mem.mono fun v hv => neg_nonneg.2 (greenFn_nonpos hw hv)
  have h := integral_eq_lintegral_of_nonneg_ae hnn
    (WP2.measurable_greenFn_right w).neg.aestronglyMeasurable
  rw [WP2.lintegral_neg_greenFn hw', ENNReal.toReal_ofReal (by nlinarith [norm_nonneg w]),
    integral_neg] at h
  linarith

theorem integrable_greenFn_prod :
    Integrable (fun z : ℂ × ℂ => greenFn z.1 z.2) (diskMeasure.prod diskMeasure) := by
  have hm : Measurable (fun z : ℂ × ℂ => greenFn z.1 z.2) := by
    unfold greenFn
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_diskMeasure_mem] with x hx using integrable_greenFn hx
  · have h : (fun x => ∫ y, ‖greenFn x y‖ ∂diskMeasure) =ᵐ[diskMeasure]
        fun x => (1 - ‖x‖ ^ 2) / 2 := by
      filter_upwards [ae_diskMeasure_mem] with x hx
      have : ∫ y, ‖greenFn x y‖ ∂diskMeasure = ∫ y, -greenFn x y ∂diskMeasure :=
        integral_congr_ae (ae_diskMeasure_mem.mono fun y hy => by
          simp only [Real.norm_eq_abs, abs_of_nonpos (greenFn_nonpos hx hy)])
      rw [this, integral_neg, integral_greenFn hx]
      ring
    refine Integrable.congr ?_ h.symm
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_diskMeasure_mem] with x hx
    have hx' : ‖x‖ < 1 := by simpa using hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [norm_nonneg x]

namespace WP2

/-! ### Interior terms of Green's identity for `P^m` and `|v-ζ|^{2m} φ` -/

/-- `W̃φ`, the bounded factor of `Δ(|v-ζ|^{2m} φ) = |v-ζ|^{2m-2} W̃φ`. -/
def wTilde (ζ : ℂ) (m : ℕ) (φ : ℂ → ℂ) (v : ℂ) : ℂ :=
  4 * ((m : ℂ) ^ 2 * φ v + m * (conj (v - ζ) * wirtBar φ v + (v - ζ) * wirt φ v) +
    ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * wirt (wirtBar φ) v)

theorem continuousOn_wTilde {φ : ℂ → ℂ} {R : ℝ} (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) (ζ : ℂ)
    (m : ℕ) : ContinuousOn (wTilde ζ m φ) (ball 0 R) := by
  intro x hx
  have hφx : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (isOpen_ball.mem_nhds hx)
  have c1 : ContinuousAt φ x := hφx.continuousAt
  have c2 : ContinuousAt (wirtBar φ) x := (contDiffAt_two_wirtBar_one hφx).continuousAt
  have c3 : ContinuousAt (wirt φ) x := (contDiffAt_two_wirt_one hφx).continuousAt
  have c4 : ContinuousAt (wirt (wirtBar φ)) x :=
    (contDiffAt_wirt (n := 0) (by simpa using contDiffAt_two_wirtBar_one hφx)).continuousAt
  unfold wTilde
  refine ContinuousAt.continuousWithinAt ?_
  fun_prop

theorem poisson_mul_norm_sq {ζ v : ℂ} (hv : v ≠ ζ) : poisson v ζ * ‖v - ζ‖ ^ 2 = 1 - ‖v‖ ^ 2 := by
  have : ‖v - ζ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hv)
  rw [poisson, norm_sub_rev ζ v]
  field_simp

theorem interior_A {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hm : 1 ≤ m) {φ : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) {v : ℂ} (hv : v ∈ unitDisc) :
    ((poisson v ζ ^ m : ℝ) : ℂ) * Δ (fun x => ((‖x - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ x) v =
      ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v := by
  have hφv : ContDiffAt ℝ 2 φ v :=
    hφ.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hv))
  have h := laplacian_norm_sub_pow_mul' (k := m + 1) (by omega) (ζ := ζ) hφv
  rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) - 4 = 2 * (m - 1) by omega] at h
  have hvζ : v ≠ ζ := ne_of_mem_unitDisc hζ hv
  have hpow : poisson v ζ ^ m * ‖v - ζ‖ ^ (2 * (m - 1)) =
      poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) := by
    rw [← poisson_mul_norm_sq hvζ, mul_pow, pow_mul, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hm]
  rw [h, ← hpow, wTilde]
  push_cast
  ring

theorem interior_B {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hm : 1 ≤ m) (φ : ℂ → ℂ) {v : ℂ}
    (hv : v ∈ unitDisc) :
    ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v * Δ (fun x => ((poisson x ζ ^ m : ℝ) : ℂ)) v =
      4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v := by
  have hvζ : v ≠ ζ := ne_of_mem_unitDisc hζ hv
  rw [laplacian_poisson_pow hζ hvζ hm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases n with _ | n
  · simp
  · have hd : ‖v - ζ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hvζ)
    have hpd := poisson_mul_norm_sq hvζ
    rw [show n + 1 + 1 - 2 = n by omega]
    have key : ‖v - ζ‖ ^ (2 * (n + 1 + 1)) * poisson v ζ ^ n * (4 / ‖ζ - v‖ ^ 4) =
        4 * (1 - ‖v‖ ^ 2) ^ n := by
      rw [← hpd, norm_sub_rev ζ v]
      field_simp
      ring
    calc _ = ((n + 1 + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) - 1) *
          (((‖v - ζ‖ ^ (2 * (n + 1 + 1)) * poisson v ζ ^ n * (4 / ‖ζ - v‖ ^ 4)) : ℝ) : ℂ) *
            φ v := by
          push_cast
          ring
      _ = _ := by
          rw [key]
          push_cast
          ring

theorem integrableOn_interior_A {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) {φ : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    IntegrableOn (fun v => ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v)
      unitDisc := by
  obtain ⟨CW, hCW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((continuousOn_wTilde hφ ζ m).mono (closedBall_subset_ball hR))
  have hP : IntegrableOn (fun v => poisson v ζ) unitDisc :=
    integrable_diskMeasure_iff.1 (integrable_poisson_left hζ)
  refine Integrable.mono' (hP.mul_const CW) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    have hPc : ContinuousOn (fun v => poisson v ζ) unitDisc :=
      (continuous_poisson_left_on ζ).mono fun v hv => ne_of_mem_unitDisc hζ hv
    exact (continuous_ofReal.comp_continuousOn
      (hPc.mul (Continuous.continuousOn (by fun_prop)))).mul
      ((continuousOn_wTilde hφ ζ m).mono (ball_subset_ball hR.le))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    have hv' : ‖v‖ < 1 := by simpa using hv
    have hP0 : 0 ≤ poisson v ζ := poisson_nonneg_of_norm_le hv'.le
    have h0 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have h1 : (1 - ‖v‖ ^ 2) ^ (m - 1) ≤ 1 := pow_le_one₀ h0 (by nlinarith [norm_nonneg v])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hP0 (pow_nonneg h0 _))]
    calc poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) * ‖wTilde ζ m φ v‖ ≤ poisson v ζ * 1 * CW :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hP0) (hCW v (ball_subset_closedBall hv))
            (norm_nonneg _) (by positivity)
      _ = poisson v ζ * CW := by ring

theorem integrableOn_interior_B (m : ℕ) {φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    IntegrableOn (fun v => 4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v)
      unitDisc :=
  integrableOn_unitDisc_of_continuousOn hR
    ((Continuous.continuousOn (by fun_prop)).mul hφ.continuousOn)

/-- Green's identity for `P(·,ζ)^m` and `|v-ζ|^{2m} φ` on `|v| < ρ`, in the limit `ρ → 1⁻`. -/
theorem tendsto_green_aux {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hm : 1 ≤ m) {φ : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R)) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * ∫ θ in (0 : ℝ)..2 * π, bndTerm ζ m φ ρ θ) (𝓝[<] 1)
      (𝓝 (∫ v in unitDisc,
        (((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v -
          4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v))) := by
  have heq : EqOn (fun v => ((poisson v ζ ^ m : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) v -
      ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v * Δ (fun v => ((poisson v ζ ^ m : ℝ) : ℂ)) v)
      (fun v => ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * wTilde ζ m φ v -
        4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v) unitDisc :=
    fun v hv => by
      simp only
      rw [interior_A hζ hm hR hφ hv, interior_B hζ hm φ hv]
  have hint := (integrableOn_interior_A hζ m hR hφ).sub (integrableOn_interior_B m hR hφ)
  have h := tendsto_setIntegral_ball (hint.congr_fun heq.symm measurableSet_ball)
  rw [setIntegral_congr_fun measurableSet_ball heq] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ hρ
  exact integral_ball_eq_bndTerm hζ hR hφ m hρ.1 hρ.2

end WP2

/-- **Lemma 2.1(b)** (local Douglas formula). -/
theorem green_boundary {φ : ℂ → ℂ} (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ ξ, φ ξ ∂circleMeasure =
      (1 / 4 : ℂ) * ∫ w, (poisson w ζ : ℂ) * Δ (fun v => ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * φ v) w
        ∂diskMeasure := by
  obtain ⟨R, hR, hφR⟩ := hφ
  have key := tendsto_nhds_unique (WP2.tendsto_green_aux hζ le_rfl hR hφR)
    (WP2.tendsto_bndTerm_integral_one hζ hR hφR)
  have hA : ∫ v in unitDisc, (poisson v ζ : ℂ) * Δ (fun v => ((‖v - ζ‖ ^ 2 : ℝ) : ℂ) * φ v) v =
      ∫ v in unitDisc, (((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (1 - 1) : ℝ) : ℂ) * WP2.wTilde ζ 1 φ v -
        4 * ((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (1 - 2) : ℝ) : ℂ) * φ v) := by
    refine setIntegral_congr_fun measurableSet_ball (fun v hv => ?_)
    have := WP2.interior_A hζ le_rfl hR hφR hv
    simp only [pow_one, mul_one] at this
    simp only [this, Nat.cast_one, sub_self, mul_zero, zero_mul, sub_zero]
  have hcont : ContinuousOn φ (sphere 0 1) :=
    hφR.continuousOn.mono (sphere_subset_ball hR)
  rw [integral_circleMeasure (WP2.aestronglyMeasurable_circleMeasure_of_continuousOn hcont),
    Real.circleAverage_def, WP2.integral_diskMeasure_eq, hA, key, Complex.real_smul,
    Complex.real_smul]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  push_cast
  field_simp
  ring

/-- **Lemma 3.3** (weighted local Douglas formula), `k ≥ 3`. -/
theorem green_boundary_weighted {k : ℕ} (hk : 3 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂weightedDiskMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  obtain ⟨R, hR, hφR⟩ := hφ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  rw [Nat.add_sub_cancel, show 2 * (m + 1) - 2 = 2 * m by omega]
  have key := tendsto_nhds_unique (WP2.tendsto_green_aux hζ (by omega) hR hφR)
    (WP2.tendsto_bndTerm_integral_zero hζ hR hφR hm)
  rw [integral_sub (WP2.integrableOn_interior_A hζ m hR hφR)
    (WP2.integrableOn_interior_B m hR hφR), sub_eq_zero] at key
  have hA : ∫ v in unitDisc, ((poisson v ζ ^ m : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * m) : ℝ) : ℂ) * φ v) v =
      ∫ v in unitDisc, ((poisson v ζ * (1 - ‖v‖ ^ 2) ^ (m - 1) : ℝ) : ℂ) * WP2.wTilde ζ m φ v :=
    setIntegral_congr_fun measurableSet_ball (fun v hv => WP2.interior_A hζ (by omega) hR hφR hv)
  have hdm : Measurable fun w => ENNReal.ofReal (diskWeight m w) :=
    ENNReal.measurable_ofReal.comp (by unfold diskWeight; fun_prop)
  have hB : ∫ v in unitDisc, (ENNReal.ofReal (diskWeight m v)).toReal • φ v =
      ∫ v in unitDisc, ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v := by
    refine setIntegral_congr_fun measurableSet_ball (fun v hv => ?_)
    have hv' : ‖v‖ < 1 := by simpa using hv
    have h0 : 0 ≤ diskWeight m v := by
      unfold diskWeight
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      exact mul_nonneg (by linarith) (pow_nonneg (by nlinarith [norm_nonneg v]) _)
    rw [ENNReal.toReal_ofReal h0, Complex.real_smul, diskWeight]
    push_cast
    ring
  have hB' : ∫ v in unitDisc, 4 * m * ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v =
      4 * m * ∫ v in unitDisc, ((m : ℂ) - 1) * (((1 - ‖v‖ ^ 2) ^ (m - 2) : ℝ) : ℂ) * φ v := by
    rw [← integral_const_mul]
    congr 1
    ext v
    ring
  rw [weightedDiskMeasure, integral_withDensity_eq_integral_toReal_smul hdm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), WP2.integral_diskMeasure_eq,
    WP2.integral_diskMeasure_eq, hA, key, hB, hB', Complex.real_smul, Complex.real_smul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast
  simp only [add_sub_cancel_right]
  field_simp

/-- Uniform version of Lemmas 2.1(b) and 3.3: for `k ≥ 2`, with `ν₁ = m` and `ν_k = μ_k`. -/
theorem green_boundary_chain {k : ℕ} (hk : 2 ≤ k) {φ : ℂ → ℂ}
    (hφ : ∃ R > 1, ContDiffOn ℝ 2 φ (ball 0 R)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∫ w, φ w ∂chainMeasure (k - 1) =
      (4 * ((k : ℂ) - 1))⁻¹ * ∫ w, ((poisson w ζ ^ (k - 1) : ℝ) : ℂ) *
        Δ (fun v => ((‖v - ζ‖ ^ (2 * k - 2) : ℝ) : ℂ) * φ v) w ∂diskMeasure := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [show 2 - 1 = 1 from rfl, chainMeasure_one, green_boundary hφ hζ]
    norm_num
  · rw [chainMeasure_of_two_le (by omega)]
    exact green_boundary_weighted hk3 hφ hζ

end RudinDiag
