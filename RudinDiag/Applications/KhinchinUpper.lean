/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Applications.CircleConvexity
public import RudinDiag.Applications.Khinchin

/-!
# Corollary 4.2: the upper bound in Khinchin's inequality for Steinhaus variables

For `2 < p` and every `d`: `B_{p,d}^p < Γ(1+p/2)` (`khinchin_upper_bound`), and with the lower bound
of `RudinDiag.Applications.Khinchin` this is Corollary 4.2 as printed (`khinchin_bounds`).  The
paper quotes the upper bound; here it is proved from the strict convexity of the circle moments
(`strictConvexOn_circleMoment`), together with the other facts quoted in §4.2:

* `(eq:Bpd)`: the supremum is attained at equal coefficients (`khinchinConstPow_eq`);
* `B_{p,d}` is strictly increasing in `d` (`strictMono_khinchinConstPow`);
* the inequality `‖∑ aⱼ zⱼ‖_{H^p}^p ≤ Γ(1+p/2) (∑ |aⱼ|²)^{p/2}` (`khinchin_inequality`), whose
  constant is optimal as `d → ∞` (`tendsto_khinchinConstPow`).

The proof: (1) equalizing the moduli of two coefficients increases the `p`-th moment, by strict
convexity; (2) replacing the Steinhaus variables one by one by standard complex Gaussians does
not decrease it, by Jensen's inequality.

Blueprint: `blueprint/modules/14-khinchin-upper-douglas-boundary.md`, §3.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal Real

namespace RudinDiag

/-! ### Circle moments -/

/-- `F_b(x) = ∫_𝕋 |b + √x ζ|^p dm(ζ)`. -/
private def circMoment (p : ℝ) (b : ℂ) (x : ℝ) : ℝ :=
  ∫ ζ, ‖b + (√x : ℂ) * ζ‖ ^ p ∂circleMeasure

private theorem circMoment_nonneg (p : ℝ) (b : ℂ) (x : ℝ) : 0 ≤ circMoment p b x :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

private theorem lintegral_circleMeasure_mul {f : ℂ → ℝ≥0∞} (hf : Measurable f) {u : ℂ}
    (hu : ‖u‖ = 1) : ∫⁻ ζ, f (u * ζ) ∂circleMeasure = ∫⁻ ζ, f ζ ∂circleMeasure := by
  conv_rhs => rw [← circleMeasure_map_mul hu]
  rw [lintegral_map hf (measurable_const_mul u)]

private theorem exists_eq_norm_mul (c : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ c = (‖c‖ : ℂ) * u :=
  ⟨exp (arg c * I), Complex.norm_exp_ofReal_mul_I _, (Complex.norm_mul_exp_arg_mul_I c).symm⟩

private theorem integrable_circleMeasure_of_continuous {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable f circleMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
  exact hC ζ (mem_closedBall_zero_iff.2 hζ.le)

/-- `∫_𝕋 |b + c ζ|^p dm(ζ) = F_b(|c|²)`. -/
private theorem lintegral_circle_eq_circMoment {p : ℝ} (hp : 0 ≤ p) (b c : ℂ) :
    ∫⁻ ζ, ‖b + c * ζ‖ₑ ^ p ∂circleMeasure = ENNReal.ofReal (circMoment p b (‖c‖ ^ 2)) := by
  obtain ⟨u, hu, hcu⟩ := exists_eq_norm_mul c
  have hmeas : Measurable fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖ₑ ^ p :=
    (by fun_prop : Measurable fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖ₑ).pow_const p
  have hcont : Continuous fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖ ^ p :=
    (by fun_prop : Continuous fun ζ : ℂ => ‖b + (‖c‖ : ℂ) * ζ‖).rpow_const fun _ => Or.inr hp
  calc ∫⁻ ζ, ‖b + c * ζ‖ₑ ^ p ∂circleMeasure
      = ∫⁻ ζ, ‖b + (‖c‖ : ℂ) * (u * ζ)‖ₑ ^ p ∂circleMeasure := by
        refine lintegral_congr fun ζ => ?_
        rw [← mul_assoc, ← hcu]
    _ = ∫⁻ ζ, ‖b + (‖c‖ : ℂ) * ζ‖ₑ ^ p ∂circleMeasure := lintegral_circleMeasure_mul hmeas hu
    _ = ENNReal.ofReal (circMoment p b (‖c‖ ^ 2)) := by
        rw [circMoment, Real.sqrt_sq (norm_nonneg c), ofReal_integral_eq_lintegral_ofReal
          (integrable_circleMeasure_of_continuous hcont)
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun ζ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-! ### Equalizing two coefficients -/

/-- `κ ↦ ∫_𝕋 F_b(s + κ Re u) dm(u)` is strictly increasing on `[0,s]`. -/
private theorem integral_circMoment_lt {p : ℝ} (hp : 2 < p) (b : ℂ) {s κ κ' : ℝ} (hκ : 0 ≤ κ)
    (hκκ' : κ < κ') (hκ's : κ' ≤ s) :
    ∫ u, circMoment p b (s + κ * u.re) ∂circleMeasure <
      ∫ u, circMoment p b (s + κ' * u.re) ∂circleMeasure := by
  have hF : Continuous (circMoment p b) := continuous_circleMoment (by linarith) b
  have hconv : StrictConvexOn ℝ (Ici 0) (circMoment p b) := strictConvexOn_circleMoment hp b
  have hκ'0 : 0 < κ' := hκ.trans_lt hκκ'
  have hint : ∀ t : ℝ, Integrable (fun u : ℂ => circMoment p b (s + t * u.re)) circleMeasure :=
    fun t => integrable_circleMeasure_of_continuous
      (hF.comp (continuous_const.add (continuous_const.mul continuous_re)))
  have hcm : Continuous fun u : ℂ => circMoment p b (s - κ' * u.re) :=
    hF.comp (continuous_const.sub (continuous_const.mul continuous_re))
  -- symmetry `u ↦ -u`
  have hsymm : ∫ u, circMoment p b (s - κ' * u.re) ∂circleMeasure =
      ∫ u, circMoment p b (s + κ' * u.re) ∂circleMeasure := by
    conv_lhs => rw [← circleMeasure_map_mul (c := -1) (by simp)]
    rw [integral_map (measurable_const_mul _).aemeasurable hcm.aestronglyMeasurable]
    simp
  set l : ℝ := (1 + κ / κ') / 2 with hl
  have hq1 : κ / κ' < 1 := (div_lt_one hκ'0).2 hκκ'
  have hq0 : 0 ≤ κ / κ' := div_nonneg hκ hκ'0.le
  have hl0 : 0 < l := by rw [hl]; linarith
  have hl1 : 0 < 1 - l := by rw [hl]; linarith
  have hκeq : κ = (2 * l - 1) * κ' := by rw [hl]; field_simp; ring
  set D : ℂ → ℝ := fun u => l * circMoment p b (s + κ' * u.re) +
    (1 - l) * circMoment p b (s - κ' * u.re) - circMoment p b (s + κ * u.re) with hD
  have hDcont : Continuous D := by
    have h1 : ∀ t : ℝ, Continuous fun u : ℂ => circMoment p b (s + t * u.re) := fun t =>
      hF.comp (continuous_const.add (continuous_const.mul continuous_re))
    exact ((continuous_const.mul (h1 κ')).add (continuous_const.mul hcm)).sub (h1 κ)
  have hcomb : ∀ y : ℝ, l * (s + κ' * y) + (1 - l) * (s - κ' * y) = s + κ * y := fun y => by
    rw [hκeq]; ring
  have hmem : ∀ y : ℝ, |y| ≤ 1 → s + κ' * y ∈ Ici (0 : ℝ) ∧ s - κ' * y ∈ Ici (0 : ℝ) := by
    intro y hy
    have h := abs_le.1 hy
    constructor <;> rw [mem_Ici] <;> nlinarith
  have hDnonneg : ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ D u := by
    intro u hu
    have h := hmem u.re ((abs_re_le_norm u).trans hu.le)
    have h2 := hconv.convexOn.2 h.1 h.2 hl0.le hl1.le (by ring)
    simp only [smul_eq_mul, hcomb] at h2
    simp only [hD]
    linarith
  have hD1 : 0 < D 1 := by
    have h := hmem 1 (by simp)
    have hne : s + κ' * 1 ≠ s - κ' * 1 := by intro h; linarith
    have h2 := hconv.2 h.1 h.2 hne hl0 hl1 (by ring)
    simp only [smul_eq_mul, hcomb] at h2
    simp only [hD, one_re]
    linarith
  have hDint : Integrable D circleMeasure := integrable_circleMeasure_of_continuous hDcont
  have hpos : 0 < ∫ u, D u ∂circleMeasure := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_circleMeasure_norm_eq_one.mono fun u hu => hDnonneg u hu) hDint]
    exact circleMeasure_pos_of_isOpen hDcont.isOpen_support ⟨1, hD1.ne', norm_one⟩
  have hint' : Integrable (fun u : ℂ => circMoment p b (s - κ' * u.re)) circleMeasure :=
    integrable_circleMeasure_of_continuous hcm
  have hsum : Integrable (fun u : ℂ => l * circMoment p b (s + κ' * u.re) +
      (1 - l) * circMoment p b (s - κ' * u.re)) circleMeasure :=
    ((hint κ').const_mul l).add (hint'.const_mul _)
  have hsplit : ∫ u, D u ∂circleMeasure =
      l * ∫ u, circMoment p b (s + κ' * u.re) ∂circleMeasure +
        (1 - l) * ∫ u, circMoment p b (s - κ' * u.re) ∂circleMeasure -
          ∫ u, circMoment p b (s + κ * u.re) ∂circleMeasure := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint κ').const_mul l) (hint'.const_mul _), ← integral_sub hsum (hint κ)]
  rw [hsplit, hsymm] at hpos
  linarith

/-- `∫∫ |b + α w + β ζ|^p dm(w) dm(ζ)`. -/
private def twoMoment (p : ℝ) (α β b : ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ∫⁻ w, ‖b + α * w + β * ζ‖ₑ ^ p ∂circleMeasure ∂circleMeasure

private theorem normSq_add_eq {α β e u : ℂ} (he : α * (starRingEnd ℂ) β = (‖α‖ * ‖β‖ : ℝ) * e)
    (hu : ‖u‖ = 1) :
    ‖α * u + β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * (e * u).re := by
  have h1 : (α * u * (starRingEnd ℂ) β).re = ‖α‖ * ‖β‖ * (e * u).re := by
    rw [mul_right_comm, he, mul_assoc, re_ofReal_mul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, h1, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, hu, mul_one]
  ring

/-- `∫∫ |b + α w + β ζ|^p = ∫_𝕋 F_b(|α|² + |β|² + 2|α||β| Re u) dm(u)`. -/
private theorem twoMoment_eq {p : ℝ} (hp : 0 ≤ p) (α β b : ℂ) :
    twoMoment p α β b = ENNReal.ofReal
      (∫ u, circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * u.re) ∂circleMeasure) := by
  have hF : Continuous (circMoment p b) := continuous_circleMoment hp b
  obtain ⟨e, he, heq⟩ := exists_eq_norm_mul (α * (starRingEnd ℂ) β)
  have heq' : α * (starRingEnd ℂ) β = (‖α‖ * ‖β‖ : ℝ) * e := by
    rw [norm_mul, Complex.norm_conj] at heq
    exact heq
  have hm : Measurable fun x : ℂ × ℂ => ‖b + (α * x.2 + β) * x.1‖ₑ ^ p :=
    (by fun_prop : Measurable fun x : ℂ × ℂ => ‖b + (α * x.2 + β) * x.1‖ₑ).pow_const p
  calc twoMoment p α β b
      = ∫⁻ ζ, ∫⁻ u, ‖b + (α * u + β) * ζ‖ₑ ^ p ∂circleMeasure ∂circleMeasure := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
        have hm' : Measurable fun w : ℂ => ‖b + α * w + β * ζ‖ₑ ^ p :=
          (by fun_prop : Measurable fun w : ℂ => ‖b + α * w + β * ζ‖ₑ).pow_const p
        rw [← lintegral_circleMeasure_mul hm' hζ]
        refine lintegral_congr fun u => ?_
        rw [show b + α * (ζ * u) + β * ζ = b + (α * u + β) * ζ by ring]
    _ = ∫⁻ u, ∫⁻ ζ, ‖b + (α * u + β) * ζ‖ₑ ^ p ∂circleMeasure ∂circleMeasure :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ u, ENNReal.ofReal
          (circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * (e * u).re)) ∂circleMeasure := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_circleMeasure_norm_eq_one] with u hu
        rw [lintegral_circle_eq_circMoment hp, normSq_add_eq heq' hu]
    _ = ∫⁻ u, ENNReal.ofReal
          (circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * u.re)) ∂circleMeasure :=
        lintegral_circleMeasure_mul (f := fun u => ENNReal.ofReal
          (circMoment p b (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * ‖α‖ * ‖β‖ * u.re)))
          (hF.measurable.comp (by fun_prop)).ennreal_ofReal he
    _ = _ := (ofReal_integral_eq_lintegral_ofReal (integrable_circleMeasure_of_continuous
          (hF.comp (by fun_prop))) (Eventually.of_forall fun _ => circMoment_nonneg _ _ _)).symm

/-- **Equalizing two coefficients** strictly increases the moment. -/
private theorem twoMoment_lt {p : ℝ} (hp : 2 < p) {α β c : ℂ} (hne : ‖α‖ ≠ ‖β‖)
    (hc : 2 * ‖c‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2) (b : ℂ) : twoMoment p α β b < twoMoment p c c b := by
  have hp0 : 0 ≤ p := by linarith
  have hlt : 2 * ‖α‖ * ‖β‖ < ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne)]
  have h := integral_circMoment_lt hp b (by positivity) hlt le_rfl
  rw [twoMoment_eq hp0, twoMoment_eq hp0, show ‖c‖ ^ 2 + ‖c‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 by linarith,
    show 2 * ‖c‖ * ‖c‖ = ‖α‖ ^ 2 + ‖β‖ ^ 2 by linarith]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (integral_nonneg fun _ => circMoment_nonneg _ _ _)).2 h

/-! ### Moments on the torus -/

/-- `W(b,a) = ∫_{𝕋^d} |b + ∑ aⱼ ζⱼ|^p dm_d`. -/
private def torusMoment (d : ℕ) (p : ℝ) (b : ℂ) (a : Fin d → ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ‖b + ∑ j, a j * ζ j‖ₑ ^ p ∂torusMeasure d

private theorem measurable_torusIntegrand {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin d → ℂ) :
    Measurable fun ζ : Fin d → ℂ => ‖b + ∑ j, a j * ζ j‖ₑ ^ p :=
  (by fun_prop : Measurable fun ζ : Fin d → ℂ => ‖b + ∑ j, a j * ζ j‖ₑ).pow_const p

/-- Integration over the first variable. -/
private theorem torusMoment_succ {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin (d + 1) → ℂ) :
    torusMoment (d + 1) p b a = ∫⁻ ζ, ∫⁻ w,
      ‖b + a 0 * w + ∑ j, a (Fin.succ j) * ζ j‖ₑ ^ p ∂circleMeasure ∂torusMeasure d := by
  rw [torusMoment, lintegral_torusMeasure_succ (measurable_torusIntegrand p b a).aemeasurable]
  refine lintegral_congr fun ζ => lintegral_congr fun w => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, add_assoc]

private theorem measurable_succIntegrand {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin (d + 1) → ℂ) :
    Measurable fun x : (Fin d → ℂ) × ℂ =>
      ‖b + a 0 * x.2 + ∑ j, a (Fin.succ j) * x.1 j‖ₑ ^ p :=
  (by fun_prop : Measurable fun x : (Fin d → ℂ) × ℂ =>
    ‖b + a 0 * x.2 + ∑ j, a (Fin.succ j) * x.1 j‖ₑ).pow_const p

/-- Integration over the first two variables. -/
private theorem torusMoment_succ_succ {d : ℕ} (p : ℝ) (b : ℂ) (a : Fin (d + 2) → ℂ) :
    torusMoment (d + 2) p b a =
      ∫⁻ ζ, twoMoment p (a 0) (a 1) (b + ∑ j : Fin d, a j.succ.succ * ζ j) ∂torusMeasure d := by
  rw [torusMoment_succ, lintegral_torusMeasure_succ
    (measurable_succIntegrand p b a).lintegral_prod_right.aemeasurable]
  refine lintegral_congr fun ζ => lintegral_congr fun v => lintegral_congr fun w => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
  congr 2
  ring_nf

private theorem measurable_twoMoment (p : ℝ) (α β : ℂ) : Measurable (twoMoment p α β) := by
  have h : Measurable fun x : (ℂ × ℂ) × ℂ => ‖x.1.1 + α * x.2 + β * x.1.2‖ₑ ^ p :=
    (by fun_prop : Measurable fun x : (ℂ × ℂ) × ℂ =>
      ‖x.1.1 + α * x.2 + β * x.1.2‖ₑ).pow_const p
  exact h.lintegral_prod_right.lintegral_prod_right

private theorem torusMoment_lt_top {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (b : ℂ) (a : Fin d → ℂ) :
    torusMoment d p b a < ⊤ := by
  have hae : ∀ᵐ ζ ∂torusMeasure d,
      ‖b + ∑ j, a j * ζ j‖ₑ ^ p ≤ ENNReal.ofReal (‖b‖ + ∑ j, ‖a j‖) ^ p := by
    filter_upwards [ae_torusMeasure_norm_eq_one d] with ζ hζ
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans ?_)
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, hζ j, mul_one]
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top

/-- `W(0,·)` is the `p`-th power of the Hardy norm of a linear form. -/
private theorem hardyNormPow_eq_torusMoment {d : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) = torusMoment d p 0 a := by
  rw [hardyNormPow_linear hp, torusMoment]
  simp only [zero_add]

/-- `W(0,·)` is continuous. -/
private theorem continuous_torusMoment (d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (torusMoment d p 0) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun _ => ENNReal.ofReal (∑ j, (‖a j‖ + 1)) ^ p)
    (Eventually.of_forall fun a' => measurable_torusIntegrand p 0 a') ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds a one_pos] with a' ha'
    filter_upwards [ae_torusMeasure_norm_eq_one d] with ζ hζ
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm, zero_add]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul, hζ j, mul_one]
    have h1 : ‖a' j - a j‖ < 1 := by
      rw [mem_ball, dist_eq_norm] at ha'
      exact (norm_le_pi_norm (a' - a) j).trans_lt ha'
    have h2 := norm_sub_norm_le (a' j) (a j)
    linarith
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  · refine Eventually.of_forall fun ζ => ?_
    have hc : Continuous fun a' : Fin d → ℂ => ‖0 + ∑ j, a' j * ζ j‖ₑ ^ p :=
      ENNReal.continuous_rpow_const.comp (by fun_prop)
    exact hc.tendsto a

/-- `W(0,·)` is invariant under permutations of the coefficients. -/
private theorem torusMoment_comp_perm {d : ℕ} (p : ℝ) (a : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    torusMoment d p 0 (a ∘ σ) = torusMoment d p 0 a := by
  rw [torusMoment, ← (measurePreserving_torusMeasure_perm d σ).lintegral_comp
    (measurable_torusIntegrand p 0 (a ∘ σ))]
  refine lintegral_congr fun ζ => ?_
  have h : ∑ j, (a ∘ σ) j * (ζ ∘ σ) j = ∑ j, a j * ζ j :=
    Equiv.sum_comp σ fun j => a j * ζ j
  rw [h]

/-- `W(0,a)` depends only on the moduli `|aⱼ|`. -/
private theorem torusMoment_norm {d : ℕ} (p : ℝ) (a : Fin d → ℂ) :
    torusMoment d p 0 (fun j => (‖a j‖ : ℂ)) = torusMoment d p 0 a := by
  choose u hu hau using fun j => exists_eq_norm_mul (a j)
  have hmp : MeasurePreserving (fun ζ : Fin d → ℂ => fun j => u j * ζ j)
      (torusMeasure d) (torusMeasure d) :=
    measurePreserving_pi _ _ fun j => ⟨measurable_const_mul (u j), circleMeasure_map_mul (hu j)⟩
  rw [torusMoment, ← hmp.lintegral_comp (measurable_torusIntegrand p 0 _)]
  refine lintegral_congr fun ζ => ?_
  have h : ∑ j, (‖a j‖ : ℂ) * (u j * ζ j) = ∑ j, a j * ζ j :=
    Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← hau j]
  rw [h]

/-! ### The maximum over the unit sphere -/

private theorem torusMoment_le_khinchinConstPow {d : ℕ} {p : ℝ} (hp : 0 < p) {a : Fin d → ℂ}
    (ha : ∑ j, ‖a j‖ ^ 2 = 1) : torusMoment d p 0 a ≤ khinchinConstPow p d := by
  rw [← hardyNormPow_eq_torusMoment hp]
  exact le_iSup₂ (f := fun (a : Fin d → ℂ) (_ : ∑ j, ‖a j‖ ^ 2 = 1) =>
    hardyNormPow d p fun z => ∑ j, a j * z j) a ha

/-- A point of the sphere with `|a₀| ≠ |a₁|` is not maximal. -/
private theorem torusMoment_lt_of_norm_ne {d : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin (d + 2) → ℂ}
    (ha : ∑ j, ‖a j‖ ^ 2 = 1) (hne : ‖a 0‖ ≠ ‖a 1‖) :
    torusMoment (d + 2) p 0 a < khinchinConstPow p (d + 2) := by
  have hp0 : 0 < p := by linarith
  set c : ℂ := (√((‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) / 2) : ℂ) with hc
  have hcn : 2 * ‖c‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    ring
  set a' : Fin (d + 2) → ℂ := Fin.cons c (Fin.cons c fun j : Fin d => a j.succ.succ) with ha'
  have h0 : a' 0 = c := rfl
  have h1 : a' 1 = c := rfl
  have h2 : ∀ j : Fin d, a' j.succ.succ = a j.succ.succ := fun j => rfl
  have hsum : ∑ j, ‖a' j‖ ^ 2 = 1 := by
    rw [← ha, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := d + 1),
      Fin.sum_univ_succ (n := d)]
    simp only [Fin.succ_zero_eq_one, h0, h1, h2]
    linarith
  refine lt_of_lt_of_le ?_ (torusMoment_le_khinchinConstPow hp0 hsum)
  have hfin := (torusMoment_lt_top hp0.le 0 a).ne
  rw [torusMoment_succ_succ] at hfin ⊢
  rw [torusMoment_succ_succ p 0 a', h0, h1]
  simp only [h2]
  exact lintegral_strict_mono (IsProbabilityMeasure.ne_zero _)
    ((measurable_twoMoment p c c).comp (by fun_prop)).aemeasurable hfin
    (Eventually.of_forall fun ζ => twoMoment_lt hp hne hcn _)

/-- A point of the sphere whose coefficients do not all have the same modulus is not maximal. -/
private theorem torusMoment_lt_of_exists_norm_ne {d : ℕ} {p : ℝ} (hp : 2 < p) {a : Fin d → ℂ}
    (ha : ∑ j, ‖a j‖ ^ 2 = 1) {i j : Fin d} (hne : ‖a i‖ ≠ ‖a j‖) :
    torusMoment d p 0 a < khinchinConstPow p d := by
  have hij : i ≠ j := fun h => hne (by rw [h])
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := by
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    exact ⟨d - 2, by omega⟩
  -- a permutation with `0 ↦ i`, `1 ↦ j`
  set τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i with hτ
  set σ : Equiv.Perm (Fin (n + 2)) := (Equiv.swap 1 (τ j)).trans τ with hσ
  have hτj : τ j ≠ 0 := fun h => hij (by
    have h' := congrArg τ h
    rw [hτ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
    exact h'.symm)
  have hσ0 : σ 0 = i := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) hτj.symm, hτ,
      Equiv.swap_apply_left]
  have hσ1 : σ 1 = j := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, hτ, Equiv.swap_apply_self]
  have hsum : ∑ k, ‖(a ∘ σ) k‖ ^ 2 = 1 := by
    rw [← ha]
    exact Equiv.sum_comp σ fun k => ‖a k‖ ^ 2
  rw [← torusMoment_comp_perm p a σ]
  exact torusMoment_lt_of_norm_ne hp hsum (by simpa [hσ0, hσ1] using hne)

/-- The supremum defining `B_{p,d}^p` is attained. -/
private theorem exists_torusMoment_eq {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ a : Fin d → ℂ, ∑ j, ‖a j‖ ^ 2 = 1 ∧ torusMoment d p 0 a = khinchinConstPow p d := by
  set S : Set (Fin d → ℂ) := {a | ∑ j, ‖a j‖ ^ 2 = 1} with hS
  have hclosed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hcompact : IsCompact S := by
    refine (isCompact_closedBall (0 : Fin d → ℂ) 1).of_isClosed_subset hclosed fun a ha => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : ‖a j‖ ^ 2 ≤ 1 := by
      rw [← (ha : ∑ j, ‖a j‖ ^ 2 = 1)]
      exact Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
  have hne : S.Nonempty := by
    have h : ∑ j, ‖(Pi.single ⟨0, hd⟩ 1 : Fin d → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    exact ⟨_, h⟩
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isMaxOn hne (continuous_torusMoment d hp.le).continuousOn
  refine ⟨a, ha, le_antisymm (torusMoment_le_khinchinConstPow hp ha) (iSup₂_le fun a' ha' => ?_)⟩
  rw [hardyNormPow_eq_torusMoment hp]
  exact hmax ha'

/-- **`(eq:Bpd)`**: the best constant is attained at equal coefficients,
`B_{p,d}^p = ‖z₁ + ⋯ + z_d‖^p_{H^p} / d^{p/2}`. -/
theorem khinchinConstPow_eq {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 1 ≤ d) :
    khinchinConstPow p d =
      hardyNormPow d p (fun z => ∑ j, z j) / ENNReal.ofReal ((d : ℝ) ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨a, ha, hmax⟩ := exists_torusMoment_eq hd hp0
  have heq : ∀ i j, ‖a i‖ = ‖a j‖ := by
    intro i j
    by_contra hne
    exact (torusMoment_lt_of_exists_norm_ne hp ha hne).ne hmax
  have hnorm : ∀ i, ‖a i‖ = (d : ℝ) ^ (-(1 / 2) : ℝ) := by
    intro i
    have h1 : (d : ℝ) * ‖a i‖ ^ 2 = 1 := by
      rw [← ha, Finset.sum_congr rfl fun j _ => by rw [heq j i], Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((d : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = ‖a i‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
        show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      exact inv_eq_of_mul_eq_one_right h1
    exact ((sq_eq_sq₀ (Real.rpow_nonneg hd0.le _) (norm_nonneg _)).1 h2).symm
  set c : ℝ := (d : ℝ) ^ (-(1 / 2) : ℝ) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hd0.le _
  have hcp : c ^ p = ((d : ℝ) ^ (p / 2))⁻¹ := by
    rw [hc, ← Real.rpow_mul hd0.le, ← Real.rpow_neg hd0.le]
    congr 1
    ring
  rw [← hmax, ← torusMoment_norm, ← hardyNormPow_eq_torusMoment hp0]
  have hfun : (fun z : Fin d → ℂ => ∑ j, (‖a j‖ : ℂ) * z j) = fun z => (c : ℂ) * ∑ j, z j := by
    funext z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hnorm j]
  rw [hfun, hardyNormPow_smul hp0.le, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc0,
    ENNReal.ofReal_rpow_of_nonneg hc0 hp0.le, hcp,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hd0 _), ENNReal.div_eq_inv_mul]

/-- `B_{p,d}^p < B_{p,d+1}^p`. -/
private theorem khinchinConstPow_lt_succ {p : ℝ} (hp : 2 < p) (d : ℕ) :
    khinchinConstPow p d < khinchinConstPow p (d + 1) := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : khinchinConstPow p 0 = 0 := by simp [khinchinConstPow]
    have h1 : torusMoment 1 p 0 (fun _ => 1) = 1 := by
      have hae : ∀ᵐ ζ ∂torusMeasure 1, ‖(0 : ℂ) + ∑ j, 1 * ζ j‖ₑ ^ p = 1 := by
        filter_upwards [ae_torusMeasure_norm_eq_one 1] with ζ hζ
        rw [← ofReal_norm]
        simp [hζ]
      rw [torusMoment, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    rw [h0]
    refine lt_of_lt_of_le (by rw [h1]; exact one_pos)
      (torusMoment_le_khinchinConstPow hp0 (a := fun _ : Fin 1 => 1) (by simp))
  · obtain ⟨a, ha, hmax⟩ := exists_torusMoment_eq hd hp0
    set a' : Fin (d + 1) → ℂ := Fin.cons 0 a with ha'
    have hsum : ∑ j, ‖a' j‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_succ, ← ha]
      simp [ha']
    have hval : torusMoment (d + 1) p 0 a' = torusMoment d p 0 a := by
      rw [torusMoment_succ, torusMoment]
      refine lintegral_congr fun ζ => ?_
      simp [ha', lintegral_const]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      simp [h] at ha
    rw [← hmax, ← hval]
    exact torusMoment_lt_of_exists_norm_ne hp hsum (i := 0) (j := i.succ)
      (by simpa [ha', eq_comm] using hi)

/-- **`B_{p,d}` is strictly increasing in `d`** (§4.2). -/
theorem strictMono_khinchinConstPow {p : ℝ} (hp : 2 < p) : StrictMono (khinchinConstPow p) :=
  strictMono_nat_of_lt_succ (khinchinConstPow_lt_succ hp)

/-! ### The standard complex Gaussian measure -/

/-- The density `π⁻¹ e^{-|z|²}`. -/
private def gaussDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (π⁻¹ * Real.exp (-‖z‖ ^ 2))

/-- The standard complex Gaussian measure `γ`. -/
private def gaussC : Measure ℂ := volume.withDensity gaussDensity

private theorem measurable_gaussDensity : Measurable gaussDensity := by
  unfold gaussDensity
  fun_prop

private theorem lintegral_gaussC {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂gaussC = ∫⁻ z, gaussDensity z * f z :=
  lintegral_withDensity_eq_lintegral_mul _ measurable_gaussDensity hf

/-- `𝔼|G|^q = Γ(1+q/2)`. -/
private theorem lintegral_enorm_rpow_gaussC {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ z, ‖z‖ₑ ^ q ∂gaussC = ENNReal.ofReal (Real.Gamma (1 + q / 2)) := by
  have hint := Complex.integral_rpow_mul_exp_neg_rpow one_le_two (q := q) (by linarith)
  have hval : (2 * π / 2) * Real.Gamma ((q + 2) / 2) = π * Real.Gamma (1 + q / 2) := by
    rw [show (q + 2) / 2 = 1 + q / 2 by ring]
    ring
  rw [hval] at hint
  have hΓ : 0 < Real.Gamma (1 + q / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hi : Integrable fun z : ℂ => ‖z‖ ^ q * Real.exp (-‖z‖ ^ (2 : ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [hint]; positivity)
  rw [lintegral_gaussC (measurable_eNorm.pow_const q)]
  calc ∫⁻ z, gaussDensity z * ‖z‖ₑ ^ q
      = ∫⁻ z : ℂ, ENNReal.ofReal (π⁻¹ * (‖z‖ ^ q * Real.exp (-‖z‖ ^ (2 : ℝ)))) := by
        refine lintegral_congr fun z => ?_
        rw [gaussDensity, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
        congr 1
        ring
    _ = ENNReal.ofReal (∫ z : ℂ, π⁻¹ * (‖z‖ ^ q * Real.exp (-‖z‖ ^ (2 : ℝ)))) :=
        (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (Eventually.of_forall fun z => by positivity)).symm
    _ = ENNReal.ofReal (Real.Gamma (1 + q / 2)) := by
        rw [integral_const_mul, hint, inv_mul_cancel_left₀ Real.pi_ne_zero]

private instance isProbabilityMeasure_gaussC : IsProbabilityMeasure gaussC := by
  constructor
  have h := lintegral_enorm_rpow_gaussC le_rfl
  simpa using h

/-- Rotation invariance of `γ`. -/
private theorem lintegral_gaussC_mul {f : ℂ → ℝ≥0∞} (hf : Measurable f) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫⁻ z, f (u * z) ∂gaussC = ∫⁻ z, f z ∂gaussC := by
  have hmp : MeasurePreserving (fun z : ℂ => u * z) volume volume := by
    have h := (rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩).measurePreserving
    have e : ⇑(rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩) = fun z : ℂ => u * z :=
      funext fun z => rotation_apply _ z
    rwa [e] at h
  have hfu : Measurable fun z => f (u * z) := hf.comp (measurable_const_mul u)
  have hg : Measurable fun z => gaussDensity z * f z := measurable_gaussDensity.mul hf
  rw [lintegral_gaussC hfu, lintegral_gaussC hf, ← hmp.lintegral_comp hg]
  refine lintegral_congr fun z => ?_
  simp [gaussDensity, hu]

/-- Jensen: a Steinhaus variable may be replaced by a Gaussian,
`∫_𝕋 |b + c ζ|^p dm(ζ) ≤ ∫ |b + |c| g|^p dγ(g)`. -/
private theorem lintegral_circle_le_gauss {p : ℝ} (hp : 2 < p) (b c : ℂ) :
    ∫⁻ ζ, ‖b + c * ζ‖ₑ ^ p ∂circleMeasure ≤ ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC := by
  have hp0 : 0 ≤ p := by linarith
  have hF : Continuous (circMoment p b) := continuous_circleMoment hp0 b
  have hm : Measurable fun g : ℂ => ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p :=
    (by fun_prop : Measurable fun g : ℂ => ‖b + (‖c‖ : ℂ) * g‖ₑ).pow_const p
  have hm2 : Measurable fun x : ℂ × ℂ => ‖b + (‖c‖ : ℂ) * (x.1 * x.2)‖ₑ ^ p :=
    (by fun_prop : Measurable fun x : ℂ × ℂ => ‖b + (‖c‖ : ℂ) * (x.1 * x.2)‖ₑ).pow_const p
  -- the right side is `∫ F_b(|c|² |g|²) dγ(g)`
  have hR : ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC =
      ∫⁻ g, ENNReal.ofReal (circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) ∂gaussC := by
    calc ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC
        = ∫⁻ ζ, ∫⁻ g, ‖b + (‖c‖ : ℂ) * (ζ * g)‖ₑ ^ p ∂gaussC ∂circleMeasure := by
          have hae : ∀ᵐ ζ ∂circleMeasure, ∫⁻ g, ‖b + (‖c‖ : ℂ) * (ζ * g)‖ₑ ^ p ∂gaussC =
              ∫⁻ g, ‖b + (‖c‖ : ℂ) * g‖ₑ ^ p ∂gaussC := by
            filter_upwards [ae_circleMeasure_norm_eq_one] with ζ hζ
            exact lintegral_gaussC_mul hm hζ
          rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ g, ∫⁻ ζ, ‖b + (‖c‖ : ℂ) * (ζ * g)‖ₑ ^ p ∂circleMeasure ∂gaussC :=
          lintegral_lintegral_swap hm2.aemeasurable
      _ = ∫⁻ g, ENNReal.ofReal (circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) ∂gaussC := by
          refine lintegral_congr fun g => ?_
          have e : ‖c‖ ^ 2 * ‖g‖ ^ 2 = ‖(‖c‖ : ℂ) * g‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, norm_norm, mul_pow]
          rw [e, ← lintegral_circle_eq_circMoment hp0]
          refine lintegral_congr fun ζ => ?_
          rw [mul_assoc, mul_comm ζ g]
  rw [lintegral_circle_eq_circMoment hp0, hR]
  rcases eq_or_ne (∫⁻ g, ENNReal.ofReal (circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) ∂gaussC) ⊤ with
    htop | htop
  · rw [htop]
    exact le_top
  have hc1 : Continuous fun g : ℂ => circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2) :=
    hF.comp (by fun_prop)
  have hint : Integrable (fun g : ℂ => circMoment p b (‖c‖ ^ 2 * ‖g‖ ^ 2)) gaussC := by
    refine ⟨hc1.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => circMoment_nonneg _ _ _)]
    exact lt_top_iff_ne_top.2 htop
  -- `𝔼|G|² = 1`
  have h2 : ∫⁻ g, ENNReal.ofReal (‖g‖ ^ 2) ∂gaussC = 1 := by
    have h := lintegral_enorm_rpow_gaussC (q := 2) (by norm_num)
    rw [show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.Gamma_two, ENNReal.ofReal_one] at h
    rw [← h]
    refine lintegral_congr fun g => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hint2 : Integrable (fun g : ℂ => ‖g‖ ^ 2) gaussC := by
    refine ⟨(by fun_prop : Continuous fun g : ℂ => ‖g‖ ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), h2]
    exact ENNReal.one_lt_top
  have hE : ∫ g, ‖c‖ ^ 2 * ‖g‖ ^ 2 ∂gaussC = ‖c‖ ^ 2 := by
    rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) hint2.aestronglyMeasurable, h2,
      ENNReal.toReal_one, mul_one]
  have hJ := (strictConvexOn_circleMoment hp b).convexOn.map_integral_le (μ := gaussC)
    (f := fun g : ℂ => ‖c‖ ^ 2 * ‖g‖ ^ 2) hF.continuousOn isClosed_Ici
    (Eventually.of_forall fun g => mem_Ici.2 (by positivity)) (hint2.const_mul _) hint
  rw [hE] at hJ
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => circMoment_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal hJ

/-- Stability of `γ` for `A² + B² = 1`, `B > 0`. -/
private theorem lintegral_gaussC_stable_aux {f : ℂ → ℝ≥0∞} (hf : Measurable f) {A B : ℝ}
    (hB : 0 < B) (hAB : A ^ 2 + B ^ 2 = 1) :
    ∫⁻ z, ∫⁻ w, f (A * z + B * w) ∂gaussC ∂gaussC = ∫⁻ u, f u ∂gaussC := by
  have hBi : 0 < B⁻¹ := inv_pos.2 hB
  have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB.ne'
  have hρ := measurable_gaussDensity
  set K : ℝ≥0∞ := ENNReal.ofReal (B ^ 2)⁻¹ with hK
  -- the inner integral after the substitution `u = A z + B w`
  have h1 : ∀ z : ℂ, ∫⁻ w, f (A * z + B * w) ∂gaussC =
      K * ∫⁻ u, gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u := by
    intro z
    have hfz : Measurable fun w : ℂ => f (A * z + B * w) := hf.comp (by fun_prop)
    rw [lintegral_gaussC hfz]
    have e1 := lintegral_comp_ofReal_mul
      (F := fun v : ℂ => gaussDensity ((B⁻¹ : ℝ) * v) * f (A * z + v)) hB
    have e2 := lintegral_add_left_eq_self (μ := volume)
      (fun u : ℂ => gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) ((A : ℂ) * z)
    simp only [Complex.ofReal_inv, inv_mul_cancel_left₀ hBC, add_sub_cancel_left] at e1 e2 ⊢
    rw [e1, e2]
  -- completing the square
  have h2 : ∀ z u : ℂ, gaussDensity z * gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) =
      gaussDensity u * gaussDensity ((B⁻¹ : ℝ) * (z - A * u)) := by
    intro z u
    simp only [gaussDensity]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    have e : ∀ x y : ℂ, π⁻¹ * Real.exp (-‖x‖ ^ 2) * (π⁻¹ * Real.exp (-‖y‖ ^ 2)) =
        π⁻¹ * π⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
      intro x y
      rw [neg_add, Real.exp_add]
      ring
    rw [e, e]
    congr 3
    have e2 : ∀ x y : ℂ, ‖((B⁻¹ : ℝ) : ℂ) * (x - A * y)‖ ^ 2 =
        (B ^ 2)⁻¹ * ((x.re - A * y.re) ^ 2 + (x.im - A * y.im) ^ 2) := by
      intro x y
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hBi.le, inv_pow,
        ← Complex.normSq_eq_norm_sq (x - A * y), Complex.normSq_apply]
      simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
      ring
    rw [e2, e2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    field_simp
    linear_combination (z.re ^ 2 + z.im ^ 2 - u.re ^ 2 - u.im ^ 2) * hAB
  -- the remaining Gaussian integral
  have h3 : ∀ u : ℂ, K * ∫⁻ z, gaussDensity ((B⁻¹ : ℝ) * (z - A * u)) = 1 := by
    intro u
    rw [lintegral_sub_right_eq_self (fun z : ℂ => gaussDensity ((B⁻¹ : ℝ) * z)),
      lintegral_comp_ofReal_mul hBi]
    have h4 : ∫⁻ z, gaussDensity z = 1 := by
      have h := lintegral_gaussC (f := fun _ => 1) measurable_const
      simpa using h.symm
    rw [h4, mul_one, hK, ← ENNReal.ofReal_mul (by positivity), inv_pow, inv_inv,
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hK' : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmz : Measurable fun x : ℂ × ℂ => gaussDensity ((B⁻¹ : ℝ) * (x.2 - A * x.1)) :=
    hρ.comp (by fun_prop)
  calc ∫⁻ z, ∫⁻ w, f (A * z + B * w) ∂gaussC ∂gaussC
      = ∫⁻ z, (K * ∫⁻ u, gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) ∂gaussC := by
        simp only [h1]
    _ = K * ∫⁻ z, ∫⁻ u, gaussDensity z * (gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) := by
        have hin : Measurable fun z : ℂ =>
            ∫⁻ u, gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u :=
          (hmz.mul (hf.comp measurable_snd)).lintegral_prod_right
        rw [lintegral_const_mul' _ _ hK', lintegral_gaussC hin]
        congr 1
        refine lintegral_congr fun z => ?_
        exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = K * ∫⁻ u, ∫⁻ z, gaussDensity z * (gaussDensity ((B⁻¹ : ℝ) * (u - A * z)) * f u) := by
        rw [lintegral_lintegral_swap ((hρ.comp measurable_fst).mul
          (hmz.mul (hf.comp measurable_snd))).aemeasurable]
    _ = ∫⁻ u, gaussDensity u * f u * (K * ∫⁻ z, gaussDensity ((B⁻¹ : ℝ) * (z - A * u))) := by
        rw [← lintegral_const_mul' _ _ hK']
        refine lintegral_congr fun u => ?_
        have hin : Measurable fun z : ℂ => gaussDensity ((B⁻¹ : ℝ) * (z - A * u)) :=
          hρ.comp (by fun_prop)
        rw [mul_left_comm, ← lintegral_const_mul _ hin]
        congr 1
        refine lintegral_congr fun z => ?_
        rw [← mul_assoc, h2]
        ring
    _ = ∫⁻ u, f u ∂gaussC := by
        simp only [h3, mul_one]
        exact (lintegral_gaussC hf).symm

/-- **Stability**: `α G + β G'` has the law of `√(α²+β²) G`. -/
private theorem lintegral_gaussC_stable {f : ℂ → ℝ≥0∞} (hf : Measurable f) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫⁻ z, ∫⁻ w, f (α * z + β * w) ∂gaussC ∂gaussC =
      ∫⁻ u, f ((√(α ^ 2 + β ^ 2) : ℝ) * u) ∂gaussC := by
  rcases eq_or_lt_of_le hβ with rfl | hβ'
  · simp [Real.sqrt_sq hα]
  set s : ℝ := √(α ^ 2 + β ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  rw [← lintegral_gaussC_stable_aux (f := fun u => f (s * u)) (A := α / s) (B := β / s)
    (hf.comp (measurable_const_mul _)) (by positivity)
    (by rw [div_pow, div_pow, ← add_div, ← hs2]; exact div_self (by positivity))]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  congr 1
  push_cast
  field_simp

/-! ### Khinchin's inequality -/

/-- Replacing all Steinhaus variables by Gaussians:
`∫_{𝕋^d} |b + ∑ aⱼ ζⱼ|^p dm_d ≤ ∫ |b + ‖a‖₂ g|^p dγ(g)`. -/
private theorem torusMoment_le_gauss {p : ℝ} (hp : 2 < p) :
    ∀ (d : ℕ) (b : ℂ) (a : Fin d → ℂ), torusMoment d p b a ≤
      ∫⁻ g, ‖b + (√(∑ j, ‖a j‖ ^ 2) : ℝ) * g‖ₑ ^ p ∂gaussC := by
  intro d
  induction d with
  | zero =>
    intro b a
    simp [torusMoment]
  | succ d ih =>
    intro b a
    set t : ℝ := √(∑ j : Fin d, ‖a j.succ‖ ^ 2) with ht
    have ht2 : t ^ 2 = ∑ j : Fin d, ‖a j.succ‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hm : ∀ s : ℝ, Measurable fun g : ℂ => ‖b + (s : ℂ) * g‖ₑ ^ p := fun s =>
      (by fun_prop : Measurable fun g : ℂ => ‖b + (s : ℂ) * g‖ₑ).pow_const p
    have hm1 : Measurable fun x : ℂ × ℂ => ‖b + a 0 * x.1 + (t : ℂ) * x.2‖ₑ ^ p :=
      (by fun_prop : Measurable fun x : ℂ × ℂ =>
        ‖b + a 0 * x.1 + (t : ℂ) * x.2‖ₑ).pow_const p
    have hm2 : Measurable fun g : ℂ => ‖b + g‖ₑ ^ p :=
      (by fun_prop : Measurable fun g : ℂ => ‖b + g‖ₑ).pow_const p
    calc torusMoment (d + 1) p b a
        = ∫⁻ w, torusMoment d p (b + a 0 * w) (fun j => a j.succ) ∂circleMeasure := by
          rw [torusMoment_succ]
          exact lintegral_lintegral_swap (measurable_succIntegrand p b a).aemeasurable
      _ ≤ ∫⁻ w, ∫⁻ g, ‖b + a 0 * w + (t : ℂ) * g‖ₑ ^ p ∂gaussC ∂circleMeasure :=
          lintegral_mono fun w => ih _ _
      _ = ∫⁻ g, ∫⁻ w, ‖b + a 0 * w + (t : ℂ) * g‖ₑ ^ p ∂circleMeasure ∂gaussC :=
          lintegral_lintegral_swap hm1.aemeasurable
      _ ≤ ∫⁻ g, ∫⁻ h, ‖b + (t * g + ‖a 0‖ * h)‖ₑ ^ p ∂gaussC ∂gaussC := by
          refine lintegral_mono fun g => ?_
          have h := lintegral_circle_le_gauss hp (b + (t : ℂ) * g) (a 0)
          simp only [add_right_comm b _ ((t : ℂ) * g), ← add_assoc]
          exact h
      _ = ∫⁻ g, ‖b + (√(t ^ 2 + ‖a 0‖ ^ 2) : ℝ) * g‖ₑ ^ p ∂gaussC :=
          lintegral_gaussC_stable hm2 (Real.sqrt_nonneg _) (norm_nonneg _)
      _ = ∫⁻ g, ‖b + (√(∑ j, ‖a j‖ ^ 2) : ℝ) * g‖ₑ ^ p ∂gaussC := by
          rw [Fin.sum_univ_succ, ht2, add_comm (∑ j : Fin d, ‖a j.succ‖ ^ 2)]

/-- **Khinchin's inequality for Steinhaus variables** (Baernstein–Culverhouse, König–Kwapień):
for `2 < p`, `‖∑ aⱼ zⱼ‖^p_{H^p(𝔻^d)} ≤ Γ(1+p/2) (∑ |aⱼ|²)^{p/2}`. -/
theorem khinchin_inequality {p : ℝ} (hp : 2 < p) {d : ℕ} (a : Fin d → ℂ) :
    hardyNormPow d p (fun z => ∑ j, a j * z j) ≤
      ENNReal.ofReal (Real.Gamma (1 + p / 2) * (∑ j, ‖a j‖ ^ 2) ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hS : 0 ≤ ∑ j, ‖a j‖ ^ 2 := by positivity
  rw [hardyNormPow_eq_torusMoment hp0]
  refine (torusMoment_le_gauss hp d 0 a).trans_eq ?_
  simp only [zero_add, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
    lintegral_enorm_rpow_gaussC hp0.le, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0.le, mul_comm,
    ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by linarith)).le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hS, show 1 / 2 * p = p / 2 by ring]

/-- **Corollary 4.2** (upper bound): `B_{p,d}^p < Γ(1+p/2)` for `2 < p` and every `d`. -/
theorem khinchin_upper_bound {p : ℝ} (hp : 2 < p) (d : ℕ) :
    khinchinConstPow p d < ENNReal.ofReal (Real.Gamma (1 + p / 2)) := by
  refine (khinchinConstPow_lt_succ hp d).trans_le (iSup₂_le fun a ha => ?_)
  have h := khinchin_inequality hp a
  rwa [ha, Real.one_rpow, mul_one] at h

/-- **Corollary 4.2**, as in the paper: for `2 < p` and `d ≥ 2`,
`d^{p/2} Γ(d)/Γ(d+p/2) < B_{p,d}^p/Γ(1+p/2) < 1`. -/
theorem khinchin_bounds {p : ℝ} (hp : 2 < p) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ (p / 2) * Real.Gamma d / Real.Gamma (d + p / 2)) <
        khinchinConstPow p d / ENNReal.ofReal (Real.Gamma (1 + p / 2)) ∧
      khinchinConstPow p d / ENNReal.ofReal (Real.Gamma (1 + p / 2)) < 1 := by
  have hΓ : 0 < Real.Gamma (1 + p / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ' : ENNReal.ofReal (Real.Gamma (1 + p / 2)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hΓ
  constructor
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl hΓ') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul' hΓ.le]
    convert khinchin_lower_bound hp hd using 2
    ring
  · rw [ENNReal.div_lt_iff (Or.inl hΓ') (Or.inl ENNReal.ofReal_ne_top), one_mul]
    exact khinchin_upper_bound hp d

/-! ### Optimality of the constant -/

/-- `n^s Γ(n+1)/Γ(n+1+s) → 1`. -/
private theorem tendsto_rpow_mul_Gamma_div {s : ℝ} (hs : 0 < s) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ s * Real.Gamma d / Real.Gamma (d + s)) atTop (𝓝 1) := by
  have hΓ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hprod : ∀ n : ℕ, ∏ j ∈ Finset.range n, (s + j) = Real.Gamma (n + s) / Real.Gamma s := by
    intro n
    induction n with
    | zero => simp [hΓ]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, show ((n + 1 : ℕ) : ℝ) + s = (n + s) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
      ring
  have h1 := (Real.GammaSeq_tendsto_Gamma s).div_const (Real.Gamma s)
  rw [div_self hΓ] at h1
  have h2 : Tendsto (fun d : ℕ => 1 + s / (d : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat s).const_add 1
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hds : 0 < (d : ℝ) + s := by positivity
  have hG : Real.Gamma (d + s) ≠ 0 := (Real.Gamma_pos_of_pos hds).ne'
  have hfact : (d.factorial : ℝ) = d * Real.Gamma d := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hd0.ne']
  rw [Real.GammaSeq, hprod, hfact, show ((d + 1 : ℕ) : ℝ) + s = (d + s) + 1 by push_cast; ring,
    Real.Gamma_add_one hds.ne']
  field_simp

/-- **The constant `Γ(1+p/2)` is optimal as `d → ∞`** (§4.2): `B_{p,d}^p → Γ(1+p/2)`. -/
theorem tendsto_khinchinConstPow {p : ℝ} (hp : 2 < p) :
    Tendsto (khinchinConstPow p) atTop (𝓝 (ENNReal.ofReal (Real.Gamma (1 + p / 2)))) := by
  have h1 := (tendsto_rpow_mul_Gamma_div (s := p / 2) (by linarith)).mul_const
    (Real.Gamma (1 + p / 2))
  rw [one_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ENNReal.tendsto_ofReal h1)
    tendsto_const_nhds ?_ (Eventually.of_forall fun d => (khinchin_upper_bound hp d).le)
  filter_upwards [eventually_ge_atTop 2] with d hd
  refine le_of_eq_of_le ?_ (khinchin_lower_bound hp hd).le
  congr 1
  ring

end RudinDiag
