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
