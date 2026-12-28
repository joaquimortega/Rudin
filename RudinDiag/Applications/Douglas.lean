/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.MainBidisc

/-!
# Corollary 4.3: an `L^p` Douglas inequality

For `2 < p` and `a' ∈ A^p(𝔻)`: `‖a'‖^p_{A^p} ≤ ‖a[z₁,z₂]‖^p_{H^p(𝔻²)}`, with equality iff `a`
is affine.  The paper states the right-hand side as the boundary integral
`∫_{𝕋²} |(a(ζ₁)-a(ζ₂))/(ζ₁-ζ₂)|^p dm₂`; we prove that form for `a` holomorphic near the
closed disc, where the identification of the Hardy norm with the boundary integral is
elementary.  The form for every `a` with `a' ∈ A^p`, with radial limits, is in
`RudinDiag.Applications.DouglasBoundary`.  For `p = 2`, `D*` is an isometry
`A²(𝔻) → H²(𝔻²)` (Douglas' formula).

Blueprint: `blueprint/modules/13-applications.md`.
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal

namespace RudinDiag

/-! ### Elementary facts -/

private theorem fst_snd_mem_of_mem_bidisc {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    z.1 ∈ unitDisc ∧ z.2 ∈ unitDisc := by
  have h : ‖z‖ < 1 := by simpa using hz
  exact ⟨by simpa using (norm_fst_le z).trans_lt h, by simpa using (norm_snd_le z).trans_lt h⟩

private theorem mk_mem_bidisc {w v : ℂ} (hw : w ∈ unitDisc) (hv : v ∈ unitDisc) :
    (w, v) ∈ bidisc := by
  rw [mem_ball_zero_iff] at hw hv ⊢
  rw [Prod.norm_def]
  exact max_lt hw hv

/-- Off the diagonal, `a[z₁,z₂]` is the difference quotient. -/
private theorem divDiff₂_of_ne (a : ℂ → ℂ) {z : ℂ × ℂ} (h : z.1 ≠ z.2) :
    divDiff₂ a z = (a z.1 - a z.2) / (z.1 - z.2) := by
  rw [eq_div_iff (sub_ne_zero.2 h), mul_comm, sub_mul_divDiff₂]

/-- `a[z₂,z₁] = a[z₁,z₂]`. -/
private theorem divDiff₂_swap (a : ℂ → ℂ) (z : ℂ × ℂ) : divDiff₂ a z.swap = divDiff₂ a z := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · subst h
    rfl
  · rw [Prod.swap_prod_mk, divDiff₂_of_ne a (z := (y, x)) (Ne.symm h),
      divDiff₂_of_ne a (z := (x, y)) h]
    dsimp only
    rw [← neg_sub (a x), ← neg_sub x, neg_div_neg_eq]

/-- An analytic function with constant derivative on the disc is affine there. -/
private theorem exists_affine_of_deriv_eq {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    {α : ℂ} (h : EqOn (deriv a) (fun _ => α) unitDisc) :
    ∃ β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  have hlin : DifferentiableOn ℂ (fun w : ℂ => α * w) unitDisc :=
    (differentiable_id.const_mul α).differentiableOn
  exact isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected
    ha.differentiableOn hlin fun w hw => by rw [h hw]; simp

/-- The derivative of a function which is affine on the disc. -/
private theorem deriv_eq_of_affine {a : ℂ → ℂ} {α β : ℂ}
    (h : EqOn a (fun w => α * w + β) unitDisc) : EqOn (deriv a) (fun _ => α) unitDisc := by
  intro w hw
  have he : a =ᶠ[𝓝 w] fun w => α * w + β := eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) h
  rw [he.deriv_eq]
  simp

/-- The divided difference of a function which is affine on the disc. -/
private theorem divDiff₂_of_affine {a : ℂ → ℂ} {α β : ℂ}
    (h : EqOn a (fun w => α * w + β) unitDisc) : EqOn (divDiff₂ a) (fun _ => α) bidisc := by
  intro z hz
  obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
  by_cases hne : z.1 = z.2
  · have hz' : z = (z.1, z.1) := Prod.ext rfl hne.symm
    rw [hz', divDiff₂_diag]
    exact deriv_eq_of_affine h h1
  · rw [divDiff₂_of_ne a hne, h h1, h h2, div_eq_iff (sub_ne_zero.2 hne)]
    ring

private theorem bergmanNormPow_const {p : ℝ} (c : ℂ) :
    bergmanNormPow 2 p (fun _ => c) = ‖c‖ₑ ^ p := by
  have := isProbabilityMeasure_weightedDiskMeasure (k := 2) le_rfl
  rw [bergmanNormPow, lintegral_const, measure_univ, mul_one]

private theorem hardyNormPow₂_const {p : ℝ} (c : ℂ) :
    hardyNormPow₂ p (fun _ => c) = ‖c‖ₑ ^ p := by
  simp only [hardyNormPow₂, lintegral_const, measure_univ, mul_one]
  exact biSup_const ⟨1 / 2, by norm_num, by norm_num⟩

private theorem bergmanNormPow_lt_top_of_bound {p : ℝ} (hp : 0 ≤ p) {g : ℂ → ℂ} {C : ℝ}
    (hC : ∀ w ∈ unitDisc, ‖g w‖ ≤ C) : bergmanNormPow 2 p g < ⊤ := by
  have := isProbabilityMeasure_weightedDiskMeasure (k := 2) le_rfl
  have hae : ∀ᵐ w ∂weightedDiskMeasure 2, ‖g w‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    filter_upwards [ae_weightedDiskMeasure_mem] with w hw
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC w hw)
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top

private theorem hardyNormPow₂_lt_top_of_bound {p : ℝ} (hp : 0 ≤ p) {f : ℂ × ℂ → ℂ} {C : ℝ}
    (hC : ∀ z ∈ bidisc, ‖f z‖ ≤ C) : hardyNormPow₂ p f < ⊤ := by
  refine lt_of_le_of_lt (iSup₂_le fun r hr => ?_)
    (ENNReal.rpow_lt_top_of_nonneg hp (ENNReal.ofReal_ne_top (r := C)))
  have hae : ∀ᵐ z ∂torusMeasure₂, ‖f (r • z)‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    filter_upwards [ae_torusMeasure₂_norm_eq_one] with z hz
    have hmem : r • z ∈ bidisc := by
      rw [mem_ball_zero_iff, norm_smul, Prod.norm_def, hz.1, hz.2, max_self, mul_one,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ hmem)
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### `𝓛` kills divided differences -/

/-- `𝓛` annihilates divided differences (paper, l. 80). -/
theorem Lop_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : Lop (-1) 1 (divDiff₂ a) z = 0 := by
  have hC : ContDiffAt ℝ 2 (divDiff₂ a) z :=
    (analyticOnNhd_divDiff₂ ha z hz).contDiffAt.restrict_scalars ℝ
  rw [Lop_eq_paper hC]
  have h1 : (fun x : ℂ × ℂ => (x.1 - x.2) * divDiff₂ a x) = fun x => a x.1 - a x.2 :=
    funext (sub_mul_divDiff₂ a)
  have h2 : d₂ (fun x : ℂ × ℂ => a x.1 - a x.2) = fun x => -wirt a x.2 := by
    funext x
    simp only [d₂, wirt, fderiv_const_sub, neg_apply]
    ring
  rw [h1, h2]
  simp [d₁, wirt]

/-- **Corollary 4.3**, inequality, in Hardy-norm form (valid for `2 ≤ p`). -/
theorem douglas_le {p : ℝ} (hp : 2 ≤ p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc) :
    bergmanNormPow 2 p (deriv a) ≤ hardyNormPow₂ p (divDiff₂ a) := by
  have h := diag_bergman_le_hardy hp (analyticOnNhd_divDiff₂ ha)
  have : diag₂ (divDiff₂ a) = deriv a := funext fun w => divDiff₂_diag a w
  rwa [this] at h

/-! ### Primitives and `D*` -/

/-- A holomorphic function on the disc has a primitive. -/
private theorem exists_primitive {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitDisc) :
    ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ EqOn (deriv a) g unitDisc := by
  obtain ⟨a, ha⟩ := hg.differentiableOn.isExactOn_ball
  have hd : DifferentiableOn ℂ a unitDisc := fun z hz =>
    (ha z hz).differentiableAt.differentiableWithinAt
  exact ⟨a, hd.analyticOnNhd isOpen_ball, fun z hz => (ha z hz).deriv⟩

/-- `D* g` only depends on the values of `g` in the disc. -/
private theorem diagAdjoint_congr {g₁ g₂ : ℂ → ℂ} (h : EqOn g₁ g₂ unitDisc) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) : diagAdjoint g₁ z = diagAdjoint g₂ z := by
  obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
  refine intervalIntegral.integral_congr fun t ht => h ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hc := (convex_ball (0 : ℂ) 1) h1 h2 (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1
    (by ring)
  simpa [Complex.real_smul] using hc

/-- `D* g = a[z₁,z₂]` on the bidisc for a primitive `a` of `g`. -/
private theorem diagAdjoint_eq_divDiff₂ {g a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hag : EqOn (deriv a) g unitDisc) : EqOn (diagAdjoint g) (divDiff₂ a) bidisc :=
  fun _ hz => by rw [← diagAdjoint_congr hag hz, diagAdjoint_deriv ha hz]

/-- The inequality in the paper's form `‖g‖_{A^p} ≤ ‖D* g‖_{H^p}` (l. 437). -/
theorem bergmanNormPow_le_hardyNormPow₂_diagAdjoint {p : ℝ} (hp : 2 ≤ p) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g unitDisc) :
    bergmanNormPow 2 p g ≤ hardyNormPow₂ p (diagAdjoint g) := by
  obtain ⟨a, ha, hag⟩ := exists_primitive hg
  rw [← bergmanNormPow_congr hag, hardyNormPow₂_congr (diagAdjoint_eq_divDiff₂ ha hag)]
  exact douglas_le hp ha

/-! ### The equality case -/

/-- For an extremal divided difference `f = a[z] = exp((2/p) ℓ)` with `exp ℓ = b[z]`:
`∂₁f ∂₂f = 0` off the diagonal. -/
private theorem d₁_mul_d₂_eq_zero {p : ℝ} (hp : 2 < p) {a b : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a unitDisc) (hb : AnalyticOnNhd ℂ b unitDisc) {ℓ : ℂ × ℂ → ℂ}
    (hℓ : AnalyticOnNhd ℂ ℓ bidisc) (hexp : ∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ b z)
    (hf : ∀ z ∈ bidisc, divDiff₂ a z = exp (((2 / p : ℝ) : ℂ) * ℓ z)) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) (hne : z.1 ≠ z.2) :
    d₁ (divDiff₂ a) z * d₂ (divDiff₂ a) z = 0 := by
  have hp0 : p ≠ 0 := by linarith
  have hlam : AnalyticOnNhd ℂ (fun x => ((2 / p : ℝ) : ℂ) * ℓ x) bidisc := fun x hx =>
    analyticAt_const.mul (hℓ x hx)
  have h1 := Lop_exp_mul_log (q := p / 2) isOpen_ball (analyticOnNhd_divDiff₂ ha) hlam
    (fun x hx => (hf x hx).symm) hz
  have hfun : (fun x => exp (((p / 2 : ℝ) : ℂ) * (((2 / p : ℝ) : ℂ) * ℓ x))) =
      fun x => exp (((1 : ℝ) : ℂ) * ℓ x) := by
    funext x
    congr 1
    rw [← mul_assoc]
    congr 1
    have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0
    push_cast
    field_simp
  have h2 := Lop_exp_mul_log (q := 1) isOpen_ball (analyticOnNhd_divDiff₂ hb) hℓ hexp hz
  have h3 : hq 1 (divDiff₂ b) z = 0 := by
    simp [hq, Lop_divDiff₂ hb hz]
  rw [hfun, h2, h3, mul_zero] at h1
  have hq0 : ((p / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]
    exact div_ne_zero hp0 two_ne_zero
  have h4 : hq (p / 2) (divDiff₂ a) z = 0 :=
    (mul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero hq0 (exp_ne_zero _))
  simp only [hq, Lop_divDiff₂ ha hz, mul_zero, zero_add] at h4
  have hq1 : ((p / 2 : ℝ) : ℂ) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [sub_re, ofReal_re, one_re, zero_re] at this
    linarith
  have key : (((p / 2 : ℝ) : ℂ) - 1) * (z.1 - z.2) *
      (d₁ (divDiff₂ a) z * d₂ (divDiff₂ a) z) = 0 := by
    rw [← h4]
    ring
  exact (mul_eq_zero.1 key).resolve_left (mul_ne_zero hq1 (sub_ne_zero.2 hne))

/-- If `∂₁ f ∂₂ f = 0` off the diagonal for `f = a[z]`, then `∂₁ f = ∂₂ f = 0` on the
diagonal: the product vanishes on the bidisc (identity theorem), and `∂₁ f(w,w) = ∂₂ f(w,w)`
by symmetry of `f`, so `(∂₁ f(w,w))² = 0`. -/
private theorem d₁_d₂_diag_eq_zero {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hG : ∀ z ∈ bidisc, z.1 ≠ z.2 → d₁ (divDiff₂ a) z * d₂ (divDiff₂ a) z = 0) {w : ℂ}
    (hw : w ∈ unitDisc) : d₁ (divDiff₂ a) (w, w) = 0 ∧ d₂ (divDiff₂ a) (w, w) = 0 := by
  set f := divDiff₂ a with hfdef
  have hfa : AnalyticOnNhd ℂ f bidisc := analyticOnNhd_divDiff₂ ha
  have hz₀ : ((1 / 2 : ℂ), (0 : ℂ)) ∈ bidisc := mk_mem_bidisc (by norm_num) (by simp)
  have hprod : EqOn (fun x => d₁ f x * d₂ f x) 0 bidisc := by
    refine ((analyticOnNhd_d₁ isOpen_ball hfa).mul (analyticOnNhd_d₂ isOpen_ball hfa))
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ × ℂ) 1).isPreconnected hz₀ ?_
    have hopen : IsOpen (bidisc ∩ {x : ℂ × ℂ | x.1 ≠ x.2}) :=
      isOpen_ball.inter (isOpen_ne_fun continuous_fst continuous_snd)
    filter_upwards [hopen.mem_nhds ⟨hz₀, by norm_num⟩] with x hx
    exact hG x hx.1 hx.2
  have hsym : d₂ f (w, w) = d₁ f (w, w) := by
    have h := congrFun (d₁_comp_swap f) (w, w)
    have hfs : (fun y => f y.swap) = f := funext fun y => divDiff₂_swap a y
    rw [hfs, Prod.swap_prod_mk] at h
    exact h.symm
  have h0 : d₁ f (w, w) ^ 2 = 0 := by
    have h := hprod (mk_mem_bidisc hw hw)
    simp only [Pi.zero_apply] at h
    rwa [hsym, ← sq] at h
  have h1 : d₁ f (w, w) = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
  exact ⟨h1, hsym.trans h1⟩

/-- If `∂₁ a[z] = ∂₂ a[z] = 0` on the diagonal, then `a' = D(a[z])` has derivative
`∂₁ a[z] + ∂₂ a[z] = 0`, so it is constant on the disc. -/
private theorem deriv_const_of_d₁_d₂_diag_eq_zero {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (h : ∀ w ∈ unitDisc, d₁ (divDiff₂ a) (w, w) = 0 ∧ d₂ (divDiff₂ a) (w, w) = 0) :
    ∃ α : ℂ, EqOn (deriv a) (fun _ => α) unitDisc := by
  have hfa : AnalyticOnNhd ℂ (divDiff₂ a) bidisc := analyticOnNhd_divDiff₂ ha
  have hderiv : ∀ w ∈ unitDisc, HasDerivAt (deriv a) 0 w := by
    intro w hw
    have hmem : (w, w) ∈ bidisc := mk_mem_bidisc hw hw
    have hd : DifferentiableAt ℂ (divDiff₂ a) (w, w) := (hfa _ hmem).differentiableAt
    have h1 : HasDerivAt (fun v : ℂ => (v, v)) ((1 : ℂ), (1 : ℂ)) w :=
      (hasDerivAt_id w).prodMk (hasDerivAt_id w)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => (v, v)) w hd.hasFDerivAt h1
    have hval : fderiv ℂ (divDiff₂ a) (w, w) ((1 : ℂ), (1 : ℂ)) = 0 := by
      have hsplit : ((1 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) := by simp
      rw [hsplit, map_add, ← d₁_of_differentiableAt hd, ← d₂_of_differentiableAt hd,
        (h w hw).1, (h w hw).2, add_zero]
    have hcomp : (divDiff₂ a ∘ fun v : ℂ => (v, v)) = deriv a :=
      funext fun v => divDiff₂_diag a v
    rwa [hval, hcomp] at h2
  obtain ⟨α, hα⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hderiv w hw).deriv)
  exact ⟨α, hα⟩

/-- **Corollary 4.3**, equality cases. -/
theorem douglas_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hfin : bergmanNormPow 2 p (deriv a) < ⊤) :
    bergmanNormPow 2 p (deriv a) = hardyNormPow₂ p (divDiff₂ a) ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  constructor
  · intro heq
    have hfa := analyticOnNhd_divDiff₂ ha
    have hdiag : diag₂ (divDiff₂ a) = deriv a := funext fun w => divDiff₂_diag a w
    have hHp : hardyNormPow₂ p (divDiff₂ a) < ⊤ := by rw [← heq]; exact hfin
    have heq' : bergmanNormPow 2 p (diag₂ (divDiff₂ a)) = hardyNormPow₂ p (divDiff₂ a) := by
      rw [hdiag]
      exact heq
    obtain ⟨α, hα⟩ : ∃ α : ℂ, EqOn (deriv a) (fun _ => α) unitDisc := by
      rcases (diag_bergman_eq_hardy_iff hp hfa hHp).1 heq' with
        h0 | ⟨b, hb, -, -, ℓ, hℓ, hexp, hf⟩
      · refine ⟨0, fun w hw => ?_⟩
        rw [← divDiff₂_diag]
        exact h0 (mk_mem_bidisc hw hw)
      · exact deriv_const_of_d₁_d₂_diag_eq_zero ha fun w hw => d₁_d₂_diag_eq_zero ha
          (fun z hz hne => d₁_mul_d₂_eq_zero hp ha hb hℓ hexp hf hz hne) hw
    obtain ⟨β, hβ⟩ := exists_affine_of_deriv_eq ha hα
    exact ⟨α, β, hβ⟩
  · rintro ⟨α, β, h⟩
    rw [bergmanNormPow_congr (deriv_eq_of_affine h), hardyNormPow₂_congr (divDiff₂_of_affine h),
      bergmanNormPow_const, hardyNormPow₂_const]

/-! ### The boundary form -/

/-- `a[z]` is holomorphic on the bidisc of radius `R` if `a` is holomorphic on the disc of
radius `R` (rescale: `a[z] = R⁻¹ (a(R ·))[z/R]`). -/
private theorem analyticOnNhd_divDiff₂_ball {a : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ a (ball 0 R)) : AnalyticOnNhd ℂ (divDiff₂ a) (ball 0 R) := by
  set c : ℂ := (R : ℂ) with hcdef
  have hc0 : c ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hcn : ‖c‖ = R := by rw [hcdef, Complex.norm_real, Real.norm_of_nonneg hR.le]
  set aR : ℂ → ℂ := fun w => a (c * w) with haRdef
  have haR : AnalyticOnNhd ℂ aR unitDisc := by
    intro w hw
    have hmem : c * w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, hcn]
      calc R * ‖w‖ < R * 1 := mul_lt_mul_of_pos_left hw hR
        _ = R := mul_one R
    exact (ha _ hmem).comp (analyticAt_const.mul analyticAt_id)
  have hF : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => c⁻¹ * divDiff₂ aR (c⁻¹ • z)) (ball 0 R) := by
    intro z hz
    have hmem : c⁻¹ • z ∈ bidisc := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, norm_inv, hcn, inv_mul_lt_iff₀ hR, mul_one]
      exact hz
    exact analyticAt_const.mul ((analyticOnNhd_divDiff₂ haR _ hmem).comp
      ((analyticAt_const (v := c⁻¹)).smul analyticAt_id))
  refine hF.congr isOpen_ball fun z _ => ?_
  obtain ⟨x, y⟩ := z
  simp only [Prod.smul_mk, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [divDiff₂_diag, divDiff₂_diag, haRdef, deriv_comp_mul_left, smul_eq_mul,
      mul_inv_cancel_left₀ hc0, inv_mul_cancel_left₀ hc0]
  · have hxy' : c⁻¹ * x ≠ c⁻¹ * y := fun h => hxy (mul_left_cancel₀ (inv_ne_zero hc0) h)
    rw [divDiff₂_of_ne aR (z := (c⁻¹ * x, c⁻¹ * y)) hxy', divDiff₂_of_ne a (z := (x, y)) hxy]
    simp only [haRdef, mul_inv_cancel_left₀ hc0]
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
    field_simp

/-- For `a` holomorphic near the closed disc, `‖a[z]‖^p_{H^p}` is the boundary integral of
the difference quotient (the diagonal of `𝕋²` is `m₂`-null). -/
private theorem hardyNormPow₂_divDiff₂_eq_boundary {p : ℝ} (hp : 1 ≤ p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    hardyNormPow₂ p (divDiff₂ a) =
      ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  obtain ⟨R, hR, haR⟩ := ha
  rw [hardyNormPow₂_eq_lintegral ⟨R, hR, analyticOnNhd_divDiff₂_ball (by linarith) haR⟩ hp]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_torusMeasure₂_ne] with ζ hζ
  rw [divDiff₂_of_ne a hζ]

private theorem bergmanNormPow_two_eq (p : ℝ) (g : ℂ → ℂ) :
    bergmanNormPow 2 p g = ∫⁻ w, ‖g w‖ₑ ^ p ∂diskMeasure := by
  rw [bergmanNormPow, weightedDiskMeasure_two]

private theorem analyticOnNhd_unitDisc_of_ball {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) : AnalyticOnNhd ℂ a unitDisc := by
  obtain ⟨R, hR, haR⟩ := ha
  exact haR.mono (ball_subset_ball hR.le)

/-- **Corollary 4.3** in the paper's boundary form `(eq:boundary)`, for `a` holomorphic on a
neighbourhood of the closed disc. -/
theorem douglas_boundary {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure ≤
      ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ := by
  rw [← bergmanNormPow_two_eq, ← hardyNormPow₂_divDiff₂_eq_boundary (by linarith) ha]
  exact douglas_le hp.le (analyticOnNhd_unitDisc_of_ball ha)

/-- Equality in the boundary form holds iff `a` is affine. -/
theorem douglas_boundary_eq_iff {p : ℝ} (hp : 2 < p) {a : ℂ → ℂ}
    (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ w, ‖deriv a w‖ₑ ^ p ∂diskMeasure =
        ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ p ∂torusMeasure₂ ↔
      ∃ α β : ℂ, EqOn a (fun w => α * w + β) unitDisc := by
  rw [← bergmanNormPow_two_eq, ← hardyNormPow₂_divDiff₂_eq_boundary (by linarith) ha]
  refine douglas_eq_iff hp (analyticOnNhd_unitDisc_of_ball ha) ?_
  obtain ⟨R, hR, haR⟩ := ha
  have hcont : ContinuousOn (deriv a) (closedBall 0 1) :=
    haR.deriv.continuousOn.mono (closedBall_subset_ball hR)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  exact bergmanNormPow_lt_top_of_bound (by linarith) fun w hw =>
    hC w (ball_subset_closedBall hw)

/-- Douglas' formula: `D*` is an isometry from `A²(𝔻)` to `H²(𝔻²)`. -/
theorem douglas_formula {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitDisc) :
    hardyNormPow₂ 2 (diagAdjoint g) = bergmanNormPow 2 2 g := by
  obtain ⟨a, ha, hag⟩ := exists_primitive hg
  rw [hardyNormPow₂_congr (diagAdjoint_eq_divDiff₂ ha hag), hardyNormPow₂_divDiff₂ ha,
    bergmanNormPow_congr hag]

/-- Douglas' formula in boundary form (paper, l. 453). -/
theorem douglas_formula_boundary {a : ℂ → ℂ} (ha : ∃ R > 1, AnalyticOnNhd ℂ a (ball 0 R)) :
    ∫⁻ ζ, ‖(a ζ.1 - a ζ.2) / (ζ.1 - ζ.2)‖ₑ ^ (2 : ℝ) ∂torusMeasure₂ =
      ∫⁻ w, ‖deriv a w‖ₑ ^ (2 : ℝ) ∂diskMeasure := by
  rw [← bergmanNormPow_two_eq, ← hardyNormPow₂_divDiff₂_eq_boundary one_le_two ha,
    hardyNormPow₂_divDiff₂ (analyticOnNhd_unitDisc_of_ball ha)]

/-! ### `D* D` is not contractive -/

private theorem norm_exp_mul_log (c : ℝ) (w : ℂ) :
    ‖exp ((c : ℂ) * log w)‖ = Real.exp (c * Real.log ‖w‖) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]

private theorem two_add_mem_slitPlane {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    2 + z.1 + z.2 ∈ slitPlane := by
  obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
  rw [mem_ball_zero_iff] at h1 h2
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have e1 := Complex.abs_re_le_norm z.1
  have e2 := Complex.abs_re_le_norm z.2
  simp only [add_re, re_ofNat]
  linarith [neg_abs_le z.1.re, neg_abs_le z.2.re]

/-- `D* D` is not contractive on `H^p` for `2 < p` (final Remark of §4). -/
theorem diagAdjoint_diag_not_contractive {p : ℝ} (hp : 2 < p) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f bidisc ∧ hardyNormPow₂ p f < ⊤ ∧
      hardyNormPow₂ p f < hardyNormPow₂ p (diagAdjoint (diag₂ f)) := by
  have hp0 : 0 < p := by linarith
  set ℓ : ℂ × ℂ → ℂ := fun z => log (2 + z.1 + z.2) with hℓdef
  set f : ℂ × ℂ → ℂ := fun z => exp (((2 / p : ℝ) : ℂ) * ℓ z) with hfdef
  have hℓ : AnalyticOnNhd ℂ ℓ bidisc := fun z hz =>
    ((analyticAt_const.add analyticAt_fst).add analyticAt_snd).clog (two_add_mem_slitPlane hz)
  have hf : AnalyticOnNhd ℂ f bidisc := fun z hz => (analyticAt_const.mul (hℓ z hz)).cexp'
  -- `f` is bounded, hence in `H^p`
  have hbound : ∀ z ∈ bidisc, ‖f z‖ ≤ Real.exp (2 / p * Real.log 4) := by
    intro z hz
    obtain ⟨h1, h2⟩ := fst_snd_mem_of_mem_bidisc hz
    rw [mem_ball_zero_iff] at h1 h2
    have hne : 2 + z.1 + z.2 ≠ 0 := slitPlane_ne_zero (two_add_mem_slitPlane hz)
    have hle : ‖2 + z.1 + z.2‖ ≤ 4 := by
      calc ‖2 + z.1 + z.2‖ ≤ ‖(2 : ℂ)‖ + ‖z.1‖ + ‖z.2‖ := norm_add₃_le
        _ ≤ 4 := by rw [Complex.norm_ofNat]; linarith
    simp only [hfdef, hℓdef, norm_exp_mul_log]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (Real.log_le_log (norm_pos_iff.2 hne) hle) (by positivity))
  have hHp : hardyNormPow₂ p f < ⊤ := hardyNormPow₂_lt_top_of_bound hp0.le hbound
  -- `f` is extremal: `f = (a₀[z])^{2/p}` with the univalent `a₀(w) = 2w + w²`
  set a₀ : ℂ → ℂ := fun w => 2 * w + w ^ 2 with ha₀def
  have hdd₀ : ∀ z, divDiff₂ a₀ z = 2 + z.1 + z.2 := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      have hd : HasDerivAt a₀ (2 * 1 + ((2 : ℕ) : ℂ) * x ^ (2 - 1)) x :=
        ((hasDerivAt_id' x).const_mul (2 : ℂ)).add (hasDerivAt_pow 2 x)
      rw [divDiff₂_diag, hd.deriv]
      dsimp only
      push_cast
      ring
    · rw [divDiff₂_of_ne a₀ (z := (x, y)) hxy, div_eq_iff (sub_ne_zero.2 hxy), ha₀def]
      ring
  have ha₀ : AnalyticOnNhd ℂ a₀ unitDisc := fun w _ =>
    (analyticAt_const.mul analyticAt_id).add (analyticAt_id.pow 2)
  have hinj : InjOn a₀ unitDisc := by
    intro x hx y hy hxy
    have h := sub_mul_divDiff₂ a₀ (x, y)
    rw [hdd₀] at h
    simp only at h
    rw [hxy, sub_self] at h
    have hne : 2 + x + y ≠ 0 := slitPlane_ne_zero (two_add_mem_slitPlane (mk_mem_bidisc hx hy))
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)
  have hvol : volume (a₀ '' unitDisc) < ⊤ := by
    refine (measure_mono (t := ball (0 : ℂ) 3) ?_).trans_lt measure_ball_lt_top
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    calc ‖2 * w + w ^ 2‖ ≤ ‖2 * w‖ + ‖w ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖w‖ + ‖w‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_ofNat]
      _ < 3 := by nlinarith [norm_nonneg w]
  have hexp : ∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a₀ z := fun z hz => by
    rw [hdd₀, hℓdef, exp_log (slitPlane_ne_zero (two_add_mem_slitPlane hz))]
  have hext : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f :=
    (diag_bergman_eq_hardy_iff hp hf hHp).2
      (Or.inr ⟨a₀, ha₀, hinj, hvol, ℓ, hℓ, hexp, fun z _ => rfl⟩)
  -- a primitive `A` of `D f`; `A` is not affine since `D f` is not constant
  obtain ⟨A, hA, hAg⟩ := exists_primitive (analyticOnNhd_diag₂ hf)
  have hBA : bergmanNormPow 2 p (deriv A) = bergmanNormPow 2 p (diag₂ f) :=
    bergmanNormPow_congr hAg
  have hfinA : bergmanNormPow 2 p (deriv A) < ⊤ := by rw [hBA, hext]; exact hHp
  have hnaff : ¬ ∃ α β : ℂ, EqOn A (fun w => α * w + β) unitDisc := by
    rintro ⟨α, β, h⟩
    have hd := deriv_eq_of_affine h
    have hm0 : (0 : ℂ) ∈ unitDisc := mem_ball_self one_pos
    have hm1 : (1 / 2 : ℂ) ∈ unitDisc := by rw [mem_ball_zero_iff]; norm_num
    have h0 : diag₂ f 0 = diag₂ f (1 / 2) := by
      rw [← hAg hm0, ← hAg hm1, hd hm0, hd hm1]
    have hn := congrArg norm h0
    simp only [diag₂, hfdef, hℓdef, norm_exp_mul_log] at hn
    rw [Real.exp_eq_exp] at hn
    have e0 : ‖(2 : ℂ) + 0 + 0‖ = 2 := by norm_num
    have e1 : ‖(2 : ℂ) + 1 / 2 + 1 / 2‖ = 3 := by norm_num
    rw [e0, e1] at hn
    have hlog : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < 2 / p)
    linarith
  refine ⟨f, hf, hHp, ?_⟩
  calc hardyNormPow₂ p f = bergmanNormPow 2 p (deriv A) := by rw [hBA, hext]
    _ < hardyNormPow₂ p (divDiff₂ A) := lt_of_le_of_ne (douglas_le hp.le hA)
        fun h => hnaff ((douglas_eq_iff hp hA hfinA).1 h)
    _ = hardyNormPow₂ p (diagAdjoint (diag₂ f)) :=
        (hardyNormPow₂_congr (diagAdjoint_eq_divDiff₂ hA hAg)).symm

end RudinDiag
