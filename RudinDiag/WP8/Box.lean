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
