/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Wirtinger calculus

Wirtinger derivatives `∂ = (∂ₓ - i ∂ᵧ)/2` and `∂̄ = (∂ₓ + i ∂ᵧ)/2` of functions `ℂ → ℂ`,
defined through the real Fréchet derivative, and their partial versions for functions of
two complex variables `ℂ × ℂ → ℂ`.  The Laplacian is Mathlib's `Δ`
(`InnerProductSpace.laplacian`).

These operators are total functions: where the function is not real-differentiable they
return junk values (Mathlib's `fderiv` is `0` there).  All calculus rules carry the
appropriate differentiability hypotheses.

Blueprint: `blueprint/modules/02-wirtinger.md`.
-/

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian

namespace RudinDiag

/-! ## One variable -/

/-- The Wirtinger derivative `∂φ = (∂ₓφ - i ∂ᵧφ)/2`. -/
def wirt (φ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ φ z 1 - I * fderiv ℝ φ z I) / 2

/-- The conjugate Wirtinger derivative `∂̄φ = (∂ₓφ + i ∂ᵧφ)/2`. -/
def wirtBar (φ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) / 2

theorem wirt_congr {φ ψ : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) : wirt φ z = wirt ψ z := by
  sorry

theorem wirtBar_congr {φ ψ : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    wirtBar φ z = wirtBar ψ z := by
  sorry

/-- For a complex-differentiable function, `∂φ = φ'`. -/
theorem wirt_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ φ z) :
    wirt φ z = deriv φ z := by
  sorry

/-- For a complex-differentiable function, `∂̄φ = 0`. -/
theorem wirtBar_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ φ z) :
    wirtBar φ z = 0 := by
  sorry

theorem wirt_conj (φ : ℂ → ℂ) (z : ℂ) :
    wirt (fun w => conj (φ w)) z = conj (wirtBar φ z) := by
  sorry

theorem wirtBar_conj (φ : ℂ → ℂ) (z : ℂ) :
    wirtBar (fun w => conj (φ w)) z = conj (wirt φ z) := by
  sorry

theorem wirt_add {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) : wirt (fun w => φ w + ψ w) z = wirt φ z + wirt ψ z := by
  sorry

theorem wirtBar_add {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirtBar (fun w => φ w + ψ w) z = wirtBar φ z + wirtBar ψ z := by
  sorry

theorem wirt_const_mul (c : ℂ) {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    wirt (fun w => c * φ w) z = c * wirt φ z := by
  sorry

theorem wirtBar_const_mul (c : ℂ) {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    wirtBar (fun w => c * φ w) z = c * wirtBar φ z := by
  sorry

/-- Leibniz rule for `∂`. -/
theorem wirt_mul {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirt (fun w => φ w * ψ w) z = wirt φ z * ψ z + φ z * wirt ψ z := by
  sorry

/-- Leibniz rule for `∂̄`. -/
theorem wirtBar_mul {φ ψ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    wirtBar (fun w => φ w * ψ w) z = wirtBar φ z * ψ z + φ z * wirtBar ψ z := by
  sorry

/-- Chain rule with a holomorphic outer function. -/
theorem wirt_comp {F φ : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F (φ z))
    (hφ : DifferentiableAt ℝ φ z) : wirt (fun w => F (φ w)) z = deriv F (φ z) * wirt φ z := by
  sorry

/-- Chain rule with a holomorphic outer function. -/
theorem wirtBar_comp {F φ : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F (φ z))
    (hφ : DifferentiableAt ℝ φ z) :
    wirtBar (fun w => F (φ w)) z = deriv F (φ z) * wirtBar φ z := by
  sorry

/-- Chain rule with a real outer function applied to a real-valued function. -/
theorem wirt_ofReal_comp {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    wirt (fun w => (χ (g w) : ℂ)) z = ((deriv χ (g z) : ℝ) : ℂ) * wirt (fun w => (g w : ℂ)) z := by
  sorry

theorem wirtBar_ofReal_comp {χ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ (g z)) (hg : DifferentiableAt ℝ g z) :
    wirtBar (fun w => (χ (g w) : ℂ)) z =
      ((deriv χ (g z) : ℝ) : ℂ) * wirtBar (fun w => (g w : ℂ)) z := by
  sorry

/-- Chain rule with a holomorphic inner function. -/
theorem wirt_comp_holomorphic {φ g : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (g z))
    (hg : DifferentiableAt ℂ g z) : wirt (fun w => φ (g w)) z = wirt φ (g z) * deriv g z := by
  sorry

/-- Chain rule with a holomorphic inner function. -/
theorem wirtBar_comp_holomorphic {φ g : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (g z))
    (hg : DifferentiableAt ℂ g z) :
    wirtBar (fun w => φ (g w)) z = wirtBar φ (g z) * conj (deriv g z) := by
  sorry

/-- Mixed Wirtinger derivatives commute for `C²` functions. -/
theorem wirt_wirtBar_comm {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    wirt (wirtBar φ) z = wirtBar (wirt φ) z := by
  sorry

/-- `Δ = 4 ∂ ∂̄` for `C²` functions. -/
theorem laplacian_eq_four_wirt_wirtBar {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    Δ φ z = 4 * wirt (wirtBar φ) z := by
  sorry

theorem contDiffAt_wirt {n : ℕ} {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ (n + 1) φ z) :
    ContDiffAt ℝ n (wirt φ) z := by
  sorry

theorem contDiffAt_wirtBar {n : ℕ} {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ (n + 1) φ z) :
    ContDiffAt ℝ n (wirtBar φ) z := by
  sorry

/-! ## Two variables: partial Wirtinger derivatives -/

/-- `∂₁u(z) = ∂(w ↦ u(w, z₂))(z₁)`. -/
def d₁ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirt (fun w => u (w, z.2)) z.1

/-- `∂̄₁u(z) = ∂̄(w ↦ u(w, z₂))(z₁)`. -/
def d₁b (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirtBar (fun w => u (w, z.2)) z.1

/-- `∂₂u(z) = ∂(w ↦ u(z₁, w))(z₂)`. -/
def d₂ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirt (fun w => u (z.1, w)) z.2

/-- `∂̄₂u(z) = ∂̄(w ↦ u(z₁, w))(z₂)`. -/
def d₂b (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := wirtBar (fun w => u (z.1, w)) z.2

/-- The Laplacian `Δ₁` in the first variable. -/
def lap₁ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := Δ (fun w => u (w, z.2)) z.1

/-- The Laplacian `Δ₂` in the second variable. -/
def lap₂ (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := Δ (fun w => u (z.1, w)) z.2

/-! ### Germ congruence -/

theorem d₁_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : d₁ u z = d₁ v z := by
  sorry

theorem d₁b_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    d₁b u z = d₁b v z := by
  sorry

theorem d₂_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) : d₂ u z = d₂ v z := by
  sorry

theorem d₂b_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    d₂b u z = d₂b v z := by
  sorry

theorem lap₁_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    lap₁ u z = lap₁ v z := by
  sorry

theorem lap₂_congr_nhds {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    lap₂ u z = lap₂ v z := by
  sorry

theorem _root_.Filter.EventuallyEq.d₁ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₁ u =ᶠ[𝓝 z] RudinDiag.d₁ v := by
  sorry

theorem _root_.Filter.EventuallyEq.d₁b {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₁b u =ᶠ[𝓝 z] RudinDiag.d₁b v := by
  sorry

theorem _root_.Filter.EventuallyEq.d₂ {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₂ u =ᶠ[𝓝 z] RudinDiag.d₂ v := by
  sorry

theorem _root_.Filter.EventuallyEq.d₂b {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    RudinDiag.d₂b u =ᶠ[𝓝 z] RudinDiag.d₂b v := by
  sorry

/-! ### Swapping the variables (definitional) -/

theorem d₁_comp_swap (u : ℂ × ℂ → ℂ) : d₁ (fun x => u x.swap) = fun x => d₂ u x.swap := rfl

theorem d₂_comp_swap (u : ℂ × ℂ → ℂ) : d₂ (fun x => u x.swap) = fun x => d₁ u x.swap := rfl

theorem d₁b_comp_swap (u : ℂ × ℂ → ℂ) : d₁b (fun x => u x.swap) = fun x => d₂b u x.swap := rfl

theorem d₂b_comp_swap (u : ℂ × ℂ → ℂ) : d₂b (fun x => u x.swap) = fun x => d₁b u x.swap := rfl

/-- The partial Wirtinger derivatives in terms of the joint real derivative. -/
theorem d₁_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₁ u z = (fderiv ℝ u z (1, 0) - I * fderiv ℝ u z (I, 0)) / 2 := by
  sorry

theorem d₁b_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₁b u z = (fderiv ℝ u z (1, 0) + I * fderiv ℝ u z (I, 0)) / 2 := by
  sorry

theorem d₂_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₂ u z = (fderiv ℝ u z (0, 1) - I * fderiv ℝ u z (0, I)) / 2 := by
  sorry

theorem d₂b_eq_fderiv {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℝ u z) :
    d₂b u z = (fderiv ℝ u z (0, 1) + I * fderiv ℝ u z (0, I)) / 2 := by
  sorry

theorem contDiffAt_d₁ {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₁ u) z := by
  sorry

theorem contDiffAt_d₁b {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₁b u) z := by
  sorry

theorem contDiffAt_d₂ {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₂ u) z := by
  sorry

theorem contDiffAt_d₂b {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (d₂b u) z := by
  sorry

/-- Partial Wirtinger derivatives commute for `C²` functions (all six pairs are recorded). -/
theorem d₁_d₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₂ u) z = d₂ (d₁ u) z := by
  sorry

theorem d₁b_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁b (d₂b u) z = d₂b (d₁b u) z := by
  sorry

theorem d₁_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₂b u) z = d₂b (d₁ u) z := by
  sorry

theorem d₁b_d₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁b (d₂ u) z = d₂ (d₁b u) z := by
  sorry

theorem d₁_d₁b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₁ (d₁b u) z = d₁b (d₁ u) z := by
  sorry

theorem d₂_d₂b_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    d₂ (d₂b u) z = d₂b (d₂ u) z := by
  sorry

theorem lap₁_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    lap₁ u z = 4 * d₁ (d₁b u) z := by
  sorry

theorem lap₂_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : ContDiffAt ℝ 2 u z) :
    lap₂ u z = 4 * d₂ (d₂b u) z := by
  sorry

/-- For a holomorphic function of two variables, `∂̄ⱼ f = 0` and `∂ⱼ f` is the complex
partial derivative. -/
theorem d₁b_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₁b f z = 0 := by
  sorry

theorem d₂b_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₂b f z = 0 := by
  sorry

theorem d₁_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₁ f z = fderiv ℂ f z (1, 0) := by
  sorry

theorem d₂_of_differentiableAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ f z) :
    d₂ f z = fderiv ℂ f z (0, 1) := by
  sorry

/-- The partial derivatives of a holomorphic function are holomorphic. -/
theorem analyticOnNhd_d₁ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (d₁ f) U := by
  sorry

theorem analyticOnNhd_d₂ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (d₂ f) U := by
  sorry

/-- Derivatives of slices of a holomorphic function. -/
theorem deriv_slice₁ {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) :
    deriv (fun w => u (w, z.2)) z.1 = d₁ u z := by
  sorry

theorem deriv_slice₂ {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) :
    deriv (fun w => u (z.1, w)) z.2 = d₂ u z := by
  sorry

end RudinDiag
