/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import Mathlib

/-!
# Basic definitions

Measures, spaces and operators used throughout the formalization of
*Contractivity of Rudin's diagonal restriction operator for `H^p` of the polydisc*
(`paper/rudinfinal.tex`).

All norms are encoded by their `p`-th powers as values in `ℝ≥0∞`, so that the
statements make sense without a priori finiteness assumptions.

Blueprint: `blueprint/modules/01-basic.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace RudinDiag

/-! ## Domains -/

/-- The open unit disc `𝔻 ⊆ ℂ`. -/
abbrev unitDisc : Set ℂ := ball (0 : ℂ) 1

/-- The open unit bidisc `𝔻² ⊆ ℂ × ℂ` (the product carries the sup norm). -/
abbrev bidisc : Set (ℂ × ℂ) := ball (0 : ℂ × ℂ) 1

/-- The open unit polydisc `𝔻^d ⊆ ℂ^d` (the sup-norm unit ball of `Fin d → ℂ`). -/
abbrev polydisc (d : ℕ) : Set (Fin d → ℂ) := ball (0 : Fin d → ℂ) 1

/-! ## Measures -/

/-- The normalized Lebesgue measure `m` on the unit circle `𝕋`, as a measure on `ℂ`. -/
def circleMeasure : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Ioc (0 : ℝ) (2 * π))).map (circleMap 0 1)

/-- The normalized area measure `μ` on the unit disc, as a measure on `ℂ`. -/
def diskMeasure : Measure ℂ :=
  (ENNReal.ofReal π)⁻¹ • volume.restrict unitDisc

/-- The weight `(k-1)(1-|w|²)^(k-2)` of the probability measure `μ_k` (for `k ≥ 2`). -/
def diskWeight (k : ℕ) (w : ℂ) : ℝ :=
  ((k : ℝ) - 1) * (1 - ‖w‖ ^ 2) ^ (k - 2)

/-- The probability measure `dμ_k(w) = (k-1)(1-|w|²)^(k-2) dμ(w)` on `𝔻`, `k ≥ 2`.
For `k = 2` this is `μ`. -/
def weightedDiskMeasure (k : ℕ) : Measure ℂ :=
  diskMeasure.withDensity fun w => ENNReal.ofReal (diskWeight k w)

/-- The measures `ν_k` of the restriction chain: `ν_1 = m` (circle) and `ν_k = μ_k` for
`k ≥ 2`. -/
def chainMeasure (k : ℕ) : Measure ℂ :=
  if k = 1 then circleMeasure else weightedDiskMeasure k

/-- The product measure `m_d = m × ⋯ × m` on the torus `𝕋^d ⊆ ℂ^d`. -/
def torusMeasure (d : ℕ) : Measure (Fin d → ℂ) :=
  Measure.pi fun _ => circleMeasure

/-- The product measure `m₂ = m × m` on `𝕋² ⊆ ℂ × ℂ`. -/
def torusMeasure₂ : Measure (ℂ × ℂ) :=
  circleMeasure.prod circleMeasure

/-! ## Hardy and Bergman spaces (via `p`-th powers of norms) -/

/-- `‖f‖^p_{H^p(𝔻²)} = sup_{0<r<1} ∫_{𝕋²} |f(r z)|^p dm₂(z)`. -/
def hardyNormPow₂ (p : ℝ) (f : ℂ × ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure₂

/-- `‖f‖^p_{H^p(𝔻^d)} = sup_{0<r<1} ∫_{𝕋^d} |f(r z)|^p dm_d(z)`. -/
def hardyNormPow (d : ℕ) (p : ℝ) (f : (Fin d → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure d

/-- `‖g‖^p_{A^p_k(𝔻)} = ∫_𝔻 |g|^p dμ_k`; for `k = 2` this is the Bergman space `A^p(𝔻)`. -/
def bergmanNormPow (k : ℕ) (p : ℝ) (g : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ‖g w‖ₑ ^ p ∂weightedDiskMeasure k

/-! ## Diagonal restriction and divided differences -/

/-- Rudin's diagonal restriction `Df(w) = f(w,w)`. -/
def diag₂ (f : ℂ × ℂ → ℂ) (w : ℂ) : ℂ := f (w, w)

/-- The diagonal restriction `D_d f(w) = f(w,…,w)`. -/
def diag {d : ℕ} (f : (Fin d → ℂ) → ℂ) (w : ℂ) : ℂ := f fun _ => w

/-- The first divided difference `a[z₁,z₂] = (a(z₁)-a(z₂))/(z₁-z₂)`, extended by
`a'(z₁)` on the diagonal. -/
def divDiff₂ (a : ℂ → ℂ) (z : ℂ × ℂ) : ℂ := dslope a z.2 z.1

/-- The divided difference of order `d-1` (`eq:dd`):
`a[z₁,…,z_d] = (2πi)⁻¹ ∮_{|w|=ρ} a(w) / ∏ⱼ (w - zⱼ) dw` with `ρ = (1+‖z‖_∞)/2`. -/
def divDiff {d : ℕ} (a : ℂ → ℂ) (z : Fin d → ℂ) : ℂ :=
  (2 * π * I)⁻¹ • ∮ w in C(0, (1 + ‖z‖) / 2), a w / ∏ j, (w - z j)

/-- The operator `D* g(z) = ∫₀¹ g((1-t)z₁ + t z₂) dt` (`eq:adjoint`). -/
def diagAdjoint (g : ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, g ((1 - t) * z.1 + t * z.2)

/-! ## Kernels -/

/-- The Poisson kernel `P(w,ζ) = (1-|w|²)/|ζ-w|²`. -/
def poisson (w ζ : ℂ) : ℝ := (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2

/-- The Green function of the disc `G(z₁,z₂) = log |(z₁-z₂)/(1-z₁ z̄₂)|`. -/
def greenFn (z₁ z₂ : ℂ) : ℝ := Real.log ‖(z₁ - z₂) / (1 - z₁ * conj z₂)‖

end RudinDiag
