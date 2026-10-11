/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# Holomorphic logarithms on convex domains

A nonvanishing holomorphic function on a convex open subset of a complex normed space has a
holomorphic logarithm.  Mathlib provides a *continuous* logarithm on simply connected sets
(`Complex.exists_continuousOn_eqOn_exp_comp`); a continuous logarithm of a holomorphic
function is automatically holomorphic, because locally it differs from `log ∘ (f / f(z₀))`
by a constant in `2πiℤ`.  This is used to define `f^{p/2}` for zero-free extremals.

Blueprint: `blueprint/modules/01-basic.md`.
-/

noncomputable section

open Complex Set Filter Topology

namespace RudinDiag

theorem exists_analytic_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (h0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ ℓ : E → ℂ, AnalyticOnNhd ℂ ℓ U ∧ ∀ z ∈ U, exp (ℓ z) = f z := by
  sorry

end RudinDiag
