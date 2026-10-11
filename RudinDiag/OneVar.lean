/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Basic.Defs

/-!
# A one-variable rigidity statement (Lemma 2.4)

If `φ, ψ` are holomorphic in `𝔻` and `φψ' + κφ'ψ ≡ 0` with `κ > 0`, then `φψ` is either
identically zero or zero-free.

Blueprint: `blueprint/modules/07-rigidity.md`.
-/

noncomputable section

open Complex Set Filter Topology

namespace RudinDiag

/-- **Lemma 2.4.** -/
theorem onevar {κ : ℝ} (hκ : 0 < κ) {φ ψ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ unitDisc)
    (hψ : AnalyticOnNhd ℂ ψ unitDisc)
    (h : ∀ w ∈ unitDisc, φ w * deriv ψ w + κ * deriv φ w * ψ w = 0) :
    (∀ w ∈ unitDisc, φ w * ψ w = 0) ∨ ∀ w ∈ unitDisc, φ w * ψ w ≠ 0 := by
  sorry

end RudinDiag
