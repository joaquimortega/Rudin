/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# Holomorphic logarithms on convex domains

A nonvanishing holomorphic function on a convex open subset of a complex normed space has a
holomorphic logarithm.  Mathlib provides a *continuous* logarithm on simply connected sets
(`Complex.exists_continuousOn_eqOn_exp_comp`); a continuous logarithm of a holomorphic
function is automatically holomorphic, because locally it differs from `log ∘ (f / f(z₀))`
by a constant in `2πiℤ`.  This is used to define `f^{p/2}` for zero-free extremals.

Blueprint: `blueprint/modules/01-basic.md`.
-/

public noncomputable section

open Complex Set Filter Topology
open scoped Real

namespace RudinDiag

/-- A continuous logarithm of a function analytic and nonzero at `z₁` is analytic at `z₁`:
near `z₁` it differs from `ℓ(z₁) + log (f / f(z₁))` by a continuous function with values in
`2πiℤ` that vanishes at `z₁`. -/
private theorem analyticAt_of_continuousAt_exp_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f ℓ : E → ℂ} {z₁ : E} (hf : AnalyticAt ℂ f z₁) (hℓ : ContinuousAt ℓ z₁)
    (he : ∀ᶠ z in 𝓝 z₁, exp (ℓ z) = f z) (h0 : f z₁ ≠ 0) : AnalyticAt ℂ ℓ z₁ := by
  set ψ : E → ℂ := fun z => ℓ z₁ + log (f z / f z₁)
  have hψ : AnalyticAt ℂ ψ z₁ := by
    refine analyticAt_const.add ((hf.div analyticAt_const h0).clog ?_)
    simp [h0, Complex.one_mem_slitPlane]
  have hcont : ContinuousAt (fun z => ℓ z - ψ z) z₁ := hℓ.sub hψ.continuousAt
  have h00 : ℓ z₁ - ψ z₁ = 0 := by simp [ψ, h0]
  have hsmall : ∀ᶠ z in 𝓝 z₁, ‖ℓ z - ψ z‖ < 2 * π := by
    have h2 : ‖ℓ z₁ - ψ z₁‖ < 2 * π := by simp [h00, Real.pi_pos]
    exact hcont.norm.eventually (eventually_lt_nhds h2)
  have hfne : ∀ᶠ z in 𝓝 z₁, f z ≠ 0 := hf.continuousAt.eventually_ne h0
  refine hψ.congr ?_
  filter_upwards [hsmall, he, hfne] with z hz hez hfz
  have hez₁ : exp (ℓ z₁) = f z₁ := he.self_of_nhds
  have h1 : exp (ℓ z - ψ z) = 1 := by
    rw [Complex.exp_sub, hez]
    simp only [ψ, Complex.exp_add, Complex.exp_log (div_ne_zero hfz h0), hez₁]
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have hn0 : n = 0 := by
    by_contra hn0
    have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have : 2 * π ≤ ‖ℓ z - ψ z‖ := by
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      nlinarith [Real.pi_pos]
    linarith
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
  exact hn.symm

theorem exists_analytic_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (h0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ ℓ : E → ℂ, AnalyticOnNhd ℂ ℓ U ∧ ∀ z ∈ U, exp (ℓ z) = f z := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun z hz => hz.elim, fun z hz => hz.elim⟩
  have : ContractibleSpace U := hc.contractibleSpace hne
  have hsc : IsSimplyConnected U := SimplyConnectedSpace.ofContractible U
  obtain ⟨ℓ, hℓc, hℓe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU hf.continuousOn
    (fun ⟨z, hz, hfz⟩ => h0 z hz hfz)
  refine ⟨ℓ, fun z hz => ?_, fun z hz => hℓe hz⟩
  have he : ∀ᶠ y in 𝓝 z, exp (ℓ y) = f y :=
    Filter.mem_of_superset (hU.mem_nhds hz) fun y hy => hℓe hy
  exact analyticAt_of_continuousAt_exp_eq (hf z hz) (hℓc.continuousAt (hU.mem_nhds hz)) he
    (h0 z hz)

end RudinDiag
