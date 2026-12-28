/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Basic.Defs

/-!
# A one-variable rigidity statement (Lemma 2.4)

If `φ, ψ` are holomorphic in `𝔻` and `φψ' + κφ'ψ ≡ 0` with `κ > 0`, then `φψ` is either
identically zero or zero-free.

The proof compares orders of vanishing (no branches of `φ^κ` are needed): if near `w₀`
we write `φ = (w-w₀)^a φ₁`, `ψ = (w-w₀)^b ψ₁` with `φ₁(w₀) ψ₁(w₀) ≠ 0`, then
`(w-w₀)(φψ' + κφ'ψ) = (w-w₀)^{a+b} [(b+κa) φ₁ψ₁ + (w-w₀)(φ₁ψ₁' + κφ₁'ψ₁)]`,
so the bracket vanishes at `w₀`, which forces `a = b = 0`.

Blueprint: `blueprint/modules/07-rigidity.md`.
-/

public noncomputable section

open Complex Set Filter Topology

namespace RudinDiag

/-- `x · (n x^{n-1}) = n x^n`, also for `n = 0`. -/
private lemma mul_natCast_mul_pow_pred (x : ℂ) (n : ℕ) :
    x * ((n : ℂ) * x ^ (n - 1)) = n * x ^ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- If `φ = (w-w₀)^a g` near `w₀`, then `(w-w₀) φ' = (w-w₀)^a (a g + (w-w₀) g')` near `w₀`. -/
private lemma eventually_sub_mul_deriv {φ g : ℂ → ℂ} {w₀ : ℂ} {a : ℕ}
    (hg : AnalyticAt ℂ g w₀) (hφ : ∀ᶠ w in 𝓝 w₀, φ w = (w - w₀) ^ a * g w) :
    ∀ᶠ w in 𝓝 w₀,
      (w - w₀) * deriv φ w = (w - w₀) ^ a * (a * g w + (w - w₀) * deriv g w) := by
  have hφ' : φ =ᶠ[𝓝 w₀] fun w => (w - w₀) ^ a * g w := hφ
  filter_upwards [hφ'.eventuallyEq_nhds, hg.eventually_analyticAt] with w hw hgw
  have hd : HasDerivAt (fun w => (w - w₀) ^ a * g w)
      (a * (w - w₀) ^ (a - 1) * 1 * g w + (w - w₀) ^ a * deriv g w) w :=
    (((hasDerivAt_id w).sub_const w₀).fun_pow a).mul hgw.differentiableAt.hasDerivAt
  rw [hw.deriv_eq, hd.deriv]
  linear_combination g w * mul_natCast_mul_pow_pred (w - w₀) a

/-- The local step of Lemma 2.4: if neither `φ` nor `ψ` vanishes identically near `w₀` and
`φψ' + κφ'ψ = 0` near `w₀`, then `φ(w₀) ψ(w₀) ≠ 0`. -/
private lemma onevar_local {κ : ℝ} (hκ : 0 < κ) {φ ψ : ℂ → ℂ} {w₀ : ℂ}
    (hφ : AnalyticAt ℂ φ w₀) (hψ : AnalyticAt ℂ ψ w₀)
    (hφ0 : ¬∀ᶠ w in 𝓝 w₀, φ w = 0) (hψ0 : ¬∀ᶠ w in 𝓝 w₀, ψ w = 0)
    (h : ∀ᶠ w in 𝓝 w₀, φ w * deriv ψ w + κ * deriv φ w * ψ w = 0) :
    φ w₀ * ψ w₀ ≠ 0 := by
  obtain ⟨a, g₁, hg₁, hg₁0, hφg⟩ := hφ.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hφ0
  obtain ⟨b, g₂, hg₂, hg₂0, hψg⟩ := hψ.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hψ0
  simp only [smul_eq_mul] at hφg hψg
  -- the bracket of the factorization
  set B : ℂ → ℂ := fun w => ((b : ℂ) + κ * a) * (g₁ w * g₂ w) +
    (w - w₀) * (g₁ w * deriv g₂ w + κ * deriv g₁ w * g₂ w) with hBdef
  have hBc : ContinuousAt B w₀ := by
    have h₁ := hg₁.continuousAt
    have h₂ := hg₂.continuousAt
    have h₁' := hg₁.deriv.continuousAt
    have h₂' := hg₂.deriv.continuousAt
    fun_prop
  have hB : ∀ᶠ w in 𝓝[≠] w₀, B w = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h, hφg, hψg, eventually_sub_mul_deriv hg₁ hφg,
      eventually_sub_mul_deriv hg₂ hψg] with w hw hφw hψw h1w h2w hne
    have hD : (w - w₀) ^ (a + b) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hne)
    have key : (w - w₀) ^ (a + b) * B w = 0 := by
      simp only [hBdef]
      linear_combination (w - w₀) * hw - φ w * h2w - κ * ψ w * h1w -
        (w - w₀) ^ b * (b * g₂ w + (w - w₀) * deriv g₂ w) * hφw -
        κ * (w - w₀) ^ a * (a * g₁ w + (w - w₀) * deriv g₁ w) * hψw
    exact (mul_eq_zero.1 key).resolve_left hD
  have hB0 : B w₀ = 0 :=
    tendsto_nhds_unique (hBc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hB.mono fun _ hw => hw.symm))
  have hsum : ((b : ℝ) + κ * a : ℝ) = 0 := by
    have h' : ((b : ℂ) + κ * a) * (g₁ w₀ * g₂ w₀) = 0 := by
      simpa [hBdef] using hB0
    have h'' : (((b : ℝ) + κ * a : ℝ) : ℂ) = 0 := by
      push_cast
      exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero hg₁0 hg₂0)
    exact_mod_cast h''
  have ha : a = 0 := by
    have : (a : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    exact_mod_cast this
  have hb : b = 0 := by
    have : (b : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    exact_mod_cast this
  subst ha hb
  rw [hφg.self_of_nhds, hψg.self_of_nhds]
  simpa using mul_ne_zero hg₁0 hg₂0

/-- **Lemma 2.4.** -/
theorem onevar {κ : ℝ} (hκ : 0 < κ) {φ ψ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ unitDisc)
    (hψ : AnalyticOnNhd ℂ ψ unitDisc)
    (h : ∀ w ∈ unitDisc, φ w * deriv ψ w + κ * deriv φ w * ψ w = 0) :
    (∀ w ∈ unitDisc, φ w * ψ w = 0) ∨ ∀ w ∈ unitDisc, φ w * ψ w ≠ 0 := by
  by_cases hall : ∀ w ∈ unitDisc, φ w * ψ w = 0
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨w₁, hw₁, hne⟩ := hall
  have hpc : IsPreconnected unitDisc := (convex_ball 0 1).isPreconnected
  have hφne : ∀ w₀ ∈ unitDisc, ¬∀ᶠ w in 𝓝 w₀, φ w = 0 := fun w₀ hw₀ hev => hne <| by
    rw [hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hw₀ hev hw₁, Pi.zero_apply,
      zero_mul]
  have hψne : ∀ w₀ ∈ unitDisc, ¬∀ᶠ w in 𝓝 w₀, ψ w = 0 := fun w₀ hw₀ hev => hne <| by
    rw [hψ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hw₀ hev hw₁, Pi.zero_apply,
      mul_zero]
  intro w₀ hw₀
  refine onevar_local hκ (hφ w₀ hw₀) (hψ w₀ hw₀) (hφne w₀ hw₀) (hψne w₀ hw₀) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hw₀] with w hw using h w hw

end RudinDiag
