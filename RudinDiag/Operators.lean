/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Wirtinger

/-!
# The operators `𝓛`, `𝓛̄`, `𝒬` and their weighted versions

For constants `c₁ c₂ : ℂ` we consider
`𝓛_{c₁,c₂} u = (z₁ - z₂) ∂₁∂₂u + c₁ ∂₁u + c₂ ∂₂u`,
`𝓛̄_{c₁,c₂} u = (z̄₁ - z̄₂) ∂̄₁∂̄₂u + c̄₁ ∂̄₁u + c̄₂ ∂̄₂u`, and `𝒬 = 𝓛 𝓛̄`.

* `𝓛 = 𝓛_{-1,1}` is the paper's `𝓛u = ∂₁∂₂((z₁-z₂)u)` (`Lop_eq_paper`);
* `𝓛_k = 𝓛_{-1,k-1}` is the paper's `(eq:Lkdef)` (`Lop_weighted_eq_paper`);
* `𝒬 = 𝒬_{-1,1}`, `𝒬_k = 𝒬_{-1,k-1}`.

The fourth-order identities (`sixteen_Qop_eq_lap₂_Wk`, `Qop_eq_Lbar_L`) are proved by
expanding both sides into derivative monomials (`Qop_expand`, `d₂_d₂b_Wk`) and normalizing the
order of the partial derivatives with the second-order commutation rules `PW.swap…`.

Blueprint: `blueprint/modules/03-operators.md`.
-/

@[expose] public noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ComplexConjugate Laplacian

namespace RudinDiag

/-- `𝓛_{c₁,c₂} u = (z₁ - z₂) ∂₁∂₂u + c₁ ∂₁u + c₂ ∂₂u`. -/
def Lop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (z.1 - z.2) * d₁ (d₂ u) z + c₁ * d₁ u z + c₂ * d₂ u z

/-- `𝓛̄_{c₁,c₂} u = (z̄₁ - z̄₂) ∂̄₁∂̄₂u + c̄₁ ∂̄₁u + c̄₂ ∂̄₂u`. -/
def LbarOp (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  conj (z.1 - z.2) * d₁b (d₂b u) z + conj c₁ * d₁b u z + conj c₂ * d₂b u z

/-- `𝒬_{c₁,c₂} = 𝓛_{c₁,c₂} 𝓛̄_{c₁,c₂}`. -/
def Qop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  Lop c₁ c₂ (LbarOp c₁ c₂ u)

/-- The weight index of `𝓛_k`: the constants are `c₁ = -1`, `c₂ = k - 1`. -/
abbrev weightConst (k : ℕ) : ℂ := (k : ℂ) - 1

/-! ### Explicit forms and first derivatives of `𝓛u`, `𝓛̄u` -/

/-- `𝓛u` as an explicit function. -/
theorem Lop_eq_fun (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) :
    Lop c₁ c₂ u = fun x => (x.1 - x.2) * d₁ (d₂ u) x + c₁ * d₁ u x + c₂ * d₂ u x := rfl

/-- `𝓛̄u` as an explicit function. -/
theorem LbarOp_eq_fun (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) :
    LbarOp c₁ c₂ u = fun x => conj (x.1 - x.2) * d₁b (d₂b u) x + conj c₁ * d₁b u x +
      conj c₂ * d₂b u x := rfl

private theorem d₁_LbarOp {c₁ c₂ : ℂ} {u : ℂ × ℂ → ℂ} {y : ℂ × ℂ} (hy : ContDiffAt ℝ 3 u y) :
    d₁ (LbarOp c₁ c₂ u) y = conj (y.1 - y.2) * d₁ (d₁b (d₂b u)) y + conj c₁ * d₁ (d₁b u) y +
      conj c₂ * d₁ (d₂b u) y := by
  have hP : DifferentiableAt ℝ (d₁b (d₂b u)) y := PW.differentiableAt₂ .d1b .d2b hy
  have h1 : DifferentiableAt ℝ (d₁b u) y := PW.d1b.differentiableAt (hy.of_le (by norm_num))
  have h2 : DifferentiableAt ℝ (d₂b u) y := PW.d2b.differentiableAt (hy.of_le (by norm_num))
  rw [LbarOp_eq_fun]
  simp (disch := fun_prop) only [d₁_add, d₁_mul, d₁_const, d₁_conj_fst_sub_snd, zero_mul,
    zero_add]

private theorem d₂_LbarOp {c₁ c₂ : ℂ} {u : ℂ × ℂ → ℂ} {y : ℂ × ℂ} (hy : ContDiffAt ℝ 3 u y) :
    d₂ (LbarOp c₁ c₂ u) y = conj (y.1 - y.2) * d₂ (d₁b (d₂b u)) y + conj c₁ * d₂ (d₁b u) y +
      conj c₂ * d₂ (d₂b u) y := by
  have hP : DifferentiableAt ℝ (d₁b (d₂b u)) y := PW.differentiableAt₂ .d1b .d2b hy
  have h1 : DifferentiableAt ℝ (d₁b u) y := PW.d1b.differentiableAt (hy.of_le (by norm_num))
  have h2 : DifferentiableAt ℝ (d₂b u) y := PW.d2b.differentiableAt (hy.of_le (by norm_num))
  rw [LbarOp_eq_fun]
  simp (disch := fun_prop) only [d₂_add, d₂_mul, d₂_const, d₂_conj_fst_sub_snd, zero_mul,
    zero_add]

private theorem d₁b_Lop {c₁ c₂ : ℂ} {u : ℂ × ℂ → ℂ} {y : ℂ × ℂ} (hy : ContDiffAt ℝ 3 u y) :
    d₁b (Lop c₁ c₂ u) y = (y.1 - y.2) * d₁b (d₁ (d₂ u)) y + c₁ * d₁b (d₁ u) y +
      c₂ * d₁b (d₂ u) y := by
  have hP : DifferentiableAt ℝ (d₁ (d₂ u)) y := PW.differentiableAt₂ .d1 .d2 hy
  have h1 : DifferentiableAt ℝ (d₁ u) y := PW.d1.differentiableAt (hy.of_le (by norm_num))
  have h2 : DifferentiableAt ℝ (d₂ u) y := PW.d2.differentiableAt (hy.of_le (by norm_num))
  rw [Lop_eq_fun]
  simp (disch := fun_prop) only [d₁b_add, d₁b_mul, d₁b_const, d₁b_fst_sub_snd, zero_mul,
    zero_add]

private theorem d₂b_Lop {c₁ c₂ : ℂ} {u : ℂ × ℂ → ℂ} {y : ℂ × ℂ} (hy : ContDiffAt ℝ 3 u y) :
    d₂b (Lop c₁ c₂ u) y = (y.1 - y.2) * d₂b (d₁ (d₂ u)) y + c₁ * d₂b (d₁ u) y +
      c₂ * d₂b (d₂ u) y := by
  have hP : DifferentiableAt ℝ (d₁ (d₂ u)) y := PW.differentiableAt₂ .d1 .d2 hy
  have h1 : DifferentiableAt ℝ (d₁ u) y := PW.d1.differentiableAt (hy.of_le (by norm_num))
  have h2 : DifferentiableAt ℝ (d₂ u) y := PW.d2.differentiableAt (hy.of_le (by norm_num))
  rw [Lop_eq_fun]
  simp (disch := fun_prop) only [d₂b_add, d₂b_mul, d₂b_const, d₂b_fst_sub_snd, zero_mul,
    zero_add]

/-- Expansion of `𝒬u = 𝓛(𝓛̄u)` into nine derivative monomials. -/
theorem Qop_expand (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    Qop c₁ c₂ u z =
      (z.1 - z.2) * (conj (z.1 - z.2) * d₁ (d₂ (d₁b (d₂b u))) z +
          conj c₁ * d₁ (d₂ (d₁b u)) z + conj c₂ * d₁ (d₂ (d₂b u)) z) +
        c₁ * (conj (z.1 - z.2) * d₁ (d₁b (d₂b u)) z + conj c₁ * d₁ (d₁b u) z +
          conj c₂ * d₁ (d₂b u) z) +
        c₂ * (conj (z.1 - z.2) * d₂ (d₁b (d₂b u)) z + conj c₁ * d₂ (d₁b u) z +
          conj c₂ * d₂ (d₂b u) z) := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hev : d₂ (LbarOp c₁ c₂ u) =ᶠ[𝓝 z] fun y => conj (y.1 - y.2) * d₂ (d₁b (d₂b u)) y +
      conj c₁ * d₂ (d₁b u) y + conj c₂ * d₂ (d₂b u) y := by
    filter_upwards [hu3.eventually (by simp)] with y hy using d₂_LbarOp hy
  have hP : DifferentiableAt ℝ (d₂ (d₁b (d₂b u))) z := PW.differentiableAt₃ .d2 .d1b .d2b hu
  have h1 : DifferentiableAt ℝ (d₂ (d₁b u)) z := PW.differentiableAt₂ .d2 .d1b hu3
  have h2 : DifferentiableAt ℝ (d₂ (d₂b u)) z := PW.differentiableAt₂ .d2 .d2b hu3
  rw [Qop, Lop, d₁_congr_nhds hev, d₁_LbarOp hu3, d₂_LbarOp hu3]
  simp (disch := fun_prop) only [d₁_add, d₁_mul, d₁_const, d₁_conj_fst_sub_snd, zero_mul,
    zero_add]

/-! ### Regularity -/

private theorem natCast_succ_add_one (n : ℕ) :
    (((n + 1 : ℕ) : WithTop ℕ∞) + 1) = (n : WithTop ℕ∞) + 2 := by
  rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

/-- `𝓛u` is `Cⁿ` where `u` is `Cⁿ⁺²`. -/
theorem contDiffAt_Lop (c₁ c₂ : ℂ) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ (n + 2) u z) : ContDiffAt ℝ n (Lop c₁ c₂ u) z := by
  have hu1 : ContDiffAt ℝ ((n + 1 : ℕ) + 1) u z := by rwa [natCast_succ_add_one]
  have h1 : ContDiffAt ℝ (n + 1 : ℕ) (d₂ u) z := PW.d2.contDiffAt hu1
  have h2 : ContDiffAt ℝ n (d₁ (d₂ u)) z := PW.d1.contDiffAt (by exact_mod_cast h1)
  have h3 : ContDiffAt ℝ n (d₁ u) z := (PW.d1.contDiffAt hu1).of_le (by simp)
  have h4 : ContDiffAt ℝ n (d₂ u) z := h1.of_le (by simp)
  rw [Lop_eq_fun]
  fun_prop

/-- `𝓛̄u` is `Cⁿ` where `u` is `Cⁿ⁺²`. -/
theorem contDiffAt_LbarOp (c₁ c₂ : ℂ) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ (n + 2) u z) : ContDiffAt ℝ n (LbarOp c₁ c₂ u) z := by
  have hu1 : ContDiffAt ℝ ((n + 1 : ℕ) + 1) u z := by rwa [natCast_succ_add_one]
  have h1 : ContDiffAt ℝ (n + 1 : ℕ) (d₂b u) z := PW.d2b.contDiffAt hu1
  have h2 : ContDiffAt ℝ n (d₁b (d₂b u)) z := PW.d1b.contDiffAt (by exact_mod_cast h1)
  have h3 : ContDiffAt ℝ n (d₁b u) z := (PW.d1b.contDiffAt hu1).of_le (by simp)
  have h4 : ContDiffAt ℝ n (d₂b u) z := h1.of_le (by simp)
  rw [LbarOp_eq_fun]
  fun_prop

/-- The paper's `𝓛 u = ∂₁∂₂((z₁-z₂)u)`, for `u` of class `C²` near `z`. -/
theorem Lop_eq_paper {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Lop (-1) 1 u z = d₁ (d₂ fun x => (x.1 - x.2) * u x) z := by
  have hev : d₂ (fun x => (x.1 - x.2) * u x) =ᶠ[𝓝 z] fun y => (y.1 - y.2) * d₂ u y - u y := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (n := 1) hu] with y hy
    simp (disch := fun_prop) only [d₂_mul, d₂_fst_sub_snd]
    ring
  have h0 : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (d₂ u) z := PW.d2.differentiableAt hu
  rw [d₁_congr_nhds hev, Lop]
  simp (disch := fun_prop) only [↓d₁_fst_sub_snd, d₁_sub, d₁_mul]
  ring

/-- Off the diagonal, `δ ≠ 0` near `z`. -/
theorem eventually_fst_ne_snd {z : ℂ × ℂ} (hz : z.1 ≠ z.2) : ∀ᶠ y in 𝓝 z, y.1 ≠ y.2 :=
  (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hz

/-- The paper's `(eq:Lkdef)` off the diagonal:
`𝓛_k u = ∂₂((z₁-z₂)^{2-k} ∂₁((z₁-z₂)^{k-1} u))`. -/
theorem Lop_weighted_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hz : z.1 ≠ z.2) :
    Lop (-1) (weightConst k) u z =
      d₂ (fun x => (x.1 - x.2) ^ (2 - (k : ℤ)) *
        d₁ (fun y => (y.1 - y.2) ^ (k - 1) * u y) x) z := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hev : (fun x => (x.1 - x.2) ^ (2 - ((n + 2 : ℕ) : ℤ)) *
      d₁ (fun y => (y.1 - y.2) ^ (n + 2 - 1) * u y) x) =ᶠ[𝓝 z]
      fun y => ((n : ℂ) + 1) * u y + (y.1 - y.2) * d₁ u y := by
    filter_upwards [eventually_fst_ne_snd hz,
      eventually_differentiableAt_of_contDiffAt (n := 1) hu] with y hy hd
    have hδ : y.1 - y.2 ≠ 0 := sub_ne_zero.mpr hy
    simp (disch := fun_prop) only [d₁_mul, d₁_pow, d₁_fst_sub_snd]
    rw [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel,
      show (2 : ℤ) - ((n + 2 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    field_simp
    push_cast
    ring
  have h0 : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (d₁ u) z := PW.d1.differentiableAt hu
  rw [d₂_congr_nhds hev, Lop, d₁_d₂_comm hu]
  simp (disch := fun_prop) only [d₂_add, d₂_mul, d₂_const, d₂_fst_sub_snd]
  push_cast [weightConst]
  ring

/-- `𝓛` and `𝓛̄` commute on `C⁴` functions, so `𝒬 = 𝓛𝓛̄ = 𝓛̄𝓛`. -/
theorem Qop_eq_Lbar_L (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    Qop c₁ c₂ u z = LbarOp c₁ c₂ (Lop c₁ c₂ u) z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hev : d₂b (Lop c₁ c₂ u) =ᶠ[𝓝 z] fun y => (y.1 - y.2) * d₂b (d₁ (d₂ u)) y +
      c₁ * d₂b (d₁ u) y + c₂ * d₂b (d₂ u) y := by
    filter_upwards [hu3.eventually (by simp)] with y hy using d₂b_Lop hy
  have hP : DifferentiableAt ℝ (d₂b (d₁ (d₂ u))) z := PW.differentiableAt₃ .d2b .d1 .d2 hu
  have h1 : DifferentiableAt ℝ (d₂b (d₁ u)) z := PW.differentiableAt₂ .d2b .d1 hu3
  have h2 : DifferentiableAt ℝ (d₂b (d₂ u)) z := PW.differentiableAt₂ .d2b .d2 hu3
  have e1 : d₁b (d₂b (d₁ (d₂ u))) z = d₁ (d₂ (d₁b (d₂b u))) z :=
    (PW.swap₂₃₄ .d1b .d2b .d1 .d2 hu3).trans ((PW.swap₁₂₄ .d1b .d1 .d2b .d2 hu).trans
      ((PW.swap₃₄₄ .d1 .d1b .d2b .d2 hu2).trans (PW.swap₂₃₄ .d1 .d1b .d2 .d2b hu3)))
  have e2 : d₁b (d₁ (d₂ u)) z = d₁ (d₂ (d₁b u)) z :=
    (PW.swap₁₂ .d1b .d1 .d2 hu3).trans (PW.swap₂₃ .d1 .d1b .d2 hu2)
  have e3 : d₂b (d₁ (d₂ u)) z = d₁ (d₂ (d₂b u)) z :=
    (PW.swap₁₂ .d2b .d1 .d2 hu3).trans (PW.swap₂₃ .d1 .d2b .d2 hu2)
  have e4 : d₁b (d₂b (d₁ u)) z = d₁ (d₁b (d₂b u)) z :=
    (PW.swap₂₃ .d1b .d2b .d1 hu2).trans (PW.swap₁₂ .d1b .d1 .d2b hu3)
  have e5 : d₁b (d₂b (d₂ u)) z = d₂ (d₁b (d₂b u)) z :=
    (PW.swap₂₃ .d1b .d2b .d2 hu2).trans (PW.swap₁₂ .d1b .d2 .d2b hu3)
  have e6 : d₁b (d₁ u) z = d₁ (d₁b u) z := PW.comm .d1b .d1 hu2
  have e7 : d₂b (d₁ u) z = d₁ (d₂b u) z := PW.comm .d2b .d1 hu2
  have e8 : d₁b (d₂ u) z = d₂ (d₁b u) z := PW.comm .d1b .d2 hu2
  have e9 : d₂b (d₂ u) z = d₂ (d₂b u) z := PW.comm .d2b .d2 hu2
  rw [Qop_expand _ _ hu, LbarOp, d₁b_congr_nhds hev, d₁b_Lop hu3, d₂b_Lop hu3]
  simp (disch := fun_prop) only [d₁b_add, d₁b_mul, d₁b_const, d₁b_fst_sub_snd, zero_mul,
    zero_add]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  ring

/-- The regular function `W_k u = |z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u)`, written without
negative powers:
`W_k u = 4((k-1)² u + (k-1)((z̄₁-z̄₂) ∂̄₁u + (z₁-z₂) ∂₁u) + |z₁-z₂|² ∂₁∂̄₁u)`. -/
def Wk (k : ℕ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  4 * (((k : ℂ) - 1) ^ 2 * u z +
    ((k : ℂ) - 1) * (conj (z.1 - z.2) * d₁b u z + (z.1 - z.2) * d₁ u z) +
    ((‖z.1 - z.2‖ ^ 2 : ℝ) : ℂ) * d₁ (d₁b u) z)

/-- `W_k u` with `|z₁ - z₂|²` written as `(z₁ - z₂)(z̄₁ - z̄₂)`. -/
theorem Wk_eq_fun (k : ℕ) (u : ℂ × ℂ → ℂ) :
    Wk k u = fun x => 4 * (((k : ℂ) - 1) ^ 2 * u x +
      ((k : ℂ) - 1) * (conj (x.1 - x.2) * d₁b u x + (x.1 - x.2) * d₁ u x) +
      (x.1 - x.2) * conj (x.1 - x.2) * d₁ (d₁b u) x) := by
  funext x
  rw [Wk, ofReal_norm_sq_eq_mul_conj]

private theorem contDiffAt_Wk_aux (k : ℕ) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ (n + 2) u z) : ContDiffAt ℝ n (Wk k u) z := by
  have hu1 : ContDiffAt ℝ ((n + 1 : ℕ) + 1) u z := by rwa [natCast_succ_add_one]
  have h0 : ContDiffAt ℝ n u z := hu.of_le (by simp)
  have h1 : ContDiffAt ℝ (n + 1 : ℕ) (d₁b u) z := PW.d1b.contDiffAt hu1
  have h2 : ContDiffAt ℝ n (d₁ u) z := (PW.d1.contDiffAt hu1).of_le (by simp)
  have h3 : ContDiffAt ℝ n (d₁b u) z := h1.of_le (by simp)
  have h4 : ContDiffAt ℝ n (d₁ (d₁b u)) z := PW.d1.contDiffAt (by exact_mod_cast h1)
  rw [Wk_eq_fun]
  fun_prop

private theorem d₂b_Wk (k : ℕ) {u : ℂ × ℂ → ℂ} {y : ℂ × ℂ} (hy : ContDiffAt ℝ 3 u y) :
    d₂b (Wk k u) y = 4 * (((k : ℂ) - 1) ^ 2 * d₂b u y +
      ((k : ℂ) - 1) * (-d₁b u y + conj (y.1 - y.2) * d₂b (d₁b u) y +
        (y.1 - y.2) * d₂b (d₁ u) y) +
      (-(y.1 - y.2) * d₁ (d₁b u) y +
        (y.1 - y.2) * conj (y.1 - y.2) * d₂b (d₁ (d₁b u)) y)) := by
  have h0 : DifferentiableAt ℝ u y := hy.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (d₁b u) y := PW.d1b.differentiableAt (hy.of_le (by norm_num))
  have h2 : DifferentiableAt ℝ (d₁ u) y := PW.d1.differentiableAt (hy.of_le (by norm_num))
  have h3 : DifferentiableAt ℝ (d₁ (d₁b u)) y := PW.differentiableAt₂ .d1 .d1b hy
  rw [Wk_eq_fun]
  simp (disch := fun_prop) only [d₂b_add, d₂b_mul, d₂b_conj_fst_sub_snd, d₂b_fst_sub_snd,
    d₂b_const]
  ring

/-- `∂₂∂̄₂ W_k u` in terms of derivatives of `u`. -/
theorem d₂_d₂b_Wk (k : ℕ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    d₂ (d₂b (Wk k u)) z = 4 * (((k : ℂ) - 1) ^ 2 * d₂ (d₂b u) z +
      ((k : ℂ) - 1) * (-d₂ (d₁b u) z + conj (z.1 - z.2) * d₂ (d₂b (d₁b u)) z -
        d₂b (d₁ u) z + (z.1 - z.2) * d₂ (d₂b (d₁ u)) z) +
      d₁ (d₁b u) z - (z.1 - z.2) * d₂ (d₁ (d₁b u)) z -
        conj (z.1 - z.2) * d₂b (d₁ (d₁b u)) z +
        (z.1 - z.2) * conj (z.1 - z.2) * d₂ (d₂b (d₁ (d₁b u))) z) := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hev : d₂b (Wk k u) =ᶠ[𝓝 z] fun y => 4 * (((k : ℂ) - 1) ^ 2 * d₂b u y +
      ((k : ℂ) - 1) * (-d₁b u y + conj (y.1 - y.2) * d₂b (d₁b u) y +
        (y.1 - y.2) * d₂b (d₁ u) y) +
      (-(y.1 - y.2) * d₁ (d₁b u) y +
        (y.1 - y.2) * conj (y.1 - y.2) * d₂b (d₁ (d₁b u)) y)) := by
    filter_upwards [hu3.eventually (by simp)] with y hy using d₂b_Wk k hy
  have h1 : DifferentiableAt ℝ (d₂b u) z := PW.d2b.differentiableAt (hu.of_le (by norm_num))
  have h2 : DifferentiableAt ℝ (d₁b u) z := PW.d1b.differentiableAt (hu.of_le (by norm_num))
  have h3 : DifferentiableAt ℝ (d₂b (d₁b u)) z := PW.differentiableAt₂ .d2b .d1b hu3
  have h4 : DifferentiableAt ℝ (d₂b (d₁ u)) z := PW.differentiableAt₂ .d2b .d1 hu3
  have h5 : DifferentiableAt ℝ (d₁ (d₁b u)) z := PW.differentiableAt₂ .d1 .d1b hu3
  have h6 : DifferentiableAt ℝ (d₂b (d₁ (d₁b u))) z := PW.differentiableAt₃ .d2b .d1 .d1b hu
  rw [d₂_congr_nhds hev]
  simp (disch := fun_prop) only [d₂_add, d₂_mul, d₂_conj_fst_sub_snd, d₂_fst_sub_snd, d₂_const,
    d₂_neg]
  ring

private theorem lap₁_normPow_mul_eq_aux {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z =
      ((‖z.1 - z.2‖ ^ (2 * k - 4) : ℝ) : ℂ) * Wk k u z := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have e1 : (fun x => ((‖x.1 - x.2‖ ^ (2 * (n + 2) - 2) : ℝ) : ℂ) * u x) =
      fun x => (x.1 - x.2) ^ (n + 1) * (conj (x.1 - x.2) ^ (n + 1) * u x) := by
    funext x
    rw [show 2 * (n + 2) - 2 = 2 * (n + 1) by omega, pow_mul, ofReal_pow,
      ofReal_norm_sq_eq_mul_conj, mul_pow, mul_assoc]
  have e2 : ((‖z.1 - z.2‖ ^ (2 * (n + 2) - 4) : ℝ) : ℂ) =
      (z.1 - z.2) ^ n * conj (z.1 - z.2) ^ n := by
    rw [show 2 * (n + 2) - 4 = 2 * n by omega, pow_mul, ofReal_pow, ofReal_norm_sq_eq_mul_conj,
      mul_pow]
  have hev : d₁b (fun x => (x.1 - x.2) ^ (n + 1) * (conj (x.1 - x.2) ^ (n + 1) * u x)) =ᶠ[𝓝 z]
      fun y => (y.1 - y.2) ^ (n + 1) * (((n : ℂ) + 1) * conj (y.1 - y.2) ^ n * u y +
        conj (y.1 - y.2) ^ (n + 1) * d₁b u y) := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (n := 1) hu] with y hy
    simp (disch := fun_prop) only [d₁b_mul, d₁b_pow, d₁b_fst_sub_snd, d₁b_conj_fst_sub_snd,
      Nat.add_sub_cancel]
    push_cast
    ring
  have hC : ContDiffAt ℝ 2
      (fun x => (x.1 - x.2) ^ (n + 1) * (conj (x.1 - x.2) ^ (n + 1) * u x)) z := by
    fun_prop
  have h0 : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (d₁b u) z := PW.d1b.differentiableAt hu
  rw [e1, lap₁_eq hC, d₁_congr_nhds hev, e2, Wk, ofReal_norm_sq_eq_mul_conj]
  simp (disch := fun_prop) only [d₁_mul, d₁_add, d₁_pow, d₁_fst_sub_snd, d₁_conj_fst_sub_snd,
    d₁_const, Nat.add_sub_cancel]
  push_cast
  ring

/-- `W_k u` agrees with `|z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u)` off the diagonal. -/
theorem Wk_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hz : z.1 ≠ z.2) :
    Wk k u z = ((‖z.1 - z.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
      lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z := by
  have ha : ‖z.1 - z.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have hpow : ‖z.1 - z.2‖ ^ (4 - 2 * (k : ℤ)) * ‖z.1 - z.2‖ ^ (2 * k - 4) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ ha, show (4 - 2 * (k : ℤ)) + ((2 * k - 4 : ℕ) : ℤ) = 0 by
      push_cast [Nat.cast_sub (by omega : 4 ≤ 2 * k)]; ring, zpow_zero]
  rw [lap₁_normPow_mul_eq_aux hk hu, ← mul_assoc, ← ofReal_mul, hpow, ofReal_one, one_mul]

/-- The form of `Wk_eq_paper` used in the proof of Lemma 3.4, valid everywhere:
`Δ₁(|z₁-z₂|^{2k-2} u) = |z₁-z₂|^{2k-4} W_k u`. -/
theorem lap₁_normPow_mul_eq {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z =
      ((‖z.1 - z.2‖ ^ (2 * k - 4) : ℝ) : ℂ) * Wk k u z :=
  lap₁_normPow_mul_eq_aux hk hu

/-- For `k = 2`: `W₂ u = Δ₁(|z₁-z₂|² u)` everywhere. -/
theorem Wk_two_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Wk 2 u z = lap₁ (fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) z := by
  have h := lap₁_normPow_mul_eq (k := 2) le_rfl hu
  rw [show 2 * 2 - 2 = 2 by norm_num, show 2 * 2 - 4 = 0 by norm_num, pow_zero, ofReal_one,
    one_mul] at h
  exact h.symm

/-- On the diagonal, `W_k u(w,w) = 4(k-1)² u(w,w)`. -/
theorem Wk_diag (k : ℕ) (u : ℂ × ℂ → ℂ) (w : ℂ) :
    Wk k u (w, w) = 4 * ((k : ℂ) - 1) ^ 2 * u (w, w) := by
  simp only [Wk, sub_self, map_zero, zero_mul, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ofReal_zero, mul_zero]
  ring

/-- `16 𝒬_k u = Δ₂ W_k u` everywhere, for `u` of class `C⁴` near `z`. -/
theorem sixteen_Qop_eq_lap₂_Wk {k : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 4 u z) :
    16 * Qop (-1) (weightConst k) u z = lap₂ (Wk k u) z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have hW : ContDiffAt ℝ 2 (Wk k u) z := by
    exact_mod_cast contDiffAt_Wk_aux k (n := 2) (by exact_mod_cast hu)
  have e1 : d₁ (d₂b u) z = d₂b (d₁ u) z := d₁_d₂b_comm hu2
  have e2 : d₁ (d₂ (d₁b u)) z = d₂ (d₁ (d₁b u)) z := PW.swap₁₂ .d1 .d2 .d1b hu3
  have e3 : d₂ (d₁b (d₂b u)) z = d₂ (d₂b (d₁b u)) z := PW.swap₂₃ .d2 .d1b .d2b hu2
  have e4 : d₁ (d₂ (d₂b u)) z = d₂ (d₂b (d₁ u)) z :=
    (PW.swap₁₂ .d1 .d2 .d2b hu3).trans (PW.swap₂₃ .d2 .d1 .d2b hu2)
  have e5 : d₁ (d₁b (d₂b u)) z = d₂b (d₁ (d₁b u)) z :=
    (PW.swap₂₃ .d1 .d1b .d2b hu2).trans (PW.swap₁₂ .d1 .d2b .d1b hu3)
  have e6 : d₁ (d₂ (d₁b (d₂b u))) z = d₂ (d₂b (d₁ (d₁b u))) z :=
    (PW.swap₁₂₄ .d1 .d2 .d1b .d2b hu).trans
      ((PW.swap₃₄₄ .d2 .d1 .d1b .d2b hu2).trans (PW.swap₂₃₄ .d2 .d1 .d2b .d1b hu3))
  rw [lap₂_eq hW, d₂_d₂b_Wk k hu, Qop_expand _ _ hu, e1, e2, e3, e4, e5, e6]
  simp only [weightConst, map_neg, map_one, map_sub, map_natCast]
  ring

/-- The paper's identity `16 𝒬_k u = Δ₂(|z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u))`, off the
diagonal. -/
theorem sixteen_Qop_weighted_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 4 u z) (hz : z.1 ≠ z.2) :
    16 * Qop (-1) (weightConst k) u z =
      lap₂ (fun x => ((‖x.1 - x.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
        lap₁ (fun y => ((‖y.1 - y.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u y) x) z := by
  have hev : (fun x => ((‖x.1 - x.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
      lap₁ (fun y => ((‖y.1 - y.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u y) x) =ᶠ[𝓝 z] Wk k u := by
    filter_upwards [eventually_fst_ne_snd hz, hu.eventually (by simp)] with y hy hy4
    exact (Wk_eq_paper hk (hy4.of_le (by norm_num)) hy).symm
  rw [lap₂_congr_nhds hev, sixteen_Qop_eq_lap₂_Wk hu]

/-- `Δ₁` and `Δ₂` commute on `C⁴` functions. -/
theorem lap₁_lap₂_comm {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    lap₁ (lap₂ u) z = lap₂ (lap₁ u) z := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  have ev2 : lap₂ u =ᶠ[𝓝 z] fun y => 4 * d₂ (d₂b u) y := by
    filter_upwards [hu2.eventually (by simp)] with y hy using lap₂_eq hy
  have ev1 : lap₁ u =ᶠ[𝓝 z] fun y => 4 * d₁ (d₁b u) y := by
    filter_upwards [hu2.eventually (by simp)] with y hy using lap₁_eq hy
  have c2 : ContDiffAt ℝ 2 (d₂ (d₂b u)) z := PW.d2.contDiffAt_two (PW.d2b.contDiffAt_three hu)
  have c1 : ContDiffAt ℝ 2 (d₁ (d₁b u)) z := PW.d1.contDiffAt_two (PW.d1b.contDiffAt_three hu)
  have ev2' : d₁b (fun y => 4 * d₂ (d₂b u) y) =ᶠ[𝓝 z] fun y => 4 * d₁b (d₂ (d₂b u)) y := by
    filter_upwards [c2.eventually (by simp)] with y hy using
      d₁b_const_mul 4 (hy.differentiableAt (by simp))
  have ev1' : d₂b (fun y => 4 * d₁ (d₁b u) y) =ᶠ[𝓝 z] fun y => 4 * d₂b (d₁ (d₁b u)) y := by
    filter_upwards [c1.eventually (by simp)] with y hy using
      d₂b_const_mul 4 (hy.differentiableAt (by simp))
  have d2' : DifferentiableAt ℝ (d₁b (d₂ (d₂b u))) z := PW.differentiableAt₃ .d1b .d2 .d2b hu
  have d1' : DifferentiableAt ℝ (d₂b (d₁ (d₁b u))) z := PW.differentiableAt₃ .d2b .d1 .d1b hu
  have e : d₁ (d₁b (d₂ (d₂b u))) z = d₂ (d₂b (d₁ (d₁b u))) z :=
    (PW.swap₂₃₄ .d1 .d1b .d2 .d2b hu3).trans ((PW.swap₁₂₄ .d1 .d2 .d1b .d2b hu).trans
      ((PW.swap₃₄₄ .d2 .d1 .d1b .d2b hu2).trans (PW.swap₂₃₄ .d2 .d1 .d2b .d1b hu3)))
  rw [lap₁_congr_nhds ev2, lap₂_congr_nhds ev1, lap₁_eq (contDiffAt_const.mul c2),
    lap₂_eq (contDiffAt_const.mul c1), d₁_congr_nhds ev2', d₂_congr_nhds ev1',
    d₁_const_mul 4 d2', d₂_const_mul 4 d1', e]

/-- The identity `16 𝒬u = Δ₁Δ₂(|z₁-z₂|² u)` from the introduction. -/
theorem sixteen_Qop_eq_lap_lap {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    16 * Qop (-1) 1 u z = lap₁ (lap₂ fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) z := by
  have hU : ContDiffAt ℝ 4 (fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) z := by
    have e : (fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) =
        fun x => (x.1 - x.2) * conj (x.1 - x.2) * u x := by
      funext x
      rw [ofReal_norm_sq_eq_mul_conj]
    rw [e]
    fun_prop
  have hev : Wk 2 u =ᶠ[𝓝 z] lap₁ (fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) := by
    filter_upwards [hu.eventually (by simp)] with y hy using Wk_two_eq (hy.of_le (by norm_num))
  have h2 : weightConst 2 = 1 := by norm_num
  rw [lap₁_lap₂_comm hU, ← lap₂_congr_nhds hev, ← sixteen_Qop_eq_lap₂_Wk hu, h2]

/-- `𝓛̄ v = conj (𝓛 (conj v))`, with no hypotheses. -/
theorem LbarOp_eq_conj_Lop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    LbarOp c₁ c₂ u z = conj (Lop c₁ c₂ (fun x => conj (u x)) z) := by
  rw [Lop, LbarOp, d₂_conj_eq, d₁_conj, d₁_conj]
  simp only [map_add, map_mul, conj_conj]

/-- For real-valued `u`, `𝒬u = 𝓛(conj (𝓛u))`. -/
theorem Qop_eq_Lop_conj_Lop_of_real (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} (hu : ∀ x, conj (u x) = u x)
    (z : ℂ × ℂ) : Qop c₁ c₂ u z = Lop c₁ c₂ (fun x => conj (Lop c₁ c₂ u x)) z := by
  have hu' : (fun x => conj (u x)) = u := funext hu
  have h : LbarOp c₁ c₂ u = fun x => conj (Lop c₁ c₂ u x) := by
    funext x
    rw [LbarOp_eq_conj_Lop, hu']
  rw [Qop, h]

/-- `𝓛` only depends on the germ. -/
theorem Lop_congr {c₁ c₂ : ℂ} {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    Lop c₁ c₂ u z = Lop c₁ c₂ v z := by
  rw [Lop, Lop, d₁_congr_nhds h.d₂, d₁_congr_nhds h, d₂_congr_nhds h]

/-- `𝓛_{c₁,c₂} f` is holomorphic at points where `f` is. -/
theorem analyticAt_Lop (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (Lop c₁ c₂ f) z := by
  have hδ : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1 - x.2) z := analyticAt_fst.sub analyticAt_snd
  rw [Lop_eq_fun]
  exact ((hδ.mul (analyticAt_d₁ (analyticAt_d₂ hf))).add
    (analyticAt_const.mul (analyticAt_d₁ hf))).add (analyticAt_const.mul (analyticAt_d₂ hf))

/-- `𝓛_{c₁,c₂} f` is holomorphic where `f` is. -/
theorem analyticOnNhd_Lop (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (_hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (Lop c₁ c₂ f) U :=
  fun x hx => analyticAt_Lop c₁ c₂ (hf x hx)

theorem contDiffAt_Wk (k : ℕ) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ (n + 2) u z) : ContDiffAt ℝ n (Wk k u) z :=
  contDiffAt_Wk_aux k hu

theorem continuousAt_Qop (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    ContinuousAt (Qop c₁ c₂ u) z := by
  have h : ContDiffAt ℝ (0 + 2 : ℕ) (LbarOp c₁ c₂ u) z := by
    exact_mod_cast contDiffAt_LbarOp c₁ c₂ (n := 2) (by exact_mod_cast hu)
  exact (contDiffAt_Lop c₁ c₂ (n := 0) (by exact_mod_cast h)).continuousAt

/-- `𝓛` is additive on `C²` functions. -/
theorem Lop_add (c₁ c₂ : ℂ) {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) :
    Lop c₁ c₂ (fun x => u x + v x) z = Lop c₁ c₂ u z + Lop c₁ c₂ v z := by
  have hev : d₂ (fun x => u x + v x) =ᶠ[𝓝 z] fun y => d₂ u y + d₂ v y := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (n := 1) hu,
      eventually_differentiableAt_of_contDiffAt (n := 1) hv] with y hu' hv' using d₂_add hu' hv'
  have hu0 : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hv0 : DifferentiableAt ℝ v z := hv.differentiableAt (by simp)
  have hu2 : DifferentiableAt ℝ (d₂ u) z := PW.d2.differentiableAt hu
  have hv2 : DifferentiableAt ℝ (d₂ v) z := PW.d2.differentiableAt hv
  rw [Lop, Lop, Lop, d₁_congr_nhds hev, d₁_add hu2 hv2, d₁_add hu0 hv0, d₂_add hu0 hv0]
  ring

/-- `𝓛(H K̄) = (𝓛H) K̄` when `K` is holomorphic: antiholomorphic factors behave as constants
for `𝓛`. -/
theorem Lop_mul_conj (c₁ c₂ : ℂ) {H K : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hH : ContDiffAt ℝ 2 H z)
    (hK : AnalyticAt ℂ K z) :
    Lop c₁ c₂ (fun x => H x * conj (K x)) z = Lop c₁ c₂ H z * conj (K z) := by
  have hKr : ∀ y, DifferentiableAt ℂ K y → DifferentiableAt ℝ (fun x => conj (K x)) y :=
    fun y h => differentiableAt_conj (h.restrictScalars ℝ)
  have hev : d₂ (fun x => H x * conj (K x)) =ᶠ[𝓝 z] fun y => d₂ H y * conj (K y) := by
    filter_upwards [hK.eventually_analyticAt,
      eventually_differentiableAt_of_contDiffAt (n := 1) hH] with y hy hHy
    rw [d₂_mul hHy (hKr y hy.differentiableAt), d₂_conj_of_differentiableAt hy.differentiableAt,
      mul_zero, add_zero]
  have hH0 : DifferentiableAt ℝ H z := hH.differentiableAt (by simp)
  have hH2 : DifferentiableAt ℝ (d₂ H) z := PW.d2.differentiableAt hH
  have hK0 := hK.differentiableAt
  rw [Lop, Lop, d₁_congr_nhds hev, d₁_mul hH2 (hKr z hK0), d₁_mul hH0 (hKr z hK0),
    d₂_mul hH0 (hKr z hK0), d₁_conj_of_differentiableAt hK0, d₂_conj_of_differentiableAt hK0]
  ring

/-- `𝒬|f|² = |𝓛f|²` for holomorphic `f`. -/
theorem Qop_normSq {c₁ c₂ : ℂ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Qop c₁ c₂ (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) z = ((‖Lop c₁ c₂ f z‖ ^ 2 : ℝ) : ℂ) := by
  have hreal : ∀ x, conj (((‖f x‖ ^ 2 : ℝ) : ℂ)) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => conj_ofReal _
  have hN : (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) = fun x => f x * conj (f x) :=
    funext fun x => ofReal_norm_sq_eq_mul_conj _
  have hev : (fun x => conj (Lop c₁ c₂ (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) x)) =ᶠ[𝓝 z]
      fun x => f x * conj (Lop c₁ c₂ f x) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    rw [hN, Lop_mul_conj c₁ c₂ (hy.contDiffAt.restrict_scalars ℝ) hy, map_mul, conj_conj,
      mul_comm]
  rw [Qop_eq_Lop_conj_Lop_of_real _ _ hreal, Lop_congr hev,
    Lop_mul_conj c₁ c₂ (hf.contDiffAt.restrict_scalars ℝ) (analyticAt_Lop c₁ c₂ hf),
    ← ofReal_norm_sq_eq_mul_conj]

/-- Dilations: `𝓛(f_r)(z) = r (𝓛f)(r z)` for the dilation `f_r(z) = f(r z)`. -/
theorem Lop_dilation {c₁ c₂ : ℂ} {f : ℂ × ℂ → ℂ} {r : ℝ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f (r • z)) :
    Lop c₁ c₂ (fun x => f (r • x)) z = r * Lop c₁ c₂ f (r • z) := by
  have hcont : Tendsto (fun x : ℂ × ℂ => r • x) (𝓝 z) (𝓝 (r • z)) :=
    (continuous_const_smul r).tendsto z
  have hd₂ : d₂ (fun x => f (r • x)) =ᶠ[𝓝 z] fun x => r * d₂ f (r • x) := by
    filter_upwards [hcont.eventually hf.eventually_analyticAt] with x hx using
      d₂_comp_smul (hx.differentiableAt.restrictScalars ℝ)
  have h2 : DifferentiableAt ℝ (d₂ f) (r • z) :=
    (analyticAt_d₂ hf).differentiableAt.restrictScalars ℝ
  have h2' : DifferentiableAt ℝ (fun x => d₂ f (r • x)) z :=
    h2.comp z (differentiableAt_id.const_smul r)
  have hf' : DifferentiableAt ℝ f (r • z) := hf.differentiableAt.restrictScalars ℝ
  rw [Lop, Lop, d₁_congr_nhds hd₂, d₁_const_mul _ h2', d₁_comp_smul h2, d₁_comp_smul hf',
    d₂_comp_smul hf']
  simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  ring

/-! ## The function `h_q` -/

/-- `h_q f = f · 𝓛f + (q-1)(z₁-z₂) ∂₁f ∂₂f` (for holomorphic `f` this is analytic, and
`𝓛(f^q) = q f^{q-2} h_q f` on `{f ≠ 0}`). -/
def hq (q : ℝ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  f z * Lop (-1) 1 f z + ((q : ℂ) - 1) * (z.1 - z.2) * d₁ f z * d₂ f z

/-- `h_q f` is analytic where `f` is. -/
theorem analyticOnNhd_hq {q : ℝ} {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (_hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (hq q f) U := by
  intro x hx
  have hfx := hf x hx
  have hδ : AnalyticAt ℂ (fun y : ℂ × ℂ => y.1 - y.2) x := analyticAt_fst.sub analyticAt_snd
  have e : hq q f = fun y => f y * Lop (-1) 1 f y +
      ((q : ℂ) - 1) * (y.1 - y.2) * d₁ f y * d₂ f y := rfl
  rw [e]
  exact (hfx.mul (analyticAt_Lop _ _ hfx)).add
    (((analyticAt_const.mul hδ).mul (analyticAt_d₁ hfx)).mul (analyticAt_d₂ hfx))

/-- Explicit form of `h_q f` through complex derivatives (gives the joint analyticity of
parametric versions, as needed for Theorem 3.2). -/
theorem hq_eq_fderiv {q : ℝ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    hq q f z = f z * ((z.1 - z.2) * fderiv ℂ (fun x => fderiv ℂ f x (0, 1)) z (1, 0)
        - fderiv ℂ f z (1, 0) + fderiv ℂ f z (0, 1)) +
      ((q : ℂ) - 1) * (z.1 - z.2) * fderiv ℂ f z (1, 0) * fderiv ℂ f z (0, 1) := by
  have hA : AnalyticAt ℂ (fun x => fderiv ℂ f x (0, 1)) z :=
    (analyticAt_d₂ hf).congr (d₂_eventuallyEq_fderiv hf)
  have h12 : d₁ (d₂ f) z = fderiv ℂ (fun x => fderiv ℂ f x (0, 1)) z (1, 0) := by
    rw [d₁_congr_nhds (d₂_eventuallyEq_fderiv hf)]
    exact d₁_of_differentiableAt hA.differentiableAt
  rw [hq, Lop, h12, d₁_of_differentiableAt hf.differentiableAt,
    d₂_of_differentiableAt hf.differentiableAt]
  ring

private theorem d₁_exp_mul (c : ℂ) {ℓ : ℂ × ℂ → ℂ} {y : ℂ × ℂ} (hℓ : DifferentiableAt ℝ ℓ y) :
    d₁ (fun x => exp (c * ℓ x)) y = exp (c * ℓ y) * (c * d₁ ℓ y) := by
  rw [d₁_comp (F := exp) differentiableAt_exp (hℓ.const_mul c), Complex.deriv_exp,
    d₁_const_mul c hℓ]

private theorem d₂_exp_mul (c : ℂ) {ℓ : ℂ × ℂ → ℂ} {y : ℂ × ℂ} (hℓ : DifferentiableAt ℝ ℓ y) :
    d₂ (fun x => exp (c * ℓ x)) y = exp (c * ℓ y) * (c * d₂ ℓ y) := by
  rw [d₂_comp (F := exp) differentiableAt_exp (hℓ.const_mul c), Complex.deriv_exp,
    d₂_const_mul c hℓ]

private theorem d₁_d₂_exp_mul (c : ℂ) {ℓ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hℓ : AnalyticAt ℂ ℓ z) :
    d₁ (d₂ fun x => exp (c * ℓ x)) z =
      exp (c * ℓ z) * (c * d₁ ℓ z) * (c * d₂ ℓ z) + exp (c * ℓ z) * (c * d₁ (d₂ ℓ) z) := by
  have hev : d₂ (fun x => exp (c * ℓ x)) =ᶠ[𝓝 z] fun y => exp (c * ℓ y) * (c * d₂ ℓ y) := by
    filter_upwards [hℓ.eventually_analyticAt] with y hy using
      d₂_exp_mul c (hy.differentiableAt.restrictScalars ℝ)
  have hℓr : DifferentiableAt ℝ ℓ z := hℓ.differentiableAt.restrictScalars ℝ
  have h2 : DifferentiableAt ℝ (d₂ ℓ) z := (analyticAt_d₂ hℓ).differentiableAt.restrictScalars ℝ
  have hE : DifferentiableAt ℝ (fun x => exp (c * ℓ x)) z := (hℓr.const_mul c).cexp
  rw [d₁_congr_nhds hev, d₁_mul hE (h2.const_mul c), d₁_exp_mul c hℓr, d₁_const_mul c h2]

/-- For an analytic logarithm `ℓ` of `f` on an open set `V`, `exp(qℓ)` is a branch of `f^q` and
`𝓛(exp(qℓ)) = q exp((q-2)ℓ) h_q f` on `V`. -/
theorem Lop_exp_mul_log {q : ℝ} {f ℓ : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (_hf : AnalyticOnNhd ℂ f V) (hℓ : AnalyticOnNhd ℂ ℓ V) (hexp : ∀ z ∈ V, exp (ℓ z) = f z)
    {z : ℂ × ℂ} (hz : z ∈ V) :
    Lop (-1) 1 (fun x => exp (q * ℓ x)) z = q * exp ((q - 2) * ℓ z) * hq q f z := by
  have hℓz := hℓ z hz
  have hℓr : DifferentiableAt ℝ ℓ z := hℓz.differentiableAt.restrictScalars ℝ
  have hfe : f =ᶠ[𝓝 z] fun x => exp (1 * ℓ x) := by
    filter_upwards [hV.mem_nhds hz] with x hx
    rw [one_mul, hexp x hx]
  have hexpq : exp (q * ℓ z) = exp ((q - 2) * ℓ z) * exp (1 * ℓ z) * exp (1 * ℓ z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  rw [hq, Lop, Lop, ← hexp z hz, d₁_congr_nhds hfe.d₂, d₁_congr_nhds hfe, d₂_congr_nhds hfe,
    d₁_d₂_exp_mul _ hℓz, d₁_d₂_exp_mul _ hℓz, d₁_exp_mul _ hℓr, d₂_exp_mul _ hℓr,
    d₁_exp_mul _ hℓr, d₂_exp_mul _ hℓr, hexpq]
  simp only [one_mul]
  ring

/-- Swapping the variables changes the sign of `h_q`. -/
theorem hq_swap {q : ℝ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z.swap) :
    hq q (fun x => f x.swap) z = -hq q f z.swap := by
  have hC : ContDiffAt ℝ 2 f z.swap := hf.contDiffAt.restrict_scalars ℝ
  simp only [hq, Lop, d₁_comp_swap, d₂_comp_swap, Prod.fst_swap, Prod.snd_swap]
  rw [← d₁_d₂_comm hC]
  ring

/-- Dilations: `h_q(f_r)(z) = r · (h_q f)(r z)`. -/
theorem hq_dilation {q : ℝ} {f : ℂ × ℂ → ℂ} {r : ℝ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f (r • z)) :
    hq q (fun x => f (r • x)) z = r * hq q f (r • z) := by
  have hf' : DifferentiableAt ℝ f (r • z) := hf.differentiableAt.restrictScalars ℝ
  rw [hq, hq, Lop_dilation hf, d₁_comp_smul hf', d₂_comp_smul hf']
  simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  ring

end RudinDiag
