# 03 — The operators $\mathcal L$, $\bar{\mathcal L}$, $\mathcal Q$, $\mathcal L_k$, $\mathcal Q_k$, $W_k$, $h_q$

**Lean module:** `RudinDiag.Operators`.

**Source:** §1 (definition of $\mathcal L$, $\mathcal Q=\mathcal L\bar{\mathcal L}=\bar{\mathcal L}\mathcal L$,
$|\mathcal Lf|^2=\mathcal Q|f|^2$, $16\mathcal Qu=\Delta_1\Delta_2(|z_1-z_2|^2u)$), proof of
Lemma 1.2 (formula for $\Delta_1U$), §3 (`eq:Lkdef`, $\mathcal Q_k$,
$16\mathcal Q_ku=\Delta_2(|z_1-z_2|^{4-2k}\Delta_1(|z_1-z_2|^{2k-2}u))$, the value
$4(k-1)^2Du$ on the diagonal), proof of Theorem 1.1 ($\mathcal Lf_r(z)=r\mathcal Lf(rz)$),
proofs of Lemma 2.5 and Theorem 3.2 (the function $h$).

**Depends on:** `Wirtinger`.
**Used by:** `Positivity`, `GreenBidisc`, `Rigidity`, `Defect`, `MainBidisc`, `Polydisc`.

## 1. Definitions (with $\delta=z_1-z_2$)

* `Lop c₁ c₂ u` $=\mathcal L_{c_1,c_2}u=\delta\,\partial_1\partial_2u+c_1\partial_1u+c_2\partial_2u$;
* `LbarOp c₁ c₂ u` $=\bar\delta\,\bar\partial_1\bar\partial_2u+\bar c_1\bar\partial_1u+\bar c_2\bar\partial_2u$
  (so $\bar{\mathcal L}v=\overline{\mathcal L\bar v}$);
* `Qop c₁ c₂ u` $=\mathcal L_{c_1,c_2}(\bar{\mathcal L}_{c_1,c_2}u)$;
* $\mathcal L=\mathcal L_{-1,1}$, $\mathcal L_k=\mathcal L_{-1,k-1}$ (`weightConst k = k - 1`),
  $\mathcal Q=\mathcal Q_{-1,1}$, $\mathcal Q_k=\mathcal Q_{-1,k-1}$;
* `Wk k u` $=4\big((k-1)^2u+(k-1)(\bar\delta\bar\partial_1u+\delta\partial_1u)+|\delta|^2\partial_1\bar\partial_1u\big)$;
* `hq q f` $=f\,\mathcal Lf+(q-1)\,\delta\,\partial_1f\,\partial_2f$.

*Why these definitions.* The paper defines $\mathcal Lu=\partial_1\partial_2(\delta u)$ and
$\mathcal L_ku=\partial_2(\delta^{2-k}\partial_1(\delta^{k-1}u))$; the latter has negative
powers of $\delta$ for $k\ge3$ and is only meaningful off the diagonal. The paper itself
observes that both are of the form $\delta\partial_1\partial_2+c_1\partial_1+c_2\partial_2$,
which is regular; we take this as the definition and prove the paper's forms as lemmas
(`Lop_eq_paper`, `Lop_weighted_eq_paper`). Likewise $W_k$ is the regular expression of
$|\delta|^{4-2k}\Delta_1(|\delta|^{2k-2}u)$ (`Wk_eq_paper`).

## 2. Statements and dependencies

| Lean | Statement | Uses |
| --- | --- | --- |
| `Lop_eq_paper` | $\mathcal L_{-1,1}u=\partial_1\partial_2(\delta u)$ | Leibniz, $\partial_2\delta=-1$, $\partial_1\delta=1$ |
| `Lop_weighted_eq_paper` | `eq:Lkdef` off the diagonal, $k\ge2$ | Leibniz, `zpow` algebra, `d₁_d₂_comm` |
| `Qop_eq_Lbar_L` | $\mathcal L\bar{\mathcal L}=\bar{\mathcal L}\mathcal L$ on $C^4$ | commutation rules |
| `Wk_eq_paper`, `Wk_two_eq` | $W_k=|\delta|^{4-2k}\Delta_1(|\delta|^{2k-2}u)$ off diag., $W_2=\Delta_1(|\delta|^2u)$ | `lap₁_eq`, Leibniz |
| `Wk_diag` | $W_k(w,w)=4(k-1)^2u(w,w)$ | $\delta=0$ |
| `sixteen_Qop_eq_lap₂_Wk` | $16\mathcal Q_ku=\Delta_2W_ku$ on $C^4$ (all $k$) | `lap₂_eq`, Leibniz, commutations |
| `sixteen_Qop_eq_lap_lap` | $16\mathcal Qu=\Delta_1\Delta_2(|\delta|^2u)$ | previous ($k=2$), `Wk_two_eq` |
| `Qop_normSq` | $\mathcal Q_{c}|f|^2=|\mathcal L_cf|^2$, $f$ holomorphic | `wirtBar_conj`, holomorphy |
| `Lop_dilation`, `hq_dilation` | $\mathcal L(f_r)(z)=r(\mathcal Lf)(rz)$, $h_q(f_r)(z)=r\,h_q f(rz)$ | chain rule |
| `analyticOnNhd_hq` | $h_qf$ holomorphic | `AnalyticOnNhd.fderiv` |
| `Lop_exp_mul_log` | $\mathcal L(e^{q\ell})=q\,e^{(q-2)\ell}h_qf$ when $e^\ell=f$ | chain rule |
| `hq_swap` | $h_q(f\circ\sigma)=-(h_qf)\circ\sigma$, $\sigma(z_1,z_2)=(z_2,z_1)$ | chain rule |

## 3. Proofs

Throughout, $u$ is $C^2$ (resp. $C^4$) on a neighbourhood of the point $z$, so every
formula for a first (resp. lower order) derivative obtained on a neighbourhood may be
differentiated again (blueprint 02, §4). The functions $\delta$ and $\bar\delta$ satisfy
$\partial_1\delta=1$, $\partial_2\delta=-1$, $\bar\partial_j\delta=0$,
$\bar\partial_1\bar\delta=1$, $\bar\partial_2\bar\delta=-1$, $\partial_j\bar\delta=0$.

**`Lop_eq_paper`.** Near $z$: $\partial_2(\delta u)=-u+\delta\partial_2u$. Then
$\partial_1(-u+\delta\partial_2u)=-\partial_1u+\partial_2u+\delta\partial_1\partial_2u$.

**`Lop_weighted_eq_paper`** ($k\ge2$, $z_1\ne z_2$; so $\delta\ne0$ near $z$). Near $z$,
$\partial_1(\delta^{k-1}u)=(k-1)\delta^{k-2}u+\delta^{k-1}\partial_1u$, so
$\delta^{2-k}\partial_1(\delta^{k-1}u)=(k-1)u+\delta\partial_1u$ (integer powers,
$\delta\ne0$). Applying $\partial_2$:
$(k-1)\partial_2u-\partial_1u+\delta\partial_2\partial_1u$, and
$\partial_2\partial_1=\partial_1\partial_2$ on $C^2$.

**`Qop_eq_Lbar_L`.** Expand both sides with Leibniz. Because $\partial_j\bar\delta=0$ and
$\bar\partial_j\delta=0$, both are equal to
$$|\delta|^2\partial_1\partial_2\bar\partial_1\bar\partial_2u
+\delta(\bar c_1\partial_1\partial_2\bar\partial_1u+\bar c_2\partial_1\partial_2\bar\partial_2u)
+\bar\delta(c_1\partial_1\bar\partial_1\bar\partial_2u+c_2\partial_2\bar\partial_1\bar\partial_2u)
+\sum_{i,j}c_i\bar c_j\,\partial_i\bar\partial_ju,$$
up to the order in which the derivatives are applied; the commutation rules on the $C^2$
functions $u$, $\partial_iu$, $\bar\partial_ju$, … ($u$ is $C^4$) identify the orders.

**`Wk_eq_paper`, `Wk_two_eq`.** With $|\delta|^{2m}=\delta^m\bar\delta^m$ and
$\Delta_1=4\partial_1\bar\partial_1$ (`lap₁_eq`):
$\bar\partial_1(\delta^{k-1}\bar\delta^{k-1}u)=\delta^{k-1}\big((k-1)\bar\delta^{k-2}u+\bar\delta^{k-1}\bar\partial_1u\big)$,
$$\partial_1\bar\partial_1(\cdots)=(k-1)\delta^{k-2}\big((k-1)\bar\delta^{k-2}u+\bar\delta^{k-1}\bar\partial_1u\big)
+\delta^{k-1}\big((k-1)\bar\delta^{k-2}\partial_1u+\bar\delta^{k-1}\partial_1\bar\partial_1u\big).$$
Multiplying by $|\delta|^{4-2k}=\delta^{2-k}\bar\delta^{2-k}$ gives
$(k-1)^2u+(k-1)\bar\delta\bar\partial_1u+(k-1)\delta\partial_1u+|\delta|^2\partial_1\bar\partial_1u$.
For $k=2$ no negative powers occur and the computation holds everywhere. In Lean the real
power `‖δ‖ ^ (2k-2)` must be rewritten as `(δ * conj δ) ^ (k-1)` (`Complex.mul_conj`,
`Complex.normSq_eq_norm_sq`).

**`sixteen_Qop_eq_lap₂_Wk`.** By `lap₂_eq`, $\Delta_2W_k=4\partial_2\bar\partial_2W_k$.
Using $\bar\partial_2\bar\delta=-1$, $\partial_2\delta=-1$:
$$\tfrac14\bar\partial_2W_k=(k-1)^2\bar\partial_2u+(k-1)\big(-\bar\partial_1u+\bar\delta\bar\partial_2\bar\partial_1u\big)
+(k-1)\delta\bar\partial_2\partial_1u+\delta\big(-\partial_1\bar\partial_1u+\bar\delta\bar\partial_2\partial_1\bar\partial_1u\big),$$
$$\tfrac14\partial_2\bar\partial_2W_k=(k-1)^2\partial_2\bar\partial_2u-(k-1)\partial_2\bar\partial_1u+(k-1)\bar\delta\partial_2\bar\partial_2\bar\partial_1u
-(k-1)\bar\partial_2\partial_1u+(k-1)\delta\partial_2\bar\partial_2\partial_1u$$
$$\qquad+\partial_1\bar\partial_1u-\bar\delta\bar\partial_2\partial_1\bar\partial_1u-\delta\partial_2\partial_1\bar\partial_1u+|\delta|^2\partial_2\bar\partial_2\partial_1\bar\partial_1u.$$
On the other hand, expanding $\mathcal Q_ku=\mathcal L_k\bar{\mathcal L}_ku$ with
$c_1=-1$, $c_2=k-1$ (real, so $\bar c_j=c_j$) gives the same nine terms after reordering
derivatives:
$|\delta|^2\partial_1\partial_2\bar\partial_1\bar\partial_2u
-\delta\partial_1\partial_2\bar\partial_1u+(k-1)\delta\partial_1\partial_2\bar\partial_2u
-\bar\delta\partial_1\bar\partial_1\bar\partial_2u+(k-1)\bar\delta\partial_2\bar\partial_1\bar\partial_2u
+\partial_1\bar\partial_1u-(k-1)\partial_1\bar\partial_2u-(k-1)\partial_2\bar\partial_1u+(k-1)^2\partial_2\bar\partial_2u.$
(Checked symbolically for symbolic $k$ in `scripts/checks/symbolic_identities.py`.)
*Implementation hint:* express every derivative monomial at $z$ through the symmetric
multilinear maps `iteratedFDeriv ℝ j u z` ($j\le4$) evaluated on the basis
$(1,0),(i,0),(0,1),(0,i)$; then the identity is a `ring` identity. Alternatively normalize
derivative orders with the commutation lemmas before `ring`.

**`sixteen_Qop_eq_lap_lap`.** By `Wk_two_eq` on a neighbourhood, $W_2u=\Delta_1(|\delta|^2u)$,
so $16\mathcal Qu=\Delta_2\Delta_1(|\delta|^2u)$; finally $\Delta_2\Delta_1=\Delta_1\Delta_2$ on
$C^4$ functions (each is $16\partial_1\bar\partial_1\partial_2\bar\partial_2$ up to order).

**`Qop_normSq`.** Let $f$ be holomorphic near $z$ and $F=\bar f$, so
$|f|^2=fF$ and $\partial_jF=0$, $\bar\partial_jF=\overline{\partial_jf}$. Near $z$:
$\bar\partial_j(fF)=f\bar\partial_jF$, $\bar\partial_1\bar\partial_2(fF)=f\bar\partial_1\bar\partial_2F$,
hence $\bar{\mathcal L}(fF)=f\,\bar{\mathcal L}F=f\,\overline{\mathcal Lf}$. The function
$G=\overline{\mathcal Lf}$ is antiholomorphic, so $\mathcal L(fG)=G\,\mathcal Lf=|\mathcal Lf|^2$.

**`Lop_dilation`, `hq_dilation`.** For $f_r(x)=f(rx)$ ($r$ real): near $z$,
$\partial_jf_r(x)=r\,(\partial_jf)(rx)$ and $\partial_1\partial_2f_r(x)=r^2(\partial_1\partial_2f)(rx)$, so
$\mathcal L_cf_r(z)=r\big[(rz_1-rz_2)\partial_1\partial_2f+c_1\partial_1f+c_2\partial_2f\big](rz)$; similarly
$h_q(f_r)(z)=r\big[f\mathcal Lf+(q-1)(rz_1-rz_2)\partial_1f\partial_2f\big](rz)$.

**`analyticOnNhd_hq`.** On the open set $U$, $\partial_jf$ and $\partial_1\partial_2f$ coincide
with complex partial derivatives of $f$, which are holomorphic.

**`Lop_exp_mul_log`.** With $F=e^{q\ell}$, $f=e^{\ell}$:
$\partial_jF=q\,\partial_j\ell\,F$, $\partial_1\partial_2F=(q\,\partial_1\partial_2\ell+q^2\partial_1\ell\partial_2\ell)F$,
$\partial_jf=\partial_j\ell\,f$, $\partial_1\partial_2f=(\partial_1\partial_2\ell+\partial_1\ell\partial_2\ell)f$. Hence
$h_qf=f^2\big(\delta\partial_1\partial_2\ell-\partial_1\ell+\partial_2\ell+q\,\delta\,\partial_1\ell\partial_2\ell\big)$ and
$\mathcal LF=qF\big(\delta\partial_1\partial_2\ell-\partial_1\ell+\partial_2\ell+q\delta\partial_1\ell\partial_2\ell\big)=q\,e^{q\ell}e^{-2\ell}h_qf$.

**`hq_swap`.** For $\tilde f=f\circ\sigma$: $\partial_1\tilde f(z)=\partial_2f(\sigma z)$,
$\partial_2\tilde f(z)=\partial_1f(\sigma z)$, $\partial_1\partial_2\tilde f(z)=\partial_1\partial_2f(\sigma z)$, and
$z_1-z_2=-((\sigma z)_1-(\sigma z)_2)$. Thus $\mathcal L\tilde f(z)=-\mathcal Lf(\sigma z)$ and
$\delta\partial_1\tilde f\partial_2\tilde f(z)=-(\delta\partial_1f\partial_2f)(\sigma z)$.

## 4. Revisions after review (reviews/blueprint-review-02-04-calculus.md)

* **Do not** go through `iteratedFDeriv ℝ 4`: Mathlib proves symmetry of higher derivatives only for
  analytic maps, not for `C⁴` maps. Prove `sixteen_Qop_eq_lap₂_Wk` by normalizing derivative orders
  with (eventual) second-order commutation lemmas and `ring`.
* New statements: `lap₁_normPow_mul_eq` (the everywhere-valid form `Δ₁(|δ|^{2k-2}u) = |δ|^{2k-4}W_k u`
  actually used by module 06), `sixteen_Qop_weighted_eq_paper` (the paper's displayed identity l. 307,
  off the diagonal), `LbarOp_eq_conj_Lop`, `Qop_eq_Lop_conj_Lop_of_real`, `Lop_congr`,
  `analyticOnNhd_Lop`, `contDiffAt_Wk`, `continuousAt_Qop`, `hq_eq_fderiv` (explicit form; gives joint
  analyticity of the parametric `h` of Theorem 3.2).
* `Qop_eq_Lbar_L`, `sixteen_Qop_eq_lap_lap`, `Qop_normSq`, `Lop_dilation`, `Lop_weighted_eq_paper` have
  no downstream consumer: they record paper statements (fidelity) and can be done last.
* `hq_swap` must not be generalized to `hqc`: the antisymmetry needs `c₁ = -c₂`.

## Exact Lean declarations

<!-- lean-source: RudinDiag/Operators.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
import RudinDiag.Wirtinger

/-!
# The operators `𝓛`, `𝓛̄`, `𝒬` and their weighted versions

For constants `c₁ c₂ : ℂ` we consider
`𝓛_{c₁,c₂} u = (z₁ - z₂) ∂₁∂₂u + c₁ ∂₁u + c₂ ∂₂u`,
`𝓛̄_{c₁,c₂} u = (z̄₁ - z̄₂) ∂̄₁∂̄₂u + c̄₁ ∂̄₁u + c̄₂ ∂̄₂u`, and `𝒬 = 𝓛 𝓛̄`.

* `𝓛 = 𝓛_{-1,1}` is the paper's `𝓛u = ∂₁∂₂((z₁-z₂)u)` (`Lop_eq_paper`);
* `𝓛_k = 𝓛_{-1,k-1}` is the paper's `(eq:Lkdef)` (`Lop_weighted_eq_paper`);
* `𝒬 = 𝒬_{-1,1}`, `𝒬_k = 𝒬_{-1,k-1}`.

Blueprint: `blueprint/modules/03-operators.md`.
-/

noncomputable section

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

/-- The paper's `𝓛 u = ∂₁∂₂((z₁-z₂)u)`, for `u` of class `C²` near `z`. -/
theorem Lop_eq_paper {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Lop (-1) 1 u z = d₁ (d₂ fun x => (x.1 - x.2) * u x) z := by
  sorry

/-- The paper's `(eq:Lkdef)` off the diagonal:
`𝓛_k u = ∂₂((z₁-z₂)^{2-k} ∂₁((z₁-z₂)^{k-1} u))`. -/
theorem Lop_weighted_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hz : z.1 ≠ z.2) :
    Lop (-1) (weightConst k) u z =
      d₂ (fun x => (x.1 - x.2) ^ (2 - (k : ℤ)) *
        d₁ (fun y => (y.1 - y.2) ^ (k - 1) * u y) x) z := by
  sorry

/-- `𝓛` and `𝓛̄` commute on `C⁴` functions, so `𝒬 = 𝓛𝓛̄ = 𝓛̄𝓛`. -/
theorem Qop_eq_Lbar_L (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    Qop c₁ c₂ u z = LbarOp c₁ c₂ (Lop c₁ c₂ u) z := by
  sorry

/-- The regular function `W_k u = |z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u)`, written without
negative powers:
`W_k u = 4((k-1)² u + (k-1)((z̄₁-z̄₂) ∂̄₁u + (z₁-z₂) ∂₁u) + |z₁-z₂|² ∂₁∂̄₁u)`. -/
def Wk (k : ℕ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  4 * (((k : ℂ) - 1) ^ 2 * u z +
    ((k : ℂ) - 1) * (conj (z.1 - z.2) * d₁b u z + (z.1 - z.2) * d₁ u z) +
    ((‖z.1 - z.2‖ ^ 2 : ℝ) : ℂ) * d₁ (d₁b u) z)

/-- `W_k u` agrees with `|z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u)` off the diagonal. -/
theorem Wk_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hz : z.1 ≠ z.2) :
    Wk k u z = ((‖z.1 - z.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
      lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z := by
  sorry

/-- The form of `Wk_eq_paper` used in the proof of Lemma 3.4, valid everywhere:
`Δ₁(|z₁-z₂|^{2k-2} u) = |z₁-z₂|^{2k-4} W_k u`. -/
theorem lap₁_normPow_mul_eq {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    lap₁ (fun x => ((‖x.1 - x.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u x) z =
      ((‖z.1 - z.2‖ ^ (2 * k - 4) : ℝ) : ℂ) * Wk k u z := by
  sorry

/-- For `k = 2`: `W₂ u = Δ₁(|z₁-z₂|² u)` everywhere. -/
theorem Wk_two_eq {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Wk 2 u z = lap₁ (fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) z := by
  sorry

/-- On the diagonal, `W_k u(w,w) = 4(k-1)² u(w,w)`. -/
theorem Wk_diag (k : ℕ) (u : ℂ × ℂ → ℂ) (w : ℂ) :
    Wk k u (w, w) = 4 * ((k : ℂ) - 1) ^ 2 * u (w, w) := by
  sorry

/-- `16 𝒬_k u = Δ₂ W_k u` everywhere, for `u` of class `C⁴` near `z`. -/
theorem sixteen_Qop_eq_lap₂_Wk {k : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 4 u z) :
    16 * Qop (-1) (weightConst k) u z = lap₂ (Wk k u) z := by
  sorry

/-- The paper's identity `16 𝒬_k u = Δ₂(|z₁-z₂|^{4-2k} Δ₁(|z₁-z₂|^{2k-2} u))`, off the
diagonal. -/
theorem sixteen_Qop_weighted_eq_paper {k : ℕ} (hk : 2 ≤ k) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ 4 u z) (hz : z.1 ≠ z.2) :
    16 * Qop (-1) (weightConst k) u z =
      lap₂ (fun x => ((‖x.1 - x.2‖ ^ (4 - 2 * (k : ℤ)) : ℝ) : ℂ) *
        lap₁ (fun y => ((‖y.1 - y.2‖ ^ (2 * k - 2) : ℝ) : ℂ) * u y) x) z := by
  sorry

/-- The identity `16 𝒬u = Δ₁Δ₂(|z₁-z₂|² u)` from the introduction. -/
theorem sixteen_Qop_eq_lap_lap {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    16 * Qop (-1) 1 u z = lap₁ (lap₂ fun x => ((‖x.1 - x.2‖ ^ 2 : ℝ) : ℂ) * u x) z := by
  sorry

/-- `𝓛̄ v = conj (𝓛 (conj v))`, with no hypotheses. -/
theorem LbarOp_eq_conj_Lop (c₁ c₂ : ℂ) (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    LbarOp c₁ c₂ u z = conj (Lop c₁ c₂ (fun x => conj (u x)) z) := by
  sorry

/-- For real-valued `u`, `𝒬u = 𝓛(conj (𝓛u))`. -/
theorem Qop_eq_Lop_conj_Lop_of_real (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} (hu : ∀ x, conj (u x) = u x)
    (z : ℂ × ℂ) : Qop c₁ c₂ u z = Lop c₁ c₂ (fun x => conj (Lop c₁ c₂ u x)) z := by
  sorry

/-- `𝓛` only depends on the germ. -/
theorem Lop_congr {c₁ c₂ : ℂ} {u v : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : u =ᶠ[𝓝 z] v) :
    Lop c₁ c₂ u z = Lop c₁ c₂ v z := by
  sorry

/-- `𝓛_{c₁,c₂} f` is holomorphic where `f` is. -/
theorem analyticOnNhd_Lop (c₁ c₂ : ℂ) {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (Lop c₁ c₂ f) U := by
  sorry

theorem contDiffAt_Wk (k : ℕ) {n : ℕ} {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : ContDiffAt ℝ (n + 2) u z) : ContDiffAt ℝ n (Wk k u) z := by
  sorry

theorem continuousAt_Qop (c₁ c₂ : ℂ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hu : ContDiffAt ℝ 4 u z) :
    ContinuousAt (Qop c₁ c₂ u) z := by
  sorry

/-- `𝒬|f|² = |𝓛f|²` for holomorphic `f`. -/
theorem Qop_normSq {c₁ c₂ : ℂ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) :
    Qop c₁ c₂ (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) z = ((‖Lop c₁ c₂ f z‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- Dilations: `𝓛(f_r)(z) = r (𝓛f)(r z)` for the dilation `f_r(z) = f(r z)`. -/
theorem Lop_dilation {c₁ c₂ : ℂ} {f : ℂ × ℂ → ℂ} {r : ℝ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f (r • z)) :
    Lop c₁ c₂ (fun x => f (r • x)) z = r * Lop c₁ c₂ f (r • z) := by
  sorry

/-! ## The function `h_q` -/

/-- `h_q f = f · 𝓛f + (q-1)(z₁-z₂) ∂₁f ∂₂f` (for holomorphic `f` this is analytic, and
`𝓛(f^q) = q f^{q-2} h_q f` on `{f ≠ 0}`). -/
def hq (q : ℝ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  f z * Lop (-1) 1 f z + ((q : ℂ) - 1) * (z.1 - z.2) * d₁ f z * d₂ f z

/-- `h_q f` is analytic where `f` is. -/
theorem analyticOnNhd_hq {q : ℝ} {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (hq q f) U := by
  sorry

/-- Explicit form of `h_q f` through complex derivatives (gives the joint analyticity of
parametric versions, as needed for Theorem 3.2). -/
theorem hq_eq_fderiv {q : ℝ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) :
    hq q f z = f z * ((z.1 - z.2) * fderiv ℂ (fun x => fderiv ℂ f x (0, 1)) z (1, 0)
        - fderiv ℂ f z (1, 0) + fderiv ℂ f z (0, 1)) +
      ((q : ℂ) - 1) * (z.1 - z.2) * fderiv ℂ f z (1, 0) * fderiv ℂ f z (0, 1) := by
  sorry

/-- For an analytic logarithm `ℓ` of `f` on an open set `V`, `exp(qℓ)` is a branch of `f^q` and
`𝓛(exp(qℓ)) = q exp((q-2)ℓ) h_q f` on `V`. -/
theorem Lop_exp_mul_log {q : ℝ} {f ℓ : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hℓ : AnalyticOnNhd ℂ ℓ V) (hexp : ∀ z ∈ V, exp (ℓ z) = f z)
    {z : ℂ × ℂ} (hz : z ∈ V) :
    Lop (-1) 1 (fun x => exp (q * ℓ x)) z = q * exp ((q - 2) * ℓ z) * hq q f z := by
  sorry

/-- Swapping the variables changes the sign of `h_q`. -/
theorem hq_swap {q : ℝ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z.swap) :
    hq q (fun x => f x.swap) z = -hq q f z.swap := by
  sorry

/-- Dilations: `h_q(f_r)(z) = r · (h_q f)(r z)`. -/
theorem hq_dilation {q : ℝ} {f : ℂ × ℂ → ℂ} {r : ℝ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f (r • z)) :
    hq q (fun x => f (r • x)) z = r * hq q f (r • z) := by
  sorry

end RudinDiag
```
<!-- /lean-source -->
