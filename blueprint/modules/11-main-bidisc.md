# 11 — Theorem 1.1

**Lean module:** `RudinDiag.MainBidisc`.

**Source:** Theorem 1.1 and its proof at the end of §2; the paragraph after Theorem 2.2
(extremal nonvanishing iff $a$ univalent; area $\pi\|a'\|^2_{A^2}$).

**Depends on:** `Defect` (`step_le`, `defect_lower_bound`), `Rigidity` (`rigidity`),
`Operators` (`hq_dilation`, `analyticOnNhd_hq`), `RudinPolydisc` (`rudin_bidisc_eq_iff`,
`hardyNormPow₂_divDiff₂`), `DividedDifference` (`analyticOnNhd_divDiff₂`),
`Basic.HardyBergman` (`bergmanNormPow_le_liminf`, `tendsto_bergman_dilation`,
`lintegral_le_hardyNormPow₂`, `eqOn_zero_of_hardyNormPow₂_eq_zero`), `Basic.HolLog`,
`Basic.Area`, `GreenDisc` (`greenFn_neg`).
**Used by:** `Polydisc` (the case $d=2$ and the first restriction step), `Applications`.

## 1. Statements

| Lean | Statement |
| --- | --- |
| `diag_bergman_le_hardy` | **(eq:mainbound)** for all $2\le p$ |
| `ne_zero_of_diag_bergman_eq_hardy` | extremals ($p>2$, $f\not\equiv0$) are zero-free |
| `diag_bergman_eq_hardy_iff` | **equality cases** for $p>2$ |
| `exists_log_divDiff₂` | for univalent $a$, $a[z_1,z_2]$ has a holomorphic logarithm (so the branch clause in the equality statement is automatic) |

*Formulation of "$f=(a[z_1,z_2])^{2/p}$".* We say: there is $\ell$ holomorphic on $\mathbb D^2$ with
$e^{\ell}=a[z_1,z_2]$ and $f=e^{(2/p)\ell}$, i.e. $f$ is a holomorphic branch of $(a[z])^{2/p}$. All branches
differ by unimodular constants $e^{2\pi i k\cdot2/p}$, and constants can be absorbed in $a$; by
`exists_log_divDiff₂` a branch exists for every univalent $a$.

## 2. Proof of the inequality

Let $2\le p$, $f$ holomorphic on $\mathbb D^2$, $0<r<1$. The dilation $g=f_r=f(r\,\cdot)$ is holomorphic on the
polydisc of radius $1/r>1$. By `step_le` ($k=2$) and Tonelli,
$\int_{\mathbb D}|f(rw,rw)|^pd\mu\le\int_{\mathbb T^2}|f(r\zeta)|^pdm_2\le\|f\|^p_{H^p}$. The function $Df$ is
continuous on $\mathbb D$, so Fatou (`bergmanNormPow_le_liminf`) gives
$\|Df\|^p_{A^p}\le\liminf_{r\to1}\int|Df(rw)|^pd\mu\le\|f\|^p_{H^p}$.

## 3. Extremals have no zeros

Let $p>2$, $q=p/2>1$, $\|f\|_{H^p}<\infty$, $\|Df\|_{A^p}=\|f\|_{H^p}$, $f\not\equiv0$.

1. By `defect_lower_bound` for $g=f_r$:
   $\int|Df_r|^pd\mu+\Theta_r\le\int_{\mathbb T^2}|f_r|^p\le\|f\|^p_{H^p}$, with
   $\Theta_r=2q^2\iint(-G)\Phi_{f_r}\,d\mu\,d\mu$.
2. By `tendsto_bergman_dilation`, $\int|Df_r|^pd\mu\to\|Df\|^p=\|f\|^p<\infty$, hence $\Theta_r\to0$.
3. By `hq_dilation`, $\Phi_{f_r}(z)=r^2|f(rz)|^{2q-4}|h_qf(rz)|^2\mathbf 1_{\{f(rz)\ne0\}}$. If $f(z)\ne0$ then
   $\Phi_{f_r}(z)\to\Phi_f(z)$ as $r\to1^-$ (continuity; $f(rz)\ne0$ eventually); if $f(z)=0$ then
   $\Phi_f(z)=0$. Fatou: $\iint\mathrm{ofReal}(2q^2(-G)\Phi_f)\le\liminf\Theta_r=0$.
4. Hence $(-G)\Phi_f=0$ $(\mu\otimes\mu)$-a.e.; since $-G>0$ off the diagonal (`greenFn_neg`) and the
   diagonal is $\mu\otimes\mu$-null, $\Phi_f=0$ a.e. On the open set $V=\mathbb D^2\cap\{f\ne0\}$ the function
   $\Phi_f=|f|^{2q-4}|h_qf|^2$ is continuous, and $\mu\otimes\mu$ charges every nonempty open subset of
   $\mathbb D^2$; so $h_qf=0$ on $V$.
5. $V\neq\emptyset$; by the identity theorem (`analyticOnNhd_hq`, $\mathbb D^2$ connected) $h_qf\equiv0$ on $\mathbb D^2$.
6. $Df\not\equiv0$: otherwise $\|f\|^p_{H^p}=\|Df\|^p_{A^p}=0$ and $f\equiv0$
   (`eqOn_zero_of_hardyNormPow₂_eq_zero`).
7. `rigidity` with $q>1$: $f$ has no zeros in $\mathbb D^2$.

This is the paper's argument with the branches $F_r$ of $f_r^{p/2}$ replaced by $h_q$ (module 04, §5;
module 07, §6).

## 4. Proof of the equality cases

($\Rightarrow$) Let $f\not\equiv0$. By §3 and `exists_analytic_log` (the bidisc is convex) there is $\lambda$
holomorphic with $e^\lambda=f$. Put $F=e^{q\lambda}$: holomorphic, $|F|^2=|f|^p$ on $\mathbb D^2$. Hence
$\|F\|^2_{H^2}=\|f\|^p_{H^p}<\infty$ and $\|DF\|^2_{A^2}=\|Df\|^p_{A^p}=\|F\|^2_{H^2}$, and `rudin_bidisc_eq_iff` gives
$a$ holomorphic on $\mathbb D$ with $a'\in A^2$ and $F=a[z_1,z_2]$ on $\mathbb D^2$. Since $F$ has no zeros,
$a$ is univalent (`injOn_of_divDiff₂_ne_zero`), and `volume_image_eq` gives
$\operatorname{area}(a(\mathbb D))=\pi\|a'\|^2_{A^2}<\infty$. With $\ell=q\lambda$: $e^\ell=F=a[z_1,z_2]$ and
$f=e^\lambda=e^{(2/p)\ell}$.

($\Leftarrow$) If $f\equiv0$ both sides vanish. Otherwise $F:=a[z_1,z_2]=e^\ell$ on $\mathbb D^2$,
$\|a'\|^2_{A^2}=\operatorname{area}(a(\mathbb D))/\pi<\infty$, $F$ is holomorphic (`analyticOnNhd_divDiff₂`) and
$\|F\|^2_{H^2}=\|a'\|^2_{A^2}<\infty$ (`hardyNormPow₂_divDiff₂`); `rudin_bidisc_eq_iff` gives
$\|DF\|_{A^2}=\|F\|_{H^2}$. Finally $|f|^p=|e^{(2/p)\ell}|^p=e^{2\Re\ell}=|F|^2$ on $\mathbb D^2$, so the norms of
$f$ coincide with those of $F$.

`exists_log_divDiff₂`: `analyticOnNhd_divDiff₂`, `divDiff₂_ne_zero_of_injOn`, `exists_analytic_log`.

## 5. Remarks for the source

* The inequality is proved for $2\le p$ by the same argument (the paper states Theorem 1.1 for
  $2<p$ and treats $p=2$ separately as Theorem 2.2).
* "Equality in (eq:mainbound) holds if and only if
  $\lim_{r\to1^-}\lim_{\varepsilon\to0^+}\int G\,\mathcal Q(|f_r|^2+\varepsilon)^{p/2}=0$": only the forward implication is used,
  and it needs $\int_{\mathbb T^2}|f_r|^p\le\|f\|^p$ (trivial from the definition as a supremum) together with
  $\int|Df_r|^p\to\|Df\|^p$ (which the paper leaves implicit; here `tendsto_bergman_dilation`).
* "Since $G<0$ almost everywhere, $\mathcal L(f^{p/2})=0$ almost everywhere, and hence everywhere, in the open set
  $\{f\ne0\}$": the passage from "a.e." to "everywhere" uses that $\mu\otimes\mu$ has full support on $\mathbb D^2$.
* "$\|Df\|_{A^p}=\|f\|_{H^p}\ne0$": this uses $\|f\|_{H^p}=0\Rightarrow f\equiv0$ (module 01, §3.10).

## 6. Revisions after review (reviews/blueprint-review-10-12-main.md)

* §3 step 4: work on the open set `V \ Δ` (nonempty when `V` is, `−G > 0` there) and use
  `diskMeasure_prod_pos_of_isOpen`; the null diagonal is not needed.
* `ne_zero_of_diag_bergman_eq_hardy` was found correct in all steps.

## Exact Lean declarations

<!-- lean-source: RudinDiag/MainBidisc.lean -->
```lean
/-
Copyright (c) 2026 Joaquim Ortega. All rights reserved.
No project-wide license has been specified.
Authors: Joaquim Ortega
-/
module

public import RudinDiag.Defect
public import RudinDiag.Rigidity
public import RudinDiag.RudinPolydisc
public import RudinDiag.Basic.HardyBergman
public import RudinDiag.Basic.HolLog
public import RudinDiag.Basic.Area

/-!
# Theorem 1.1: contractivity of `D : H^p(𝔻²) → A^p(𝔻)` for `p ≥ 2`, and its extremals

Blueprint: `blueprint/modules/11-main-bidisc.md`.

## Proof outline

* The inequality: `step_le` (`k = 2`) for the dilations `f_r = f(r ·)`, the splitting of `m₂`,
  and Fatou's lemma in `r` (`bergmanNormPow_le_liminf`).
* Extremals have no zeros: `defect_lower_bound` for `f_r` and `tendsto_bergman_dilation` show
  that the defect integrals `Θ_r` tend to `0`; Fatou's lemma in `r` (with `hq_dilation`) gives
  `∬ (-G) Φ_f = 0`; the full support of `μ ⊗ μ` and the continuity of the integrand off the
  diagonal on `{f ≠ 0}` give `h_q f = 0` on a nonempty open set, hence everywhere (identity
  theorem), and `rigidity` concludes.
* Equality cases: a logarithm `L` of the zero-free extremal, `F = exp(qL)` with `|F|² = |f|^p`,
  and the equality cases of Rudin's Theorem 2.2 (`rudin_bidisc_eq_iff`).
-/

public noncomputable section

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace RudinDiag

/-! ### Elementary facts about the bidisc and dilations -/

private lemma mk_mem_bidisc {a b : ℂ} (ha : a ∈ unitDisc) (hb : b ∈ unitDisc) :
    (a, b) ∈ bidisc := by
  simp only [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff] at ha hb ⊢
  exact ⟨ha, hb⟩

private lemma fst_mem_unitDisc {z : ℂ × ℂ} (hz : z ∈ bidisc) : z.1 ∈ unitDisc := by
  rw [mem_ball_zero_iff] at hz ⊢
  exact (norm_fst_le z).trans_lt hz

private lemma snd_mem_unitDisc {z : ℂ × ℂ} (hz : z ∈ bidisc) : z.2 ∈ unitDisc := by
  rw [mem_ball_zero_iff] at hz ⊢
  exact (norm_snd_le z).trans_lt hz

private lemma norm_real_smul {r : ℝ} (hr : 0 < r) (z : ℂ × ℂ) : ‖r • z‖ = r * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]

/-- Dilations by `r ∈ (0,1)` map the ball of radius `r⁻¹` into the bidisc. -/
private lemma smul_mem_bidisc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : ℂ × ℂ}
    (hz : ‖z‖ < r⁻¹) : r • z ∈ bidisc := by
  rw [mem_ball_zero_iff, norm_real_smul hr.1]
  calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hr.1
    _ = 1 := mul_inv_cancel₀ hr.1.ne'

private lemma smul_mem_bidisc_of_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : ℂ × ℂ}
    (hz : ‖z‖ ≤ 1) : r • z ∈ bidisc :=
  smul_mem_bidisc hr (hz.trans_lt ((one_lt_inv₀ hr.1).2 hr.2))

/-- The dilation `f_r = f(r ·)` is holomorphic on the ball of radius `r⁻¹ > 1`. -/
private lemma analyticOnNhd_dilation {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : AnalyticOnNhd ℂ (fun z => f (r • z)) (ball 0 r⁻¹) := by
  intro z hz
  have hlin : AnalyticAt ℂ (fun x : ℂ × ℂ => r • x) z := by
    simp_rw [← Complex.coe_smul]
    exact analyticAt_const.fun_smul analyticAt_id
  exact (hf _ (smul_mem_bidisc hr (mem_ball_zero_iff.1 hz))).comp hlin

private lemma exists_dilation {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ R > 1, AnalyticOnNhd ℂ (fun z => f (r • z)) (ball 0 R) :=
  ⟨r⁻¹, (one_lt_inv₀ hr.1).2 hr.2, analyticOnNhd_dilation hf hr⟩

/-- The diagonal of the dilation is the dilation of the diagonal. -/
private lemma dilation_diag (f : ℂ × ℂ → ℂ) (r : ℝ) (w : ℂ) :
    f (r • (w, w)) = diag₂ f (r * w) := by
  simp only [Prod.smul_mk, Complex.real_smul, diag₂]

private lemma aemeasurable_dilation_torus {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℝ) :
    AEMeasurable (fun z => ‖f (r • z)‖ₑ ^ p) torusMeasure₂ := by
  refine aemeasurable_torusMeasure₂_of_continuousOn isOpen_ball (fun z h₁ h₂ => ?_)
    ((ENNReal.continuous_rpow_const.comp continuous_eNorm).comp_continuousOn
      (analyticOnNhd_dilation hf hr).continuousOn)
  rw [mem_ball_zero_iff, Prod.norm_def, h₁, h₂, max_self]
  exact (one_lt_inv₀ hr.1).2 hr.2

/-! ### Measure-theoretic facts about `μ ⊗ μ` -/

/-- `μ ⊗ μ` is concentrated on the bidisc. -/
private lemma ae_diskMeasure_prod_mem : ∀ᵐ z ∂(diskMeasure.prod diskMeasure), z ∈ bidisc := by
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := diskMeasure)
    (ν := diskMeasure)).ae ae_diskMeasure_mem
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := diskMeasure)
    (ν := diskMeasure)).ae ae_diskMeasure_mem
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  exact mk_mem_bidisc hz₁ hz₂

private lemma aemeasurable_of_continuousOn_bidisc {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℂ × ℂ → X} (hφ : ContinuousOn φ bidisc) :
    AEMeasurable φ (diskMeasure.prod diskMeasure) := by
  have h := hφ.aemeasurable (μ := diskMeasure.prod diskMeasure) measurableSet_ball
  rwa [Measure.restrict_eq_self_of_ae_mem ae_diskMeasure_prod_mem] at h

private lemma measurable_greenFn : Measurable fun z : ℂ × ℂ => greenFn z.1 z.2 := by
  unfold greenFn
  fun_prop

/-! ### Norms of `0` and transfer of norms between `|F|^a` and `|f|^b` -/

private lemma bergmanNormPow_zero {k : ℕ} {p : ℝ} (hp : 0 < p) :
    bergmanNormPow k p (fun _ => 0) = 0 := by
  simp [bergmanNormPow, ENNReal.zero_rpow_of_pos hp]

private lemma hardyNormPow₂_zero {p : ℝ} (hp : 0 < p) : hardyNormPow₂ p (fun _ => 0) = 0 := by
  simp [hardyNormPow₂, ENNReal.zero_rpow_of_pos hp]

/-- If `|F|^a = |f|^b` on the bidisc, the Hardy norms agree. -/
private lemma hardyNormPow₂_eq_of_enorm_rpow_eq {a b : ℝ} {F f : ℂ × ℂ → ℂ}
    (h : ∀ z ∈ bidisc, ‖F z‖ₑ ^ a = ‖f z‖ₑ ^ b) : hardyNormPow₂ a F = hardyNormPow₂ b f := by
  unfold hardyNormPow₂
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [ae_torusMeasure₂_norm_eq_one] with z hz
  refine h _ (smul_mem_bidisc_of_le hr ?_)
  rw [Prod.norm_def, hz.1, hz.2, max_self]

/-- If `|F|^a = |f|^b` on the bidisc, the Bergman norms of the diagonals agree. -/
private lemma bergmanNormPow_diag₂_eq_of_enorm_rpow_eq {a b : ℝ} {F f : ℂ × ℂ → ℂ}
    (h : ∀ z ∈ bidisc, ‖F z‖ₑ ^ a = ‖f z‖ₑ ^ b) :
    bergmanNormPow 2 a (diag₂ F) = bergmanNormPow 2 b (diag₂ f) := by
  unfold bergmanNormPow
  refine lintegral_congr_ae ?_
  filter_upwards [ae_weightedDiskMeasure_mem] with w hw
  exact h (w, w) (mk_mem_bidisc hw hw)

private lemma enorm_exp_rpow (w : ℂ) (s : ℝ) :
    ‖exp w‖ₑ ^ s = ENNReal.ofReal (Real.exp (w.re * s)) := by
  rw [← ofReal_norm, Complex.norm_exp, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul]

/-! ### Theorem 1.1: the inequality -/

/-- **Theorem 1.1**, inequality `(eq:mainbound)`; valid for all `2 ≤ p` (the case `p = 2` is
Rudin's Theorem 2.2). -/
theorem diag_bergman_le_hardy {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) :
    bergmanNormPow 2 p (diag₂ f) ≤ hardyNormPow₂ p f := by
  refine (bergmanNormPow_le_liminf (analyticOnNhd_diag₂ hf).continuousOn
    (by linarith)).trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  calc ∫⁻ w, ‖diag₂ f (r * w)‖ₑ ^ p ∂weightedDiskMeasure 2
      = ∫⁻ w, ‖(fun z => f (r • z)) (w, w)‖ₑ ^ p ∂weightedDiskMeasure 2 := by
        simp only [dilation_diag]
    _ ≤ ∫⁻ ζ, ∫⁻ w, ‖(fun z => f (r • z)) (w, ζ)‖ₑ ^ p ∂chainMeasure (2 - 1)
          ∂circleMeasure :=
          step_le (k := 2) (g := fun z => f (r • z)) le_rfl hp (exists_dilation hf hr)
    _ = ∫⁻ z, ‖f (r • z)‖ₑ ^ p ∂torusMeasure₂ := by
        rw [show (2 : ℕ) - 1 = 1 from rfl, chainMeasure_one,
          lintegral_torusMeasure₂ (aemeasurable_dilation_torus hf hr p)]
    _ ≤ hardyNormPow₂ p f := lintegral_le_hardyNormPow₂ f hr

/-! ### Extremals: the defect tends to zero -/

/-- The integrand of the defect term of `defect_lower_bound`. -/
private def defectIntegrand (p : ℝ) (g : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) * defectDensity (p / 2) g z)

private lemma aemeasurable_defectIntegrand (p : ℝ) {g : ℂ × ℂ → ℂ}
    (hg : ContinuousOn g bidisc) (hhg : ContinuousOn (hq (p / 2) g) bidisc) :
    AEMeasurable (defectIntegrand p g) (diskMeasure.prod diskMeasure) := by
  set Ψ : ℂ × ℂ → ℝ := fun w =>
    if w.1 = 0 then 0 else ‖w.1‖ ^ (2 * (p / 2) - 4) * ‖w.2‖ ^ 2
  have hΨ : Measurable Ψ :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
      (by fun_prop)
  have hgh : AEMeasurable (fun z => (g z, hq (p / 2) g z)) (diskMeasure.prod diskMeasure) :=
    aemeasurable_of_continuousOn_bidisc (hg.prodMk hhg)
  have : defectIntegrand p g = fun z =>
      ENNReal.ofReal (2 * (p / 2) ^ 2 * (-greenFn z.1 z.2) * Ψ (g z, hq (p / 2) g z)) := rfl
  rw [this]
  exact ENNReal.measurable_ofReal.comp_aemeasurable
    ((measurable_const.mul measurable_greenFn.neg).aemeasurable.mul (hΨ.comp_aemeasurable hgh))

/-- The defect integrals `Θ_r` of the dilations of an extremal tend to `0` as `r → 1⁻`. -/
private lemma tendsto_defect_zero {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤)
    (heq : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f) :
    Tendsto (fun r : ℝ => ∫⁻ z, defectIntegrand p (fun x => f (r • x)) z
      ∂(diskMeasure.prod diskMeasure)) (𝓝[<] 1) (𝓝 0) := by
  set H := hardyNormPow₂ p f
  set B : ℝ → ℝ≥0∞ := fun r => ∫⁻ w, ‖diag₂ f (r * w)‖ₑ ^ p ∂weightedDiskMeasure 2
  have hB : Tendsto B (𝓝[<] 1) (𝓝 H) := heq ▸
    tendsto_bergman_dilation le_rfl (analyticOnNhd_diag₂ hf).continuousOn (by linarith)
  have hsub : Tendsto (fun r => H - B r) (𝓝[<] 1) (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hB (Or.inl hHp.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have key := (defect_lower_bound hp (exists_dilation hf hr)).trans
    (lintegral_le_hardyNormPow₂ f hr)
  have hBr : ∫⁻ w, ‖(fun x => f (r • x)) (w, w)‖ₑ ^ p ∂diskMeasure = B r := by
    simp only [B, dilation_diag, weightedDiskMeasure_two]
  rw [hBr] at key
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hHp.ne (le_self_add.trans key)) key

/-- Pointwise convergence of the defect integrands at a point where `f ≠ 0`. -/
private lemma tendsto_defectIntegrand {p : ℝ} {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    {z : ℂ × ℂ} (hz : z ∈ bidisc) (h0 : f z ≠ 0) :
    Tendsto (fun r : ℝ => defectIntegrand p (fun x => f (r • x)) z) (𝓝[<] 1)
      (𝓝 (defectIntegrand p f z)) := by
  set q := p / 2
  set ψ : ℝ → ℝ := fun r => ‖f (r • z)‖ ^ (2 * q - 4) * ‖(r : ℂ) * hq q f (r • z)‖ ^ 2
  have hsm : ContinuousAt (fun r : ℝ => r • z) 1 :=
    (continuous_id.smul continuous_const).continuousAt
  have hf1 : ContinuousAt (fun r : ℝ => f (r • z)) 1 := by
    refine ContinuousAt.comp (g := f) ?_ hsm
    rw [one_smul]
    exact (hf z hz).continuousAt
  have hh1 : ContinuousAt (fun r : ℝ => hq q f (r • z)) 1 := by
    refine ContinuousAt.comp (g := hq q f) ?_ hsm
    rw [one_smul]
    exact (analyticOnNhd_hq isOpen_ball hf z hz).continuousAt
  have hψ : ContinuousAt ψ 1 :=
    (hf1.norm.rpow_const (Or.inl (by simpa using h0))).mul
      ((continuous_ofReal.continuousAt.mul hh1).norm.pow 2)
  have hψ1 : ψ 1 = defectDensity q f z := by
    simp [ψ, defectDensity, h0]
  have hlim : Tendsto (fun r => ENNReal.ofReal (2 * q ^ 2 * (-greenFn z.1 z.2) * ψ r))
      (𝓝[<] 1) (𝓝 (defectIntegrand p f z)) := by
    have hc : ContinuousAt (fun r => ENNReal.ofReal (2 * q ^ 2 * (-greenFn z.1 z.2) * ψ r)) 1 :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hψ)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [hψ1] at this
  refine hlim.congr' ?_
  have hne : ∀ᶠ r in 𝓝[<] (1 : ℝ), f (r • z) ≠ 0 :=
    (hf1.eventually_ne (by simpa using h0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, Ioo_mem_nhdsLT zero_lt_one] with r hr0 hr
  have hrz : r • z ∈ bidisc := smul_mem_bidisc_of_le hr (mem_ball_zero_iff.1 hz).le
  simp only [defectIntegrand, defectDensity, ite_eq_right hr0, hq_dilation (hf _ hrz), ψ, q]

/-- For an extremal, the defect integral of `f` itself vanishes (Fatou's lemma in `r`). -/
private lemma lintegral_defectIntegrand_eq_zero {p : ℝ} (hp : 2 ≤ p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤)
    (heq : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f) :
    ∫⁻ z, defectIntegrand p f z ∂(diskMeasure.prod diskMeasure) = 0 := by
  set ν := diskMeasure.prod diskMeasure
  set F : ℝ → ℂ × ℂ → ℝ≥0∞ := fun r =>
    if r ∈ Ioo (0 : ℝ) 1 then defectIntegrand p (fun x => f (r • x)) else 0
  have hFr : ∀ᶠ r in 𝓝[<] (1 : ℝ), F r = defectIntegrand p (fun x => f (r • x)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    simp only [F, ite_eq_left hr]
  have hmeas : ∀ r, AEMeasurable (F r) ν := by
    intro r
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · simp only [F, ite_eq_left hr]
      have hg := (analyticOnNhd_dilation hf hr).mono
        (ball_subset_ball ((one_lt_inv₀ hr.1).2 hr.2).le)
      exact aemeasurable_defectIntegrand p hg.continuousOn
        (analyticOnNhd_hq isOpen_ball hg).continuousOn
    · simp only [F, ite_eq_right hr]
      exact aemeasurable_const
  have hpt : ∀ᵐ z ∂ν, defectIntegrand p f z ≤ liminf (fun r => F r z) (𝓝[<] 1) := by
    filter_upwards [ae_diskMeasure_prod_mem] with z hz
    by_cases h0 : f z = 0
    · simp [defectIntegrand, defectDensity, h0]
    · refine ((tendsto_defectIntegrand hf hz h0).congr' ?_).liminf_eq.ge
      filter_upwards [hFr] with r hr
      rw [hr]
  have hint : liminf (fun r => ∫⁻ z, F r z ∂ν) (𝓝[<] 1) = 0 := by
    refine ((tendsto_defect_zero hp hf hHp heq).congr' ?_).liminf_eq
    filter_upwards [hFr] with r hr
    rw [hr]
  refine le_antisymm ?_ zero_le
  calc ∫⁻ z, defectIntegrand p f z ∂ν ≤ ∫⁻ z, liminf (fun r => F r z) (𝓝[<] 1) ∂ν :=
        lintegral_mono_ae hpt
    _ ≤ liminf (fun r => ∫⁻ z, F r z ∂ν) (𝓝[<] 1) := lintegral_liminf_le' hmeas
    _ = 0 := hint

/-! ### Extremals: `h_q f ≡ 0` -/

private lemma one_sub_mul_conj_ne_zero {a b : ℂ} (ha : a ∈ unitDisc) (hb : b ∈ unitDisc) :
    1 - a * conj b ≠ 0 := by
  rw [mem_ball_zero_iff] at ha hb
  intro h
  have h1 : ‖a * conj b‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- The Green function is continuous off the diagonal of the bidisc. -/
private lemma continuousAt_greenFn {z : ℂ × ℂ} (hz : z ∈ bidisc) (hne : z.1 ≠ z.2) :
    ContinuousAt (fun x : ℂ × ℂ => greenFn x.1 x.2) z := by
  have hden := one_sub_mul_conj_ne_zero (fst_mem_unitDisc hz) (snd_mem_unitDisc hz)
  unfold greenFn
  refine ContinuousAt.log ?_ ?_
  · exact ((continuous_fst.sub continuous_snd).continuousAt.div
      (continuous_const.sub (continuous_fst.mul
        (continuous_conj.comp continuous_snd))).continuousAt hden).norm
  · exact norm_ne_zero_iff.2 (div_ne_zero (sub_ne_zero.2 hne) hden)

/-- If the defect integral of `f` vanishes, `h_q f = 0` at every point of the bidisc off the
diagonal where `f ≠ 0` (full support of `μ ⊗ μ`). -/
private lemma hq_eq_zero_of_defect {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc)
    (hI : ∫⁻ z, defectIntegrand p f z ∂(diskMeasure.prod diskMeasure) = 0) {z₀ : ℂ × ℂ}
    (hz₀ : z₀ ∈ bidisc) (hf0 : f z₀ ≠ 0) (hΔ : z₀.1 ≠ z₀.2) : hq (p / 2) f z₀ = 0 := by
  by_contra hh
  set q := p / 2
  set φ : ℂ × ℂ → ℝ := fun z =>
    2 * q ^ 2 * (-greenFn z.1 z.2) * (‖f z‖ ^ (2 * q - 4) * ‖hq q f z‖ ^ 2)
  have hφ : ContinuousAt φ z₀ :=
    (continuousAt_const.mul (continuousAt_greenFn hz₀ hΔ).neg).mul
      (((hf z₀ hz₀).continuousAt.norm.rpow_const (Or.inl (norm_ne_zero_iff.2 hf0))).mul
        ((analyticOnNhd_hq isOpen_ball hf z₀ hz₀).continuousAt.norm.pow 2))
  have hφ0 : 0 < φ z₀ := by
    have hG := greenFn_neg (fst_mem_unitDisc hz₀) (snd_mem_unitDisc hz₀) hΔ
    have hq0 : 0 < q := by simp only [q]; linarith
    exact mul_pos (mul_pos (by positivity) (neg_pos.2 hG))
      (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hf0) _) (pow_pos (norm_pos_iff.2 hh) 2))
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ bidisc ∧ f z ≠ 0 ∧ φ z₀ / 2 < φ z := by
    filter_upwards [isOpen_ball.mem_nhds hz₀, (hf z₀ hz₀).continuousAt.eventually_ne hf0,
      hφ.eventually (lt_mem_nhds (half_lt_self hφ0))] with z h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨U, hUp, hUo, hz₀U⟩ := _root_.eventually_nhds_iff.1 hev
  have hpos : 0 < (diskMeasure.prod diskMeasure) U :=
    diskMeasure_prod_pos_of_isOpen hUo (fun z hz => (hUp z hz).1) ⟨z₀, hz₀U⟩
  have hle : U.indicator (fun _ => ENNReal.ofReal (φ z₀ / 2)) ≤ defectIntegrand p f := by
    intro z
    by_cases hzU : z ∈ U
    · obtain ⟨-, hfz, hφz⟩ := hUp z hzU
      rw [indicator_of_mem hzU]
      simp only [defectIntegrand, defectDensity, ite_eq_right hfz]
      exact ENNReal.ofReal_le_ofReal hφz.le
    · rw [indicator_of_notMem hzU]
      exact zero_le
  have := lintegral_mono (μ := diskMeasure.prod diskMeasure) hle
  rw [lintegral_indicator_const hUo.measurableSet, hI, nonpos_iff_eq_zero, mul_eq_zero] at this
  rcases this with h | h
  · exact (ENNReal.ofReal_pos.2 (half_pos hφ0)).ne' h
  · exact hpos.ne' h

/-- A function that is not identically zero on the bidisc is nonzero at some point off the
diagonal. -/
private lemma exists_ne_zero_offDiag {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f bidisc)
    (hne : ¬ EqOn f 0 bidisc) : ∃ z ∈ bidisc, f z ≠ 0 ∧ z.1 ≠ z.2 := by
  simp only [EqOn, Pi.zero_apply, not_forall] at hne
  obtain ⟨z, hz, hfz⟩ := hne
  have hW : ∀ᶠ x in 𝓝 z, x ∈ bidisc ∧ f x ≠ 0 :=
    Filter.Eventually.and (f := 𝓝 z) (isOpen_ball.mem_nhds hz)
      ((hf z hz).continuousAt.eventually_ne hfz)
  have hcont : Tendsto (fun t : ℂ => z + (t, 0)) (𝓝 0) (𝓝 z) :=
    (by fun_prop : Continuous fun t : ℂ => z + (t, 0)).tendsto' 0 z (by simp)
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht₃⟩ :=
    (((hcont.eventually hW).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {t : ℂ | t ≠ 0} ∈ 𝓝[≠] (0 : ℂ))).exists
  by_cases hΔ : z.1 = z.2
  · refine ⟨z + (t, 0), ht₁, ht₂, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, add_zero, hΔ]
    exact fun h => ht₃ (by simpa using h)
  · exact ⟨z, hz, hfz, hΔ⟩

/-- For an extremal with `p > 2`, the analytic function `h_q f` vanishes on the bidisc. -/
private lemma hq_eq_zero_of_extremal {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤)
    (heq : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f) (hne : ¬ EqOn f 0 bidisc) :
    ∀ z ∈ bidisc, hq (p / 2) f z = 0 := by
  have hI := lintegral_defectIntegrand_eq_zero hp.le hf hHp heq
  obtain ⟨z₀, hz₀, hfz₀, hΔ⟩ := exists_ne_zero_offDiag hf hne
  have hev : hq (p / 2) f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀, (hf z₀ hz₀).continuousAt.eventually_ne hfz₀,
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hΔ] with z h₁ h₂ h₃
    exact hq_eq_zero_of_defect hp hf hI h₁ h₂ h₃
  intro z hz
  exact (analyticOnNhd_hq isOpen_ball hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 1).isPreconnected hz₀ hev hz

/-! ### Theorem 1.1: extremals -/

/-- Extremals for `p > 2` have no zeros in the bidisc. -/
theorem ne_zero_of_diag_bergman_eq_hardy {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤)
    (heq : bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f) (hne : ¬ EqOn f 0 bidisc) :
    ∀ z ∈ bidisc, f z ≠ 0 := by
  rcases rigidity (by linarith) hf (hq_eq_zero_of_extremal hp hf hHp heq hne) with hD | hnz
  · refine absurd ?_ hne
    refine eqOn_zero_of_hardyNormPow₂_eq_zero hf (by linarith) ?_
    rw [← heq, bergmanNormPow_congr (g₁ := diag₂ f) (g₂ := fun _ => 0) fun w hw => hD w hw,
      bergmanNormPow_zero (by linarith)]
  · exact hnz

/-- **Theorem 1.1**, equality cases (`2 < p`): for `f ∈ H^p(𝔻²)`, equality holds iff `f ≡ 0`
or `f` is an analytic branch of `(a[z₁,z₂])^{2/p}` with `a` univalent on `𝔻` and `a(𝔻)` of
finite area. -/
theorem diag_bergman_eq_hardy_iff {p : ℝ} (hp : 2 < p) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f bidisc) (hHp : hardyNormPow₂ p f < ⊤) :
    bergmanNormPow 2 p (diag₂ f) = hardyNormPow₂ p f ↔
      EqOn f 0 bidisc ∨
        ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a unitDisc ∧ InjOn a unitDisc ∧
          volume (a '' unitDisc) < ⊤ ∧
          ∃ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ bidisc ∧
            (∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a z) ∧
            ∀ z ∈ bidisc, f z = exp (((2 / p : ℝ) : ℂ) * ℓ z) := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro heq
    by_cases h0 : EqOn f 0 bidisc
    · exact Or.inl h0
    right
    obtain ⟨L, hL, hexp⟩ := exists_analytic_log isOpen_ball (convex_ball 0 1) hf
      (ne_zero_of_diag_bergman_eq_hardy hp hf hHp heq h0)
    set c : ℂ := ((p / 2 : ℝ) : ℂ)
    set F : ℂ × ℂ → ℂ := fun z => exp (c * L z)
    have hF : AnalyticOnNhd ℂ F bidisc := fun z hz => (analyticAt_const.mul (hL z hz)).cexp
    have hnorm : ∀ z ∈ bidisc, ‖F z‖ₑ ^ (2 : ℝ) = ‖f z‖ₑ ^ p := by
      intro z hz
      rw [← hexp z hz, enorm_exp_rpow, enorm_exp_rpow, re_ofReal_mul]
      ring_nf
    have hH := hardyNormPow₂_eq_of_enorm_rpow_eq hnorm
    have hB := bergmanNormPow_diag₂_eq_of_enorm_rpow_eq hnorm
    obtain ⟨a, ha, ha', hFa⟩ := (rudin_bidisc_eq_iff hF (hH ▸ hHp)).1 (by rw [hB, hH, heq])
    have hinj : InjOn a unitDisc :=
      injOn_of_divDiff₂_ne_zero fun z hz => (hFa hz).symm ▸ exp_ne_zero _
    refine ⟨a, ha, hinj, ?_, fun z => c * L z, fun z hz => analyticAt_const.mul (hL z hz),
      fun z hz => hFa hz, fun z hz => ?_⟩
    · rw [volume_image_eq ha hinj]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha'
    · rw [← hexp z hz, ← mul_assoc, ← ofReal_mul, show 2 / p * (p / 2) = 1 by field_simp,
        ofReal_one, one_mul]
  · rintro (h0 | ⟨a, ha, -, -, ℓ, -, hexp, hfℓ⟩)
    · rw [bergmanNormPow_congr (g₁ := diag₂ f) (g₂ := fun _ => 0)
        fun w hw => h0 (mk_mem_bidisc hw hw),
        hardyNormPow₂_congr (g := fun _ => 0) h0, bergmanNormPow_zero hp0, hardyNormPow₂_zero hp0]
    · have hnorm : ∀ z ∈ bidisc, ‖divDiff₂ a z‖ₑ ^ (2 : ℝ) = ‖f z‖ₑ ^ p := by
        intro z hz
        rw [← hexp z hz, hfℓ z hz, enorm_exp_rpow, enorm_exp_rpow, re_ofReal_mul]
        congr 2
        field_simp
      have hH := hardyNormPow₂_eq_of_enorm_rpow_eq hnorm
      have hB := bergmanNormPow_diag₂_eq_of_enorm_rpow_eq hnorm
      have hH2 : hardyNormPow₂ 2 (divDiff₂ a) < ⊤ := hH ▸ hHp
      have hda : bergmanNormPow 2 2 (deriv a) < ⊤ := hardyNormPow₂_divDiff₂ ha ▸ hH2
      rw [← hH, ← hB]
      exact (rudin_bidisc_eq_iff (analyticOnNhd_divDiff₂ ha) hH2).2 ⟨a, ha, hda, fun _ _ => rfl⟩

/-- The branch condition in Theorem 1.1 is automatic: for univalent `a`, `a[z₁,z₂]` has an
analytic logarithm on the bidisc. -/
theorem exists_log_divDiff₂ {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a unitDisc)
    (hinj : InjOn a unitDisc) :
    ∃ ℓ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ ℓ bidisc ∧ ∀ z ∈ bidisc, exp (ℓ z) = divDiff₂ a z :=
  exists_analytic_log isOpen_ball (convex_ball 0 1) (analyticOnNhd_divDiff₂ ha)
    fun _ hz => divDiff₂_ne_zero_of_injOn ha hinj hz

end RudinDiag
```
<!-- /lean-source -->
