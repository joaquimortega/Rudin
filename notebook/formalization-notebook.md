# Formalization notebook

Mistakes, gaps, clarifications and possible simplifications found in
the manuscript `rudinfinal.tex` (not in the repository; SHA-256 `0c1139e0…5f4`) while preparing and
implementing the Lean formalization. Line numbers refer to that file.

Each entry has a **type**:

* **Error**: a false statement or step.
* **Gap**: a step that needs an argument the paper does not give.
* **Clarification**: an imprecise or implicit point.
* **Simplification**: a shorter or more elementary route.
* **Formalization**: a choice forced by Lean/Mathlib that does not affect the mathematics.

The **resolution** says how the formalization handles the entry.

Every identity of the paper was checked before formalization:
* `scripts/checks/symbolic_identities.py` (exact, sympy) covers Lemma 2.3's coefficients and
  discriminant, `eq:Lkdef`, the $16\mathcal Q_k$ identity (also for symbolic $k$), the quadratic
  formula `eq:quadratic` at sample points, the rigidity identities, the $h_q$ antisymmetry,
  Lemma 3.3's Laplacian, Lemma 3.4's measure identity and `eq:binom`.
* `scripts/checks/numeric_green.py` (quadrature) covers Lemmas 2.1(a), 2.1(b), 3.3, 1.2 and 3.4
  on non-holomorphic polynomial test functions.
* `scripts/checks/numeric_khinchin_douglas.py` (quadrature) covers the identities behind the upper
  bound of Corollary 4.2 and the boundary form of Corollary 4.3 (Part IV).

No identity failed. **No error affecting the validity of the main results was found.**

---

## Part I — Blueprint stage (2026-10-11)

### N1. Lemma 2.3 holds for $p\ge2$ (l. 165–198) — Simplification
The proof only uses $q=p/2\ge1$: for $q=1$, $A_\varepsilon=1$, $B_\varepsilon=C_\varepsilon=0$. Hence the proof of the
inequality in Theorem 1.1 covers $p=2$ (Rudin's inequality) as well, and the same holds for
Theorem 3.2 and Lemma 3.5. The abstract already says "$2\le p<\infty$".
*Resolution:* `Qop_regPow_nonneg`, `diag_bergman_le_hardy` and `polydisc_bergman_le_hardy` are
stated for `2 ≤ p`.

### N2. `eq:Lkdef` involves negative powers of $z_1-z_2$ (l. 303–307) — Clarification
For $k\ge3$, $\mathcal L_ku=\partial_2((z_1-z_2)^{2-k}\partial_1((z_1-z_2)^{k-1}u))$ and the formula
$16\mathcal Q_ku=\Delta_2(|z_1-z_2|^{4-2k}\Delta_1(|z_1-z_2|^{2k-2}u))$ are meaningful only off the
diagonal. The same applies to the "fact" that $|z_1-z_2|^{4-2k}\Delta_1(|z_1-z_2|^{2k-2}u)$
equals $4(k-1)^2Du$ when $z_2=z_1$ (l. 318), which is a statement about a continuous extension.
The expanded form $\mathcal L_k=\delta\partial_1\partial_2-\partial_1+(k-1)\partial_2$ (which the paper also gives, l. 321) is regular.
The regular function $W_ku=4((k-1)^2u+(k-1)(\bar\delta\bar\partial_1u+\delta\partial_1u)+|\delta|^2\partial_1\bar\partial_1u)$ satisfies
$16\mathcal Q_ku=\Delta_2W_ku$ everywhere, for every $k$.
*Resolution:* `Lop`, `Wk` are the definitions; `Lop_weighted_eq_paper` and `Wk_eq_paper` prove
the paper's forms off the diagonal; `sixteen_Qop_eq_lap₂_Wk` and `Wk_diag` hold everywhere.

### N3. Details of Lemma 3.4 omitted (l. 310–318) — Gap
"We omit the details." The details are as follows (blueprint 06, §2). Fix $\zeta_2$. Lemma 3.3 gives
$\int u(\cdot,\zeta_2)\,d\mu_{k-1}=\frac1{4(k-1)^2}\int P(z_1,\zeta_2)W_ku(z_1,\zeta_2)\,d\mu_k(z_1)$, using the measure
identity. Integrate over $\zeta_2$, apply Fubini, then apply Lemma 2.1(a) in $z_2$ at $w=z_1$ to
$W_ku(z_1,\cdot)$, using $\Delta_2W_ku=16\mathcal Q_ku$ and $W_ku(z_1,z_1)=4(k-1)^2u(z_1,z_1)$. The constant
$2/(k-1)^2$ and the placement of the measures ($\mu$ in $z_2$, $\mu_k$ in $z_1$) were also confirmed
numerically.
*Resolution:* `green_bidisc_chain`.

### N4. Lemmas 1.2/3.4 and 2.1(b)/3.3 can be unified — Simplification
With $\nu_1:=m$ and $\nu_k:=\mu_k$ ($k\ge2$), Lemma 3.3 for $k=2$ reads
$\int\varphi\,d\nu_1=\frac14\int P\Delta(|w-\zeta|^2\varphi)\,d\mu$, which is Lemma 2.1(b). Likewise, Lemma 3.4 for
$k=2$ is Lemma 1.2. In the proof of Theorem 3.2 one then has $I_1=\int_{\mathbb T^{d-1}}\int|f_r|^pd\nu_1$ as well,
so the first restriction step needs no separate treatment.
*Resolution:* `green_boundary_chain`, `green_bidisc_chain`, `chainMeasure`; `step_le` is
stated for all $k\ge2$.

### N5. Proof of Lemma 2.1(b): Green's identity on $\mathbb D_\varepsilon$ (l. 123–129) — Clarification / Formalization
$\mathbb D_\varepsilon=\{w\in\mathbb D:|w-\zeta|>\varepsilon\}$ has two corners, and "standard estimates" are left to
the reader. Mathlib has no Green identity on such domains, nor on discs. The formalization
uses Green's second identity on the *centred* discs $|v|<\rho$ (polar coordinates + FTC) and lets
$\rho\to1$. The boundary term is controlled by explicit bounds (blueprint 05, §4: (F2) and a
Cauchy–Schwarz estimate $\int P|v-\zeta|\,d\theta\le2\pi\sqrt{1-\rho^2}$). The same scheme proves
Lemma 3.3, where for $k\ge3$ the boundary terms are $O((1-\rho^2)^{k-2})$.
*Resolution:* blueprint 05; helper "Lemma G".

### N6. Lemma 2.1(a) without excision — Simplification / Formalization
The classical proof excises a small disc around $w$. Instead, apply Green's identity on $\mathbb D$ to
$\varphi$ and the smooth kernel $K_\eta=\frac12\log(|v-w|^2+\eta)-\log|1-\bar wv|$. Then
$\Delta K_\eta=2\eta/(|v-w|^2+\eta)^2$ is an approximate identity, and $K_\eta\to G(w,\cdot)$, $K_\eta|_{\mathbb T}\to0$,
$\partial_rK_\eta|_{\mathbb T}\to P(w,\cdot)$ uniformly. No Möbius change of variables is needed.
*Resolution:* blueprint 05, §3.

### N7. Lemma 2.4 by orders of vanishing (l. 206–210) — Simplification
The paper uses local branches of $\varphi^\kappa$, local constancy of $|\varphi|^\kappa|\psi|$ off the zero set, and
the connectedness of the complement of a discrete set. A shorter argument: if $\varphi\psi\not\equiv0$ and
$\varphi,\psi$ vanish to orders $a,b$ at $w_0$, then the lowest-order coefficient of
$\varphi\psi'+\kappa\varphi'\psi$ at $w_0$ is $(b+\kappa a)\varphi_1\psi_1(w_0)$. This forces $a=b=0$ because $\kappa>0$.
*Resolution:* `onevar`, blueprint 07, §2.

### N8. Branches of $f^{p/2}$ can be avoided (l. 212–227, 235–240) — Simplification
For any local branch $F=e^{q\ell}$ of $f^q$, $\mathcal L(F)=q\,e^{(q-2)\ell}h_qf$ with the *holomorphic* function
$h_qf=f\mathcal Lf+(q-1)(z_1-z_2)\partial_1f\partial_2f$ (the function $h$ of l. 342 for $d=2$). So:
* the hypothesis of Lemma 2.5 is equivalent to $h_qf=0$ on $\{f\ne0\}$, i.e. $h_qf\equiv0$ when
  $f\not\equiv0$;
* the limit $\lim_{\varepsilon\to0}\mathcal Q(|f_r|^2+\varepsilon)^{p/2}=|\mathcal LF_r|^2$ is $q^2|f_r|^{2q-4}|h_qf_r|^2$, read off from the
  explicit formula `eq:quadratic` (the coefficients converge as $\varepsilon\to0$ at $x=|f_r|^2>0$).

The proofs of Theorem 1.1 and Lemma 2.5 then involve no branches at all. In Lemma 2.5,
$f\partial_2g+(q-1)g\partial_2f=q\,h_qf$.
*Resolution:* `hq`, `Lop_exp_mul_log`, `tendsto_Qop_regPow`, `rigidity` (analytic form),
`rigidity_of_branches` (paper's form).

### N9. "No isolated zeros in $\mathbb D^2$" (l. 227) — Clarification / Formalization
Only isolatedness of each zero of $f$ is used: zeros lie in $Z\times Z$ with $Z$ the discrete zero set of
$Df$. The cited fact has a two-line proof by the minimum modulus principle applied to slices
$f(z_1,\cdot)$ for $z_1\to z_1^*$ (blueprint 07, §3). Mathlib has no several-variable results of this kind.
*Resolution:* `not_isolated_zero`.

### N10. Implicit limits in the proof of Theorem 1.1 (l. 230–241) — Gap
"Equality in (1.1) holds if and only if $\lim_r\lim_\varepsilon\int G\,\mathcal Q(\dots)=0$" uses three things. First, the
defect $\int_{\mathbb T^2}|f_r|^p-\int_{\mathbb D}|Df_r|^p$ tends to $\|f\|^p_{H^p}-\|Df\|^p_{A^p}$. This needs
$\int|f_r|^p\le\|f\|^p$, which is the definition, and $\int_{\mathbb D}|Df_r|^pd\mu\to\|Df\|^p_{A^p}$. The latter follows from
Fatou and the elementary bound $\int|g(rw)|^pd\mu_k\le r^{-2}\int|g|^pd\mu_k$, with no subharmonicity needed.
Second, "almost everywhere, and hence everywhere, in the open set $\{f\ne0\}$" uses that $\mu\otimes\mu$ has
full support on $\mathbb D^2$. Third, "$\|f\|_{H^p}\neq0$" uses $\|f\|_{H^p}=0\Rightarrow f\equiv0$ (e.g. Poisson
majorization).
*Resolution:* `lintegral_dilation_le`, `tendsto_bergman_dilation`,
`eqOn_zero_of_hardyNormPow₂_eq_zero`, blueprint 11.

### N11. Meaning of "$f=(a[z])^{2/p}$" (l. 59, 285) — Clarification
The power is an analytic branch. Branches differ by unimodular constants, which can be absorbed
into $a$. A branch exists for univalent $a$ (Theorem 1.1) because $a[z_1,z_2]$ is then zero-free:
$a'\ne0$ for univalent $a$, which the paper uses implicitly, and the bidisc is convex. In Theorem 3.2
nonvanishing is assumed explicitly.
*Resolution:* statements use $\exists\ell$ with $e^\ell=a[z]$ and $f=e^{(2/p)\ell}$; `exists_log_divDiff₂`
and `deriv_ne_zero_of_injOn` show the branch clause is automatic for $d=2$.

### N12. Equality case of Theorem 3.2 uses boundary values (l. 339–345) — Gap / Simplification
The argument with $f_\zeta$ "understood in terms of boundary values" for $\zeta\in\mathbb T^{d-2}$ needs several facts:
* boundary-value theory for $H^p(\mathbb D^d)$ (existence a.e. of $f_\zeta$ as an element of $H^p(\mathbb D^2)$);
* Fubini for boundary functions, giving $\int\|f_\zeta\|^p_{H^p}dm_{d-2}=\|f\|^p_{H^p}$;
* that $h_\zeta$ "is given by the boundary values of $h$", and that vanishing of these boundary values
  for a.e. $\zeta$ forces $h\equiv0$, which needs uniqueness for boundary values of $H^1$-type functions
  of the remaining variables.

None of this is stated, and it is far from Mathlib.

An interior argument avoids boundary values (blueprint 12, Step B). The first-step defect at radius $r$,
$\varepsilon(r)=2q^2\int_{\mathbb T^{d-2}}\iint(-G)\Phi_{f_r(\cdot,\cdot,\zeta)}$, tends to $0$. On a compact $K\subset\mathbb D^2$ where
$-G\ge c>0$, Cauchy–Schwarz gives $\iint_{K\times\mathbb T^{d-2}}|h f^N(rz,r\xi)|\to0$, with $N=\lfloor p-2\rfloor$ chosen so that
$|hf^N|\le(\Phi)^{1/2}|f|^{s/2}$ with $0<s\le p$. Since $hf^N$ is holomorphic, its torus means in $\xi$ are
monotone in the radius (Poisson majorization). Hence $hf^N=0$ on $\operatorname{int}K\times\mathbb D^{d-2}$, so $h\equiv0$.
*Resolution:* `ne_zero_of_polydisc_eq` follows Step B. This is a suggested replacement for
l. 339–345.

### N13. "Invariant under permutations, so the same holds for any two variables" (l. 348) — Clarification
What is needed is that $h$ built from any pair $(z_i,z_j)$ vanishes. This follows by applying the
*whole* equality argument (not only Lemma 2.5) to $f\circ\sigma$, which is again extremal because both
norms are permutation invariant.
*Resolution:* blueprint 12, Step C.

### N14. Theorem 3.1: "By orthogonality and (3.2)" (l. 271) — Gap
The identity $\|f\|^2_{H^2(\mathbb D^d)}=\sum|c_\alpha|^2$ and its diagonal analogue need a convergent
expansion of $f$ in monomials on $r\mathbb T^d$. This is standard but nontrivial in several variables;
Mathlib lacks Hartogs/Osgood. It can be obtained from the homogeneous expansion
$f(\lambda z)=\sum_n\lambda^nP_n(z)$ (a one-variable power series in $\lambda$), Cauchy estimates, and the multilinear
expansion of $P_n$. The equality case of Cauchy–Schwarz is cleanest through the variance identity
$S_n-|\sigma_n|^2/N_n=\sum_{|\alpha|=n}|c_\alpha-\sigma_n/N_n|^2$.
*Resolution:* blueprint 09, §§2–4.

### N15. Properties of divided differences asserted without proof (l. 249–251) — Gap
"It is a symmetric analytic function in $\mathbb D^d$ that satisfies $a[w,\dots,w]=a^{(d-1)}(w)/(d-1)!$". All of
this follows from the single expansion $a[z]=\sum_na_{n+d-1}h_n(z)$ ($h_n$ the complete homogeneous
symmetric polynomials), which is also what the proof of Theorem 3.1 uses (l. 273). Analyticity of
$a[z_1,z_2]$ in two variables is needed for Corollary 4.3; it follows from this series, which has
radius $\ge1$.
*Resolution:* `hasSum_divDiff`, `analyticOnNhd_divDiff₂`, blueprint 08.

### N16. Corollary 4.3: boundary integral versus Hardy norm (l. 439–444) — Gap / Clarification
The right side of `eq:boundary` is a boundary integral. The proof ("established above") yields
$\|a'\|_{A^p}\le\|D^*a'\|_{H^p}$. Identifying $\|D^*a'\|_{H^p}$ with the boundary integral uses three facts:
* $a$ extends continuously to $\overline{\mathbb D}$ when $a'\in A^p$, $p>2$;
* $D^*a'\in H^p$, by the duality argument via the M. Riesz theorem;
* $\|f\|_{H^p}=\|f^*\|_{L^p}$.

Also, "$a'\in A^p$" should read "$a$ is analytic in $\mathbb D$ and $a'\in A^p$".
*Resolution:* `douglas_le`, `douglas_eq_iff` (Hardy-norm form, general $a$);
`douglas_boundary(_eq_iff)` (boundary form, $a$ holomorphic near $\overline{\mathbb D}$);
`douglas_radialLimit_le`, `douglas_radialLimit_eq_iff` (boundary form, every $a$ with $a'\in A^p$; see N83).

### N17. Corollary 4.1: "Suppose that $\|P\|_{L^\infty}=P(1)$" (l. 365) — Clarification
One may only assume $|P(1)|=\|P\|_\infty$ (after a rotation), or $P(1)=\|P\|_\infty$ after multiplying by a
unimodular constant. Only $|Df|$ matters, so this is harmless. Simpler: for any $\zeta_0\in\mathbb T$ use
$f(z_1,z_2)=\sum c_k\zeta_0^kz_1^kz_2^{n-k}$, so that $Df(w)=P(\zeta_0)w^n$.
*Resolution:* `nikolskii`, blueprint 13, §2.

### N18. Monotonicity of integral means is not needed for the inequalities — Simplification
In all "let $r\to1^-$" steps leading to the inequalities, the $H^p$ side is a supremum and the
Bergman side is handled by Fatou. Subharmonicity (monotone means) is needed only in two places:
identifying the $H^p$ norm with a boundary integral for functions holomorphic near the closed
polydisc, and the interior argument of N12.
*Resolution:* blueprint 01, §4.

### N19. Lemma 2.3 uses $\mathcal Q=\bar{\mathcal L}\mathcal L$ (l. 174–183) — Clarification
"Applying $\bar{\mathcal L}$ to (2.1)" computes $\bar{\mathcal L}\mathcal Lu$, while $\mathcal Q$ is defined as $\mathcal L\bar{\mathcal L}$. The commutation
$\mathcal L\bar{\mathcal L}=\bar{\mathcal L}\mathcal L$ (on $C^4$ functions) is stated in the introduction (l. 77) and relies on
$\partial_j\bar\delta=0=\bar\partial_j\delta$ and on symmetry of mixed derivatives. Also,
"$\mathcal Lf$ and $\delta\partial_1f\partial_2f$ behave as constants under $\bar{\mathcal L}$" means
$\bar{\mathcal L}(Gh)=h\bar{\mathcal L}G$ for holomorphic $h$; this holds because $\bar{\mathcal L}$ has no zeroth-order term.
*Resolution:* `Qop_eq_Lbar_L`, blueprint 04, §3.

### N20. Theorem 2.2 through Theorem 3.1 — Simplification (formalization route)
Theorem 2.2 is the case $d=2$ of Theorem 3.1. Deriving it this way avoids solving $\mathcal Lf\equiv0$ (l. 155–157).
In "$(z_1-z_2)f(z)=a(z_1)+b(z_2)$" the paper implicitly uses that a function with $\partial_1\partial_2F=0$ on the
bidisc splits additively, which holds on convex (or product) domains.
*Resolution:* `rudin_bidisc_eq_iff` from `rudin_polydisc_eq_iff`; the PDE route is kept in the
blueprint (09, §6) as a fallback.

### N21. Not formalized (discussion or literature)
The following are not formalized:
* the ratio $p\,\mathrm B(p/2,1/2)/(2+p)$ for $z_1+z_2$ (l. 66);
* the power trick (l. 63);
* the remarks after Corollary 4.1 and Theorem 3.2;
* `eq:Bpd` and the upper bound in Corollary 4.2 (literature) — *proved since 2026-12-28, see N86–N88*;
* the Stirling expansions;
* the Riesz projection remark;
* the duality equivalence;
* the remark on $D^*D$.

Corollary 4.2's lower bound needs only $B_{p,d}\ge\|z_1+\dots+z_d\|_{H^p}/\sqrt d$, which is the trivial direction
of `eq:Bpd`.

### N22. Minor points
* l. 128: "an arc of length at most $\pi\varepsilon$" is correct: the arc of $|w-\zeta|=\varepsilon$ inside $\mathbb D$ subtends an
  angle $<\pi$.
* l. 126: the outward normal derivative of $P(\cdot,\zeta)$ on $\mathbb T\setminus\{\zeta\}$ is indeed $-2/|w-\zeta|^2$.
* l. 298 (Lemma 3.3): the "direct computation" $|w-\zeta|^{2k-2}\Delta(P^{k-1})=4(k-1)(k-2)(1-|w|^2)^{k-3}$ follows
  from $P=\Re\frac{\zeta+w}{\zeta-w}$ and $|\nabla P|^2=4/|w-\zeta|^4$.
* l. 307: "Since holomorphic derivatives commute with multiplication by antiholomorphic
  functions and vice versa": this also needs commutation of $\partial_j$ with $\bar\partial_k$, i.e. $C^4$ regularity of $u$.

---

## Part II — Review stage (2026-10-11)

Six independent agent reviews (`reviews/blueprint-review-*.md`) checked every scaffold statement
against the paper. **No statement was false or unfaithful and no error of the paper was found.** The
paper-relevant findings are below. Formalization-only findings (API names, measurability, instances)
are recorded in the "Revisions after review" sections of the blueprint notes.

### N23. Correction to N12: Step B needs a null-set lemma when $2<p<3$ — Error (in our blueprint, not the paper)
Our interior replacement for l. 339–345 claimed $H=hf^N=0$ at zeros of $f$. For $2<p<3$ we have
$N=\lfloor p-2\rfloor=0$, and $h=(q-1)(z_1-z_2)\partial_1f\partial_2f$ need not vanish there (e.g.
$f=z_1+2z_2-1$ at $(\frac12,\frac14)$). No other $N$ works for $q<3/2$. The pointwise Cauchy–Schwarz
bound holds only $\mu\otimes\mu$-a.e.: $\{F=0,\ h_qF\ne0\}$ is null in every $z_2$-slice. If
$F(z_1,\cdot)\equiv0$ then $\partial_2F(z_1,\cdot)\equiv0$ and $h_qF=0$; otherwise the zeros of the slice are discrete.
*Resolution:* `ae_hq_eq_zero_of_eq_zero`, blueprint 12 Step B.

### N24. $\bar{\mathcal L}$ is never defined (l. 81–83, 306) — Clarification
$\bar{\mathcal L}$ (and $\overline{\mathcal L_k}$) must be the conjugate operator $\bar{\mathcal L}v=\overline{\mathcal L\bar v}$, i.e.
$\bar\partial_1\bar\partial_2((\bar z_1-\bar z_2)u)$. For the remark at l. 320–321 ("only uses that $\mathcal L$ is of the form…")
with complex constants, $\bar{\mathcal L}$ must carry $\bar c_1,\bar c_2$; with unconjugated constants
`eq:quadratic` still holds formally, but $\bar{\mathcal L}\bar f\ne\overline{\mathcal Lf}$ and the completion of the
square no longer proves positivity. All constants in the paper are real, so nothing is wrong.
*Resolution:* `LbarOp` uses `conj c₁`, `conj c₂`.

### N25. Lemma 2.3 without $\mathcal L\bar{\mathcal L}=\bar{\mathcal L}\mathcal L$ (l. 172–183) — Simplification
For real-valued $u$, $\bar{\mathcal L}u=\overline{\mathcal Lu}$, so $\mathcal Qu=\mathcal L(\overline{\mathcal Lu})$. Conjugating `eq:chainrule` and
using the holomorphic mirror $\partial_j(\chi(x)f^m)=(x\chi'+m\chi)f^{m-1}\partial_jf$ of the paper's step gives
$\mathcal L(\varphi'f)=A\mathcal Lf+\bar fBE$ and $\mathcal L(\varphi''f^2)=fB\mathcal Lf+CE$. This yields `eq:quadratic` directly; the
commutation (N19), and with it fourth-order symmetry of mixed derivatives, is not needed.

### N26. Scope of `eq:quadratic` — Clarification
`eq:quadratic` is an identity for every real $q$ and $\varepsilon>0$. The hypothesis $p\ge2$ enters only through
$A_\varepsilon>0$ and the sign of $A_\varepsilon C_\varepsilon-xB_\varepsilon^2$. Lemmas 2.3/3.5 are pointwise statements: "analytic on a
neighbourhood of the closed bidisc" is only needed to apply Lemmas 1.2/3.4.

### N27. The identity actually used in Lemma 3.4 (l. 316–318) — Clarification (refines N2)
The proof uses $\Delta_1(|\delta|^{2k-2}u)=|\delta|^{2k-4}W_ku$, which holds *everywhere* for $k\ge2$ with natural
exponents. The "fact that $|\delta|^{4-2k}\Delta_1(\dots)$ equals $4(k-1)^2Du$ when $z_2=z_1$" becomes the plain
evaluation $W_k(w,w)=4(k-1)^2u(w,w)$. Lemmas 2.1(b) and 3.3 can then be written as
$\int\varphi\,d\nu_{k-1}=\frac1{4(k-1)^2}\int P(w,\zeta)\widetilde W_k\varphi(w)\,d\mu_k(w)$, $k\ge2$, which makes absolute convergence
evident: $|\cdot|\le C\,P$ and $\int P(\cdot,\zeta)\,d\mu=1$.
*Resolution:* `lap₁_normPow_mul_eq`, `laplacian_norm_sub_pow_mul`.

### N28. Order of the Laplacians in Lemma 1.2 (l. 92, 132–137) — Clarification
The statement uses $16\mathcal Qu=\Delta_1\Delta_2U$, but the proof applies Lemma 2.1(a) in $z_2$ to $\Delta_1U(z_1,\cdot)$, so it uses
$\Delta_2\Delta_1U$. The two agree for $C^4$ $u$. The case $k=2$ of $16\mathcal Q_ku=\Delta_2W_ku$ gives $\Delta_2\Delta_1U$ directly.

### N29. Lemma 3.3: $P^{k-1}$ is not integrable and the excision is implicit (l. 298–300) — Clarification
For $k\ge3$, $P(\cdot,\zeta)^{k-1}\notin L^1(\mathbb D)$. "Green's second identity applied to $P^{k-1}$ and
$|w-\zeta|^{2k-2}\varphi$" therefore needs the same excision near $\zeta$ as Lemma 2.1(b), or our exhaustion by centred
discs (N5). The integrand is integrable (indeed bounded) only because
$\Delta(|w-\zeta|^{2k-2}\varphi)=O(|w-\zeta|^{2k-4})$. On the small arc the boundary contribution is $O(\varepsilon^{k-1})$.

### N30. Implicit integrability and Fubini (l. 100, 139) — Clarification
The integral in 2.1(b) converges absolutely because $P(\cdot,\zeta)\in L^1(\mu)$ with mass $1$ (mean-value property on
the circles $|w|=r$). "Followed by Fubini's theorem" (l. 139) uses $|P\Delta_1U|\le CP$ on $\mathbb D\times\mathbb T$.
Lemma 2.1(a) is applied to $\Delta_1U(z_1,\cdot)$, which is $C^2$ precisely because $u$ is $C^4$.

### N31. "$\mathcal L(f^q)$ merely changes sign" (l. 227) — Clarification
Precisely, $\mathcal L(F\circ\sigma)=-(\mathcal LF)\circ\sigma$ for every $C^2$ $F$, with $\sigma(z_1,z_2)=(z_2,z_1)$, and branches of $f^q$
are mapped to branches of $(f\circ\sigma)^q$. In analytic form, $h_q(f\circ\sigma)=-(h_qf)\circ\sigma$. The antisymmetry uses
$c_1=-c_2$ and fails for $\mathcal L_k$ with $k\ge3$; the paper never needs that case.

### N32. Sharpness in Lemmas 2.4 and 2.5 — Clarification
$\kappa>0$ cannot be dropped: for $\kappa=0$ take $\varphi=w$, $\psi=1$; for $\kappa=-1$ take $\varphi=\psi=w$. Nor can $q>1$:
$f=z_1+z_2=a[z]$ with $a=w^2$ has $h_1f=f\mathcal Lf\equiv0$, a zero at $(\frac12,-\frac12)$, and $Df=2w\not\equiv0$. This is
exactly where $p>2$ enters the equality case of Theorem 1.1.

### N33. `eq:dd` (l. 249–253): choice of $\rho$ and analyticity — Gap / Clarification
* The value is independent of $\rho\in(\|z\|_\infty,1)$ by Cauchy's theorem; the formalization fixes
  $\rho=(1+\|z\|_\infty)/2$ and never uses the independence.
* Because $\rho$ depends on $z$, continuity in $z$ does not follow from the integral directly.
* "Analytic in $\mathbb D^d$" requires an explicit power series of radius $\ge1$, since Mathlib has no
  Hartogs/Osgood theorem. It follows from $a[z]=\sum_na_{n+d-1}h_n(z)$ with $\|P_n\|\le\binom{n+d-1}{n}|a_{n+d-1}|$.
  This is used in the converse of Theorem 3.2 through $\|a[\cdot]\|_{H^2}=\|D_d(a[\cdot])\|_{A^2_d}$.
* $a$ is determined only modulo polynomials of degree $\le d-2$.

*Resolution:* `analyticOnNhd_divDiff`, `hasSum_divDiff`.

### N34. Theorem 2.2, proof (l. 156–158): the "if" direction — Gap
It is not argued that $a'\in A^2$ implies $a[z]\in H^2(\mathbb D^2)$ with $\|a[z]\|_{H^2}=\|a'\|_{A^2}$. Along the paper's lines,
$\mathcal Lf_r\equiv0$ gives $\|f_r\|_{H^2}=\|Df_r\|_{A^2}$ by Lemma 1.2, and $r\to1$ needs $\|Df_r\|_{A^2}\to\|Df\|_{A^2}$ (cf. N10). In the
"only if" direction, "since $Df=a'$ and $\|f\|_{H^2}=\|a'\|_{A^2}$" is just the assumed equality.
*Resolution:* `hardyNormPow₂_divDiff₂`, valid in $[0,\infty]$.

### N35. Theorem 3.1 (l. 273–275) — Clarification
* The "if" direction needs the monomial coefficients of an arbitrary $a[z]$, namely $c_\alpha=a_{|\alpha|+d-1}$, i.e. the
  expansion of `eq:dd` for general $a$, not only for monomials.
* Analyticity of $a=\sum b_nw^{n+d-1}$ uses $\sum\binom{n+d-1}{n}|b_n|^2<\infty$.
* "Hence $f\in H^2$ iff $a^{(d-1)}\in A^2_d$" is the identity $\|a[\cdot]\|^2_{H^2}=\|a^{(d-1)}\|^2_{A^2_d}/((d-1)!)^2$ in $[0,\infty]$,
  valid for every analytic $a$.
* A shorter proof averages over the diagonal rotation $\zeta\mapsto e^{i\theta}\zeta$ and uses one-variable Parseval. This
  avoids several-variable uniform convergence and Cauchy estimates.

### N36. Diagonal convention (l. 59, 75, 147, 441) — Clarification
$(a(z_1)-a(z_2))/(z_1-z_2)$ is to be read as $a'(z_1)$ on the diagonal, which `eq:dd` provides for $d=2$. The claim
"nonvanishing iff univalent" (l. 161) uses $a'\ne0$ on the diagonal.
*Resolution:* `divDiff₂ a z := dslope a z.2 z.1`.

### N37. Area formula (l. 161) — Clarification
"In which case $a(\mathbb D)$ has area $\pi\|a'\|^2_{A^2}$" is the area formula for injective holomorphic maps (real Jacobian
$|a'|^2$). It is stated without reference, but it is part of the proof of Theorem 1.1's equality case, since it turns
"$a'\in A^2$" into "$a(\mathbb D)$ has finite area". It needs only injectivity and differentiability.
*Resolution:* `volume_image_eq`.

### N38. `μ_d` is a probability measure (l. 245) — Clarification
This is the case $s=0$ of `eq:binom`. The substitution $t=r^2$ in `eq:binom` must tolerate the singularity of $t^s$ at $0$
for $-1<s<0$.

### N39. Second Fatou application and its d-analogue (l. 237–238, 339) — Clarification
Passing $r\to1$ needs three facts: $\mathcal L(f_r^{p/2})(z)=r\,\mathcal L(f^{p/2})(rz)$ for branches; $f(rz)\ne0$ for $r$ near 1 when
$f(z)\ne0$; and the switch of region from $\{f_r\ne0\}$ to $\{f\ne0\}$. In Theorem 3.2, "By (3.5), $I_2\to\|f\|^p$" uses
$\|D_df_r\|^p_{A^p_d}\to\|D_df\|^p_{A^p_d}$ together with the assumed equality.

### N40. Correction to N10
Only the "only if" direction of l. 233–234 is used. It needs $\int_{\mathbb T^2}|f_r|^p\le\|f\|^p$ and $\int|Df_r|^p\to\|Df\|^p$. That
$\int_{\mathbb T^2}|f_r|^p\to\|f\|^p$ would require monotone means and is needed only for the unused "if" direction.

### N41. Pairs in the propagation step (l. 348) — Simplification
Propagating zeros along the pairs $(z_1,z_j)$, $j=2,\dots,d$, each time with the same $w$, also reaches $(w,\dots,w)$ and
needs only transpositions.

### N42. Corollary 4.3 and the README — Clarification (complements N16)
The weakening of `eq:boundary` to $a$ holomorphic near $\overline{\mathbb D}$ cannot be removed by dilation either. The
Lipschitz bound $|a(\zeta_1)-a(\zeta_2)|\lesssim|\zeta_1-\zeta_2|^{1-2/p}$ gives the integrand $|\zeta_1-\zeta_2|^{-2}$, which is not
integrable on $\mathbb T^2$, so dominated convergence fails. The general case is formalized in Hardy-norm form, and since
2026-12-28 also in the boundary form, by dilating one variable at a time (N83, N84).

### N43. Unformalized claims missing from N21
The following claims are not formalized:
* "the restriction of $D^*$ to $A^2$ is the adjoint of $D$" and "$D^*D$ is the orthogonal projection …, contractive on
  $H^\infty$" (l. 433, 456);
* the sharp Khinchin inequality, the monotonicity of $B_{p,d}$ and the CLT limit (l. 391–397) — *proved since
  2026-12-28, see N86–N89*;
* the sphere-averaging proof (l. 409–410);
* Jackson, the Ibragimov–Timan bound and Instanes (l. 370–382);
* "$\|D\|=1$" (l. 65);
* the claimed equivalence in the AI disclosure (l. 103).

The final remark of §4 ($D^*D$ not contractive) *is* now formalized (`diagAdjoint_diag_not_contractive`).

### N44. Exact verification
`scripts/checks/exact_green.py` and `exact_bidisc.py`, contributed by a reviewer, use exact rational arithmetic. They
verify:
* Lemma 2.1(a), identically in $(|w|,\arg w)$;
* Lemmas 2.1(b) and 3.3 for $k=2,3,4$ and two boundary points;
* Lemmas 1.2 and 3.4 for $k=2,\dots,5$.

This upgrades the numerical checks, whose quadrature for 2.1(b) at $\zeta=1$ was only accurate to 3%. Swapping $\mu$ and
$\mu_k$ in Lemma 3.4, or replacing $2/(k-1)^2$ by $2/(k-1)$, gives nonzero residuals, so the placement and the constant
are essential.

## Part III — Implementation stage

### N45. Lemma 2.4 holds exactly for $\kappa\notin\mathbb Q_{\le0}$ — Clarification / generalization (WP5)
The proof by orders of vanishing uses $\kappa>0$ only to conclude, from $b+\kappa a=0$ with $a,b\in\mathbb N$, that
$a=b=0$. So the lemma holds for every complex $\kappa$ that is not a nonpositive rational. The condition is also
necessary: for $\kappa=-b/a$ ($a\ge1$, $b\ge0$), $\varphi=w^a$, $\psi=w^b$ satisfy $\varphi\psi'+\kappa\varphi'\psi\equiv0$, while
$\varphi\psi=w^{a+b}$ is neither $\equiv0$ nor zero-free.

### N46. Where $q>1$ enters Lemma 2.5 — Clarification (WP5)
In the analytic form, $q$ enters only through Lemma 2.4 with $\kappa=q-1$. The identity $f\partial_2g+(q-1)g\partial_2f=q\,h_qf$
holds for every $q$, and the swap, discreteness and isolated-zero steps do not use $q$. Hence the analytic form holds
whenever $q-1\notin\mathbb Q_{\le0}$, which includes every $q>1$.

### N47. Structure of the last step of Lemma 2.5 (l. 227) — Clarification (WP5)
The argument shows that, inside $\mathbb D^2$, $Z(f)\subseteq Z(Df)\times Z(Df)$. When $Df\not\equiv0$ this set is discrete, which
is what the paper means by "the zero set of $f$ is discrete". In the formalization, only "$Df\ne0$ on a punctured
neighbourhood of every point" is used.

### N48. "No isolated zeros" needs much less than analyticity — Clarification (WP5)
The minimum-modulus proof uses only joint continuity of $f$ near $z^*$ and holomorphy in $z_2$ for fixed $z_1$, on any
open $U\subseteq\mathbb C^2$. Its compactness input is the tube lemma on $\{z_1^*\}\times\{|z_2-z_2^*|=r\}$.

### N49. Redundant area hypothesis in the equality statement of Theorem 1.1 — Clarification (WP7)
For $f\in H^p(\mathbb D^2)$ of the form $f=(a[z_1,z_2])^{2/p}$, finite area of $a(\mathbb D)$ is automatic. Since
$|f|^p=|a[z]|^2$, we get $\pi^{-1}\operatorname{area}(a(\mathbb D))=\|a'\|^2_{A^2}=\|a[\cdot]\|^2_{H^2}=\|f\|^p_{H^p}<\infty$. The area clause is
only needed to say which branches $(a[z])^{2/p}$ belong to $H^p$ without assuming $f\in H^p$. The "if" direction of the
formalization uses $f\in H^p$ and not the area bound.

### N50. "a.e., and hence everywhere, in $\{f\ne0\}$" (l. 237–238) — Simplification (WP7)
It suffices to get $h_qf=0$ near a *single* point $z_0$ with $f(z_0)\ne0$ and $z_0\ne$ diagonal. If $h_qf(z_0)\ne0$, the
continuous integrand $2q^2(-G)|f|^{2q-4}|h_qf|^2$ is positive on a neighbourhood $U$ of $z_0$, so the integral is
$\ge c\,(\mu\otimes\mu)(U)>0$, which is a contradiction. The identity theorem for $h_qf$ then gives $h_qf\equiv0$. Neither "$G<0$
a.e." nor the nullity of the diagonal is needed. The point must be taken off the diagonal, because Lean's convention
$G(z,z)=\log0=0$ makes the integrand vanish there.

### N51. Fatou in $r$ for the Green term — Formalization (WP7)
`lintegral_liminf_le'` needs every member of the family to be a.e.-measurable. For $r\notin(0,1)$, $f(r\,\cdot)$ is
uncontrolled on $\mathbb D^2$, so the integrands must first be truncated in the parameter. This is the only
measurability subtlety in the proof of Theorem 1.1, and it is invisible on paper.

### N52. Realness of the Green term (Lemmas 1.2, 3.4; proof of Theorem 1.1) — Clarification (WP3)
The sign argument "$\iint G\,\mathcal Q_ku_\varepsilon\le0$" presupposes that $\mathcal Q_ku$ is real. This holds for every real $C^4$ $u$, since
$16\mathcal Q_ku=\Delta_2W_ku$ and $W_ku$ is real for real $u$. One sentence in the paper would make the argument
self-contained. In the formalization it is read off Lemma 2.3/3.5 directly: `0 ≤ z` in `ℂ` means real and $\ge0$.

### N53. Fubini and absolute convergence in Lemmas 1.2/3.4 need less than stated — Simplification (WP3)
* With $z_1$ outside, $|P\,W_ku|\le\|W_ku\|_\infty P$ and $\int_{\mathbb T}P(z_1,\cdot)\,dm=1$ suffice. No estimate of $P(\cdot,\zeta)$ over the disc
  is needed (sharpens N30).
* The Green term converges absolutely because $\int_{\mathbb D}|G(z_1,\cdot)|\,d\mu=(1-|z_1|^2)/2\le\frac12$. Integrability of $G$
  against $\mu_k\otimes\mu$ is not needed. $G\in L^1(\mu\otimes\mu)$ is used only for $k=2$, to identify the iterated integral
  with the double integral of Lemma 1.2.

### N54. The first Fatou application is a genuine limit (l. 236–238) — Clarification (WP3)
Lemma 1.2 for $u_\varepsilon$ gives $2T_\varepsilon=\int_{\mathbb T^2}u_\varepsilon-\int_{\mathbb D}Du_\varepsilon$ exactly, with $T_\varepsilon=\iint(-G)\mathcal Qu_\varepsilon\ge0$. So $T_\varepsilon$ converges
by dominated convergence on the right. Fatou is still the natural tool for the integrand: at $|g|^2=0$ the
coefficients $B_\varepsilon,C_\varepsilon$ are of order $\varepsilon^{q-2}$, so for $p<4$, $\mathcal Qu_\varepsilon$ is not uniformly bounded near the zero set of $g$.
Also, $\int|Dg|^p\le\int_{\mathbb T^2}|g|^p$ already holds for each $\varepsilon>0$ before passing to the limit.

### N55. Fatou along `𝓝[>] 0` needs measurability for all $\varepsilon\in\mathbb R$ — Formalization (WP3)
As with $r$ (N51), the formalization uses the sequence $\varepsilon_n=1/(n+1)$.

### N56. End of the proof of Corollary 4.3 (l. 448–450) — Simplification (WP9)
Symmetry of $f=a[z_1,z_2]$ gives $\partial_1f(w,w)=\partial_2f(w,w)$. Together with $\partial_1f\,\partial_2f\equiv0$ this gives $(\partial_1f(w,w))^2=0$.
Then $a''(w)=\frac{d}{dw}f(w,w)=(\partial_1f+\partial_2f)(w,w)=0$, so $a$ is affine. Neither the integral-domain step nor
"$f$ is constant" is needed.

### N57. "$\mathcal L$ annihilates divided differences" (l. 80) — Clarification (WP9)
With the convention $a[z,z]=a'(z)$, the identity $(z_1-z_2)a[z]=a(z_1)-a(z_2)$ holds everywhere. So
$\partial_1\partial_2((z_1-z_2)a[z])=0$ is immediate.

### N58. The final remark of §4 (l. 456) — Clarification (WP9)
The witness $(2+z_1+z_2)^{2/p}$ has a branch point at $(-1,-1)\in\mathbb T^2$. It lies in $H^p$ because it is bounded by
$4^{2/p}$, not through a boundary integral. It is an extremal through $a_0(w)=2w+w^2$, which is univalent on $\mathbb D$ with
image of finite area. The hypothesis $Df\in A^p$ of Corollary 4.3 comes for free from extremality. Strictness holds
because a primitive of $Df$ is not affine.

### N59. Steinhaus identity (l. 389) — Clarification (WP9)
$\mathbb E|\sum a_jZ_j|^p=\|\sum a_jz_j\|^p_{H^p}$ holds for every $p>0$ by homogeneity alone; no boundary theory is needed.

### N60. One commutation lemma for all Wirtinger operators — Simplification (WP1)
$D\varphi(z)v=\partial\varphi(z)v+\bar\partial\varphi(z)\bar v$ holds for every function. Every first-order operator of the paper ($\partial,\bar\partial,\partial_j,\bar\partial_j$)
therefore has the form $u\mapsto(Du\cdot a+s\,Du\cdot b)/2$, and any two such operators commute on $C^2$ functions by symmetry of
$D^2u$. This single statement covers all 16 ordered pairs, $\partial\bar\partial=\bar\partial\partial$, and $\Delta=4\partial\bar\partial$.

### N61. Regularity bookkeeping of the fourth-order identities (l. 77, 92, 307) — Clarification (WP1)
$16\mathcal Q_ku=\Delta_2W_ku$, $\mathcal L\bar{\mathcal L}=\bar{\mathcal L}\mathcal L$ and $\Delta_1\Delta_2=\Delta_2\Delta_1$ need only second-order symmetry, applied to $u$ and
to its first and second partial Wirtinger derivatives.
* $16\mathcal Q_ku=\Delta_2W_ku$: six of the nine monomials must be reordered, the worst by three adjacent transpositions.
* $\mathcal L\bar{\mathcal L}=\bar{\mathcal L}\mathcal L$: up to four transpositions.

Each transposition costs one order of regularity, which is why $C^4$ is exactly enough.

### N62. "$\mathcal Lf$ and $\delta\partial_1f\partial_2f$ behave as constants under $\bar{\mathcal L}$" (l. 177) — Clarification (WP1)
The precise statement is $\mathcal L_c(H\bar K)=(\mathcal L_cH)\bar K$ for $K$ holomorphic and $H\in C^2$ (since $\partial_j\bar K=0$), and the mirror
statement for $\bar{\mathcal L}$. Together with $\mathcal Qu=\mathcal L(\overline{\mathcal Lu})$ for real $u$, `eq:quadratic` reduces to three short identities.
Only the first derivatives $A=x\varphi''+\varphi'$ and $B=A'$ are needed, together with $C=(xB)'$; derivatives of $\varphi$ of
order four never enter.

### N63. The completion of the square (l. 194–196) — Clarification (WP1)
$A(A|X|^2+2\Re(fBX\bar E)+C|E|^2)=|AX+\bar fBE|^2+(AC-|f|^2B^2)|E|^2$ holds for arbitrary real $A,B,C$. Positivity needs only $A>0$
and the discriminant condition. That $B$ is real is essential, since it gives $\overline{\bar fBE}=fB\bar E$; this is another reason
why $\bar{\mathcal L}$ must carry $\bar c_j$ (N24).

### N64. Bidisc statements are the case $d=2$ of the polydisc ones — Simplification (WP4)
The map $z\mapsto(z_0,z_1)$ from `Fin 2 → ℂ` to `ℂ × ℂ` preserves $m_2$ and the sup norm. So the §1 facts about $H^p(\mathbb D^2)$
(vanishing norm, boundary-integral form, monotone means) are literally the $d=2$ cases of the §3 facts, and only one
proof of each is needed.

### N65. `eq:binom` is the normalisation of the Beta distribution (l. 268) — Clarification (WP4)
After $t=r^2$, `eq:binom` is exactly the normalisation of the $\mathrm{Beta}(s+1,d-1)$ density, which Mathlib provides in
$[0,\infty]$ form for all positive parameters (`ProbabilityTheory.lintegral_betaPDF_eq_one`). This gives all $s>-1$, and the
case $s=0$ gives $\mu_d(\mathbb D)=1$.

### N66. Subharmonicity of $|g|^p$ costs only Poisson plus Jensen — Formalization (WP4)
For $p\ge1$: $|g(w)|^p\le\int P(w,\cdot)|g|^p\,dm$ follows from the Poisson formula for holomorphic $g$ and Jensen's inequality
$\|\cdot\|_{L^1(\nu)}\le\|\cdot\|_{L^p(\nu)}$ for the probability measure $\nu=P\,dm$. This treats $p=1$ uniformly. Monotone means then follow from
$\int_{\mathbb T}P(\rho\xi,\zeta)\,dm(\xi)=1$, using the symmetry $|\zeta-\rho\xi|=|\xi-\rho\zeta|$ on $\mathbb T\times\mathbb T$.

### N67. Univalent $\Rightarrow a'\ne0$ (implicit at l. 161) — Clarification (WP4, complements N11)
Write $a-a(w_0)=k^m$ with $k=(w-w_0)h$, $k'(w_0)\ne0$, $m\ge2$. By the inverse function theorem, $k$ is open at $w_0$. The two
preimages of $\varepsilon$ and $\varepsilon e^{2\pi i/m}$ are then distinct but have the same $a$-value. The open mapping theorem is not needed.

### N68. Fatou in $r$ needs no positivity of $p$ — Clarification (WP4)
$x\mapsto x^p$ is continuous on $[0,\infty]$ for every real $p$, so Fatou's lemma for dilations holds for all $p$.

### N69. Step B uses subharmonicity only in the remaining variables — Simplification (WP8)
The paper uses subharmonicity "first in $\zeta$ and then in $w$". The interior route needs only monotone integral means in
$\xi$, with $p=1$, of the holomorphic function $hf^N$. In the slice variables $(z_1,z_2)$, Fatou's lemma ($r\to1$ with $\sigma$ fixed) and
full support of $\mu\otimes\mu$ on boxes suffice. Any compact $K$ away from the diagonal on which $-G$ is bounded below works. A
product of two disjoint closed discs, e.g. $\bar D(\frac14,\frac18)\times\bar D(-\frac14,\frac18)$ with $c_K=\log\frac{10}9$, makes the
a.e.-to-everywhere step a product-measure statement.

### N70. The two-variable $h$ is jointly holomorphic in all $d$ variables (l. 342) — Clarification (WP8)
The proof of Theorem 3.2 uses that $h$, built from the variables $(z_1,z_2)$ of a $d$-variable $f$, is holomorphic on $\mathbb D^d$:
for the identity theorem, and for the monotone means in the remaining variables. This holds because $h_q$ is a
polynomial in $f$ and its first and mixed second partial derivatives. The paper uses it implicitly.

### N71. The converse in Theorem 3.2 needs no finiteness hypothesis — Clarification (WP8)
That $f=(a[z])^{2/p}$ is extremal uses neither $f\in H^p$ nor $a^{(d-1)}\in A^2_d$. The identity
$\|a[\cdot]\|_{H^2}=\|D_d(a[\cdot])\|_{A^2_d}$ holds for every $a$ holomorphic in $\mathbb D$, both sides possibly $\infty$, and $|f|^p=|a[z]|^2$
pointwise.

### N72. $d=2$ needs no separate treatment — Formalization (WP8)
Theorem 3.2 is proved uniformly for $d=n+2$, $n\ge0$. For $n=0$, `torusMeasure 0` is a Dirac mass, and the chain induction
starts at $J^{(0)}_k(g)=\int|g(w,())|^p\,d\nu_k$.

### N73. Theorem 3.1: the defect is a squared distance — Clarification / strengthening (WP6)
The variance identity gives, for every holomorphic $f$ on $\mathbb D^d$ and in $[0,\infty]$,
$\|f\|^2_{H^2}=\|D_df\|^2_{A^2_d}+\sum_n\sum_{|\alpha|=n}|c_\alpha-b_n|^2$, where $b_n=\binom{n+d-1}{n}^{-1}\sum_{|\alpha|=n}c_\alpha$. The $h_n$ are orthogonal with
$\|h_n\|^2=\binom{n+d-1}n$, so $\Pi f=\sum b_nh_n$ is the orthogonal projection onto the divided differences, $D_d\Pi f=D_df$, and
$\|f\|^2-\|D_df\|^2=\|f-\Pi f\|^2_{H^2}$. Hence $D_d$ is a partial isometry with initial space the divided differences. This is the
$d$-variable form of the remark at l. 456 and a stability version of the equality case.

### N74. Theorem 3.1 in $[0,\infty]$ without $f\in H^2$ (l. 271) — Clarification (WP6)
Both norms are computed exactly: $\|f\|^2_{H^2}=\sum_n\int|P_n|^2dm_d$ and $\|D_df\|^2_{A^2_d}=\sum_n|P_n(1,\dots,1)|^2/\binom{n+d-1}n$. So the
inequality is a termwise comparison. The displayed identity with a subtraction is only meaningful for $f\in H^2$; the
termwise form avoids $\infty-\infty$.

### N75. Only one-variable analysis is needed for Theorem 3.1 — Simplification (WP6; confirms N35)
The multi-index Taylor series on $\mathbb D^d$ is never used. The $c_\alpha$ are the monomial coefficients of the homogeneous
parts $P_n$ of the Taylor series at $0$. The radial expansion $f(\lambda z)=\sum\lambda^nP_n(z)$ is one-variable Taylor theory, and
the $H^2$ norm is computed by averaging over the diagonal rotations together with one-variable Parseval.

### N76. The diagonal value of $a[z_1,z_2]$ is not a limit — Clarification (WP6)
In the formal proof, the diagonal case of $a[z_1,z_2]=(a(z_1)-a(z_2))/(z_1-z_2)$ is the case $d=2$ of $a[w,\dots,w]=a^{(d-1)}(w)/(d-1)!$. That
identity is the Taylor series of $a^{(d-1)}$ compared termwise with $h_n(w,\dots,w)=\binom{n+d-1}nw^n$.

### N77. Lemma 2.1(b) with an explicit boundary identity and rate — Simplification (WP2; refines N5)
On $|v|=\rho<1$, with $e=e^{i\theta}$, $V=|v-\zeta|^2\varphi$ and $t=\Re((v-\zeta)\bar e)$:
$$P\partial_rV-V\partial_rP=2\rho\varphi+P(\cdot,\zeta)\,(4t\varphi+|v-\zeta|^2\partial_r\varphi).$$
This follows from $\partial_rP=-(2/|v-\zeta|^2)(\rho+Pt)$ and $P|v-\zeta|^2=1-\rho^2$. Since $|t|\le|v-\zeta|$, AM–GM gives
$\big|\rho\int(P\partial_rV-V\partial_rP)\,d\theta-2\rho^2\int\varphi(\rho e^{i\theta})\,d\theta\big|\le2\pi(4\|\varphi\|_\infty+2\|\nabla\varphi\|_\infty)\sqrt{1-\rho^2}$.
So Green's identity on smooth centred discs proves 2.1(b) with an explicit rate, avoiding the non-smooth domain
$\{|w-\zeta|>\varepsilon\}$ and the "standard estimates" of l. 128.

### N78. Lemma 3.3: the boundary terms vanish at rate $(1-\rho^2)^{k-2}$ — Clarification (WP2)
For $k\ge3$ the boundary integrand on $|v|=\rho$ is bounded by $(10(k-1)\|\varphi\|_\infty+\|\nabla\varphi\|_\infty)(1-\rho^2)^{k-2}$, uniformly in $\theta$.

### N79. The "direct computation" of Lemma 3.3, for every exponent — Confirmation (WP2)
$\Delta(P^m)=4m(m-1)P^{m-2}/|v-\zeta|^4$ for every $m\ge1$. For $m=1$ this is harmonicity of $P$. Hence
$|v-\zeta|^{2m}\Delta(P^m)=4m(m-1)(1-|v|^2)^{m-2}=4m\,w_m(v)$, where $w_m$ is the density of $\mu_m$. This is machine-checked.

### N80. $\int G\,d\mu$ without Lemma 2.1(a) — Simplification (WP2)
The circle means are $⨍_{|v|=r}G(w,v)=\log\max(r,|w|)$ for $0<r\le1$ (Jensen-type formula, in Mathlib). Polar coordinates then give
$\int_{\mathbb D}G(w,\cdot)\,d\mu=2\int_0^1r\log\max(r,|w|)\,dr=(|w|^2-1)/2$. The same computation gives $G(w,\cdot)\in L^1(\mu)$ and, by Tonelli,
$G\in L^1(\mu\otimes\mu)$.

### N81. Mollified Green kernel for Lemma 2.1(a) — Clarification (WP2; refines N6)
Let $K_\eta=\frac12\log(|v-w|^2+\eta)-\log|1-\bar wv|$. Then $\Delta K_\eta=2\eta/(|v-w|^2+\eta)^2$ exactly, and $G(w,\cdot)\le K_\eta\le\frac12\log5-\log(1-|w|)$
on $\mathbb D$. The radial derivative on $\mathbb T$ converges uniformly to $P(w,\cdot)$. So the classical representation formula is
a short limit argument from Green's second identity on the unit disc.

### N82. Regularity actually used in Lemmas 2.1 and 3.3 — Clarification (WP2)
The hypothesis "$C^2$ near $\overline{\mathbb D}$" enters only through two facts: $\varphi$ and $D\varphi$ are bounded on $\overline{\mathbb D}$, and
$\partial\varphi$, $\bar\partial\varphi$, $\partial\bar\partial\varphi$ are continuous there.

---

## Part IV — Completion of §4 (2026-12-28, WP10)

### N83. The boundary form of Corollary 4.3 for every $a$ with $a'\in A^p$ (l. 437–444) — Gap, closed
"Since the boundary values of $D^*a'$ are $(a(\zeta_1)-a(\zeta_2))/(\zeta_1-\zeta_2)$" (l. 435) is used to pass from $\|D^*a'\|_{H^p}$ to
the boundary integral, and N16 lists what this needs. It can be proved directly, without duality, the
M. Riesz theorem or the boundary theory of $H^p(\mathbb D^2)$: for $p\ge1$ and $a'\in A^p$,
$$\|a[z_1,z_2]\|^p_{H^p(\mathbb D^2)}=\int_{\mathbb T^2}\Big|\frac{a(\zeta_1)-a(\zeta_2)}{\zeta_1-\zeta_2}\Big|^pdm_2\quad\text{in }[0,\infty].$$
For "$\le$", pass to the boundary in one variable at a time: first in $z_2$ for fixed $z_1\in\mathbb D$, then in $z_1$
for fixed $z_2\in\mathbb T$. Each step uses only the monotonicity of circle means and dominated convergence. "$\ge$" is Fatou's
lemma.
*Resolution:* `hardyNormPow₂_divDiff₂_eq_radialLimit`, `douglas_radialLimit_le`, `douglas_radialLimit_eq_iff`,
blueprint 14, §4.

### N84. The pole on the circle — Clarification (WP10)
For $\zeta_2\in\mathbb T$ the slice $z\mapsto(a(z)-a(\zeta_2))/(z-\zeta_2)$ has its pole on the circle, and its dilations have no evident
integrable bound. Replace $\zeta_2$ by $(1+\varepsilon)\zeta_2$ in the denominator. The bound is then explicit, and on $\mathbb T$ the
modulus of the new quotient is at most the old one, since $|\zeta-\zeta_2|\le|\zeta-(1+\varepsilon)\zeta_2|$. So nothing is lost as
$\varepsilon\to0$.
*Resolution:* `lintegral_slice_fst_aux`, `lintegral_slice_fst_le`.

### N85. What $a(\zeta)$ means in `eq:boundary` (l. 441) — Clarification (WP10)
The paper does not say what $a(\zeta)$ is for $\zeta\in\mathbb T$. For $a'\in A^p$, $p\ge1$, the radial variation $V(\zeta)=\int_0^1|a'(t\zeta)|\,dt$ is in
$L^p(\mathbb T)$ (Jensen's inequality and polar coordinates). So the radial limit exists for a.e. $\zeta$, and $|a(r\zeta)|\le|a(0)|+V(\zeta)$ is the
dominating function of N83. Fatou's theorem is not needed. For $p>2$ the function $a$ even extends continuously to
$\overline{\mathbb D}$ (N16); this is not used and not formalized. For $p=2$ the same argument covers Douglas' formula for
every $a$ with $a'\in A^2$ (l. 453).
*Resolution:* `radialLimit`, `ae_tendsto_radialLimit`, `douglas_formula_radialLimit`.

### N86. One convexity statement gives all the quoted facts of §4.2 (l. 391–397) — Simplification (WP10)
The paper quotes the upper bound of Corollary 4.2, `eq:Bpd` and the monotonicity of $B_{p,d}$ in $d$. All follow from the
strict convexity of $x\mapsto\int_{\mathbb T}|b+\sqrt x\,\zeta|^pdm(\zeta)$ on $[0,\infty)$, for $p>2$ and $b\in\mathbb C$:
* equalizing two coefficients increases the moment strictly, which gives `eq:Bpd` and its uniqueness (all maximal
  $a$ have $|a_j|=d^{-1/2}$);
* $(0,a)$ is never maximal, so $B_{p,d}<B_{p,d+1}$;
* Jensen's inequality replaces the Steinhaus variables by Gaussians, so $B^p_{p,d}\le\Gamma(1+p/2)$, and the monotonicity makes this
  strict.
*Resolution:* `strictConvexOn_circleMoment`, `khinchinConstPow_eq`, `strictMono_khinchinConstPow`, `khinchin_inequality`,
`khinchin_upper_bound`, `khinchin_bounds`, blueprint 14, §§2–3.

### N87. The convexity in one real variable — Simplification (WP10)
The usual proof writes the derivative in $x$ as an area integral of $\Delta|w|^p=p^2|w|^{p-2}$ and uses that $|w|^{p-2}$ is
subharmonic. In the formalization $N_p(r)=\int|b+re^{i\theta}|^pd\theta$ and $R_p(r)=r\int|v|^{p-2}\langle v,e^{i\theta}\rangle d\theta$, $v=b+re^{i\theta}$, satisfy
$N_p'=\frac prR_p$ and $R_p'=p\,r\,N_{p-2}$, and the first derivative test is applied twice. The singular case $2<p<4$, where
$|w|^{p-4}$ appears in the second derivative, needs no separate treatment.
*Resolution:* `hasDerivAt_mom`, `hasDerivAt_mul_rad`, `strictMonoOn_mom`.

### N88. $d\ge2$ in Corollary 4.2 (l. 399) — Clarification (WP10)
The hypothesis $d\ge2$ is needed only for the strict lower bound: for $d=1$ both sides of it are equal to
$1/\Gamma(1+p/2)$. The upper bound holds for every $d$.
*Resolution:* `khinchin_upper_bound` has no hypothesis on $d$.

### N89. Optimality of $\Gamma(1+p/2)$ without the central limit theorem (l. 396–397) — Simplification (WP10)
$B^p_{p,d}\to\Gamma(1+p/2)$ follows from the two bounds of Corollary 4.2 and $d^s\Gamma(d)/\Gamma(d+s)\to1$.
*Resolution:* `tendsto_khinchinConstPow`.
