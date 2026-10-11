# Formalization notebook

Mistakes, gaps, clarifications and possible simplifications found in
[`paper/rudinfinal.tex`](../paper/rudinfinal.tex) (SHA-256 `0c1139e0…5f4`) while preparing and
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
`douglas_boundary(_eq_iff)` (boundary form, $a$ holomorphic near $\overline{\mathbb D}$).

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
* `eq:Bpd` and the upper bound in Corollary 4.2 (literature);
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

## Part II — Review stage

*(entries added after the independent reviews)*

## Part III — Implementation stage

*(entries added while proving the Lean statements)*
