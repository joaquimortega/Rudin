#!/usr/bin/env python3
"""Exact symbolic checks of the algebraic identities used in rudinfinal.tex.

Wirtinger calculus is modelled by treating z_j and conj(z_j) as independent
symbols (z1, z2, w1, w2 with w_j standing for conj z_j).
"""
import sympy as sp

x, eps, q = sp.symbols('x epsilon q', positive=True)

# --- Lemma 2.3: A, B, C and the discriminant -------------------------------
phi = (x + eps)**q
A = sp.diff(x * sp.diff(phi, x), x)
B = sp.diff(A, x)
C = sp.diff(x * B, x)
disc = sp.simplify(A * C - x * B**2)
claimed = q**2 * (q - 1) * eps * (x + eps)**(2*q - 6) * (2*eps**2 + 2*q*eps*x + q*(q - 1)*x**2)
assert sp.simplify(disc / claimed) == 1, disc
assert sp.simplify(A - q*(x+eps)**(q-2)*(q*x+eps)) == 0
assert sp.simplify(B - q*(q-1)*(x+eps)**(q-3)*(q*x+2*eps)) == 0
assert sp.simplify(C - q*(q-1)*(x+eps)**(q-4)*(q*(q-1)*x**2+4*(q-1)*eps*x+2*eps**2)) == 0
# limits as eps -> 0 (x > 0)
A0, B0, C0 = [sp.simplify(e.subs(eps, 0)) for e in (A, B, C)]
assert sp.simplify(A0 - q**2*x**(q-1)) == 0
assert sp.simplify(B0 - q**2*(q-1)*x**(q-2)) == 0
assert sp.simplify(C0 - q**2*(q-1)**2*x**(q-2)) == 0
print('Lemma 2.3 discriminant identity and eps->0 limits: OK')

# --- Wirtinger model --------------------------------------------------------
z1, z2, w1, w2 = sp.symbols('z1 z2 w1 w2')
c1, c2 = sp.symbols('c1 c2')
d1 = lambda e: sp.diff(e, z1)
d2 = lambda e: sp.diff(e, z2)
db1 = lambda e: sp.diff(e, w1)
db2 = lambda e: sp.diff(e, w2)
delta, deltab = z1 - z2, w1 - w2

def Lop(u, a=c1, b=c2):
    return delta*d1(d2(u)) + a*d1(u) + b*d2(u)

def Lbar(u, a=c1, b=c2):
    return deltab*db1(db2(u)) + sp.conjugate(a)*db1(u) + sp.conjugate(b)*db2(u)

# L_k expansion: d2(delta^{2-k} d1(delta^{k-1} u)) = delta d1 d2 u - d1 u + (k-1) d2 u
k = sp.symbols('k')
U = sp.Function('U')(z1, z2, w1, w2)
lhs = d2(delta**(2-k) * d1(delta**(k-1) * U))
rhs = delta*d1(d2(U)) - d1(U) + (k-1)*d2(U)
assert sp.simplify(sp.expand(lhs - rhs)) == 0
print('Expansion of L_k (eq:Lkdef): OK')

# 16 Q_k u = Delta_2(|delta|^{4-2k} Delta_1(|delta|^{2k-2} u)), Delta_j = 4 d_j db_j
Lap1 = lambda e: 4*d1(db1(e))
Lap2 = lambda e: 4*d2(db2(e))
ad = delta*deltab
for kk in [2, 3, 4, 5]:
    Qk = Lop(Lbar(U, -1, kk-1), -1, kk-1)
    rhs = Lap2(ad**(2-kk) * Lap1(ad**(kk-1) * U))
    assert sp.simplify(sp.expand(16*Qk - rhs)) == 0, kk
    # W_k := |delta|^{4-2k} Delta_1(|delta|^{2k-2} u), regular expression
    W = sp.expand(sp.simplify(ad**(2-kk) * Lap1(ad**(kk-1) * U)))
    Wreg = 4*((kk-1)**2*U + (kk-1)*(deltab*db1(U) + delta*d1(U)) + ad*d1(db1(U)))
    assert sp.simplify(W - sp.expand(Wreg)) == 0, kk
    # commutation L Lbar = Lbar L
    assert sp.simplify(sp.expand(Lop(Lbar(U, -1, kk-1), -1, kk-1) - Lbar(Lop(U, -1, kk-1), -1, kk-1))) == 0
print('16 Q_k u = Delta_2(|d|^{4-2k} Delta_1(|d|^{2k-2} u)) and W_k formula for k=2..5: OK')

# --- Lemma 2.3 quadratic formula for Q u, generic constants, concrete f -----
def check_quadratic(f, qq, ca, cb, pts):
    fb = f.subs({z1: w1, z2: w2}, simultaneous=True)
    fb = fb.subs(sp.I, -sp.I) if fb.has(sp.I) else fb
    ee = sp.Rational(1, 3)
    xx = f*fb
    u = (xx + ee)**qq
    Qu = Lbar(Lop(u, ca, cb), ca, cb)
    Lf = Lop(f, ca, cb)
    Lfb = Lbar(fb, ca, cb)
    E = delta*d1(f)*d2(f)
    Eb = deltab*db1(fb)*db2(fb)
    Aq = qq*(xx+ee)**(qq-2)*(qq*xx+ee)
    Bq = qq*(qq-1)*(xx+ee)**(qq-3)*(qq*xx+2*ee)
    Cq = qq*(qq-1)*(xx+ee)**(qq-4)*(qq*(qq-1)*xx**2+4*(qq-1)*ee*xx+2*ee**2)
    formula = Aq*Lf*Lfb + f*Bq*Lf*Eb + fb*Bq*E*Lfb + Cq*E*Eb
    for (a1, a2) in pts:
        sub = {z1: a1, z2: a2, w1: sp.conjugate(a1), w2: sp.conjugate(a2)}
        v1 = complex(sp.N(Qu.subs(sub), 30))
        v2 = complex(sp.N(formula.subs(sub), 30))
        assert abs(v1 - v2) < 1e-12 * max(1, abs(v1)), (v1, v2)
        assert v1.real >= -1e-12 and abs(v1.imag) < 1e-12 * max(1, abs(v1))

pts = [(sp.Rational(1, 3) + sp.I/5, -sp.Rational(1, 2) + sp.I/7),
       (sp.Rational(2, 5), sp.Rational(1, 9) - sp.I/3),
       (-sp.Rational(1, 4) - sp.I/2, sp.Rational(3, 5))]
f = 1 + 2*z1 - z2**2 + sp.I*z1*z2 + z1**3/3
for qq in [sp.Rational(3, 2), sp.Rational(5, 2), sp.Rational(7, 3)]:
    check_quadratic(f, qq, -1, 1, pts)          # L = L_2
    check_quadratic(f, qq, -1, 2, pts)          # L_3
    check_quadratic(f, qq, -1, 4, pts)          # L_5
print('Lemma 2.3/3.5 quadratic formula and positivity at sample points: OK')

# --- h_q identity: L(f^q) = q f^{q-2} h with h = f Lf + (q-1) delta d1f d2f -
fq = sp.Function('F')(z1, z2)
qq = sp.symbols('qq')
lhs = Lop(fq**qq, -1, 1)
h = fq*Lop(fq, -1, 1) + (qq-1)*delta*d1(fq)*d2(fq)
assert sp.simplify(sp.powsimp(sp.expand(lhs/fq**(qq-2) - qq*h), force=True)) == 0
g = fq + qq*delta*d1(fq)
assert sp.simplify(sp.powsimp(sp.expand(d1(delta*fq**qq)/fq**(qq-1) - g), force=True)) == 0
assert sp.simplify(sp.expand(fq*d2(g) + (qq-1)*g*d2(fq) - qq*h)) == 0
print('Rigidity identities (h_q, g): OK')

# Symmetry: h_q(f o swap) = - h_q(f) o swap
F2 = sp.Function('F')
fs = F2(z2, z1)
hs = fs*Lop(fs, -1, 1) + (qq-1)*delta*d1(fs)*d2(fs)
a, b = sp.symbols('a b')
Fab = F2(a, b)
hab = (Fab*((a-b)*sp.diff(Fab, a, b) - sp.diff(Fab, a) + sp.diff(Fab, b))
       + (qq-1)*(a-b)*sp.diff(Fab, a)*sp.diff(Fab, b))
hswap = hab.subs({a: z2, b: z1}, simultaneous=True)
assert sp.simplify(sp.expand((hs + hswap).doit())) == 0
print('Antisymmetry of h_q under swap: OK')

# --- Lemma 3.3 direct computation: |w-zeta|^{2k-2} Lap(P^{k-1}) = 4(k-1)(k-2)(1-|w|^2)^{k-3}
w, wb = sp.symbols('w wb')
zeta = sp.exp(sp.I*sp.Rational(7, 10))
zetab = sp.exp(-sp.I*sp.Rational(7, 10))
P = (1 - w*wb)/((w - zeta)*(wb - zetab))
for kk in [3, 4, 5, 6]:
    expr = ((w-zeta)*(wb-zetab))**(kk-1) * 4*sp.diff(P**(kk-1), w, wb)
    target = 4*(kk-1)*(kk-2)*(1 - w*wb)**(kk-3)
    assert sp.simplify(expr - target) == 0, kk
print('Lemma 3.3 Laplacian of P^{k-1}: OK')
# (k-1) P^{k-1} dmu = P |w-zeta|^{4-2k} dmu_k
for kk in [3, 4, 5]:
    lhs = (kk-1)*P**(kk-1)
    rhs = P*((w-zeta)*(wb-zetab))**(2-kk)*(kk-1)*(1-w*wb)**(kk-2)
    assert sp.simplify(lhs - rhs) == 0
print('Lemma 3.4 measure identity: OK')

# --- Corollary 4.1 / eq:binom with s = n p/2 -------------------------------
s, dd = sp.symbols('s d', positive=True)
r = sp.symbols('r', positive=True)
mom = sp.integrate((dd-1)*(1-r**2)**(dd-2)*r**(2*s)*2*r, (r, 0, 1), conds='none')
assert sp.simplify(sp.gammasimp(mom - sp.gamma(dd)*sp.gamma(1+s)/sp.gamma(dd+s))) == 0
print('eq:binom moment formula: OK')

# --- 16 Q_k u = Delta_2 W_k u with the regular W_k, symbolic k ---------------
kk = sp.symbols('kk')
Wreg = 4*((kk-1)**2*U + (kk-1)*(deltab*db1(U) + delta*d1(U)) + ad*d1(db1(U)))
Qk = Lop(Lbar(U, -1, kk-1), -1, kk-1)
# Lbar with conjugate constants: kk is real, so conj(kk-1) = kk-1
Qk = Qk.subs(sp.conjugate(kk), kk)
assert sp.simplify(sp.expand(Lap2(Wreg) - 16*Qk)) == 0
print('16 Q_k u = Delta_2 W_k u for symbolic k (regular W_k): OK')
