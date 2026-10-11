#!/usr/bin/env python3
"""Exact (symbolic) verification of Lemmas 2.1(a), 2.1(b), 3.3 on polynomial test functions."""
import sympy as sp

z, zb = sp.symbols('z zb')
rho, r = sp.symbols('rho r', positive=True)
U = sp.symbols('U')   # e^{i alpha}, |U| = 1

def monomials(expr, x, xb):
    p = sp.Poly(sp.expand(expr), x, xb)
    return [(m[0], m[1], c) for m, c in p.terms()]

def jcd_radial(c, d):
    """J_{c,d}(rho e^{i alpha}) := int_D G(z1,z2) z2^c zb2^d dmu(z2) = e^{i m alpha} f(rho), m=c-d."""
    m = c - d
    if m == 0:
        A = 2*(sp.log(rho)*rho**(2*c+2)/(2*c+2) + sp.integrate(r**(2*c+1)*sp.log(r), (r, rho, 1)))
        B = 0
    else:
        am = abs(m)
        A = -sp.Rational(1, am)*(sp.integrate(r**(c+d+1)*(r/rho)**am, (r, 0, rho))
                                 + sp.integrate(r**(c+d+1)*(rho/r)**am, (r, rho, 1)))
        B = -rho**am/(2*am*(max(c, d)+1))
    return sp.simplify(A - B)

def lap(e, x, xb):
    return 4*sp.diff(e, x, xb)

# Lemma 2.1(a), symbolic in rho = |w| and U = e^{i arg w}
phi = 1 + 2*z*zb**2 - 3*zb + z**2*zb**2/2 + sp.I*z**3 + z*zb + 5*z**3*zb - 7*zb**4*z
w, wb = rho*U, rho/U
lhs = phi.subs({z: w, zb: wb})
poiss = sum(cf*(w**(c-d) if c >= d else wb**(d-c)) for c, d, cf in monomials(phi, z, zb))
gpart = sum(cf*U**(c-d)*jcd_radial(c, d) for c, d, cf in monomials(lap(phi, z, zb), z, zb))
print('Lemma 2.1(a) residual:', sp.simplify(sp.expand(lhs - poiss - gpart/2)))

# Lemmas 2.1(b), 3.3 via w = zeta(1 + s e^{ib}), b in (pi/2, 3pi/2), 0 < s < -2 cos b
s, b = sp.symbols('s b', real=True)
E = sp.symbols('E')    # e^{ib}
def P_weighted_integral(F, zeta, k):
    zetab = sp.conjugate(zeta)
    Fw = sp.expand(F.subs({z: zeta*(1 + s*E), zb: zetab*(1 + s/E)}))
    cosb = (E + 1/E)/2
    integrand = sp.expand(sp.cancel((-(2*cosb + s))**(k-1) * Fw / s**(k-2)))   # P^(k-1) F * s
    inner = sp.expand(sp.integrate(integrand, (s, 0, -2*cosb)))
    val = sp.integrate(sp.expand(inner.subs(E, sp.exp(sp.I*b))), (b, sp.pi/2, 3*sp.pi/2))
    return sp.nsimplify(sp.simplify(val/sp.pi))

def circle_mean(F):
    return sum(cf for c, d, cf in monomials(F, z, zb) if c == d)

def mu_weight_mean(F, j):   # int F dmu_j, j >= 2 (eq:binom)
    return sum(cf/sp.binomial(c + j - 1, c) for c, d, cf in monomials(F, z, zb) if c == d)

phi2 = 1 + 2*z*zb**2 - 3*zb + z**2*zb**2/2 + sp.I*z**3 + z*zb
for zeta in [sp.Integer(1), sp.Rational(3, 5) + sp.Rational(4, 5)*sp.I]:
    zetab = sp.conjugate(zeta)
    for k in [2, 3, 4]:
        V = ((z - zeta)*(zb - zetab))**(k-1)*phi2
        rhs = P_weighted_integral(lap(V, z, zb), zeta, k)/(4*(k-1))
        lhsv = circle_mean(phi2) if k == 2 else mu_weight_mean(phi2, k-1)
        print('k=%d zeta=%s: lhs=%s rhs=%s' % (k, zeta, lhsv, sp.simplify(rhs)))
