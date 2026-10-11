#!/usr/bin/env python3
"""Exact (symbolic) verification of Lemmas 1.2 and 3.4 on a polynomial test function
(from reviews/blueprint-review-05-06-green.md, Appendix A)."""
import sympy as sp
from exact_green import jcd_radial, rho
z1, z1b, z2, z2b = sp.symbols('z1 z1b z2 z2b')
d1 = lambda e: sp.diff(e, z1); d2 = lambda e: sp.diff(e, z2)
db1 = lambda e: sp.diff(e, z1b); db2 = lambda e: sp.diff(e, z2b)
dl, dlb = z1 - z2, z1b - z2b
def Lop(v, c1, c2): return dl*d1(d2(v)) + c1*d1(v) + c2*d2(v)
def Lbar(v, c1, c2): return dlb*db1(db2(v)) + sp.conjugate(c1)*db1(v) + sp.conjugate(c2)*db2(v)
def terms4(e): return list(sp.Poly(sp.expand(e), z1, z1b, z2, z2b).terms())

def GQ_integral(Q, k, swap=False):
    """int int G(z1,z2) Q dmu(z2) dmu_k(z1); swap=True puts mu_k on z2 instead."""
    tot = 0
    for (a, bb, c, d), cf in terms4(Q):
        if swap: a, bb, c, d = c, d, a, bb
        if a - bb + (c - d) != 0: continue
        tot += cf*sp.integrate(2*(k-1)*rho**(a+bb+1)*(1-rho**2)**(k-2)*jcd_radial(c, d), (rho, 0, 1))
    return sp.nsimplify(sp.simplify(tot))

def lhs_val(u, k):   # int_T int u(w,zeta) dnu_{k-1}(w) dm(zeta)
    return sum(cf*(1 if k == 2 else sp.Rational(1, sp.binomial(a + k - 2, a)))
               for (a, bb, c, d), cf in terms4(u) if c == d and a == bb)

def diag_val(u, k):  # int u(w,w) dmu_k
    return sum(cf/sp.binomial(a + c + k - 1, a + c) for (a, bb, c, d), cf in terms4(u) if a + c == bb + d)

u = 1 + z1*z2b + 2*z1**2*z1b*z2b**2 - sp.I*z2*z1b**2 + z1*z1b*z2*z2b + 3*z2**2*z2b \
    + 5*z1**3*z2b**2*z1b - 2*z2**2*z1b**3*z2b + z1**2*z1b**2*z2*z2b**2
for k in [2, 3, 4, 5]:
    Q = sp.expand(Lop(Lbar(u, -1, k-1), -1, k-1))
    gq, gq_sw = GQ_integral(Q, k), GQ_integral(Q, k, swap=True)
    lhs, dg = lhs_val(u, k), diag_val(u, k)
    print(k, 'diff', sp.simplify(lhs - (dg - sp.Rational(2, (k-1)**2)*gq)),
          '| swapped', sp.simplify(lhs - (dg - sp.Rational(2, (k-1)**2)*gq_sw)),
          '| 2/(k-1)', sp.simplify(lhs - (dg - sp.Rational(2, k-1)*gq)))
