#!/usr/bin/env python3
"""Numerical sanity checks of the Green-type identities of rudinfinal.tex.

Test functions are polynomials in z, conj z (not holomorphic), so all derivatives are
computed exactly with sympy, and integrals by tensor Gauss quadrature in polar coordinates.
The checks confirm Lemma 2.1(a),(b), Lemma 3.3 and Lemmas 1.2 / 3.4 (normalizations,
constants and the placement of the measures mu, mu_k).
"""
import numpy as np
import sympy as sp

z, zb = sp.symbols('z zb')
rng = np.random.default_rng(1)

# Gauss-Legendre in r on (0,1) and trapezoid in theta (periodic -> spectral)
def disc_nodes(nr=60, nt=96):
    x, w = np.polynomial.legendre.leggauss(nr)
    r = (x + 1) / 2; wr = w / 2
    t = 2*np.pi*np.arange(nt)/nt; wt = np.full(nt, 1/nt)
    R, T = np.meshgrid(r, t, indexing='ij')
    W = (wr[:, None]*wt[None, :]) * 2*R          # d mu = (1/pi) r dr dtheta = 2 r dr dtheta/(2 pi)
    return (R*np.exp(1j*T)).ravel(), W.ravel()

def circle_nodes(nt=256):
    t = 2*np.pi*np.arange(nt)/nt
    return np.exp(1j*t), np.full(nt, 1/nt)

def lap(expr):              # Delta = 4 d dbar
    return 4*sp.diff(expr, z, zb)

def num(expr, *vars_):
    return sp.lambdify(vars_, expr, 'numpy')

P = lambda w, zeta: (1 - abs(w)**2)/abs(zeta - w)**2
G = lambda a, b: np.log(np.abs((a - b)/(1 - a*np.conj(b))))

phi = 1 + 2*z*zb**2 - 3*zb + z**2*zb**2/2 + sp.I*z**3 + z*zb
fphi = num(phi, z, zb)
W, Wt = disc_nodes(80, 128)
C, Ct = circle_nodes(512)
ev = lambda f, x: f(x, np.conj(x))

# Lemma 2.1(a) at a few interior points (log singularity handled by fine quadrature)
for w0 in [0.3+0.2j, -0.5j, 0.6]:
    lhs = ev(fphi, np.array([w0]))[0]
    rhs = np.sum(P(w0, C)*ev(fphi, C)*Ct) + 0.5*np.sum(G(w0, W)*ev(num(lap(phi), z, zb), W)*Wt)
    print('2.1(a) w=%s: lhs=%.6f%+.6fi  rhs=%.6f%+.6fi' % (w0, lhs.real, lhs.imag, rhs.real, rhs.imag))

# Lemma 2.1(b) and Lemma 3.3 for zeta on T
Wf, Wft = disc_nodes(200, 400)
for zeta in [1.0, np.exp(0.7j)]:
    zs, zsb = sp.nsimplify(complex(zeta).real) + sp.I*sp.nsimplify(round(complex(zeta).imag, 12)), None
    Zs = complex(zeta)
    for k in [2, 3, 4]:
        V = ((z - Zs)*(zb - np.conj(Zs)))**(k-1) * phi
        lapV = num(sp.expand(lap(V)), z, zb)
        rhs = np.sum(P(Wf, Zs)**(k-1)*ev(lapV, Wf)*Wft)/(4*(k-1))
        if k == 2:
            lhs = np.sum(ev(fphi, C)*Ct)
        else:
            dens = (k-2)*(1-np.abs(Wf)**2)**(k-3)
            lhs = np.sum(ev(fphi, Wf)*dens*Wft)
        print('Lemma %s k=%d zeta=%s: lhs=%.6f%+.6fi rhs=%.6f%+.6fi' % ('2.1(b)' if k == 2 else '3.3', k, np.round(Zs, 3), lhs.real, lhs.imag, rhs.real, rhs.imag))

# Lemma 1.2 and 3.4: u polynomial in z1, z1bar, z2, z2bar
z1, z1b, z2, z2b = sp.symbols('z1 z1b z2 z2b')
u = 1 + z1*z2b + 2*z1**2*z1b*z2b**2 - sp.I*z2*z1b**2 + z1*z1b*z2*z2b + 3*z2**2*z2b
d1 = lambda e: sp.diff(e, z1); d2 = lambda e: sp.diff(e, z2)
db1 = lambda e: sp.diff(e, z1b); db2 = lambda e: sp.diff(e, z2b)
dl, dlb = z1 - z2, z1b - z2b
def Lk(v, k): return dl*d1(d2(v)) - d1(v) + (k-1)*d2(v)
def Lkb(v, k): return dlb*db1(db2(v)) - db1(v) + (k-1)*db2(v)
fu = num(u, z1, z1b, z2, z2b)
Wa, Wat = disc_nodes(40, 64)
Z1, Z2 = np.meshgrid(Wa, Wa, indexing='ij'); M1, M2 = np.meshgrid(Wat, Wat, indexing='ij')
mask = np.abs(Z1 - Z2) > 0
for k in [2, 3, 4]:
    Qk = num(sp.expand(Lk(Lkb(u, k), k)), z1, z1b, z2, z2b)
    Qv = Qk(Z1, np.conj(Z1), Z2, np.conj(Z2))
    dens1 = (k-1)*(1-np.abs(Z1)**2)**(k-2)       # mu_k in z1
    gterm = np.sum(np.where(mask, G(Z1, Z2), 0)*Qv*M1*M2*dens1)
    diag = np.sum(fu(Wf, np.conj(Wf), Wf, np.conj(Wf))*(k-1)*(1-np.abs(Wf)**2)**(k-2)*Wft)
    if k == 2:
        Cc1, Cc2 = np.meshgrid(C, C, indexing='ij'); T1, T2 = np.meshgrid(Ct, Ct, indexing='ij')
        lhs = np.sum(fu(Cc1, np.conj(Cc1), Cc2, np.conj(Cc2))*T1*T2)
    else:
        Dw, Dwt = disc_nodes(80, 128)
        A1, A2 = np.meshgrid(Dw, C, indexing='ij'); B1, B2 = np.meshgrid(Dwt, Ct, indexing='ij')
        lhs = np.sum(fu(A1, np.conj(A1), A2, np.conj(A2))*(k-2)*(1-np.abs(A1)**2)**(k-3)*B1*B2)
    rhs = diag - 2/(k-1)**2*gterm
    print('Lemma %s k=%d: lhs=%.5f%+.5fi rhs=%.5f%+.5fi' % ('1.2' if k == 2 else '3.4', k, lhs.real, lhs.imag, rhs.real, rhs.imag))
