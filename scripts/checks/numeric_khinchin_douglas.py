#!/usr/bin/env python3
"""Numerical sanity checks of the identities behind Corollaries 4.2 (upper bound) and 4.3
(boundary form); see `blueprint/modules/14-khinchin-upper-douglas-boundary.md`.

1. d/dr int |b+r z|^p dm = (p/r) R_p(r),  d/dr R_p(r) = p r int |b+r z|^(p-2) dm, with
   R_p(r) = int |v|^(p-2) <v, r z> dm, v = b + r z.
2. x -> int |b + sqrt(x) z|^p dm is strictly convex on [0, oo) (p > 2).
3. Equalizing two coefficients increases int |b + a0 w0 + a1 w1|^p.
4. int |b + c z|^p dm <= E |b + c G|^p, G standard complex Gaussian, and E |G|^p = Gamma(1+p/2).
5. ||a[z]||_{H^p}^p = int_{T^2} |(a(z1)-a(z2))/(z1-z2)|^p for a(z) = z^2 + (1-z)^s (not
   holomorphic near the closed disc), and the inequality of Corollary 4.3 (equality for p = 2).
"""
import math
import numpy as np

N = 4096
Z = np.exp(2j * np.pi * (np.arange(N) + 0.5) / N)
rng = np.random.default_rng(0)


def mean(b, r, p):
    return np.mean(np.abs(b + r * Z) ** p)


def R(b, r, p):
    v = b + r * Z
    return np.mean(np.abs(v) ** (p - 2) * (v * np.conj(r * Z)).real)


worst = 0.0
for p in (2.3, 3.0, 5.5):
    for b in (0.0, 0.4, 1.0 + 0.5j):
        for r in (0.3, 0.9, 1.7):
            h = 1e-5
            d1 = (mean(b, r + h, p) - mean(b, r - h, p)) / (2 * h)
            d2 = (R(b, r + h, p) - R(b, r - h, p)) / (2 * h)
            worst = max(worst, abs(d1 - p / r * R(b, r, p)), abs(d2 - p * r * mean(b, r, p - 2)))
print(f"1. derivative identities: max error {worst:.1e}")

gap = np.inf
for p in (2.1, 3.0, 5.5):
    for b in (0.0, 0.4, 1.0, 2.0):
        x = np.linspace(0, 6, 61)
        f = np.array([mean(b, math.sqrt(t), p) for t in x])
        gap = min(gap, np.min(f[2:] - 2 * f[1:-1] + f[:-2]))
print(f"2. smallest second difference: {gap:.2e} (> 0)")

gap = np.inf
W = np.exp(2j * np.pi * (np.arange(256) + 0.5) / 256)
w0, w1 = np.meshgrid(W, W)
for p in (2.1, 3.0, 5.5):
    for b in (0.0, 0.4, 1.0, 2.0):
        for t in (0.0, 0.2, 0.5, 0.65):
            u = np.mean(np.abs(b + math.sin(t) * w0 + math.cos(t) * w1) ** p)
            e = np.mean(np.abs(b + math.sqrt(0.5) * (w0 + w1)) ** p)
            gap = min(gap, e - u)
print(f"3. smallest gain by equalizing: {gap:.2e} (> 0)")

gap, err = np.inf, 0.0
t, wt = np.polynomial.laguerre.laggauss(60)
for p in (2.1, 3.0, 5.5):
    err = max(err, abs(np.sum(wt * t ** (p / 2)) / math.gamma(1 + p / 2) - 1))
    for b in (0.0, 0.4, 1.0, 2.0):
        for c in (0.3, 1.0):
            g = sum(w * mean(b, c * math.sqrt(s), p) for s, w in zip(t, wt))
            gap = min(gap, g - mean(b, c, p))
print(f"4. smallest Gaussian gain: {gap:.2e} (> 0); moment, relative error {err:.1e}")

n = 1500
z1 = np.exp(2j * np.pi * (np.arange(n) + 0.25) / n)
z2 = np.exp(2j * np.pi * (np.arange(n) + 0.75) / n)
A, B = np.meshgrid(z1, z2)
xs, ws = np.polynomial.legendre.leggauss(400)
for s, p in ((0.8, 3.0), (0.7, 2.5), (0.6, 2.0)):
    a = lambda z: z ** 2 + np.exp(s * np.log(1 - z))
    bd = np.mean(np.abs((a(A) - a(B)) / (A - B)) ** p)
    r = 0.999
    hp = np.mean(np.abs((a(r * A) - a(r * B)) / (r * (A - B))) ** p)
    rr = 1 - ((1 - xs) / 2) ** 3                # nodes accumulate at the circle
    jac = 3 * ((1 - xs) / 2) ** 2 / 2
    th = np.exp(2j * np.pi * (np.arange(6000) + 0.5) / 6000)
    ap = np.array([np.mean(np.abs(2 * q * th - s * np.exp((s - 1) * np.log(1 - q * th))) ** p) for q in rr])
    berg = np.sum(ws * jac * 2 * rr * ap)
    print(f"5. s={s}, p={p}: |a'|_Ap^p = {berg:.4f}, r=0.999 mean = {hp:.4f}, boundary = {bd:.4f}")
