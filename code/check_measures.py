"""Checks for Part I: the measures mu_a = sum_{k>=1} delta_{k-a}, a = 1/4 and a = 1/2.

Every counting and Riesz check uses exact integer or rational arithmetic.
Only the heat check uses floating point (mpmath, 40 digits).
"""
import sys
from fractions import Fraction as F
from math import comb, factorial, floor
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import check, finish

mp.mp.dps = 40
Q, H = F(1, 4), F(1, 2)


def powers(a, n, top):
    """Atoms (value, mass) of mu_a^{*n} up to top, by direct convolution."""
    atoms = {F(0): 1}
    for _ in range(n):
        new = {}
        for x, m in atoms.items():
            k = 1
            while x + k - a <= top:
                new[x + k - a] = new.get(x + k - a, 0) + m
                k += 1
        atoms = new
    return sorted(atoms.items())


# 1. Counting formula mu_a^{*n}([0,L]) = binom(floor(L + n a), n).
bad = 0
for a in (Q, H):
    for n in range(1, 6):
        tot = 0
        for x, m in powers(a, n, F(14)):
            tot += m
            bad += tot != comb(floor(x + n * a), n)
check("counting formula agrees with direct convolution (n=1..5)", bad == 0, f"{bad} mismatches")

# 2. Sharp Polya for mu_{1/4}: at the jump L = M - n/4 the count is binom(M,n).
worst, viol = (F(0), 0, 0), 0
for n in range(2, 61):
    for M in range(n, n + 400):
        L = M - n * Q
        r = F(comb(M, n) * factorial(n)) / L ** n
        viol += r > 1
        if r > worst[0]:
            worst = (r, n, M)
check("mu_1/4 satisfies sharp Polya at every jump, n=2..60, M<n+400", viol == 0,
      f"largest ratio {float(worst[0]):.6f} at n={worst[1]}, M={worst[2]}")
check("mu_1/4 fails at n=1", F(1) / (1 - Q) == F(4, 3), "ratio 4/3 at L=3/4")

# 3. mu_{1/2} fails for every n: explicit witness M = n^2 + n, L = M - n/2.
viol = 0
for n in range(1, 121):
    M = n * n + n
    viol += not F(comb(M, n) * factorial(n)) > (M - n * H) ** n
check("mu_1/2 fails sharp Polya at M=n^2+n, n=1..120", viol == 0, f"{viol} exceptions")
for n in (1, 2, 5, 10, 20):
    r, M = max((F(comb(M, n) * factorial(n)) / (M - n * H) ** n, -M) for M in range(n, n * n + 200))
    print(f"     n={n:2d}: largest ratio {float(r):.6f} at M={-M}")
check("the simpler witness M=n fails at n=6", factorial(6) < 3 ** 6, "720 < 729")

# 4. First Riesz mean: L^2/2 - R_1(mu_a;L) = (L-M)^2/2 + M(1/2-a) on [M-a, M+1-a].
bad = eq = neg = 0
for a in (Q, H):
    for j in range(1, 60 * 40):
        L = F(j, 40)
        R1 = sum((L - (k - a) for k in range(1, floor(L + a) + 1)), F(0))
        M = floor(L + a)
        d = L * L / 2 - R1
        bad += d != (L - M) ** 2 / 2 + M * (H - a)
        neg += d < 0 or (a == Q and d == 0)
        eq += a == H and d == 0
check("Riesz identity exact on 2 x 2399 rational points", bad == 0)
check("R_1 deficit strict for a=1/4, nonnegative for a=1/2", neg == 0,
      f"{eq} equality points for a=1/2, all integers")

# 5. Heat: Z_a(t) = e^{a t}/(e^t - 1) < 1/t.
m = {a: mp.mpf(0) for a in (Q, H)}
for i in range(-600, 301):
    t = mp.mpf(10) ** (mp.mpf(i) / 100)
    for a in m:
        m[a] = max(m[a], t * mp.exp(mp.mpf(a.numerator) / a.denominator * t) / mp.expm1(t))
for a, v in m.items():
    check(f"heat inequality strict, a={a}, t in [1e-6, 1e3]", v < 1, f"1 - max = {mp.nstr(1 - v, 4)}")
finish("check_measures.py")
