"""Checks for the constants of Part II: telescoping, Markov factor, d=2 constant, Gautschi, c_d."""
import sys
from fractions import Fraction as F
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import check, finish

mp.mp.dps = 50


def G(k):
    """Gamma(k/2) = q * sqrt(pi)^e, returned as (q, e) exactly."""
    q, e = F(1), k % 2
    j = k
    while j > 2:
        j -= 2
        q *= F(j, 2)
    return q, e


def L_exact(two_g, m):
    """L_{g,m} (4 pi)^{m/2} as (q, e), with g = two_g / 2."""
    (a, x), (b, y) = G(two_g + 2), G(two_g + 2 + m)
    return a / b, x - y


def L(g, m):
    return mp.gamma(g + 1) / ((4 * mp.pi) ** (mp.mpf(m) / 2) * mp.gamma(g + 1 + mp.mpf(m) / 2))


# 1. (prod_{j<k} L_{jd/2,d}) L_{kd/2,d-1} L_{kd/2+(d-1)/2,(n-1-k)d} = L_{0,nd-1}.
cases = bad = 0
for d in range(2, 9):
    for n in range(2, 26):
        for k in range(1, n):
            q, e = F(1), 0
            for two_g, m in [(j * d, d) for j in range(k)] + [(k * d, d - 1), (k * d + d - 1, (n - 1 - k) * d)]:
                a, x = L_exact(two_g, m)
                q, e = q * a, e + x
            cases += 1
            bad += (q, e) != L_exact(0, n * d - 1)
check("Gamma telescoping, exact rational arithmetic, d=2..8, n<=25", bad == 0, f"{cases} cases, error exactly 0")

err = mp.mpf(0)
for d in (2, 3, 5):
    for n in (10, 100, 200):
        for k in (1, n // 2, n - 1):
            p = mp.mpf(1)
            for j in range(k):
                p *= L(mp.mpf(j * d) / 2, d)
            g = mp.mpf(k * d) / 2
            p *= L(g, d - 1) * L(g + mp.mpf(d - 1) / 2, (n - 1 - k) * d)
            err = max(err, abs(p / L(0, n * d - 1) - 1))
check("Gamma telescoping, 50-digit floats up to n=200", err < mp.mpf("1e-15"), f"max relative error {mp.nstr(err, 3)}")

# 2. Markov factor (1 + 2/D)^{D/2} < e, increasing.
v = [(1 + mp.mpf(2) / D) ** (mp.mpf(D) / 2) for D in list(range(1, 5001)) + [10 ** 5, 10 ** 7]]
check("Markov factor increases and stays below e", all(a < b for a, b in zip(v, v[1:])) and v[-1] < mp.e,
      f"e - max = {mp.nstr(mp.e - v[-1], 4)} at D=1e7")
f = max(abs((L(0, D) ** -1 * L(1, D) * (1 + mp.mpf(2) / D) ** (1 + mp.mpf(D) / 2)
        / (mp.mpf(2) / D)) / (1 + mp.mpf(2) / D) ** (mp.mpf(D) / 2) - 1) for D in range(1, 400))
check("R_1 to N transfer loses exactly (1+2/D)^{D/2}", f < mp.mpf("1e-40"), f"max relative error {mp.nstr(f, 3)}")

# 3. d=2 constant. q(D) = L_{1,D}/(2 L_{1/2,D}) (1+1/D)^{1+D/2} sqrt(D), limit sqrt(2e/pi).
lim = mp.sqrt(2 * mp.e / mp.pi)


def q(D):
    D = mp.mpf(D)
    r = mp.gamma(2) / mp.gamma(mp.mpf(3) / 2) * mp.exp(mp.loggamma(D / 2 + mp.mpf(3) / 2) - mp.loggamma(D / 2 + 2))
    return r / 2 * (1 + 1 / D) ** (1 + D / 2) * mp.sqrt(D)


v = [q(D) for D in range(2, 4001)] + [q(10 ** 5), q(10 ** 7)]
check("d=2 factor increases to, and stays below, sqrt(2e/pi) < 1.316",
      all(a < b for a, b in zip(v, v[1:])) and v[-1] < lim < mp.mpf("1.316"),
      f"q(2)={mp.nstr(v[0], 8)}, q(1e7)={mp.nstr(v[-1], 8)}, limit={mp.nstr(lim, 10)}")
bad = 0
for D in range(2, 60, 2):
    al = 1 + mp.mpf(1) / D
    for i in range(0, 1001):
        x = al * i / 1000
        bad += mp.sqrt(max(1 - x, 0)) > (al - x) / (2 * mp.sqrt(al - 1)) + mp.mpf("1e-45")
check("tangent bound sqrt(1-x)_+ <= (alpha-x)_+/(2 sqrt(alpha-1))", bad == 0)

# 4. Gautschi: sqrt(g+1+d/2) L_{g,d}/L_{g,d-1} >= 1/sqrt(4 pi).
lo = min(mp.sqrt(g + 1 + mp.mpf(d) / 2) * L(g, d) / L(g, d - 1) * mp.sqrt(4 * mp.pi)
         for d in range(2, 9) for g in [mp.mpf(i) / 2 for i in range(0, 200)])
check("Gautschi step", lo >= 1, f"min normalised value {mp.nstr(lo, 8)}")

# 5. Accumulated deficit: sum_k 1/(1+sqrt((d+4)/(kd+4) x)) >= c min(n, n^{3/2}/sqrt(x)), x = 2 Lambda.
c, lo = 1 / (4 * mp.sqrt(12)), mp.inf
for d in (2, 3, 4, 8):
    for n in list(range(1, 41)) + [100, 400]:
        for e in range(-4, 25):
            Lam = mp.mpf(n) * mp.mpf(10) ** (mp.mpf(e) / 4)
            s = mp.fsum(1 / (1 + mp.sqrt(mp.mpf(d + 4) / (k * d + 4) * 2 * Lam)) for k in range(1, n + 1))
            lo = min(lo, s / min(mp.mpf(n), mp.mpf(n) ** 1.5 / mp.sqrt(Lam)))
check("deficit sum >= c_d min(n, n^{3/2} Lambda^{-1/2}), c_d = 1/(4 sqrt 12)", lo > c,
      f"grid minimum {mp.nstr(lo, 5)} against {mp.nstr(c, 5)}")
finish("check_constants.py")
