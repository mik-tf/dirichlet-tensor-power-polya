"""Checks on explicit spectra: the square (0,pi)^2, its products, and a synthetic planar spectrum."""
import sys
from math import exp, pi, sqrt, lgamma, log
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import check, finish, log_L

VOL, K = pi ** 2, 90
j = np.arange(1, K + 1)
E1 = np.sort((j[:, None] ** 2 + j[None, :] ** 2).ravel()).astype(float)
E1 = E1[E1 <= K ** 2]
LMAX2 = 700.0
small = E1[E1 <= LMAX2]
E2 = np.sort((small[:, None] + small[None, :]).ravel())
E2 = E2[E2 <= LMAX2]


def R(ev, g, t):
    x = t - ev[ev < t]
    return float(np.sum(x ** g))


def cl(g, m, t, vol):
    return exp(log_L(g, m) + log(vol) + (g + m / 2) * log(t))


# 1. Step 1 on a grid, then Step 2 with that c_1. The square has u >= 2 in its spectrum.
us = np.linspace(0.05, 4000, 40000)
cs = np.concatenate([[0.0], np.cumsum(E1)])
idx = np.searchsorted(E1, us)
r1 = idx * us - cs[idx]
c1 = min(1.0, float(np.min((1 - r1 / (exp(log_L(1, 2)) * VOL * us ** 2)) * (1 + np.sqrt(us)))))
check("Step 1: a positive c_1 fits the square on (0,4000]", 0 < c1 <= 1, f"grid c_1 = {c1:.4f}")
viol, tight = 0, 0.0
for g in (1, 1.5, 2, 3, 5, 10, 20, 50):
    for t in np.linspace(1, 4000, 500):
        b = cl(g, 2, t, VOL) * (1 - c1 / (1 + sqrt(3 / (g + 2) * t)))
        r = R(E1, g, t) / b
        viol += r > 1 + 1e-12
        tight = max(tight, r)
check("Step 2: Beta-Jensen bound, 8 orders x 500 energies", viol == 0, f"largest ratio {tight:.5f}")

# 2. Slicing bound: N(product) = sum_l N(Omega; Lambda - mu_l) by direct count.
bad = 0
for t in np.linspace(5, LMAX2, 60):
    inner = np.searchsorted(E1, t - small[small <= t] , side="right").sum()
    bad += inner != np.searchsorted(E2, t, side="right")
check("slicing identity for N(Omega x Omega)", bad == 0)

# 3. Coherent-state lower bound with the product cut-off chi = min(1, dist/delta).
viol, top, cnt = 0, 0.0, 0
for dl in (0.05, 0.1, 0.2, 0.4, 0.8, 1.2):
    s = (np.arange(4000) + 0.5) / 4000 * dl
    n2 = (pi - 2 * dl) ** 2 + float(np.mean((s / dl) ** 2 * 4 * (pi - 2 * s)) * dl)
    g2 = (pi ** 2 - (pi - 2 * dl) ** 2) / dl ** 2
    for m, ev, tm in ((1, E1, 4000), (2, E2, LMAX2)):
        for beta in (1, 1.5, 2, 3.5, 6):
            for t in np.linspace(5, tm, 80):
                x = t - m * g2 / n2
                if x <= 0:
                    continue
                low = n2 ** m * exp(log_L(beta, 2 * m)) * x ** (beta + m)
                r = low / R(ev, beta, t)
                cnt += 1
                viol += r > 1
                top = max(top, r)
check("coherent-state lower bound on the square and its product", viol == 0, f"{cnt} cases, largest ratio {top:.4f}")

# 4. d=2 Term 2 bound on the square: R_{1/2} <= sqrt(2e/pi) times the classical value.
for m, ev, tm in ((1, E1, 4000), (2, E2, LMAX2)):
    D = 2 * m
    lim = sqrt(2 * np.e / pi)
    r = max(R(ev, 0.5, t) / cl(0.5, D, t, VOL ** m) for t in np.linspace(2, tm, 2000))
    check(f"d=2: R_1/2 <= sqrt(2e/pi) R_1/2^cl, D={D}", r <= lim, f"largest ratio {r:.4f}")

# 5. Synthetic planar spectrum: k + 0.6 sqrt(k), the first three moved to 2.4.
k = np.arange(1, 801)
S = k + 0.6 * np.sqrt(k)
S[:3] = 2.4


def top_ratio(ev, n, fact):
    ev = np.sort(ev)
    last = np.searchsorted(ev, ev, side="right")
    r = last * fact / ev ** n
    i = int(np.argmax(r))
    return float(r[i]), float(ev[i])


S2 = (S[:, None] + S[None, :]).ravel()
S2 = S2[S2 <= 800]
s = S[S <= 120]
S3 = (s[:, None, None] + s[None, :, None] + s[None, None, :]).ravel()
S3 = S3[S3 <= 120]
r = [top_ratio(S, 1, 1), top_ratio(S2, 2, 2), top_ratio(S3, 3, 6)]
us = np.linspace(0.01, 800, 400001)
cs = np.concatenate([[0.0], np.cumsum(S)])
idx = np.searchsorted(S, us)
rr = float(np.max((idx * us - cs[idx]) / (us ** 2 / 2)))
check("synthetic spectrum fails at n=1", r[0][0] > 1, f"ratio {r[0][0]:.4f} at Lambda={r[0][1]:.2f}")
check("synthetic spectrum has a strict R_1 bound", rr < 1, f"largest R_1 ratio {rr:.4f}")
check("synthetic spectrum holds at n=2 (Lambda <= 800)", r[1][0] < 1, f"largest ratio {r[1][0]:.4f}")
check("synthetic spectrum holds at n=3 (Lambda <= 120)", r[2][0] < 1, f"largest ratio {r[2][0]:.4f}")
finish("check_spectral.py")
