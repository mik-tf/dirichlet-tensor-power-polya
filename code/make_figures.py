"""Draw the three figures of the paper into ../figures as PDF and PNG."""
from math import comb, factorial
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent.parent / "figures"
BLUE, ORANGE, GREEN, GREY = "#0072B2", "#D55E00", "#009E73", "#555555"
plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 9.5,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "legend.frameon": False, "pdf.fonttype": 42})


def save(fig, name):
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(OUT / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def fig_measures():
    """Ratio of the n-th power count to L^n/n! for a = 1/4 and a = 1/2."""
    fig, axes = plt.subplots(1, 2, figsize=(6.9, 2.9), sharey=True)
    for ax, a, name in ((axes[0], 0.25, "1/4"), (axes[1], 0.5, "1/2")):
        x = np.linspace(0.02, 14, 6000)
        for n, c, ls in ((1, ORANGE, "-"), (2, BLUE, "-"), (5, GREEN, "--")):
            r = [comb(int(np.floor(L + n * a)), n) * factorial(n) / L ** n for L in x]
            ax.plot(x, r, color=c, ls=ls, lw=1.2, label=f"$n={n}$")
        ax.axhline(1, color=GREY, lw=0.9, ls=":")
        ax.set_xlim(0, 14)
        ax.set_ylim(0, 2.1)
        ax.set_xlabel(r"energy $\Lambda$")
        ax.set_title(rf"$a={name}$", fontsize=10)
    axes[0].set_ylabel(r"$\mu_a^{*n}([0,\Lambda])\,/\,(\Lambda^n/n!)$")
    axes[1].legend(loc="upper right")
    fig.tight_layout(w_pad=2)
    save(fig, "fig1_measures")


def fig_regimes():
    """Left: the two regimes. Right: the d=2 constant."""
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.9, 2.9))
    n = np.logspace(0, 3, 200)
    ax.fill_between(n, 1e-1, n ** 3, color=BLUE, alpha=0.16, lw=0)
    ax.fill_between(n, n ** 3, 1e11, color=ORANGE, alpha=0.16, lw=0)
    ax.plot(n, n ** 3, color="black", lw=1.4)
    ax.set(xscale="log", yscale="log", xlim=(1, 1e3), ylim=(1e-1, 1e11),
           xlabel=r"number of factors $n$", ylabel=r"energy $\Lambda$")
    ax.text(1.5, 2e8, "Regime B\nboundary deficits", va="center", fontsize=9)
    ax.text(28, 2e1, "Regime A\nRiesz induction", va="center", fontsize=9)
    ax.text(60, 1.5e4, r"$\Lambda=A n^3$", ha="left", va="center", fontsize=9)
    from scipy.special import gammaln
    D = np.arange(2, 401, 2)
    q = np.exp(gammaln(D / 2 + 1.5) - gammaln(D / 2 + 2)) / np.sqrt(np.pi) * (1 + 1 / D) ** (1 + D / 2) * np.sqrt(D)
    bx.plot(D, q, "o", ms=2.6, color=BLUE)
    bx.axhline(np.sqrt(2 * np.e / np.pi), color=ORANGE, lw=1.3)
    bx.text(30, 1.3175, r"$\sqrt{2e/\pi}=1.31549$", color=ORANGE, va="bottom", ha="left", fontsize=9)
    bx.text(22, 1.262, r"$q(D)$ at $D=2(n-1)$", color=BLUE, va="center", fontsize=9)
    bx.set(xscale="log", xlabel=r"dimension $D$", ylabel="half-order constant", ylim=(1.18, 1.335))
    fig.tight_layout(w_pad=2)
    save(fig, "fig2_regimes")


def fig_healing():
    """Synthetic planar spectrum: fails for one copy, holds for two and three."""
    k = np.arange(1, 801)
    S = k + 0.6 * np.sqrt(k)
    S[:3] = 2.4
    s = S[S <= 45]
    fig, ax = plt.subplots(figsize=(5.4, 3.0))
    ev = {1: s, 2: (s[:, None] + s[None, :]).ravel(), 3: (s[:, None, None] + s[None, :, None] + s[None, None, :]).ravel()}
    x = np.linspace(0.05, 40, 8000)
    for n, c, ls in ((1, ORANGE, "-"), (2, BLUE, "-"), (3, GREEN, "--")):
        r = np.searchsorted(np.sort(ev[n]), x, side="right") * factorial(n) / x ** n
        ax.plot(x, r, color=c, ls=ls, lw=1.3, label=f"$n={n}$")
    ax.axhline(1, color=GREY, lw=0.9, ls=":")
    ax.annotate(r"ratio $1.25$ at $\Lambda=2.4$", (2.4, 1.25), (6, 1.3), va="center", fontsize=9,
                arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.8})
    ax.set(xlim=(0, 40), ylim=(0, 1.42), xlabel=r"energy $\Lambda$", ylabel=r"count divided by $\Lambda^n/n!$")
    ax.legend(loc="lower right", ncol=3)
    save(fig, "fig3_healing")


fig_measures()
fig_regimes()
fig_healing()
print("wrote", ", ".join(sorted(p.name for p in OUT.glob("fig*"))))
