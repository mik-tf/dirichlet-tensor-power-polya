"""Shared helpers: a small checker with a counted receipt, and semiclassical constants."""
import sys
from math import lgamma, log, pi

FAILS = 0
COUNT = 0


def check(name, ok, info=""):
    """Record one check and print one receipt line."""
    global FAILS, COUNT
    COUNT += 1
    if not ok:
        FAILS += 1
    print(f"[{'ok' if ok else 'FAIL'}] {name}" + (f": {info}" if info else ""))


def finish(script):
    print(f"{script}: {COUNT - FAILS}/{COUNT} checks passed")
    sys.exit(1 if FAILS else 0)


def log_L(g, m):
    """log of L_{g,m} = Gamma(g+1) / ((4 pi)^(m/2) Gamma(g+1+m/2))."""
    return lgamma(g + 1) - m / 2 * log(4 * pi) - lgamma(g + 1 + m / 2)
