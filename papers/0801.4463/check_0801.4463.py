# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:0801.4463
M. P. Heller, R. A. Janik, T. Lukowski,
"A new derivation of Luscher F-term and fluctuations around the giant magnon"

Requires Python 3.8+ and mpmath (pip install mpmath).

    python check_0801.4463.py          # giant magnon momentum p = 1.1
    python check_0801.4463.py 2.0      # another momentum, 0 < p < pi
"""
import math
import sys
import time
from cmath import exp as cexp
from mpmath import mp, mpf, mpmathify, quad, sin, cos, exp, log, sqrt, asinh, atanh, pi, inf

try:
    P = mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf(11) / 10
except ValueError:
    P = mpf(-1)
if not 0 < P < pi:
    sys.exit("p must be a number with 0 < p < pi.")

START = time.time()
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def report(name, ok, detail=""):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print(("  PASS  " if ok else "  FAIL  ") + name)
    if detail:
        print("          " + detail)


def show(z, n=10):
    return mp.nstr(mp.chop(mpmathify(z), mpf(10) ** -9 * max(abs(z), mpf(10) ** -30)), n)


def compare(name, value, expected, tol=1e-9):
    report(name, abs(value - expected) <= tol * max(abs(expected), mpf(10) ** -30),
           f"computed {show(value)}   paper {show(expected)}")


print(f"arXiv:0801.4463  -  checks (giant magnon at p = {show(P)})")

# Gauss-Legendre nodes on [-1, 1]
mp.dps = 20
GL = []
for i in range(1, 13):
    x = mp.findroot(lambda t: mp.legendre(24, t), mp.cos(pi * (i - 0.25) / 24.5))
    d = mp.diff(lambda t: mp.legendre(24, t), x)
    w = float(2 / ((1 - x * x) * d * d))
    GL += [(float(x), w), (-float(x), w)]


def integrate(f, a, b, panels):
    h = (b - a) / panels
    return sum(w * f(a + h * (i + 0.5 + x / 2)) for i in range(panels) for x, w in GL) * h / 2


def mode_momentum(t, L, delta):
    """Solve k = t + delta(k)/L."""
    k = t
    for _ in range(200):
        h = 1e-5
        g = k - t - delta(k) / L
        step = g / (1 - (delta(k + h) - delta(k - h)) / (2 * h * L))
        k -= step
        if abs(step) < 1e-14 * (1 + abs(k)):
            break
    return k


def fluctuation_sum(L, eps, delta, v, N):
    """Half the sum over modes of eps(k) - (v/L) delta(k) - vacuum, with the
    m = 0 term of the Poisson resummation (the integral over n) removed."""
    def F(t):
        k = mode_momentum(t, L, delta)
        return eps(k) - v * delta(k) / L - eps(t)
    step = 2 * math.pi / L
    total = math.fsum(F(step * n) for n in range(-N, N + 1))
    T = step * (N + 0.5)
    s = math.asinh(T)
    integral = integrate(lambda x: F(math.sinh(x)) * math.cosh(x), -s, s, 60) / step
    h = 0.01 * T
    slope = lambda t: (F(t + h) - F(t - h)) / (2 * h) * step
    return 0.5 * (total - integral + (slope(T) - slope(-T)) / 24)


# =====================================================================
section("1. Sum over fluctuations = F-term, for an arbitrary dispersion relation")
# A particle at rest; dispersion relation and phase shift are arbitrary functions.
L = 5.0
eps = lambda k: math.sqrt(1 + k * k + k ** 4 / 10)
deps = lambda k: (k + k ** 3 / 5) / eps(k)
delta = lambda k: 1.3 * math.exp(-(k - 0.3) ** 2) - 0.6 * math.exp(-2 * (k + 0.5) ** 2)
lhs = fluctuation_sum(L, eps, delta, 0.0, 12)
n, K = 4000, 9.0
rhs = 0
for m in range(1, 16):
    rhs += sum(cexp(-1j * m * L * k) * deps(k)
               * (cexp(1j * m * delta(k)) + cexp(-1j * m * delta(-k)) - 2)
               for k in (-K + 2 * K * i / n for i in range(n))) * (2 * K / n) / (4j * math.pi * m)
report("all windings m, exact phase shifts, real momenta", abs(lhs - rhs) < 1e-9 * abs(lhs) + 1e-11,
       f"mode sum {lhs:.11f}   integral formula {rhs.real:.11f}")

# The same with velocity v = deps(p)/dp. For real momenta the two halves of the
# formula carry opposite signs of v; crossing symmetry makes them equal.
v = 0.3
lhs = fluctuation_sum(L, eps, delta, v, 12)
rhs = 0
for m in range(1, 16):
    rhs += sum(cexp(-1j * m * L * k) * ((deps(k) - v) * (cexp(1j * m * delta(k)) - 1)
                                        + (deps(k) + v) * (cexp(-1j * m * delta(-k)) - 1))
               for k in (-K + 2 * K * i / n for i in range(n))) * (2 * K / n) / (4j * math.pi * m)
report("the same for a moving particle, before using crossing symmetry",
       abs(lhs - rhs) < 1e-9 * abs(lhs) + 1e-11,
       f"mode sum {lhs:.11f}   integral formula {rhs.real:.11f}")

# =====================================================================
section("2. Sum over fluctuations = F-term, for a moving particle")
# Crossing-symmetric diagonal S-matrix of sinh-Gordon type, eps(k) = sqrt(1+k^2)
b, tp = 0.6, 0.4
rel = lambda k: math.sqrt(1 + k * k)
phase = lambda k: math.pi - 2 * math.atan(math.sinh(math.asinh(k) - tp) / b)
for L in (1.5, 2.5):
    lhs = fluctuation_sum(L, rel, phase, math.tanh(tp), 400)

    def f(th, leading=False):
        c = math.cosh(th - tp)
        S, e = (c - b) / (c + b), math.exp(-L * math.cosh(th))
        val = -(S - 1) * e if leading else math.log((1 - S * e) / (1 - e))
        return c * val / (2 * math.pi * math.cosh(tp))
    full = integrate(f, -6, 6, 30)
    lead = integrate(lambda t: f(t, True), -6, 6, 30)
    report(f"mode sum equals the Euclidean formula with the logarithm, L = {L}",
           abs(lhs - full) < 1e-7 * abs(full),
           f"mode sum {lhs:.10f}   formula {full:.10f}   (m = 1 F-term alone {lead:.10f})")

# =====================================================================
section("3. Giant magnon: scattering phases at the saddle point")
mp.dps = 60
P = mpf(P)
s = sin(P / 2)
g = mpf(10) ** 15                                   # g = sqrt(lambda)/(4 pi)
xqp, xqm = 1j * (1 + 1 / (4 * g)), 1j * (1 - 1 / (4 * g))


def x_magnon(g):
    r = (1 + sqrt(1 + 16 * g ** 2 * s ** 2)) / (4 * g * s)
    return r * mp.expj(P / 2), r * mp.expj(-P / 2)


xpp, xpm = x_magnon(g)


def chi_afs(x, y):
    return -g * (1 / y - 1 / x) * (1 - (1 - x * y) * log(1 - 1 / (x * y)))


def sigma2(chi, qp, qm, pp, pm):
    return exp(2j * (chi(qm, pm) - chi(qp, pm) + chi(qp, pp) - chi(qm, pp)))


afs = sigma2(chi_afs, xqp, xqm, xpp, xpm)
compare("AFS phase: (1+sin(p/2))/(1-sin(p/2)) e^(-ip) e^(-2 sin(p/2))",
        afs, (1 + s) / (1 - s) * mp.expj(-P) * exp(-2 * s))

mp.dps = 25


def chi_hl(x, y):
    f = lambda x, y: quad(lambda u: 2 * u / (x * y - u * u) * atanh(u / y), [0, 0.5, 1]) / pi
    return f(x, y) - f(y, x)


gm = mpf(10) ** 6
pp, pm = x_magnon(gm)
hl = sigma2(chi_hl, 1j * (1 + 1 / (4 * gm)), 1j * (1 - 1 / (4 * gm)), pp, pm)
report("the one-loop (Hernandez-Lopez) phase drops out: factor -> 1", abs(hl - 1) < 1e-4,
       f"factor - 1 = {show(hl - 1, 4)} at g = 10^6")

mp.dps = 60
phq, php = sqrt(xpp / xpm), sqrt(xqm / xqp)
a1 = (xpm - xqp) / (xpp - xqm) * phq * php
a2 = (xqm - xqp) * (xpm - xpp) * (xpm - xqp) / ((xqm - xpp) * (xqm * xpm - xqp * xpp)) * phq * php
a6 = (xqp - xpp) / (xqm - xpp) * php
S0 = (xqm - xpp) / (xqp - xpm) * (1 - 1 / (xqp * xpm)) / (1 - 1 / (xqm * xpp)) * afs
root = (cos(P / 4) + sin(P / 4)) / (cos(P / 4) - sin(P / 4))
compare("S^5 scalars", S0 * a1 ** 2, (1 + s) / (1 - s) * exp(-2 * s))
compare("AdS_5 scalars", S0 * a6 ** 2, exp(-2 * s))
compare("fermions", S0 * a1 * a6, root * exp(-2 * s))
strace = S0 * (2 * a1 + a2 - 2 * a6) ** 2
compare("supertrace over all 16 states: 16 sin^2(p/4)/(1-sin(p/2)) e^(-2 sin(p/2))",
        strace, 16 * sin(P / 4) ** 2 / (1 - s) * exp(-2 * s))

# =====================================================================
section("4. Giant magnon: the leading quantum correction")
mp.dps = 40
g, J = mpf(10) ** 9, mpf(10) ** 16                 # J/g large, J/g^3 small
w = sqrt(4 * g / J)
gauss = w * quad(lambda t: exp(-2 * J * (asinh(sqrt(1 + (w * t) ** 2) / (4 * g))
                                         - asinh(1 / (4 * g)))), [-inf, 0, inf])
lam = (4 * pi * g) ** 2
compare("saddle point: integral of the exponential factor, times e^(J/2g)",
        gauss, lam ** (mpf(1) / 4) / sqrt(J), 1e-5)
# eps'(p)/eps'(q*): eps' = 4 g^2 sin(p)/eps, and eps(q*) = i q -> 0 at the saddle
ratio = lambda q: (4 * g ** 2 * sin(P) / sqrt(1 + 16 * g ** 2 * s ** 2)) \
    / (4 * g ** 2 * sin(-2j * asinh(sqrt(1 + q * q) / (4 * g))) / (1j * q))
report("Jacobian factor 1 - eps'(p)/eps'(q*) -> 1 at the saddle point",
       abs(ratio(mpf(10) ** -12)) < 1e-10 and abs(ratio(mpf(10) ** -14)) < 1e-12)
final = -gauss / (2 * pi) * strace
compare("complete result, without the exponential", final,
        -lam ** (mpf(1) / 4) / (2 * pi * sqrt(J)) * 16 * sin(P / 4) ** 2 / (1 - s) * exp(-2 * s), 1e-5)

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - START:.0f} s)")
sys.exit(1 if failed else 0)
