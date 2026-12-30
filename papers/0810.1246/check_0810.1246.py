# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:0810.1246
T. Lukowski, O. Ohlsson Sax,
"Finite size giant magnons in the SU(2) x SU(2) sector of AdS_4 x CP^3"

Requires Python 3.8+ and mpmath (pip install mpmath).

    python check_0810.1246.py          # momentum p = 1.1
    python check_0810.1246.py 2.0      # another momentum, 0 < p < pi

Conventions follow the paper: lambda = 8 g^2.
"""
import sys
import time
from mpmath import (mp, mpf, mpc, mpmathify, sin, cos, cot, exp, log, sqrt, pi, e, findroot,
                    ellipk, ellipe, ellippi)

mp.dps = 60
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


s = sin(P / 2)
phase = mp.expj(P / 2)
print(f"arXiv:0810.1246  -  checks at p = {show(P)}")

# =====================================================================
section("1. Algebraic curve of the infinite-size SU(2) magnon")
g, Q = mpf("1.7"), mpf(3)
rt = sqrt(Q ** 2 / 4 + 16 * g ** 2 * s ** 2)
r = (Q / 2 + rt) / (4 * g * s)
Xp, Xm = r * phase, r / phase
G = lambda x: -1j * log((x - Xp) / (x - Xm))
big = mpf(10) ** 25


def charges(G, G0, alpha):
    """J and Q from the 1/x terms of q_3 + q_4 and q_3 - q_4."""
    x = big
    q3 = alpha * x / (x * x - 1) - G(1 / x) + G0
    q4 = alpha * x / (x * x - 1) + G(x)
    return 2 * g * x * (q3 + q4), 2 * g * x * (q3 - q4)


G0 = -1j * log(Xp / Xm)
compare("momentum from the inversion symmetry", G0, P)
E = mpf(20)
J, Qc = charges(G, G0, E / (2 * g))
compare("charge Q", Qc, Q)
compare("dispersion relation E - J/2 = sqrt(Q^2/4 + 16 g^2 sin^2(p/2))", E - J / 2, rt)

# =====================================================================
section("2. Finite-size SU(2) magnon from the curve")


def finite_magnon(delta, phi):
    """Solve momentum p and Q = 0 for X^+ at given Y^+ - X^+ = i delta e^(i phi)."""
    shift = 1j * delta * mp.expj(phi)

    def eqs(a, b):
        X = mpc(a, b)
        Y = X + shift
        w = sqrt(X) + sqrt(Y)
        return (4 * mp.arg(w) - P, mp.im(X + Y + 2 / (sqrt(X) * sqrt(Y))))
    X = mpc(*findroot(eqs, (cos(P / 2), s)))
    return X, X + shift


d, ph = mpf(10) ** -12, mpf("0.35")
X, Y = finite_magnon(d, ph)
# E - J/2 = -(i/2) g (X^+ - X^- + Y^+ - Y^- - 2/sqrt(X^+Y^+) + 2/sqrt(X^-Y^-))
EJ = g * mp.im(X + Y - 2 / (sqrt(X) * sqrt(Y)))
compare("energy shift -(g/4) delta^2 sin(p/2) cos(p - 2 phi), divided by g delta^2",
        (EJ - 4 * g * s) / (g * d ** 2), -s * cos(P - 2 * ph) / 4)

d = mpf(10) ** -3
X, Y = finite_magnon(d, ph)
Xc, Yc = mp.conj(X), mp.conj(Y)
mid = (X + Y) / 2
ra, rb = sqrt(mid - X), sqrt(mid - Y)
den = sqrt(mid - Xc) + sqrt(mid - Yc)
lhs = ((ra + rb) / den) * ((ra - rb) / den)         # exp of (i/2)(G(x+i0) + G(x-i0))
rhs = ((Y - X) / (mid - Xc)) / (1 + sqrt((mid - Yc) / (mid - Xc))) ** 2
report("sum of G on the two sides of a cut", min(abs(lhs - rhs), abs(lhs + rhs)) < 1e-30 * abs(rhs))

g, Q = mpf(10) ** 20, mpf(1)                        # strong coupling, Q fixed
rt = sqrt(Q ** 2 / 4 + 16 * g ** 2 * s ** 2)
r = (Q / 2 + rt) / (4 * g * s)
Xp, Xm = r * phase, r / phase
image = -1j * log((1 / Xp - Xp) / (1 / Xp - Xm)) + 1j * log(Xp / Xm)
compare("G(1/X^+) - G(0) at strong coupling: exponential, divided by g",
        exp(1j * image) / g, 8j * s ** 2 / Q * mp.expj(-P / 2), 1e-12)
# cut condition: (e^(i phi) delta/(8 s))^2 * e^(i image) = e^(2 pi i n) e^(-E/(4 g s))
for n, name, target in ((mpf(0), "n = 0", 2 * Q * s ** 2), (P / (4 * pi), "n = p/(4 pi)", mpf(0))):
    d2 = 64 * s ** 2 * mp.expjpi(2 * n) * exp(-1j * image)   # delta^2 e^(2 i phi), no exponential
    shift = -g / 4 * s * mp.re(d2 * mp.expj(-P))
    report(f"energy shift for {name}, without the exponential", abs(shift - target) < 1e-12,
           f"computed {show(shift)}   paper {show(target)}")

# =====================================================================
section("3. Finite-size SU(2) x SU(2) magnon from the curve")
for n, name, target in ((mpf(0), "n = 0", -32 * s ** 3 * cos(P)), (P / (2 * pi), "n = p/(2 pi)", -32 * s ** 3)):
    d2 = 64 * s ** 2 * mp.expjpi(2 * n)
    compare(f"energy shift/g for {name}, without the exponential",
            -s / 2 * mp.re(d2 * mp.expj(-P)), target)

# =====================================================================
section("4. Luscher mu-term")
# Kinematics of AdS_5 x S^5 with g -> 2g; there E_5 = 2 E_4
g = mpf(10) ** 20
h = 2 * g
rr = (1 + sqrt(1 + 16 * h ** 2 * s ** 2)) / (4 * h * s)
x2p, x2m = rr * phase, rr / phase
x1m = x2p
c = x1m + 1 / x1m + 1j / h
x1p = min(((c + sqrt(c * c - 4)) / 2, (c - sqrt(c * c - 4)) / 2),
          key=lambda x: abs(x - x2p * (1 + 1 / (2 * h * s))))
qs = -1j * log(x1p / x1m)
e4p = 4 * g ** 2 * sin(P) / sqrt(mpf(1) / 4 + 16 * g ** 2 * s ** 2)
eq5 = 2j * h * (x1m - x1p) - 1
e4q = 4 * g ** 2 * sin(qs) / (eq5 / 2)
kin = 1 - e4p * 2 / (e4q * 2)
compare("kinematic factor sin^2(p/2)", kin, s ** 2, 1e-12)
compare("exponent: q* = -i/(4 g sin(p/2)), times g", qs * g, -1j / (4 * s), 1e-12)

dx = 1 / (1j * 2j * h * (1 - (1 - 1 / x1m ** 2) / (1 - 1 / x1p ** 2)))    # dx_1^-/dq
eta = sqrt(x2p / x2m) * sqrt(x1m / x1p)
eta2 = sqrt(x1m / x1p)


def residue(e12, e2):
    """Residue of S_0/sigma (2 a_1 + a_2 + 2 a_6) at x_1^- = x_2^+."""
    A1 = -(x2m - x1p) * e12
    A2 = A1 * (x1m - x1p) * (x2m - x2p) / (x1p * x2p - x1m * x2m)
    A6 = (x1p - x2p) * e2
    return (1 - 1 / (x1p * x2m)) / (1 - 1 / (x1m * x2p)) * (2 * A1 + A2 + 2 * A6) / dx


compare("residue without dressing factor, string frame, times g", residue(eta, eta2) * g,
        1j / s ** 3 * phase, 1e-12)
compare("residue without dressing factor, spin chain frame, times g", residue(1, 1) * g,
        1j / s ** 3, 1e-12)


def chi(x, y):
    return -h * (1 / y - 1 / x) * (1 - (1 - x * y) * log(1 - 1 / (x * y)))


afs = exp(2j * (chi(x1m, x2m) - chi(x1p, x2m) + chi(x1p, x2p)))
sig2 = afs * 4 / e ** 2                             # HL and higher loops: 1/2 * 8/e^2
compare("dressing factor sigma^2/g^2 = -(16/e^2) e^(-ip) sin^4(p/2)", sig2 / g ** 2,
        -16 / e ** 2 * mp.expj(-P) * s ** 4, 1e-12)
sigma = sqrt(sig2 * mp.expj(P)) * mp.expj(-P / 2)
if mp.im(sigma * phase) < 0:                        # overall sign of the square root
    sigma = -sigma
for name, args, target, real in (
        ("string frame", (eta, eta2), 2j / e * s, mpf(0)),
        ("spin chain frame", (1, 1), 2j / e * s * mp.expj(-P / 2), 2 / e * s ** 2)):
    mu = -0.5j * kin * residue(*args) * sigma
    compare(f"mu-term, {name}, without the exponential", mu, target, 1e-12)
    report("    its real part", abs(mp.re(mu) - real) < 1e-12, f"{show(mp.re(mu))}")
compare("exponentials: e^(-J/(8 g s)) and e^(-E/(4 g s)) differ by a factor e",
        exp((4 * g * s) / (4 * g * s)), e)

# two magnons in different sectors: S_0 S~_0 multiplies two copies of the matrix part
for name, args, target in (("string frame", (eta, eta2), -32 / e ** 2 * s ** 3),
                           ("spin chain frame", (1, 1), -32 / e ** 2 * s ** 3 * cos(P))):
    A = residue(*args) * dx / ((1 - 1 / (x1p * x2m)) / (1 - 1 / (x1m * x2p)))
    res = (1 - 1 / (x1p * x2m)) / (1 - 1 / (x1m * x2p)) / (x1p - x2m) * A ** 2 / dx * sig2
    compare(f"SU(2) x SU(2) mu-term/g, {name}, without e^(-J/(4 g s))",
            mp.re(-1j * kin * res) / g, target, 1e-12)

# =====================================================================
section("5. Independent check: classical string on R x S^2 x S^2")
# The string moves identically on both spheres, which gives the giant magnon on
# R x S^2 with tension T = 4g. All charges are complete elliptic integrals (T = 1).


def string(V, Om):
    u0, u1 = V ** 2 / Om ** 2, 1 / Om ** 2
    A = 1 - u0
    m, c = (u1 - u0) / A, 2 * (1 - V ** 2) / Om
    K = ellipk(m) / sqrt(A)
    U = K - sqrt(A) * ellipe(m)
    I = ellippi(-(u1 - u0) / u0, m) / (u0 * sqrt(A))
    return c * K, c * (Om ** 2 * U - V ** 2 * K) / (Om * (1 - V ** 2)), \
        c * V * (I - Om ** 2 * K) / (Om * (1 - V ** 2))


Om = 1 + mpf(10) ** -14
V = findroot(lambda v: string(v, Om)[2] - P, (cos(P / 2), cos(P / 2) * (1 + mpf(10) ** -4)))
E, J, _ = string(V, Om)
ratio = (E - J - 2 * s) / (-8 / e ** 2 * s ** 3 * exp(-J / s))
report("finite-size correction from the exact solution matches the formula", abs(ratio - 1) < 1e-6,
       f"exact/formula = {show(ratio)} at J/(4 g) = {show(J)}")

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - START:.0f} s)")
sys.exit(1 if failed else 0)
