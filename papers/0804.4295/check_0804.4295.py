# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:0804.4295
R. A. Janik, T. Lukowski, "From nesting to dressing"

Requires Python 3.8+ and mpmath (pip install mpmath).

    python check_0804.4295.py          # O(2n) models up to n = 8
    python check_0804.4295.py 15       # up to n = 15
"""
import sys
import time
from mpmath import (mp, mpf, mpc, mpmathify, quad, quadosc, sinh, cosh, sin, cos, exp, log, sqrt,
                    pi, inf, loggamma, zeta, besselj, polylog, matrix, lu_solve)

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 8
if NMAX < 3:
    sys.exit("The largest n must be at least 3.")
mp.dps = 20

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


print("arXiv:0804.4295  -  checks")

# =====================================================================
section("1. (RSOS)_3 model")
K = lambda y: 1 / (2 * pi * cosh(y))


def phi_rsos(th):
    """(1/2 pi i) d/dtheta log sigma, from the integral representation."""
    return quad(lambda t: cos(t * th / pi) / cosh(t / 2) ** 2, [0, 5, 20, 60]) / (8 * pi ** 2)


ok, detail = True, ""
for th in (mpf("0.3"), mpf("1.7"), mpf(4)):
    conv = quad(lambda y: K(th - y) * K(y), [-40, -5, 0, th, th + 5, 40]) / 2
    ok &= abs(phi_rsos(th) - conv) < 1e-14
    detail = f"theta = {show(th)}: {show(phi_rsos(th))}   {show(conv)}"
report("dressing kernel equals (1/2) K*K", ok, detail)
f = lambda y: log(sinh(y / 2 + 1j * pi / 4) / sinh(y / 2 - 1j * pi / 4)) / (2j * pi)
report("nested Bethe equation gives the kernel K, up to orientation",
       all(abs(abs(mp.diff(f, y)) - K(y)) < 1e-10 for y in (mpf("0.4"), mpf("-1.3"))))

# =====================================================================
section("2. O(2n) models: nested levels give the dressing factor")
hat = lambda a, k: -mp.sign(a) * exp(-abs(a * k))             # Fourier transform of phi_a
h = mpf(1) / 2
ok = True
for a in (h, -h, mpf(1)):
    for k in (mpf("0.7"), mpf(2)):
        ft = 2 * quadosc(lambda x: -a / (pi * (x * x + a * a)) * cos(k * x), [0, inf], omega=k)
        ok &= abs(ft - hat(a, k)) < 1e-10
report("Fourier transform of phi_a is -sgn(a) e^(-|a k|)", ok)


def nested(n, k):
    """Solve the Fourier-transformed nested equations without holes;
    return rho_hat for the roots coupled to the momentum-carrying node."""
    if n == 2:                                       # two separate nodes
        links = []
        couple = {1: 1, 2: 1}
    else:
        links = [(1, 3), (2, 3)] + [(i, i + 1) for i in range(3, n)]
        couple = {n: 1}
    A, rhs = matrix(n, n), matrix(n, 1)
    for i in range(n):
        A[i, i] = 1 - hat(1, k)
    for i, j in links:
        A[i - 1, j - 1] -= hat(-h, k)
        A[j - 1, i - 1] -= hat(-h, k)
    for i in couple:
        rhs[i - 1] = hat(-h, k)
    rho = lu_solve(A, rhs)
    return sum(rho[i - 1] for i in couple)


def phi_hat(n, k):
    q = hat(-1, k)
    return q * (1 + q ** (n - 2)) / (1 + q ** (n - 1)) / 2


ok = all(abs(-hat(h, k) * nested(n, k) / 2 - phi_hat(n, k)) < 1e-15
         for n in range(2, NMAX + 1) for k in (mpf("0.2"), mpf(1), mpf(3)))
report(f"solution of the nested equations gives the formula for phi_sigma, n = 2..{NMAX}", ok)
k = mpf("0.9")
report("O(4): both forms of the kernel agree",
       abs(-hat(h, k) * hat(-h, k) / (1 - hat(1, k)) - phi_hat(2, k)) < 1e-15
       and abs(phi_hat(2, k) - exp(-k) / (1 + exp(-k))) < 1e-15)

# =====================================================================
section("3. O(2n) models: the result satisfies unitarity and crossing")


def sigma_sq_integral(n, x):
    f = lambda k: sin(k * x) / k * (exp(-k) + exp(-(n - 1) * k)) / (1 + exp(-(n - 1) * k))
    return exp(2j * quad(f, [0, 1, 4, 10, 25, 60]))


def sigma_sq(n, x):
    """The same integral written with Gamma functions, valid for complex x."""
    l = 2 * mpf(n - 1)
    F = lambda c: (loggamma((c + n - 1 + 1j * x) / l) + loggamma((c - 1j * x) / l)
                   - loggamma((c + 1j * x) / l) - loggamma((c + n - 1 - 1j * x) / l))
    return exp(F(1) + F(n - 1))


x = mpf("0.63")
report("integral representation agrees with a product of Gamma functions, n = 2..6",
       all(abs(sigma_sq_integral(n, x) - sigma_sq(n, x)) < 1e-14 for n in range(2, 7)))
transmission = lambda n, x: sigma_sq(n, x) * x / (x - 1j)
z = mpc("0.63", "0.21")
report("unitarity: sigma_2(x) sigma_2(-x) = x^2/(1+x^2)",
       all(abs(transmission(n, z) * transmission(n, -z) - z ** 2 / (1 + z ** 2)) < 1e-14
           for n in range(2, NMAX + 1)))
report(f"crossing: sigma_2(i(n-1) - x) = sigma_2(x), n = 2..{NMAX}",
       all(abs(transmission(n, 1j * (n - 1) - z) / transmission(n, z) - 1) < 1e-13
           for n in range(2, NMAX + 1)))

# =====================================================================
section("4. AdS_5 x S^5: elimination of the nested roots")
g = mpf("0.8")
k, K14, K34, K41, K43 = mpf("1.1"), mpf("0.37"), mpf("-0.81"), mpf("1.3"), mpf("0.55")
p, m = hat(1 / (2 * g), k), hat(-1 / (2 * g), k)
A = matrix([[1, -m, 0], [-p, 1 - hat(-1 / g, k), -p], [0, -p, 1]])
rho = lu_solve(A, matrix([K14, 0, -K34]))
Lk = 1 / (exp(k / g) - 1)
report("kernel L(k) = 1/(e^(|k|/g) - 1)", abs(p * p / (1 - hat(-1 / g, k)) - Lk) < 1e-16)
report("densities rho_1 and rho_3 in terms of rho_4",
       abs(rho[0] - (K14 - Lk * (K14 - K34))) < 1e-15
       and abs(rho[2] - (Lk * (K14 - K34) - K34)) < 1e-15)
report("dressing kernel from the proposal",
       abs(K41 * rho[0] + K43 * rho[2]
           - (K41 * K14 - K43 * K34 - (K41 - K43) * Lk * (K14 - K34))) < 1e-15)

# =====================================================================
section("5. AdS_5 x S^5: the BES/DHM dressing phase")
G = lambda z: quad(lambda k: k * exp(-1j * k * z) / (exp(k) - 1), [0, 1, 5, 15, 50])
z = mpf("0.7")
report("integral formula for log Gamma(1+iz) (second derivative)",
       abs(G(z) + mp.diff(lambda w: loggamma(1 + 1j * w), z, 2)) < 1e-12)

mp.dps = 15
X, Y = mpf("2.1") * mp.expj("0.5"), mpf("1.9") * mp.expj("-0.8")
N = 48
circle = [mp.expjpi(mpf(2) * i / N) for i in range(N)]


def double_contour(kernel, x, y):
    """Integral over two unit circles, dz1 dz2/(2 pi)^2 kernel(u1-u2)/((x-z1)(y-z2))."""
    u = [2 * z.real for z in circle]
    # 2 cos(a) - 2 cos(b) takes few distinct values
    memo = {}
    total = mpc(0)
    for i, z1 in enumerate(circle):
        for j, z2 in enumerate(circle):
            key = round(float(u[i] - u[j]), 12)
            if key not in memo:
                memo[key] = kernel(u[i] - u[j])
            total += memo[key] * z1 * z2 / ((x - z1) * (y - z2))
    return -total / N ** 2                          # dz = i z d(angle)


dhm = lambda x, y: -1j * double_contour(lambda u: loggamma(1 + 1j * g * u), x, y)
chi_dhm = dhm(X, Y) - dhm(Y, X)


def c_rs(r, s):
    if (s - r) % 2 == 0:
        return mpf(0)
    f = lambda t: besselj(r - 1, 2 * g * t) * besselj(s - 1, 2 * g * t) / (t * (exp(t) - 1))
    return 2 * cos(pi * (s - r - 1) / 2) * (r - 1) * (s - 1) * quad(f, [0, 4, 12, 40])


def chi_series(x, y, top=22):
    tot = mpc(0)
    for r in range(2, top):
        for s_ in range(r + 1, top, 2):
            if r + s_ > top + 2:
                break
            tot -= c_rs(r, s_) / ((r - 1) * (s_ - 1)) \
                * (x ** (1 - r) * y ** (1 - s_) - y ** (1 - r) * x ** (1 - s_))
    return tot


ser = chi_series(X, Y)
report("DHM double contour integral agrees with the BES coefficients c_{r,s}(g)",
       abs(chi_dhm - ser) < 1e-6 * abs(ser), f"{show(chi_dhm)}   {show(ser)}")

# Formula obtained from the nested kernels; subtractions that integrate to zero
# on the circles make the k-integral converge at k = 0.


def nested_kernel(u):
    f = lambda k: (sin(k * u) - k * u * exp(-k)) / k / (exp(k / g) - 1)
    return -quad(f, [0, 1, 4, 12, 40]) / pi


nest = 2 * pi * double_contour(nested_kernel, X, Y)
report("dressing phase built from the nested kernels equals chi of DHM",
       abs(nest - chi_dhm) < 1e-9 * abs(chi_dhm), f"{show(nest)}   {show(chi_dhm)}")

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - START:.0f} s)")
sys.exit(1 if failed else 0)
