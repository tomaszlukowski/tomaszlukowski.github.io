# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:0906.4062
Z. Bajnok, A. Hegedus, R. A. Janik, T. Lukowski, "Five loop Konishi from AdS/CFT"

Requires Python 3.8+ and mpmath (pip install mpmath).

    python check_0906.4062.py          # bound states Q = 1..146 before extrapolation
    python check_0906.4062.py 200      # up to Q = 236 (more digits, slower)

Notation follows the paper: g^2 = lambda/(16 pi^2), q is the mirror momentum, Q the
bound state number, u the rapidity of the two magnons (u, -u), u_0 = 1/(2 sqrt 3).
"""
import sys
import time
from mpmath import (mp, mpf, mpc, matrix, sqrt, zeta, psi, euler, pi, quad, inf, factorial, exp, log,
                    besselj, loggamma, polylog, cot, sin, chop)

START = time.time()
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 110
if NMAX < 60:
    sys.exit("The number of bound states must be at least 60.")
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def report(name, ok, detail=""):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print(("  PASS  " if ok else "  FAIL  ") + name, flush=True)
    if detail:
        print("          " + detail)


def close(a, b, tol=mpf(10) ** -20):
    return abs(a - b) <= tol * max(1, abs(b))


def show(x, n=14):
    return mp.nstr(chop(x, mpf(10) ** -12), n)


def digamma(x):
    return psi(0, x)


# ---------- Laurent series in one variable t: t^val (c0 + c1 t + ...) ----------
TERMS = 9


class Series:
    def __init__(self, c, val=0):
        c = [mp.mpmathify(x) for x in c][:TERMS]
        self.c, self.val = c + [mpf(0)] * (TERMS - len(c)), val

    def __add__(self, o):
        if not isinstance(o, Series):
            o = Series([o])
        v = min(self.val, o.val)
        a = ([mpf(0)] * (self.val - v) + self.c)[:TERMS]
        b = ([mpf(0)] * (o.val - v) + o.c)[:TERMS]
        c = [x + y for x, y in zip(a, b)]
        while c[0] != 0 and abs(c[0]) < mpf(10) ** (-mp.dps // 2) or c[0] == 0 and any(c):
            c, v = c[1:] + [mpf(0)], v + 1              # drop vanishing leading terms at once
        return Series(c, v)

    __radd__ = __add__

    def __neg__(self):
        return Series([-x for x in self.c], self.val)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, o):
        if not isinstance(o, Series):
            return Series([x * o for x in self.c], self.val)
        return Series([sum(self.c[i] * o.c[k - i] for i in range(k + 1)) for k in range(TERMS)],
                      self.val + o.val)

    __rmul__ = __mul__

    def inverse(self):
        c, v = self.c, self.val
        while abs(c[0]) < mpf(10) ** (-mp.dps // 2):    # remove leading zeros
            c, v = c[1:] + [mpf(0)], v + 1
        out = [1 / c[0]]
        for k in range(1, TERMS):
            out.append(-sum(c[i] * out[k - i] for i in range(1, k + 1)) / c[0])
        return Series(out, -v)

    def __truediv__(self, o):
        return self * (o.inverse() if isinstance(o, Series) else 1 / mpf(1) / o)

    def __rtruediv__(self, o):
        return self.inverse() * o

    def __pow__(self, n):
        out = self
        for _ in range(n - 1):
            out = out * self
        return out

    def residue(self):
        k = -1 - self.val
        return self.c[k] if 0 <= k < TERMS else mpf(0)


def extrapolate(term, N, K=36):
    """Sum over n = 1..infinity, using that the tail has an expansion in 1/n."""
    total, partial = mpf(0), []
    for n in range(1, N + K + 1):
        total += term(n)
        partial.append(total)
    return mp.fsum((-1) ** (k + K) * mpf(N + k) ** K / (factorial(k) * factorial(K - k))
                   * partial[N + k - 1] for k in range(K + 1))


# =====================================================================
# Integrand of the paper; every function accepts numbers and Series for q.
def pair(q, u, s):                                  # (q + i s)^2 - 4 u^2
    return (q + 1j * s) ** 2 - 4 * u ** 2


def Y8(q, Q, u):
    return 16384 * Q ** 2 * (q ** 2 + Q ** 2 - 1 - 4 * u ** 2) ** 2 / (
        (q ** 2 + Q ** 2) ** 4 * pair(q, u, Q + 1) * pair(q, u, Q - 1) * pair(q, u, 1 - Q) * pair(q, u, -Q - 1))


def matrix_part(q, Q, u):
    w, n = 1 + 4 * u ** 2, q ** 2 + Q ** 2
    return (16 * q * (1 - Q - 4 * u ** 2 - 1j * q) / ((q + 1j * Q) * pair(q, u, 1 - Q) * w) - 16 / w ** 2
            + 16 * (n - 1) / (n * (n - 1 - 4 * u ** 2))
            + 4 * (5 * n + 4 * Q - 5 - 4 * u ** 2) / (n * w))


def scalar_leading(q, Q, u):
    return pair(q, u, 1 - Q) * (1 + 4 * u ** 2) ** 2 / (pair(q, u, -Q - 1) * pair(q, u, Q + 1) * pair(q, u, Q - 1))


def scalar_rational(q, Q, u):
    w, n = 1 + 4 * u ** 2, q ** 2 + Q ** 2
    t = lambda s: 2 * q * (q + 1j * s) / pair(q, u, s)
    return -32 / ((1j * q + Q) * w) + 32 / w ** 2 + 8 / n * (
        t(1 - Q) - t(Q - 1) - t(-Q - 1) - t(Q + 1) - 2 * (n + 2 * Q) / w)


def scalar_psi(q, Q, u):
    return 16 / (1 + 4 * u ** 2) * (digamma((-1j * q - Q) / 2) - digamma((-1j * q + Q) / 2))


def exponential(q, Q):
    return -16 / (q ** 2 + Q ** 2)


def bethe_mod(q, Q, u):
    v, n = 2 * u - q, q ** 2 + Q ** 2
    return (-2 * q / n + 1 / (v - 1j - 1j * Q) + 1 / (v + 1j - 1j * Q) + 1 / (v - 1j + 1j * Q)
            + 1 / (v + 1j + 1j * Q) - 2 * (q + 2 * u) / (1 - n + 4 * u ** 2))


def Y82(q, Q):
    n = q ** 2
    return (-4718592 * Q ** 2 * (16 + 9 * n ** 2 - 12 * Q ** 2 + 9 * Q ** 4 + 6 * n * (-10 + 3 * Q ** 2))
            * (-4 + 3 * n + 3 * Q ** 2) * (-16 - 9 * n ** 2 - 12 * Q ** 2 + 27 * Q ** 4 + 6 * n * (-2 + 3 * Q ** 2))
            / ((9 * n ** 2 + 6 * n * (2 - 6 * Q + 3 * Q ** 2) + (4 - 6 * Q + 3 * Q ** 2) ** 2) ** 2
               * (9 * n ** 2 + 6 * n * (2 + 6 * Q + 3 * Q ** 2) + (4 + 6 * Q + 3 * Q ** 2) ** 2) ** 2
               * (n + Q ** 2) ** 4))


print("arXiv:0906.4062  -  checks")
mp.dps = 110
z3, z5, z7, r3 = zeta(3), zeta(5), zeta(7), sqrt(mpf(3))
mp.dps = 50

# =====================================================================
section("1. Asymptotic Bethe ansatz for the Konishi operator")


def ps_mul(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(len(a))]


def ps_inv(a):
    out = [1 / a[0]]
    for k in range(1, len(a)):
        out.append(-sum(a[i] * out[k - i] for i in range(1, k + 1)) / a[0])
    return out


def konishi_bethe():
    """Series in h = g^2 for the momentum and for Delta = 2 E(p)."""
    n = 5
    u = [mpc(1 / (2 * r3))] + [mpc(0)] * (n - 1)

    def x(w):                                       # g x(w): w/2 (1 + sqrt(1 - 4h/w^2))
        iw, out = ps_inv(w), list(w)
        power, iw2 = iw, ps_mul(iw, iw)
        for k, cat in enumerate((1, 1, 2, 5), start=1):
            for i in range(k, n):
                out[i] -= cat * power[i - k]
            power = ps_mul(power, iw2)
        return out

    def state():
        return x([u[0] + 0.5j] + u[1:]), x([u[0] - 0.5j] + u[1:])
    for order in range(1, n):
        xp, xm = state()                            # partner: x+(-p) = -x-(p), x-(-p) = -x+(p)
        num, den = ps_mul(xp, xp), ps_mul(xm, xm)
        num = ps_mul(num, [2 * a for a in xp])      # (x+(p) - x-(-p))
        den = ps_mul(den, [2 * a for a in xm])      # (x-(p) - x+(-p))
        ip, im = ps_inv(xp), ps_inv(xm)
        num = ps_mul(num, [mpc(1)] + ps_mul(im, im)[:-1])
        den = ps_mul(den, [mpc(1)] + ps_mul(ip, ip)[:-1])
        # chi(x1, x2) = -(2 zeta(3) g^6 - 20 zeta(5) g^8)(a1 - a2)/(a1 a2)^2 with a = g x

        def chi(ia, ib):                            # arguments 1/a1, 1/a2
            a2b = ps_mul(ps_mul(ia, ib), [q - p for p, q in zip(ia, ib)])     # (a1 - a2)/(a1 a2)^2
            return [mpc(0)] * 3 + [-2 * z3 * a2b[0], -2 * z3 * a2b[1] + 20 * z5 * a2b[0]]
        neg = lambda s: [-c for c in s]
        terms = (chi(ip, neg(im)), chi(ip, neg(ip)), chi(im, neg(im)), chi(im, neg(ip)))
        theta = [a - b - c + d for a, b, c, d in zip(*terms)]
        den = ps_mul(den, [mpc(1)] + [2j * c for c in theta[1:]])
        ratio = ps_mul(num, ps_inv(den))
        # derivative of 2 log((u+i/2)/(u-i/2)) + log((2u+i)/(2u-i))
        u[order] = -ratio[order] / (-2j / (u[0] ** 2 + mpf(1) / 4) - 4j / (4 * u[0] ** 2 + 1))
    xp, xm = state()
    r = ps_mul(xp, ps_inv(xm))                      # exp(i p)
    dr = [k * c for k, c in enumerate(r)]           # h d/dh
    dp = ps_mul(dr, ps_inv(r))
    p = [-1j * log(r[0])] + [-1j * dp[k] / k for k in range(1, n)]
    e = [1j * (a - b) for a, b in zip(ps_inv(xp), ps_inv(xm))]
    return u, p, [mpf(2) + 2] + [4 * c for c in e]


u, p, energy = konishi_bethe()
want = [2 * pi / 3, -r3, 9 * r3 / 2, -24 * r3 * (1 + z3), r3 / 4 * (671 + 960 * (z3 + z5))]
report("momentum p(g) through g^8", all(close(a, b) for a, b in zip(p, want)),
       "  ".join(show(a, 10) for a in p))
want = [4, 12, -48, 336, -(2820 + 288 * z3), 26508 + 4320 * z3 + 2880 * z5]
report("Delta_ABA = 4 + 12 g^2 - 48 g^4 + 336 g^6 - (2820 + 288 zeta(3)) g^8 + (26508 + ...) g^10",
       all(close(a, b) for a, b in zip(energy, want)), "  ".join(show(a, 12) for a in energy))
report("rapidity u = 1/(2 sqrt 3) + (4/sqrt 3) g^2 + ...", close(u[1], 4 / r3))


def c_rs(r, s, g, terms=12):
    """BES coefficient from the power series of the two Bessel functions."""
    a = [mpf(-1) ** k / (factorial(k) * factorial(k + r - 1)) for k in range(terms)]
    b = [mpf(-1) ** k / (factorial(k) * factorial(k + s - 1)) for k in range(terms)]
    n = r + s - 2
    return 2 * mp.cospi(mpf(s - r - 1) / 2) * (r - 1) * (s - 1) * mp.fsum(
        c * g ** (n + 2 * k) * factorial(n + 2 * k - 1) * zeta(n + 2 * k) for k, c in enumerate(ps_mul(a, b)))


g = mpf(1) / 20
direct = 2 * 2 * quad(lambda t: besselj(1, 2 * g * t) * besselj(2, 2 * g * t) / (t * mp.expm1(t)), [0, 1, 5, 20, 60, 120])
report("weak-coupling series of c_{2,3} agrees with the Bessel integral at g = 1/20",
       close(direct, c_rs(2, 3, g, 30), mpf(10) ** -15), show(direct, 16))
g, ok = mpf(10) ** -12, True
for r in range(2, 6):
    for s in range(r + 1, 9):
        lead = 2 * mp.cospi(mpf(s - r - 1) / 2) / (factorial(r - 2) * factorial(s - 2)) * g ** (r + s - 2) * (
            factorial(r + s - 3) * zeta(r + s - 2) - g ** 2 / (r * s) * (r + s) * factorial(r + s - 1) * zeta(r + s))
        ok &= close(c_rs(r, s, g) / g ** (r + s - 2), lead / g ** (r + s - 2), mpf(10) ** -40)
report("two leading orders of c_{r,s}(g) for r < s <= 8", ok)

# =====================================================================
section("2. Dressing phase with one particle in mirror kinematics")
mp.dps = 25
a1, a2 = mpf("0.3") + mpf("0.35") * 1j, mpf("0.7") + 0.5j
series = mp.fsum(2 * mp.cospi(mpf(s - 3) / 2) * a1 ** (s - 1) * zeta(s) for s in range(3, 160))
closed = 2 * euler + digamma(1 - 1j * a1) + digamma(1 + 1j * a1)
report("the infinite sum over c_{2,s} gives 2 gamma_E + psi(1 - i a_1) + psi(1 + i a_1)",
       close(series, closed, mpf(10) ** -18), show(series))
mp.dps = 20


def dhm(x1, x2, g, inside, n=36):
    """DHM double contour integral (trapezoidal rule); the term -i I_2(x1, x2) is added
    when x1 lies inside the unit circle."""
    w = [mp.expjpi(mpf(2) * (k + mpf(1) / 2) / n) for k in range(n)]
    v = [mp.expjpi(mpf(2) * k / n) for k in range(n)]

    def I2(y):
        a = y + 1 / y
        out = mpc(0)
        for s in v:
            z = 1j * g * (a - s - 1 / s)
            out += s / (s - x2) * (loggamma(1 + z) - loggamma(1 - z))
        return out / n
    total = 1j * sum(s / (s - x1) * I2(s) for s in w) / n
    return total - 1j * I2(x1) if inside else total


g = mpf(1) / 20
x1, x2 = mpf(3) + 1j, mpf(-2) + 2j
bes = -mp.fsum(c_rs(r, s, g) / ((r - 1) * (s - 1)) * (x1 ** (1 - r) * x2 ** (1 - s) - x1 ** (1 - s) * x2 ** (1 - r))
               for r in range(2, 11) for s in range(r + 1, 13))
val = dhm(x1, x2, g, False)
report("double contour integral = BES series for two physical particles (g = 1/20)",
       close(val / bes, 1, mpf(10) ** -8), f"{mp.nstr(val, 12)}   {mp.nstr(bes, 12)}")
vals = [dhm(g / a1, a2 / g, g, True) * a2 / g ** 2 for g in (mpf(1) / 100, mpf(1) / 200, mpf(1) / 400)]
r1 = [(4 * vals[i + 1] - vals[i]) / 3 for i in range(2)]
lim = (16 * r1[1] - r1[0]) / 15
report("continued integral for x_1 inside the circle: g^2 limit equals the psi functions",
       close(lim, closed, mpf(10) ** -8), f"{show(lim, 10)}   {show(closed, 10)}")

# =====================================================================
section("3. Integrand from the explicit S-matrix (g = 1e-10)")
mp.dps = 100


def kinematics(q, Q, u, g):
    r = sqrt(1 + 16 * g ** 2 / (q ** 2 + Q ** 2))
    f = lambda w: w / (4 * g) * (1 + sqrt(1 - 16 * g ** 2 / w ** 2))
    return (q + 1j * Q) / (4 * g) * (1 + r), 4 * g / ((q - 1j * Q) * (1 + r)), f(2 * u + 1j), f(2 * u - 1j)


def fermion(q, u, Q, j, g):
    zp, zm, xp, xm = kinematics(q, Q, u, g)
    ph = sqrt(xp / xm)
    a66 = Q * (xm - zm) / (xp - zm) * ph
    a77 = mpf(2) / Q * zm * (xm - zp) * (1 - xm * zp) / (zp * (xp - zm) * (1 - xm * zm)) * ph
    return mpf(Q - j) / Q ** 2 * a66 + mpf(j) / 2 * a77


def boson_a22(q, u, Q, g):
    zp, zm, xp, xm = kinematics(q, Q, u, g)
    return -(2 * zm * zp * (Q + xm * zm - (1 + Q) * xm * zp) + 2 * xp * (zp + zm * (-1 + Q * (-1 + xm * zp)))) \
        / (Q * (1 + Q) * zp * (xp - zm) * (1 - xm * zm))


def last_boson(q, u, Q, g):
    return mpf(1) / (Q + 1) + mpf(Q) / 2 * boson_a22(q, u, Q, g)


def boson_block(q, u, Q, j, g):
    zp, zm, xp, xm = kinematics(q, Q, u, g)
    D = (xp - zm) * (1 - xm * zm)
    a1010 = mpf(2) / (Q - 1) * zm * (xm - zp) * (1 - xp * zp) / (zp * D)
    a42 = -1j * mpf(Q - 1) / Q * zm * (xm - xp) / (zp * D)
    a24 = 1j * mpf(Q - 1) / Q * (zm - zp) ** 2 * (xm - xp) / D
    a44 = -mpf(Q - 1) / (2 * Q * xp * D) * (Q * (xm ** 2 * xp * zm - xm * (xp + zm) + xp * zm * (2 - xp * zm))
                                            - (xm - xp) * xp * zm * (zm - zp))
    return matrix([[mpf(Q + 1 - j) / (Q + 1) + mpf(j) / 2 * boson_a22(q, u, Q, g), mpf(j) * (Q - j) / (Q - 1) * a42],
                   [a24 / (Q - 1), mpf(2) * (Q - j) / (Q - 1) ** 2 * a44 + mpf(j - 1) / 2 * a1010]])


def ddq(f, q):
    e = mpf(10) ** -30
    return (f(q + e) - f(q - e)) / (2 * e)


def supertrace(q, us, Q, g, derivative=False, fermions=True):
    """str of the product over us; with derivative=True d/dq acts on the first factor."""
    first = (lambda f: ddq(f, q)) if derivative else (lambda f: f(q))
    rest = us[1:]
    total = (0 if derivative else 1) + first(lambda y: last_boson(y, us[0], Q, g)) \
        * mp.fprod(last_boson(q, v, Q, g) for v in rest)
    for j in range(Q if fermions else 0):
        total -= 2 * first(lambda y: fermion(y, us[0], Q, j, g)) * mp.fprod(fermion(q, v, Q, j, g) for v in rest)
    for j in range(1, Q):
        B = first(lambda y: boson_block(y, us[0], Q, j, g))
        for v in rest:
            B = B * boson_block(q, v, Q, j, g)
        total += B[0, 0] + B[1, 1]
    return total


def scalar(q, u, Q, g):
    """Product of sl(2) scattering matrices over the constituents of the bound state."""
    big = lambda w: w * (1 + sqrt(1 - 4 / w ** 2)) / 2
    _, _, xp, xm = kinematics(q, Q, u, g)
    v = q * sqrt(1 + 16 * g ** 2 / (q ** 2 + Q ** 2))
    edge = [big((v - 1j * Q + 2j * i) / (2 * g)) for i in range(Q + 1)]
    out = mpf(1)
    for i in range(Q):
        zm, zp = (1 / edge[0] if i == 0 else edge[i]), edge[i + 1]
        out *= (zm - xp) / (zp - xm) * (1 - 1 / (zp * xm)) / (1 - 1 / (zm * xp))
    return out


def two_orders(f, power=0):
    """f = g^power (a + a b g^2 + ...): return a and b."""
    g = mpf(10) ** -10
    s1, s2 = f(g) / g ** power, f(2 * g) / (2 * g) ** power
    lead = (4 * s1 - s2) / 3
    return lead, (s2 - s1) / (3 * g ** 2) / lead


points = [(mpf("0.73"), mpf("0.41")), (mpf("-1.3"), 1 / (2 * r3))]
g0, res = mpf(10) ** -10, {k: True for k in ("mat", "s0", "s2", "ex", "y8", "ba", "dr")}
for Q in (1, 2, 3, 4):
    for q, u in points:
        m_lead, m_sub = two_orders(lambda g: supertrace(q, (u, -u), Q, g), 2)
        s_lead, s_sub = two_orders(lambda g: scalar(q, u, Q, g) * scalar(q, -u, Q, g))
        e_lead, e_sub = two_orders(lambda g: (kinematics(q, Q, u, g)[1] / kinematics(q, Q, u, g)[0]) ** 2, 4)
        res["mat"] &= close(m_sub, matrix_part(q, Q, u), mpf(10) ** -12)
        res["s0"] &= close(s_lead, scalar_leading(q, Q, u), mpf(10) ** -12)
        res["s2"] &= close(s_sub, scalar_rational(q, Q, u) + scalar_psi(q, Q, u), mpf(10) ** -12)
        res["ex"] &= close(e_lead, 16 / (q * q + Q * Q) ** 2, mpf(10) ** -12) and \
            close(e_sub, exponential(q, Q), mpf(10) ** -12)
        res["y8"] &= close(s_lead * m_lead ** 2 * e_lead, Y8(q, Q, u), mpf(10) ** -12)
        lhs = ddq(lambda y: scalar(y, u, Q, g0), q) / scalar(q, u, Q, g0) \
            + 2 * supertrace(q, (u, -u), Q, g0, True) / supertrace(q, (u, -u), Q, g0)
        res["ba"] &= close(lhs, bethe_mod(q, Q, u), mpf(10) ** -12)
report("leading integrand Y^(8) from scalar, matrix and exponential factors, Q = 1..4", res["y8"] and res["s0"])
report("next order of the matrix part", res["mat"])
report("next order of the scalar part (rational + psi functions)", res["s2"])
report("next order of the exponential part", res["ex"])
report("modification of the Bethe ansatz: trace with one q-derivative equals Y^(8) A(q,Q,u)", res["ba"])
q = mpf("0.73")
report("Y^(8,2) = (4/sqrt 3) dY^(8)/du at u_0", all(
    close(4 / r3 * (Y8(q, Q, 1 / (2 * r3) + mpf(10) ** -30) - Y8(q, Q, 1 / (2 * r3) - mpf(10) ** -30))
          / (2 * mpf(10) ** -30), Y82(q, Q), mpf(10) ** -12) for Q in (1, 2, 3, 4)))
v1, v2 = -mpf(1) / 3, 1 / r3                        # du/dp and u_1 - u_2 at p = 2 pi/3
kern = 2j / (v2 ** 2 + 1)
report("derivatives of the Bethe-Yang equations at p = 2 pi/3 are 5i/2 and -i/2",
       close(2j - kern * v1, 2.5j) and close(kern * v1, -0.5j))

# =====================================================================
section("4. Integration by residues")
mp.dps = 80
u0 = 1 / (2 * r3)
W0 = 1 + 4 * u0 ** 2


def five_loop(q, Q, psi_part):
    """Complete five-loop integrand, Delta = -sum_Q int dq/(2 pi) (...). The Bethe ansatz modification
    adds +(4/sqrt 3) sum_Q int dq/(2 pi) Phi_Q, hence its minus sign here. psi_part = psi((-iq-Q)/2) + psi((iq+Q)/2) + 2 gamma_E.
    All terms except the psi functions of the dressing part are symmetrised in q."""
    y = Y8(q, Q, u0)
    ba, rational = (sum(f(s * q, Q, u0) for s in (1, -1)) / 2
                    for f in (bethe_mod, lambda *a: 2 * matrix_part(*a) + scalar_rational(*a)))
    rational = rational + exponential(q, Q) + 16 / W0 * 2 * Q / (q ** 2 + Q ** 2)
    return y * (-4 / r3 * ba + rational - 16 / W0 * psi_part) + Y82(q, Q)


q = mpf("0.73")
report("symmetrised psi functions of the scalar part equal +2Q/(q^2 + Q^2)", all(
    close(scalar_psi(q, Q, u0) + scalar_psi(-q, Q, u0), 2 * 16 / W0 * 2 * Q / (q ** 2 + Q ** 2)) for Q in (1, 2, 3, 4)))
mp.dps = 80
EVEN = [mpf(0)] + [-2 * zeta(2 * k + 1) for k in range(1, 5)]


def psi_at_iQ():                                    # x = i t/2: psi(x) + psi(-x) + 2 gamma_E
    c = [mpf(0)] * TERMS
    for k in range(1, 4):
        c[2 * k] = EVEN[k] * mpf(-1) ** k / mpf(4) ** k
    return Series(c)


def kinematic(Q):
    return -1j * five_loop(Series([1j * Q, 1]), Q, psi_at_iQ()).residue()


DYN = {}


def psi_taylor(x, slope):
    if (x, slope) not in DYN:
        DYN[x, slope] = [psi(k, x) / factorial(k) * slope ** k for k in range(TERMS)]
    return DYN[x, slope]


def dynamical(Q, s):
    """Residues at q = i(Q+s) +- 2 u_0; for Q = 1, s = -1 the integrand is regular."""
    total = mpc(0)
    if Q + s == 0:
        return total
    for sign in (1, -1):
        shift = 2 * u0 * sign
        # (-iq-Q)/2 = (s - i shift)/2 and (iq+Q)/2 = (i shift - s)/2
        p = Series(psi_taylor((s - 1j * shift) / 2, -0.5j)) + Series(psi_taylor((1j * shift - s) / 2, 0.5j)) + 2 * euler
        total += -1j * five_loop(Series([1j * (Q + s) + shift, 1]), Q, p).residue()
    return total


def psi_residue(n, Q):
    """Printed residue (times -i) of the dressing part at q = i(Q+2n)."""
    sgn = 1 if n > 0 else -1
    return -864 * mpf(Q) ** 2 * (1 + 3 * n ** 2 + 3 * n * Q) ** 2 * sgn / (
        mpf(n) ** 4 * (1 - 3 * n ** 2 + 9 * n ** 4) * mpf(n + Q) ** 4
        * ((1 + 3 * n ** 2 + 6 * n * Q + 3 * Q ** 2) ** 2 - (3 * n + 3 * Q) ** 2))


ok = True
for Q in (1, 2, 5, 8):
    s = Y8(Series([1j * Q, 1]), Q, u0) * psi_at_iQ() * (-16 / W0)
    ok &= close(-1j * s.residue(), 3456 * (-2 + 12 * Q ** 2 - 45 * Q ** 4 + 27 * Q ** 6) * zeta(3)
                / (mpf(Q) ** 3 * (1 - 3 * Q ** 2 + 9 * Q ** 4) ** 2))
report("residue of the dressing part at q = iQ", ok,
       "" if ok else f"ratio at Q = 8: {show(-1j * s.residue() / (3456 * (-2 + 12 * Q ** 2 - 45 * Q ** 4 + 27 * Q ** 6) * zeta(3) / (mpf(Q) ** 3 * (1 - 3 * Q ** 2 + 9 * Q ** 4) ** 2)))}")
ok = True
for Q in (1, 2, 3, 6):
    for n in [k for k in range(-(Q // 2), 5) if k]:
        # psi(z) ~ -1/(z + m) at the pole; dz/dq = i/2 for n > 0 and -i/2 for n < 0
        rho = -1 / (0.5j if n > 0 else -0.5j)
        ok &= close(-1j * Y8(mpc(1j * (Q + 2 * n)), Q, u0) * (-16 / W0) * rho, psi_residue(n, Q))
report("residues of the psi functions at q = i(Q+2n)", ok,
       "" if ok else show(-1j * Y8(mpc(1j * (Q + 2 * n)), Q, u0) * (-16 / W0) * rho / psi_residue(n, Q)))


def psi_total(Q, N=40):
    """All psi-function residues for one Q; a pole at q = 0 counts one half."""
    left = mp.fsum(psi_residue(n, Q) * (mpf(1) / 2 if Q + 2 * n == 0 else 1) for n in range(-(Q // 2), 0))
    return left + extrapolate(lambda n: psi_residue(n, Q), N, 24)


def integrand_real(q, Q):
    """The integrand on the real line without any symmetrisation: poles at q = 0 cancel."""
    ps = digamma((-1j * q + Q) / 2) + digamma((1j * q + Q) / 2) + 2 * euler
    return Y8(q, Q, u0) * (-4 / r3 * bethe_mod(q, Q, u0) + 2 * matrix_part(q, Q, u0) + scalar_rational(q, Q, u0)
                           + exponential(q, Q) - 16 / W0 * ps) + Y82(q, Q)


for Q in (1, 2, 3):
    res = kinematic(Q) + dynamical(Q, 1) + dynamical(Q, -1) + psi_total(Q)
    mp.dps = 20
    num = -quad(lambda x: mp.re(integrand_real(x, Q) + integrand_real(-x, Q)),
                [0, mpf(Q) / 2, Q + 1, 2 * Q + 3, 40, inf]) / (2 * pi)
    mp.dps = 80
    report(f"Q = {Q}: numerical integral = sum of the residues", close(num, res, mpf(10) ** -10),
           f"{show(num)}   {show(res)}")

# =====================================================================
section(f"5. Sum over bound states (Q up to {NMAX + 36}, then extrapolated)")
four = extrapolate(lambda Q: -1j * Y8(Series([1j * Q, 1]), Q, u0).residue(), NMAX)
report("four loops: 324 + 864 zeta(3) - 1440 zeta(5)", close(four, 324 + 864 * zeta(3) - 1440 * zeta(5)), show(four, 20))
dyn = extrapolate(lambda Q: dynamical(Q, 1) + dynamical(Q, -1), NMAX)


def dynamical_symmetric(Q, s, sign):
    """Residue at q = i(Q+s) + 2 u_0 sign with the complete integrand symmetrised; the psi
    functions then combine to psi((-iq+Q)/2) + psi((iq+Q)/2)."""
    shift = 2 * u0 * sign
    ps = Series(psi_taylor(Q + (s - 1j * shift) / 2, -0.5j)) + Series(psi_taylor((1j * shift - s) / 2, 0.5j)) \
        + 2 * euler
    q = Series([1j * (Q + s) + shift, 1])
    return (five_loop(q, Q, ps) - Y8(q, Q, u0) * (16 / W0 * 2 * Q / (q ** 2 + Q ** 2))).residue()


worst = max(abs(dynamical_symmetric(Q, 1, sg) + dynamical_symmetric(Q + 1, -1, sg)) / abs(dynamical_symmetric(Q, 1, sg))
            for Q in (1, 2, 3, 5, 10, 30) for sg in (1, -1))
report("symmetrised integrand: dynamical residues cancel between bound states Q and Q+1", worst < mpf(10) ** -40,
       f"largest relative remainder {mp.nstr(worst, 2)}")


def psi_sum_closed(n):
    n = mpf(n)
    return 1728 * (3 * n ** 2 - 1) * (-1 + 3 * n ** 2 + 3 * n ** 3 - 9 * n ** 4 + 9 * n ** 5
                                      + (n ** 3 - 3 * n ** 5 + 9 * n ** 7) * psi(2, 1 + n)) \
        / (n ** 6 * (1 - 3 * n ** 2 + 9 * n ** 4) ** 2)


def psi_sum_numeric(n):
    right = extrapolate(lambda Q: psi_residue(n, Q), 60, 30)
    left = extrapolate(lambda k: psi_residue(-n, 2 * n + k), 60, 30)
    return right + left + psi_residue(-n, 2 * n) / 2


report("sum of the psi-function residues over Q at fixed n = 1, 2, 3, 7",
       all(close(psi_sum_numeric(n), psi_sum_closed(n)) for n in (1, 2, 3, 7)))
kin = extrapolate(kinematic, NMAX)
psis = extrapolate(psi_sum_closed, NMAX)
total = kin + psis + dyn
z3, z5, z7 = zeta(3), zeta(5), zeta(7)
final = -11340 + 2592 * z3 - 5184 * z3 ** 2 - 11520 * z5 + 30240 * z7
report("five-loop wrapping: -11340 + 2592 zeta(3) - 5184 zeta(3)^2 - 11520 zeta(5) + 30240 zeta(7)",
       close(total, final), f"{show(total, 24)}   {show(final, 24)}")
full = 26508 + 4320 * z3 + 2880 * z5 + final
report("complete g^10 term: -96(-158 - 72 zeta(3) + 54 zeta(3)^2 + 90 zeta(5) - 315 zeta(7))",
       close(full, -96 * (-158 - 72 * z3 + 54 * z3 ** 2 + 90 * z5 - 315 * z7))
       and close(-2820 - 288 * z3 + four, 96 * (-26 + 6 * z3 - 15 * z5)), show(full, 20))

# =====================================================================
section("6. Single impurity at beta = 1/2 (Appendix A)")


def y8s(q, Q):                                      # printed with the opposite sign, see the page
    return 4096 * Q ** 2 * (q ** 2 + Q ** 2 - 1) ** 2 / (
        (q ** 2 + Q ** 2) ** 4 * (q ** 2 + (Q - 1) ** 2) * (q ** 2 + (Q + 1) ** 2))


def s0s(q, Q):
    return -(q - 1j * (Q - 1)) / ((q + 1j * (Q - 1)) * (q - 1j * (Q + 1)) * (q + 1j * (Q + 1)))


def rat_s(q, Q):                                    # last term with 16 q^2, see the page
    w = 1 + 4 * q ** 2
    return (8 + (16 * (2j * q - 1) * q ** 2 - 16 * (2 + q * (1j + 6 * q)) * Q) / (w * (q ** 2 + Q ** 2))
            + 16j * q * (2 * q ** 2 - 1 + Q) / (w * (q ** 2 + (Q - 1) ** 2))
            - 16 * q ** 2 * (3 + 2 * Q) / (w * (q ** 2 + (Q + 1) ** 2)))


def mat_s(q, Q):
    return -4 * (q ** 3 - 1j * q ** 2 * (Q - 3) - 1j * (Q - 1) ** 3 + q * (Q ** 2 + 1)) \
        / ((q ** 2 + Q ** 2) * (q - 1j * (Q - 1)))


def comb_s(q, Q):
    n = q ** 2
    return -8 * (n ** 2 * (7 + 2 * Q) + (3 + 2 * Q) * (Q ** 2 - 1) ** 2 + 2 * n * (5 + 2 * Q) * (1 + Q ** 2)) \
        / ((n + (Q - 1) ** 2) * (n + Q ** 2) * (n + (Q + 1) ** 2))


mp.dps = 100
q, zero, ok, ok2, ok3 = mpf("0.73"), mpf(0), True, True, True
for Q in (1, 2, 3, 4):
    m_lead, m_sub = two_orders(lambda g: supertrace(q, (zero,), Q, g, fermions=False), 2)
    s_lead, s_sub = two_orders(lambda g: scalar(q, zero, Q, g))
    ok &= close(m_lead, -16 * Q * (q * q + Q * Q - 1) / ((q * q + Q * Q) * (Q + 1j * q - 1)), mpf(10) ** -12) \
        and close(s_lead, s0s(q, Q), mpf(10) ** -12) \
        and close(s_lead * m_lead ** 2 * 16 / (q * q + Q * Q) ** 2, y8s(q, Q), mpf(10) ** -12)
    ok2 &= close(m_sub, mat_s(q, Q), mpf(10) ** -12) and close(
        s_sub, rat_s(q, Q) + 8 * digamma(-(1j * q + Q) / 2) - 8 * digamma((-1j * q + Q) / 2), mpf(10) ** -12)
    ok3 &= close(rat_s(q, Q) + 2 * mat_s(q, Q) + exponential(q, Q), comb_s(q, Q))
report("leading order of the scalar and (bosonic) matrix part and Y^(8), Q = 1..4", ok)
report("next order of the matrix and scalar part", ok2)
report("rational parts combine to a function even in q", ok3)

mp.dps = 80


def dyn_s(Q, f):
    """Residues at q = i(Q-1) and i(Q+1); for Q = 1 there is no pole at q = 0."""
    out = mpc(0)
    for s in ((-1, 1) if Q > 1 else (1,)):
        out += -1j * f(Series([1j * (Q + s), 1]), Q, s).residue()
    return out


def psi_dyn(s):
    x = mpf(s) / 2
    return Series(psi_taylor(x, -0.5j)) + Series(psi_taylor(-x, 0.5j)) + 2 * euler


z3, z5, z7 = zeta(3), zeta(5), zeta(7)
val = extrapolate(lambda Q: -1j * y8s(Series([1j * Q, 1]), Q).residue(), NMAX)
report("four loops: 128(4 zeta(3) - 5 zeta(5))", close(val, 128 * (4 * z3 - 5 * z5)), show(val, 18))
rk = extrapolate(lambda Q: -1j * (y8s(Series([1j * Q, 1]), Q) * comb_s(Series([1j * Q, 1]), Q)).residue(), NMAX)
rd = extrapolate(lambda Q: dyn_s(Q, lambda q, Q, s: y8s(q, Q) * comb_s(q, Q)), NMAX)
report("rational part, kinematical pole: (128/27)(72 pi^2 - 30 pi^4 + 2 pi^6 - 1296 zeta(3) - ...)",
       close(rk, mpf(128) / 27 * (72 * pi ** 2 - 30 * pi ** 4 + 2 * pi ** 6 - 1296 * z3 - 1080 * z5 + 2835 * z7)),
       show(rk, 18))
report("rational part, dynamical poles: -(256/3)(-12 pi^2 + pi^4)",
       close(rd, -mpf(256) / 3 * (-12 * pi ** 2 + pi ** 4)), show(rd, 18))


def res_s(n, Q):                                    # residue at q = i(Q+2n), -8 psi((iq+Q)/2)
    return -1j * y8s(mpc(1j * (Q + 2 * n)), Q) * (-8) * (-1 / (0.5j if n > 0 else -0.5j))


def printed_s(n, Q):
    return -256 * mpf(Q) ** 2 * (1 + 4 * n * (n + Q)) ** 2 / (
        mpf(n) ** 4 * (4 * n ** 2 - 1) * mpf(n + Q) ** 4 * (4 * (n + Q) ** 2 - 1))


ratio = res_s(2, 3) / printed_s(2, 3)
report("residues at q = i(Q+2n), n > 0", all(close(res_s(n, Q), printed_s(n, Q)) for n in (1, 2, 5) for Q in (1, 2, 3, 6)),
       "" if close(ratio, 1) else f"computed/printed = {show(ratio)}")
# total psi part, again with the scalar psi functions symmetrised: 8(2Q/(q^2+Q^2)) - 8 psi_part
psi_rat = lambda q, Q, ps: y8s(q, Q) * (16 * Q / (q ** 2 + Q ** 2) - 8 * ps)
pk = extrapolate(lambda Q: -1j * psi_rat(Series([1j * Q, 1]), Q, psi_at_iQ()).residue(), NMAX)
pd = extrapolate(lambda Q: dyn_s(Q, lambda q, Q, s: psi_rat(q, Q, psi_dyn(s))), NMAX)


ok = all(close(res_s(-n, n + m), 256 * mpf(m + n) ** 2 * (1 - 4 * n * m) ** 2
               / (mpf(n) ** 4 * (4 * n * n - 1) * mpf(m) ** 4 * (4 * m * m - 1))) for n in (1, 2) for m in (2, 3, 7))
report("residues at q = i(Q+2n), n < 0", ok)
prefix = [mpf(0)] * 5                               # sums over n < m of n^k/(n^4 (4n^2-1))


def psi_shell(m):
    """All residues with n + Q = m (n > 0) and Q - n = m (n < 0; one half if m = n, i.e. q = 0)."""
    a = [m, 1 - 4 * m * m, -4 * m]                  # (m+n)(1-4nm)
    b = [m, 4 * m * m - 1, -4 * m]                  # (m-n)(1+4nm)
    c = [sum(a[i] * a[k - i] - b[i] * b[k - i] for i in range(3) if 0 <= k - i < 3) for k in range(5)]
    w = lambda n: 1 / (mpf(n) ** 4 * (4 * n * n - 1))
    out = 256 * w(m) * (mp.fsum(x * y for x, y in zip(c, prefix)) + w(m) * (2 * m) ** 2 * mpf(1 - 4 * m * m) ** 2 / 2)
    for k in range(5):
        prefix[k] += w(m) * mpf(m) ** k
    return out


pn = extrapolate(psi_shell, NMAX)
psi_total_s = pk + pd + pn
report("psi-function part: (256/27)(-pi^2 (pi^2 - 12)^2 + 54(4 - 3 zeta(3)) zeta(3))",
       close(psi_total_s, mpf(256) / 27 * (-pi ** 2 * (pi ** 2 - 12) ** 2 + 54 * (4 - 3 * z3) * z3)),
       show(psi_total_s, 18))
report("five loops: -128(12 zeta(3)^2 + 32 zeta(3) + 40 zeta(5) - 105 zeta(7))",
       close(rk + rd + psi_total_s, -128 * (12 * z3 ** 2 + 32 * z3 + 40 * z5 - 105 * z7)),
       show(rk + rd + psi_total_s, 18))
report("all dynamical residues together sum to zero", abs(rd + pd) < mpf(10) ** -18, mp.nstr(abs(rd + pd), 2))

# =====================================================================
section("7. Sums with psi functions (Appendix B)")
mp.dps = 25
# R_1(x) = (3x + 2)/(3x^2 + 3x + 1) has poles at s = -1/2 +- i/(2 sqrt 3)
s1 = -mpf(1) / 2 + 1j / (2 * sqrt(mpf(3)))
c1 = (3 * s1 + 2) / (3 * (s1 - mp.conj(s1)))
inverse_laplace = lambda t: 2 * mp.re(c1 * exp(s1 * t))
R1 = lambda x: (3 * mpf(x) + 2) / (3 * mpf(x) ** 2 + 3 * x + 1)
report("Laplace representation of R_1", close(quad(lambda t: exp(-2 * t) * inverse_laplace(t), [0, 5, 20, 60]),
                                             R1(2), mpf(10) ** -15))
ok = True
for m in (1, 2, 3):
    t0 = mpf("0.8")
    lhs = quad(lambda s: s ** m / (-mp.expm1(-s) * mp.expm1(t0 + s)), [0, 1, 5, 20, 70])
    ok &= close(lhs, -factorial(m) * (polylog(m + 1, exp(-t0)) - zeta(m + 1)) / mp.expm1(t0), mpf(10) ** -15)
report("integral over t' for m = 1, 2, 3", ok)
mp.dps = 45
direct2 = extrapolate(lambda Q: R1(Q) * psi(2, Q), 60, 24)
mp.dps = 20
integral2 = quad(lambda t: inverse_laplace(t) * 2 * (polylog(3, exp(-t)) - zeta(3)) / mp.expm1(t), [0, 1, 4, 12, 50])
report("sum over Q of R_1(Q) psi''(Q) equals the single integral", close(direct2, integral2, mpf(10) ** -8),
       f"{show(direct2, 10)}   {show(integral2, 10)}")
R2 = lambda x: 1 / (3 * mpf(x) ** 2 + 3 * x + 1)
inv2 = lambda t: 2 * mp.re(exp(s1 * t) / (3 * (s1 - mp.conj(s1))))
integral0 = quad(lambda t: inv2(t) * (euler + log(-mp.expm1(-t))) / (-mp.expm1(t)), [0, mpf(1) / 10, 1, 4, 12, 50])
N = 4000                                            # direct sum with Euler-Maclaurin tail
part = mp.fsum(R2(Q) * digamma(Q) for Q in range(1, N))
f = lambda x: R2(x) * digamma(x)
tail = quad(f, [N, 10 * N, 1000 * N, inf]) + f(N) / 2 - mp.diff(f, N) / 12
report("sum over Q of R_1(Q) psi(Q) equals the single integral", close(part + tail, integral0, mpf(10) ** -8),
       f"{show(part + tail, 10)}   {show(integral0, 10)}")

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - START:.0f} s)")
sys.exit(1 if failed else 0)
