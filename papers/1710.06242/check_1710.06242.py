#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:1710.06242
J. Henriksson, T. Lukowski, "Perturbative Four-Point Functions from the
Analytic Conformal Bootstrap"

Run:   python check_1710.06242.py [P]
P      power of x1 and x2 up to which the correlators are expanded, 10 to 24
       (default 14); twists up to 2P and all spins that fit are compared

Needs Python 3.8 or newer and mpmath (python -m pip install mpmath).
Sections 1, 3-6 use exact rational numbers.  zeta_2 enters all formulas
polynomially with rational coefficients; there it is replaced by a random
rational number Z2 on both sides, which tests every power of zeta_2.
"""
import random
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

T0 = time.time()
passed = failed = 0


def check(text, ok):
    global passed, failed
    if ok:
        passed += 1
    else:
        failed += 1
    print(("  PASS  " if ok else "  FAIL  ") + text, flush=True)


def section(text):
    print("\n" + text, flush=True)


def argument():
    if len(sys.argv) == 1:
        return 14
    if len(sys.argv) == 2 and sys.argv[1].isdigit() and 10 <= int(sys.argv[1]) <= 24:
        return int(sys.argv[1])
    print("usage: python check_1710.06242.py [P]   with P from 10 to 24")
    sys.exit(2)


P = argument()
try:
    import mpmath as mp
except ImportError:
    print("This tool needs mpmath:  python -m pip install mpmath")
    sys.exit(2)
mp.mp.dps = 30
random.seed(171006242)
Z2 = F(random.randint(100, 900), 97)        # stands for zeta_2
C1, C2 = F(random.randint(20, 90), 91), F(-random.randint(20, 90), 53)  # values of c

# --------------------------------------------------------------------------
# double power series in x1, x2: M[i][j] is the coefficient of x1^i x2^j
# --------------------------------------------------------------------------
N1 = P + 1


def zero():
    return [[F(0)] * N1 for _ in range(N1)]


def outer(a, b):
    return [[x * y for y in b] for x in a]


def add(*terms):
    """Sum of coefficient*matrix."""
    r = zero()
    for c, m in terms:
        if c:
            for i in range(N1):
                ri, mi = r[i], m[i]
                for j in range(N1):
                    if mi[j]:
                        ri[j] += c * mi[j]
    return r


def mult(a, b):
    r = zero()
    nb = [(i, j, b[i][j]) for i in range(N1) for j in range(N1) if b[i][j]]
    for i in range(N1):
        for j in range(N1):
            x = a[i][j]
            if x:
                for k, l, y in nb:
                    if i + k <= P and j + l <= P:
                        r[i + k][j + l] += x * y
    return r


def shifted(m, i0, j0):
    r = zero()
    for i in range(i0, N1):
        for j in range(j0, N1):
            r[i][j] = m[i - i0][j - j0]
    return r


def unit(n):
    return [F(i == n) for i in range(N1)]


ONE = outer(unit(0), unit(0))
U = outer(unit(1), unit(1))
lin = [F(1), F(-1)] + [F(0)] * (P - 1)
V = outer(lin, lin)
IV = outer([F(1)] * N1, [F(1)] * N1)                 # 1/v
LG = [F(0)] + [F(-1, n) for n in range(1, N1)]       # log(1-x)
LV = add((1, outer(LG, unit(0))), (1, outer(unit(0), LG)))      # log v
DIV = lambda a: [[a[i + j + 1] if i + j + 1 < len(a) else F(0) for j in range(N1)]
                 for i in range(N1)]                  # (a(x1) - a(x2))/(x1 - x2)
PHI_LOG = DIV([F(0)] + [F(-1, n) for n in range(1, 2 * P + 3)])       # coefficient of log u
PHI_REG = DIV([F(0)] + [F(2, n * n) for n in range(1, 2 * P + 3)])    # the rest


@lru_cache(None)
def block1d(b):
    """k_b(x) = x^b 2F1(b,b,2b;x) as a series."""
    r, t = [F(0)] * N1, F(1)
    for n in range(P - b + 1):
        r[b + n] = t
        t = t * F((b + n) ** 2, (2 * b + n) * (n + 1)) if b else F(0)
    return r


@lru_cache(None)
def dblock1d(b):
    """d/db k_b(x) without the term log(x) k_b(x)."""
    r, k = [F(0)] * N1, block1d(b)
    for n in range(1, P - b + 1):
        if b == 0:
            r[n] = F(1, 2 * n)
        else:
            r[b + n] = k[b + n] * 2 * (sum(F(1, b + j) for j in range(n))
                                      - sum(F(1, 2 * b + j) for j in range(n)))
    return r


@lru_cache(None)
def inverse_triangle():
    """Matrix T with x^n = sum_b T[n][b] k_b."""
    t = []
    for n in range(N1):
        rest, row = unit(n), [F(0)] * N1
        for b in range(n, N1):
            row[b] = rest[b]
            if row[b]:
                k = block1d(b)
                for i in range(b, N1):
                    rest[i] -= row[b] * k[i]
        t.append(row)
    return t


def project(f):
    """f = sum c[a][b] k_a(x1) k_b(x2)."""
    t = inverse_triangle()
    half = [[sum(f[i][n] * t[n][b] for n in range(b + 1) if f[i][n]) for b in range(N1)]
            for i in range(N1)]
    return [[sum(half[n][b] * t[n][a] for n in range(a + 1) if half[n][b]) for b in range(N1)]
            for a in range(N1)]


def times_difference(g):
    """(x1 - x2) g."""
    return [[(g[i - 1][j] if i else 0) - (g[i][j - 1] if j else 0) for j in range(N1)]
            for i in range(N1)]


def decompose(g_log, g_reg):
    """For G = u (g_log log u + g_reg): the coefficients of G_{tau,l} and of
    d/dtau G_{tau,l}, as dictionaries (h, l) with h = tau/2; also checks that
    odd spins and l < 0 do not appear."""
    cl = project(times_difference(g_log))
    f = times_difference(g_reg)
    clean, gam = True, {}
    for h in range(1, N1):
        for l in range(0, P - h + 1):
            c = cl[h + l][h - 1]
            if l % 2 and c:
                clean = False
            if l % 2 == 0:
                gam[h, l] = 2 * c
                if c:
                    k1, k2, d1, d2 = block1d(h + l), block1d(h - 1), dblock1d(h + l), dblock1d(h - 1)
                    for i in range(N1):
                        for j in range(N1):
                            f[i][j] -= c * (d1[i] * k2[j] + k1[i] * d2[j]
                                            - d2[i] * k1[j] - k2[i] * d1[j])
    cr, alp = project(f), {}
    for h in range(1, N1):
        for l in range(0, P - h + 1):
            if l % 2 and cr[h + l][h - 1]:
                clean = False
            if l % 2 == 0:
                alp[h, l] = cr[h + l][h - 1]
    return gam, alp, clean


# --------------------------------------------------------------------------
# CFT data
# --------------------------------------------------------------------------

@lru_cache(None)
def S(k, n):
    return sum((F(1, i ** k) for i in range(1, n + 1)), F(0))


def tree(h, l, c):
    """<a^(0)_{2h,l}> of the paper."""
    if h == 1:
        return 2 * c * F(factorial(l) ** 2, factorial(2 * l))
    return (2 * F(factorial(h - 2) ** 2 * factorial(h + l - 1) ** 2,
                  factorial(2 * h - 4) * factorial(2 * h + 2 * l - 2)) * PP(h, l, c))


def PP(h, l, c):
    return c * (-1) ** h + (2 * h + l - 2) * (l + 1)


def dlog_tree(h, l, c, z2):
    """d/dl log <a^(0)>."""
    r = 2 * (S(1, h + l - 1) - S(1, 2 * h + 2 * l - 2))
    return r + (F(2 * h + 2 * l - 1) / PP(h, l, c) if h > 1 else 0)


NAMES = ("11", "10", "00", "ext", "mu", "nu")


def gamma_data(name, h, l, c, z2):
    """The part of <gamma> multiplying the parameter `name`: value and l-derivative.
    For h = 1 the truncated part (nu) has no derivative term."""
    s = S(1, h + l - 1)
    ds = z2 - S(2, h + l - 1)
    if h == 1:
        return {"11": (-4 * s, -4 * ds), "10": (F(2), F(0)),
                "nu": (F(l == 0), F(0))}.get(name, (F(0), F(0)))
    eta, p, d4 = (-1) ** h, PP(h, l, c), F(h == 2)
    a = S(1, h - 2)
    num, dnum, const = {
        "11": (4 * eta * (a + s + d4 / 2), 4 * eta * ds, 0),
        "10": (F(-4 * eta), 0, 0),
        "00": (F(0), 0, 0),
        "ext": (F(2 * eta), 0, 2),
        "mu": (F(-4), 0, 0),
        "nu": (-4 * (a - s + 1), 4 * ds, 0)}[name]
    return c * num / p + const, c * dnum / p - c * num * (2 * h + 2 * l - 1) / p ** 2


def alpha_data(name, h, l, c, z2):
    """The part of <alpha-hat> multiplying the parameter `name`."""
    s = S(1, h + l - 1)
    if h == 1:
        return {"01": -2 * s, "00": F(1), "mu": F(l == 0)}.get(name, F(0))
    eta, p, d4 = (-1) ** h, PP(h, l, c), F(h == 2)
    a, b, a2 = S(1, h - 2), S(1, 2 * h - 4), S(2, h - 2)
    return {
        "11": 4 * c * eta / p * (-z2 + a * a - a * b - a2 / 2 - d4 / 2 + (2 * a - b + d4 / 4) * s),
        "10": 2 * c * eta / p * (-3 * a + 2 * b - 3 * d4 / 4 - s),
        "00": c * eta / p,
        "ext": (2 * c * eta / p * (1 + a - b + d4 / 2) - (2 * h - 3) / p
                + 2 * (-1 + 2 * a - b + s)),
        "mu": 4 * c / p * (-a + b),
        "nu": 2 * c / p * (-z2 - 2 * a - 2 * a * a + 2 * b + a2 + 2 * a * b + 2 * (a - b) * s),
    }[name]


def full_data(par, h, l, c, z2):
    """(<a0 gamma>, <a1>) for given parameters {name: value}."""
    a0 = tree(h, l, c)
    par = dict(par)
    if h == 1:
        par["01"] = par.get("10", 0) - par.get("ext", 0)
    g = dg = al = F(0)
    for nm, val in par.items():
        if not val:
            continue
        x, y = gamma_data(nm, h, l, c, z2)
        g, dg = g + val * x, dg + val * y
        al += val * alpha_data(nm, h, l, c, z2)
    trunc = par.get("nu", 0) if h == 1 and l == 0 else 0
    # the formula with d/dl holds for the untruncated part of gamma
    return a0 * g, a0 * al + a0 * (dg + dlog_tree(h, l, c, z2) * (g - trunc)) / 2


# --------------------------------------------------------------------------
# the functions of the paper, divided by u: coefficient of log u and the rest
# --------------------------------------------------------------------------
U2, V2 = mult(U, U), mult(V, V)


def over_v(m):
    return mult(m, IV)


def with_phi(pre):
    pre = over_v(pre)
    return mult(pre, PHI_LOG), mult(pre, PHI_REG)


POLY11 = add((1, ONE), (1, U2), (1, V2), (-2, U), (-2, V), (-2, mult(U, V)))
UOV, UOV2 = over_v(U), over_v(over_v(U))
BASE = {}
BASE["11"] = with_phi(POLY11)
BASE["10"] = (over_v(add((1, ONE), (1, V), (-2, U))),
              over_v(mult(add((1, ONE), (1, U), (-2, V)), LV)))
BASE["00"] = (zero(), over_v(add((1, ONE), (1, U), (1, V))))
BASE["nu"] = with_phi(add((-1, U), (-1, V), (-1, mult(U, V))))


def ext_function(c):
    return (add((1, U), (1, UOV2), (2 * c, UOV)),
            mult(add((c, ONE), (-1, UOV2), (-c, IV), (-c, UOV)), LV))


def compare(par, g_log, g_reg, c):
    gam, alp, clean = decompose(g_log, g_reg)
    if not clean:
        return False
    for key in gam:
        if (gam[key], alp[key]) != full_data(par, *key, c, Z2):
            return False
    return True


# ==========================================================================
print("Checks for arXiv:1710.06242 (four-point functions from the analytic bootstrap), P = %d" % P)
section("1. Tree level (Section 2)")
ok = True
for c in (C1, C2):
    g0 = add((1, U), (1, UOV2), (c, ONE), (c, IV), (c, UOV))
    gam, alp, clean = decompose(zero(), g0)
    ok &= clean and all(alp[k] == tree(*k, c) for k in alp)
check("G^(0) = 1 + sum <a^(0)> G: all %d structure constants (twists 2 to %d), two values of c"
      % (len(alp), 2 * P), ok)
lead = [sum(tree(1, l, C1) * block1d(l + 1)[n] for l in range(0, P, 2)) for n in range(N1)]
full = [[F(0)] * N1 for _ in range(N1)]
for l in range(0, P, 2):
    k0, k1 = block1d(0), block1d(l + 1)
    full = add((1, full), (tree(1, l, C1), outer(k1, k0)), (-tree(1, l, C1), outer(k0, k1)))
check("twist conformal block H_2 = c u/v + c u",
      full == times_difference(add((C1, IV), (C1, ONE))))
ok = True
for h in range(2, 12):
    for l in range(0, 12, 2):
        j2 = (h + l) * (h + l - 1)
        t2 = 2 * C1 * F(factorial(h + l - 1) ** 2, factorial(2 * (h + l - 1)))
        ok &= tree(h, l, C1) == (F(factorial(h - 2) ** 2, factorial(2 * h - 4)) / C1 *
                                 (C1 * (-1) ** h - (h - 2) * (h - 1) + j2) * t2)
check("higher-twist structure constants from those of twist two", ok)

section("2. Casimir operators (Section 3, numerically)")


def kb(b, x):
    return mp.power(x, b) * mp.hyp2f1(b, b, 2 * b, x) if b else mp.mpf(1)


def Gblock(tau, l, x1, x2):
    a, b = mp.mpf(tau) / 2 + l, mp.mpf(tau) / 2 - 1
    return x1 * x2 / (x1 - x2) * (kb(a, x1) * kb(b, x2) - kb(a, x2) * kb(b, x1))


def casimir(f, tau, x1, x2):
    d = lambda i, j: mp.diff(f, (x1, x2), (i, j))
    r = -mp.mpf(tau * (tau - 6)) / 4 * f(x1, x2)
    r += (1 - x1) * x1 ** 2 * d(2, 0) - x1 ** 2 * d(1, 0)
    r += (1 - x2) * x2 ** 2 * d(0, 2) - x2 ** 2 * d(0, 1)
    return r + 2 * x1 * x2 / (x1 - x2) * ((1 - x1) * d(1, 0) - (1 - x2) * d(0, 1))


ok = oks = okx = True
x1, x2 = mp.mpf("0.23"), mp.mpf("0.61")
for tau, l in ((2, 0), (2, 2), (4, 0), (4, 4), (6, 2), (8, 2)):
    f = lambda a, b: Gblock(tau, l, a, b)
    j2 = (mp.mpf(tau) / 2 + l) * (mp.mpf(tau) / 2 + l - 1)
    ok &= abs(casimir(f, tau, x1, x2) / (j2 * f(x1, x2)) - 1) < 1e-9 if j2 else \
        abs(casimir(f, tau, x1, x2)) < 1e-9
    # superconformal: C_S = u^-2 C u^2 - 2 tau + 2 on u^-2 G_{tau+4,l}
    f = lambda a, b: Gblock(tau + 4, l, a, b)
    js = (mp.mpf(tau) / 2 + l + 1) * (mp.mpf(tau) / 2 + l + 2)
    val = casimir(f, tau, x1, x2) + (2 - 2 * tau) * f(x1, x2)
    oks &= abs(val / (js * f(x1, x2)) - 1) < 1e-9
    y1, y2 = x1 / (x1 - 1), x2 / (x2 - 1)          # u -> u/v, v -> 1/v
    okx &= abs(mp.re(Gblock(tau, l, y1, y2)) / Gblock(tau, l, x1, x2) - 1) < 1e-20
check("C G_{tau,l} = J^2 G_{tau,l} with J^2 = (tau/2+l)(tau/2+l-1)", ok)
check("C_S (u^-2 G_{tau+4,l}) = (tau/2+l+1)(tau/2+l+2) u^-2 G_{tau+4,l}", oks)
check("G_{tau,l}(u/v, 1/v) = G_{tau,l}(u,v) for even l", okx)

section("3. H-functions (Section 3)")
# Laurent polynomials in e = 1 - x2 times powers of log e: {(power, k): coeff}


def clean_up(f):
    return {k: v for k, v in f.items() if v}


def lmul(f, poly):
    r = {}
    for (p, k), c in f.items():
        for q, d in enumerate(poly):
            if d:
                r[p + q, k] = r.get((p + q, k), 0) + c * d
    return clean_up(r)


def ldiff(f):
    """d/dx2 = -d/de"""
    r = {}
    for (p, k), c in f.items():
        r[p - 1, k] = r.get((p - 1, k), 0) - c * p
        if k:
            r[p - 1, k - 1] = r.get((p - 1, k - 1), 0) - c * k
    return clean_up(r)


def ladd(*fs):
    r = {}
    for c, f in fs:
        for k, v in f.items():
            r[k] = r.get(k, 0) + c * v
    return clean_up(r)


def reduced(f, sup=False):
    """D-bar (or D-bar_S) acting on f(x2), x2 = 1 - e."""
    d1 = ldiff(f)
    d2 = ldiff(d1)
    x2x2e = [0, 1, -2, 1]                                   # x^2 (1-x)
    if sup:     # -x + (2-3x) x d + (1-x) x^2 d^2
        return ladd((1, lmul(f, [-1, 1])), (1, lmul(d1, [-1, 4, -3])), (1, lmul(d2, x2x2e)))
    # (2-x)(1 - x d) + x^2 (1-x) d^2
    return ladd((1, lmul(f, [1, 1])), (-1, lmul(d1, [1, 0, -1])), (1, lmul(d2, x2x2e)))


def power_part(f):
    return {k: v for k, v in f.items() if k[0] < 0}


ok = True
for b in range(1, 6):
    k, n = block1d(b), P - 2
    xk = [F(0)] + k[:-1]                                    # x k_b(x)
    d1 = [i * xk[i] for i in range(N1)]                      # x d/dx
    d2 = [i * (i - 1) * xk[i] for i in range(N1)]            # x^2 d^2/dx^2
    g = [xk[i] - d1[i] for i in range(N1)]
    img = [2 * g[i] - (g[i - 1] if i else 0) + d2[i] - (d2[i - 1] if i else 0) for i in range(N1)]
    ok &= img == [b * (b - 1) * c for c in xk]
check("D-bar (x k_b(x)) = b(b-1) x k_b(x)", ok)
ok = True
for f in ({(-1, 0): F(1)}, {(-1, 1): F(1)}, {(2, 2): F(1), (0, 1): F(3)}):
    ok &= lmul(reduced(f, True), [1, -2, 1]) == reduced(lmul(f, [1, -2, 1]))
check("D-bar_S = x^-2 D-bar x^2 = -x + (2-3x) x d + (1-x) x^2 d^2", ok)
H = [{(-1, 0): F(1)}]
for m in range(12):
    H.append(reduced(H[-1]))
ok = all(H[m][-m - 1, 0] == factorial(m) ** 2 for m in range(13))
check("leading coefficient of H_2^(m): Gamma(1-m)^2, m = 0, ..., -12", ok)
ok = True
for q in range(1, 13):
    m = -q
    ok &= H[q].get((-q, 0), 0) == F(m * (2 * m * m - 6 * m + 1), 3) * factorial(q - 1) ** 2
    if q > 1:
        ok &= H[q].get((1 - q, 0), 0) == (F((m - 1) * m * (m + 1) * (20 * m ** 3 - 54 * m * m - 35 * m + 36), 90)
                                          * factorial(q - 2) ** 2)
check("the two subleading coefficients, down to m = -12", ok)
ok = power_part(H[1]) == {(-2, 0): 1, (-1, 0): -3}
hl = reduced({(-1, 1): F(-1, 2)})
ok &= {k: hl.get(k, 0) for k in ((-2, 0), (-2, 1), (-1, 1))} == {(-2, 0): 1, (-2, 1): F(-1, 2), (-1, 1): F(3, 2)}
e0 = {(0, 2): F(-1, 12)}
ok &= power_part(ladd((1, hl), (1, reduced(e0)))).get((-1, 0), 0) == F(-19, 6)
check("H_2^(-1) and H_2^(-1,log) as printed in the toy example", ok)


def bernoulli(n):
    b = [F(1)]
    for m in range(1, n + 1):
        b.append(-sum(comb(m + 1, k) * b[k] for k in range(m)) / (m + 1))
    return b


def harmonic_coefficients(n):
    """S_1(l) = log J + gamma_E + sum_m c_m/J^(2m), J^2 = l(l+1): matching of
    S_1(l) = log l + gamma_E + 1/(2l) - sum B_2k/(2k l^2k) in y = 1/l."""
    top = 2 * n
    b = bernoulli(top)
    lhs = [F(0)] * (top + 1)
    lhs[1] = F(1, 2)
    for k in range(1, n + 1):
        lhs[2 * k] -= b[2 * k] / (2 * k)
    for k in range(1, top + 1):                 # - (1/2) log(1 + y)
        lhs[k] -= F((-1) ** (k + 1), 2 * k)
    out = []
    for m in range(1, n + 1):                   # J^-2m = y^2m (1+y)^-m
        c = lhs[2 * m]
        out.append(c)
        for j in range(top - 2 * m + 1):
            lhs[2 * m + j] -= c * (-1) ** j * comb(m + j - 1, j)
    return out, not any(lhs)


cm, exact = harmonic_coefficients(9)
check("S_1(l) = log J + gamma_E + sum c_m/J^2m with c = 1/6, -1/30, 4/315, -1/105, ... "
      "(no odd powers of 1/l left)", exact and cm[:4] == [F(1, 6), F(-1, 30), F(4, 315), F(-1, 105)])


def log2_series(sup, count):
    """e_i from: D^M[sum e_i e^i log^2 e] = - sum_m c_m D^(M-m)[1/e], power parts."""
    base = [{(-1, 0): F(1)}]
    for _ in range(count):
        base.append(reduced(base[-1], sup))
    es, fine = [], True
    images = []
    for i in range(count):
        f = {(i, 2): F(1)}
        col = [f]
        for _ in range(count):
            f = reduced(f, sup)
            col.append(f)
        images.append(col)
    for M in range(1, count + 1):
        want = power_part(ladd(*[(-cm[m - 1], base[M - m]) for m in range(1, M + 1)]))
        have = power_part(ladd(*[(es[i], images[i][M]) for i in range(M - 1)]))
        new = power_part(images[M - 1][M])
        rest = ladd((1, want), (-1, have))
        e = rest.get((-1, 0), F(0)) / new[-1, 0]
        es.append(e)
        fine &= not ladd((1, rest), (-e, new))
    return es, fine


E1 = [F(-1, 12), F(1, 10), F(-5, 504), F(-8, 2835), F(-251, 199584), F(-55967, 81081000),
      F(-2499683, 5837832000), F(-50019793, 173675502000)]
E2 = [F(-1, 12), F(-1, 15), F(-151, 2520), F(-127, 2268), F(-53219, 997920),
      F(-8327609, 162162000), F(-290756381, 5837832000), F(-5620770149, 115783668000)]
es, fine = log2_series(False, 8)
check("log^2 terms of H_2^(0,log): the 8 printed coefficients e_i, and all other power divergent "
      "terms match", fine and es == E1)
es, fine = log2_series(True, 8)
check("the same in the superconformal case", fine and es == E2)


def tail_test(series, terms):
    """Numerical sum over spins minus the predicted divergent terms must be of
    the form sum (a_i + b_i log e) e^i; these are removed with the operators
    (T - 2^-i)^2, T f(e) = f(e/2).  Returns the remaining relative size."""
    pts = [mp.mpf(1) / 8 / 2 ** j for j in range(11)]
    vals = [series(e) - terms(e) for e in pts]
    ref = max(abs(v) for v in vals)
    for i in range(5):
        for _ in range(2):
            vals = [vals[j + 1] - vals[j] / mp.mpf(2) ** i for j in range(len(vals) - 1)]
    return abs(vals[-1]) / ref


def spin_sum(insert):
    def f(e):
        x, tot, l = 1 - e, mp.mpf(0), 0
        while True:
            t = (2 * mp.gamma(l + 1) ** 2 / mp.gamma(2 * l + 1) * insert(l) * x * kb(l + 1, x))
            tot += t
            if l > 6 and abs(t) < mp.mpf(10) ** -20 * abs(tot):
                return tot
            l += 2
    return f


mp.mp.dps = 22
ins = lambda l: mp.log(mp.mpf(l * (l + 1))) / 2 if l else mp.mpf(0)
ssum = lru_cache(None)(spin_sum(ins))


def predicted(n):
    return lambda e: (-mp.log(e) / 2 - mp.euler) / e + sum(
        mp.mpf(E1[i].numerator) / E1[i].denominator * e ** i for i in range(n)) * mp.log(e) ** 2


good, bad = tail_test(ssum, predicted(8)), tail_test(ssum, predicted(0))
print("        remaining size with the log^2 terms %s, without them %s" % (mp.nstr(good, 2), mp.nstr(bad, 2)))
check("direct sum over spins of <a> log J x k_{l+1}(x) for 1-x = 2^-3, ..., 2^-13 "
      "(numerically)", good < 1e-8 and bad > 1e3 * good)


def kernel(j, e):
    s = mp.sqrt(e)
    ex = (1 + mp.sqrt(1 + 4 * j * j / e)) / 2
    f = lambda w: (2 * j / (w * e * (1 - w * s)) *
                   mp.power(w * (1 - e) * (1 - w * s) / (w + s - w * e), ex))
    return mp.quad(f, [0, j / 4, j, 2 * j, 4 * j, 1 / s])


mp.mp.dps = 20
ok = True
for j in (mp.mpf("0.6"), mp.mpf("1.3")):
    lead = 4 * j * mp.besselk(0, 2 * j)
    sub = -mp.mpf(4) / 3 * (j * mp.besselk(0, 2 * j) + (1 + 2 * j * j) * mp.besselk(1, 2 * j))
    r = [(kernel(j, e) - lead / e) for e in (mp.mpf("4e-5"), mp.mpf("1e-5"))]
    print("        j = %s: subleading term %s, printed %s" % (j, mp.nstr(2 * r[1] - r[0], 6), mp.nstr(sub, 6)))
    ok &= abs((2 * r[1] - r[0]) / sub - 1) < 1e-3
check("expansion of the integral kernel K_2(j, e) (numerically)", ok)
i0 = mp.quad(lambda j: 4 * j * mp.besselk(0, 2 * j), [0, 1, 5, 30])
i1 = mp.quad(lambda j: 4 * j * mp.besselk(0, 2 * j) * mp.log(j), [0, 1, 5, 30])
check("int 4 j K_0(2j) = 1 and int 4 j K_0(2j) log j = -gamma_E",
      abs(i0 - 1) < 1e-12 and abs(i1 + mp.euler) < 1e-10)

section("4. Twist two and higher twists (Section 4)")
LI2 = [F(0)] + [F(1, n * n) for n in range(1, N1)]


def mul1(a, b):
    r = [F(0)] * N1
    for i, x in enumerate(a):
        if x:
            for j in range(N1 - i):
                r[i + j] += x * b[j]
    return r


GEO = [F(1)] * N1                                           # 1/(1-x)
XG = [F(0)] + [F(1)] * P                                    # x/(1-x)
c = C1
FF = {  # name: (coefficient of log(x1 x2), the rest), functions of x2
    "11": ([c * a for a in mul1(XG, LG)],
           [2 * c * (a - Z2 * (b + (n == 0))) for n, (a, b) in enumerate(zip(mul1(XG, LI2), GEO))]),
    "10": ([c * (a + (n == 0)) for n, a in enumerate(GEO)], [-c * a for a in LG]),
    "01": ([F(0)] * N1, [c * a for a in mul1(XG, LG)]),
    "00": ([F(0)] * N1, [c * (a + (n == 0)) for n, a in enumerate(GEO)])}
ok = True
for name, (flog, frest) in FF.items():
    slog, srest = [F(0)] * N1, [F(0)] * N1
    for l in range(0, P, 2):
        g, dg = gamma_data(name, 1, l, c, Z2)
        a0 = tree(1, l, c)
        a1 = a0 * (alpha_data(name, 1, l, c, Z2) + (dg + dlog_tree(1, l, c, Z2) * g) / 2)
        k, d = block1d(l + 1), dblock1d(l + 1)
        for n in range(N1):
            slog[n] += a0 * g * k[n] / 2
            srest[n] += a1 * k[n] + a0 * g * d[n] / 2
    m = N1 if P % 2 else N1 - 0
    ok &= slog[1:m] == flog[:m - 1] and srest[1:m] == frest[:m - 1]
check("gamma = -4 a11 S_1 + 2 a10, alpha-hat = -2 a01 S_1 + a00 sum up to F_11, F_10, F_01, F_00 "
      "(x2^0 to x2^%d)" % (P - 1), ok)


def linear_in_s(fn, h):
    """fn(l) = (c/P)(X + Y S_1(h+l-1)): returns X, Y (checked with a third spin)."""
    pts = [(S(1, h + l - 1), fn(l) * PP(h, l, C1) / C1) for l in (0, 2, 4)]
    y = (pts[1][1] - pts[0][1]) / (pts[1][0] - pts[0][0])
    x = pts[0][1] - y * pts[0][0]
    assert pts[2][1] == x + y * pts[2][0]
    return x, y


def pole(name):
    """1/(c e) part of the tower sum: series multiplying (log e)^i (log x1)^j,
    from sum <a^(0)_2> (X + Y S_1) x2 k(x2) = c (X - Y/2 log e)/e."""
    r = {(i, j): [F(0)] * N1 for i in (0, 1) for j in (0, 1)}
    for h in range(2, P + 2):
        pre = F(factorial(h - 2) ** 2, factorial(2 * h - 4))
        k, d = block1d(h - 1), dblock1d(h - 1)
        ag = linear_in_s(lambda l: gamma_data(name, h, l, C1, Z2)[0], h)
        aa = linear_in_s(lambda l: alpha_data(name, h, l, C1, Z2), h)
        for i, w in ((0, 1), (1, F(-1, 2))):
            for n in range(N1):
                r[i, 0][n] += pre * w * (aa[i] * k[n] + ag[i] * d[n] / 2)
                r[i, 1][n] += pre * w * ag[i] * k[n] / 2
    return {key: mul1(XG, v) for key, v in r.items()}


# crossed channel: u^2/v^2 times the truncated part of twist two at (v,u), v -> 0
X2 = mul1(XG, XG)
none = [F(0)] * N1
want_mu = {(0, 0): none, (1, 0): none, (0, 1): [-2 * a for a in X2], (1, 1): none}
check("mu_0: gamma and alpha-hat for all twists > 2 reproduce the pole 1/v of the crossed spin-0 "
      "block", pole("mu") == want_mu)
# d/db k_b(1-y) at b = 1: -log y * [...] + [...]
dlogy = [-(a + b) for a, b in zip([sum((2 + 2 * S(1, n)) * ((n + i) == t) * (-1) ** i for n in range(t + 1)
                                       for i in (0, 1) if n + i == t) for t in range(N1)], LG)]
drest = [sum(-2 * (Z2 - S(2, n)) * (-1) ** (t - n) for n in (t - 1, t) if n >= 0) for t in range(N1)]
y0 = mp.mpf("0.03")
num = mp.diff(lambda b: kb(b, 1 - y0), 1)
ser = sum((mp.mpf(dlogy[n].numerator) / dlogy[n].denominator * mp.log(y0)
           + mp.mpf((drest[n] + 2 * Z2 * ((n == 0))).numerator) / (drest[n] + 2 * Z2 * ((n == 0))).denominator
           - (2 * mp.zeta(2) if n == 0 else 0)) * y0 ** n for n in range(min(N1, 9)))
ok = abs(num - ser) < 1e-10
want_nu = {(0, 0): mul1(X2, drest), (0, 1): mul1(X2, dlogy), (1, 0): none, (1, 1): [-a for a in X2]}
check("nu_0: the same for the derivative of the block (including log v)", ok and pole("nu") == want_nu)

section("5. The complete one-loop correlator (Sections 4.4 and 4.5)")
for name, par in (("11", {"11": 1, "00": 2 * Z2}), ("10", {"10": 1}), ("00", {"00": 1}),
                  ("nu", {"nu": 1, "mu": -1}), ("ext", {"ext": 1})):
    ok = True
    for c in (C1, C2):
        if name == "ext":
            gl, gr = ext_function(c)
        else:
            gl, gr = (add((c, m)) for m in BASE[name])
        ok &= compare(par, gl, gr, c)
    check("G_%s = sum over blocks with the CFT data %s, all twists and spins" %
          (name, {"11": "alpha_11 = 1, alpha_00 = 2 zeta_2", "nu": "nu_0 = -mu_0 = 1",
                  "ext": "gamma_ext = 1"}.get(name, "alpha_%s = 1" % name)), ok)

mp.mp.dps = 30


def box(x1, x2):
    return ((mp.log((1 - x1) / (1 - x2)) * mp.log(x1 * x2) + 2 * (mp.polylog(2, x1) - mp.polylog(2, x2)))
            / (x1 - x2))


def G0(u, v, c):
    return 1 + u * u + u * u / v ** 2 + c * (u + u / v + u * u / v)


def functions(x1, x2, c):
    u, v = x1 * x2, (1 - x1) * (1 - x2)
    lu, lv, ph = mp.log(u), mp.log(v), box(x1, x2)
    return {"11": c * u * (1 + u * u + v * v - 2 * u - 2 * v - 2 * u * v) / v * ph,
            "10": c * u * ((1 + v - 2 * u) * lu + (1 + u - 2 * v) * lv) / v,
            "00": c * u / v * (1 + u + v),
            "nu": -c * u * (u + v + u * v) / v * ph,
            "ext": ((u * u + u * u / v ** 2 + 2 * c * u * u / v) * lu
                    + (c * u - u * u / v ** 2 - c * u / v - c * u * u / v) * lv)}


cc = mp.mpf("0.37")
ok1 = ok2 = True
for x1, x2 in ((mp.mpf("0.21"), mp.mpf("0.64")), (mp.mpc("0.4", "0.3"), mp.mpc("0.4", "-0.3"))):
    u, v = x1 * x2, (1 - x1) * (1 - x2)
    a, b = functions(x1, x2, cc), functions(1 - x1, 1 - x2, cc)
    d = functions(x1 / (x1 - 1), x2 / (x2 - 1), cc)
    for name in a:
        extra = G0(u, v, cc) * (mp.log(u) - mp.log(v)) if name == "ext" else 0
        ok1 &= abs(a[name] - u * u / v ** 2 * b[name] - extra) < 1e-20
        ok2 &= abs(a[name] - d[name]) < 1e-20
check("all five functions satisfy the bootstrap equation at order g", ok1)
check("and G(u,v) = G(u/v, 1/v)", ok2)

# sums over blocks at a point, in ordinary complex arithmetic
KMAX = 44


def kval(b, x):
    """k_b(x) and its derivative in b."""
    t, tot, dt, dtot = 1.0, 0j, 0.0, 0j
    pw = 1 + 0j
    for n in range(130):
        tot += t * pw
        dtot += dt * pw
        if b == 0:
            t, dt = 0.0, 0.5 / (n + 1)
        else:
            q = (b + n) ** 2 / ((2 * b + n) * (n + 1))
            dq = q * (2 / (b + n) - 2 / (2 * b + n))
            t, dt = t * q, dt * q + t * dq
        pw *= x
    import cmath
    return x ** b * tot, x ** b * (dtot + cmath.log(x) * tot)


def block_sum(par, x1, x2, c):
    k1 = [kval(b, x1) for b in range(KMAX + 1)]
    k2 = [kval(b, x2) for b in range(KMAX + 1)]
    z, tot = float(mp.zeta(2)), 0j
    for h in range(1, KMAX + 1):
        for l in range(0, KMAX - h + 1, 2):
            ag, a1 = full_data(par, h, l, c, z)
            (p, dp), (q, dq) = k1[h + l], k2[h - 1]
            (r, dr), (s, ds) = k2[h + l], k1[h - 1]
            tot += float(a1) * (p * q - r * s) + float(ag) * (dp * q + p * dq - dr * s - r * ds) / 2
    return x1 * x2 / (x1 - x2) * tot


def violation(par):
    x1, x2, c = 0.45 + 0.12j, 0.45 - 0.12j, F(37, 100)
    u, v = (x1 * x2).real, ((1 - x1) * (1 - x2)).real
    a, b = block_sum(par, x1, x2, c), block_sum(par, 1 - x1, 1 - x2, c)
    return abs(a / (u * u / v ** 2 * b) - 1), a


va, val = violation({"nu": 1, "mu": -1})
vm, _ = violation({"mu": 1})
vn, _ = violation({"nu": 1})
ref = functions(mp.mpc("0.45", "0.12"), mp.mpc("0.45", "-0.12"), mp.mpf("0.37"))["nu"]
print("        relative violation of crossing: nu_0 = -mu_0: %.1e, mu_0 only: %.1e, nu_0 only: %.1e"
      % (va, vm, vn))
check("the sum over blocks is crossing symmetric for mu_0 = -nu_0 and not for mu_0 or nu_0 alone "
      "(numerically)", va < 1e-7 and abs(val / complex(ref) - 1) < 1e-7 and vm > 1e-3 and vn > 1e-3)

# --- Konishi ----------------------------------------------------------------
KON = {"11": F(-1, 2), "10": F(0), "00": -6 - Z2, "nu": F(3), "mu": F(-3), "ext": F(3)}
ok = all(full_data(KON, 1, l, C1, Z2)[0] == tree(1, l, C1) * (2 * S(1, l) if l else 3)
         for l in range(0, 20, 2))
check("Konishi: <gamma_{2,l}> = 2 S_1(l) for l > 0 and 3 for l = 0; <a^(1)_{2,0}> = -18 c",
      ok and full_data(KON, 1, 0, C1, Z2)[1] == -18 * C1)
c = C1
pre = with_phi(add((-c / 2, add((1, ONE), (4, U), (4, V), (4, mult(U, V)), (1, U2), (1, V2)))))
kon_log = add((1, pre[0]), (3, over_v(add((1, over_v(U)), (1, mult(U, V)), (2 * c, U)))))
kon_reg = add((1, pre[1]), (-6 * c, BASE["00"][1]),
              (3, mult(over_v(add((-1, over_v(U)), (-c, ONE), (-c, U), (c, V))), LV)))
check("the final Konishi correlator is the sum over blocks with these constants",
      compare(KON, kon_log, kon_reg, c))


def konishi_gamma(h, l, c, printed=False):
    a, s, eta, p = S(1, h - 2), S(1, h + l - 1), (-1) ** h, PP(h, l, c)
    last = h + l - 1 if printed else s
    return 6 + 12 * c / p * (s - a) + c * eta / p * (6 - (h == 2) - 2 * a - 2 * last)


def konishi_alpha(h, l, c, z2):
    a, b, a2, s = S(1, h - 2), S(1, 2 * h - 4), S(2, h - 2), S(1, h + l - 1)
    eta, p, d4 = (-1) ** h, PP(h, l, c), F(h == 2)
    return (6 * (-1 + 2 * a - b + s) - F(3 * (2 * h - 3)) / p
            + c / p * (12 * (a - b) + eta * (-4 * a + 2 * b - d4 / 2)) * s
            + 6 * c / p * (-z2 - 2 * a * a + 2 * a * b + a2)
            + c * eta / p * (z2 + 6 * a - 2 * a * a - 6 * b + 2 * a * b + a2 + 4 * d4))


okg = oka = True
okp = False
for h in range(2, 12):
    for l in range(0, 12, 2):
        g = sum(v * gamma_data(n, h, l, c, Z2)[0] for n, v in KON.items())
        a = sum(v * alpha_data(n, h, l, c, Z2) for n, v in KON.items())
        okg &= g == konishi_gamma(h, l, c)
        okp |= g != konishi_gamma(h, l, c, True)
        oka &= a == konishi_alpha(h, l, c, Z2)
check("Konishi CFT data: anomalous dimensions, with S_1(tau_0/2+l-1) in the last term", okg and okp)
check("Konishi CFT data: modified structure constants", oka)

section("6. Half-BPS operators (Section 5)")


def tree_s(t, l, c):
    """<A^(0)_{2t,l}>"""
    return tree(t + 2, l, c) if t > 1 else 2 * c * F(factorial(l + 2) ** 2, factorial(2 * l + 4))


def data_s(t, l, c, z2):
    """(<A0 gamma>, <A1>) from the formulas of the appendix, tau_0 = 2t."""
    s, ds = S(1, t + l + 1), z2 - S(2, t + l + 1)
    dlog = 2 * (S(1, t + l + 1) - S(1, 2 * t + 2 * l + 2))
    if t == 1:
        g, dg, al = 2 * s, 2 * ds, -z2
    else:
        eta, p = (-1) ** t, PP(t + 2, l, c)
        a, b, a2, dp = S(1, t), S(1, 2 * t), S(2, t), F(2 * t + 2 * l + 3)
        dlog += dp / p
        num = (eta + 1) * a + (eta - 1) * s
        g = -2 * c / p * num
        dg = -2 * c / p * (eta - 1) * ds + 2 * c * num * dp / p ** 2
        al = -2 * c / p * (((2 * eta - 1) * a + (1 - eta) * b) * s + (1 + eta) * a * a
                           - (1 + eta) * a * b - F(1 + eta, 2) * a2 + F(1 - eta, 2) * z2)
    a0 = tree_s(t, l, c)
    return a0 * g, a0 * (al + (dg + dlog * g) / 2)


# replace zeta_2 in the data by Z2: the correlator itself contains no zeta_2
ok, first = True, None
for c in (C1, C2):
    ph = with_phi(add((-c / 2, U2)))
    gam, alp, clean = decompose(*ph)
    ok &= clean
    for h, l in gam:
        if h < 3:
            ok &= gam[h, l] == 0 and alp[h, l] == 0
        else:
            ok &= (gam[h, l], alp[h, l]) == data_s(h - 2, l, c, Z2)
    ok &= alp[3, 0] == -c
check("H = -c u Phi/(2v) = sum over superblocks with the printed data for all twists; "
      "a^(1)_{2,0} = -c", ok)
ok = True
for x1, x2 in ((mp.mpf("0.21"), mp.mpf("0.64")), (mp.mpc("0.4", "0.3"), mp.mpc("0.4", "-0.3"))):
    fn = lambda a, b: -cc * a * b / (2 * (1 - a) * (1 - b)) * box(a, b)
    u, v = x1 * x2, (1 - x1) * (1 - x2)
    ok &= abs(fn(x1, x2) - u * u / v ** 2 * fn(1 - x1, 1 - x2)) < 1e-20
    ok &= abs(fn(x1, x2) - fn(x1 / (x1 - 1), x2 / (x2 - 1)) / v ** 2) < 1e-20
check("H satisfies v^2 H(u,v) = u^2 H(v,u) and H(u,v) = H(u/v,1/v)/v^2", ok)
x1, x2 = mp.mpf(10) ** -14, mp.mpf("0.43")
lt = -cc * x1 * (2 * mp.polylog(2, x2) + (mp.log(x1) + mp.log(x2)) * mp.log(1 - x2)) / (2 * (1 - x2))
check("its leading term for x1 -> 0", abs(-cc * x1 * x2 / (2 * (1 - x1) * (1 - x2)) * box(x1, x2) / lt - 1) < 1e-10)

# --- superconformal blocks ---------------------------------------------------


def hyp_reg(alpha, a, cpar, order):
    """[x^-alpha 2F1(a,a;cpar;x)], regular part, as a series."""
    r, t = [F(0)] * (order + 1), F(1)
    for n in range(order + max(alpha, 0) + 1):
        if 0 <= n - alpha <= order:
            r[n - alpha] = t
        t = t * F((a + n) ** 2, (cpar + n) * (n + 1)) if cpar + n else F(0)
    return r


def poly1(a, b, order):
    r = [F(0)] * (order + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x and y and i + j <= order:
                r[i + j] += x * y
    return r


def determinant(m):
    if not m:
        return F(1)
    return sum((-1) ** j * m[0][j] * determinant([r[:j] + r[j + 1:] for r in m[1:]])
               for j in range(len(m)) if m[0][j])


def superblock(gam, lam, y, order):
    """(x1 - x2) F^{gamma,lambda}(x, y) for given y, coefficients of x1^i x2^j.
    Rows 1, 2 of the matrix are multiplied by (x_i - y1)(x_i - y2)."""
    p = gam // 2
    lam = (list(lam) + [0, 0])[:p]
    q = [y[0] * y[1], -y[0] - y[1], F(1)]
    row = [poly1(q, hyp_reg(n - lam[n - 1], lam[n - 1] + 1 - n + p, 2 * lam[n - 1] + 2 - 2 * n + gam, order),
                 order) for n in range(1, p + 1)]
    row += [poly1([-y[1], F(1)], [F(1)], order), poly1([-y[0], F(1)], [F(1)], order)]
    low = []
    for m in range(1, p + 1):
        fy = []
        for yj in y:
            tot, t = F(0), F(1)
            for n in range(p - m + 1):
                tot += t * yj ** n
                if 2 * m - gam + n:
                    t = t * F((m - p + n) ** 2, (2 * m - gam + n) * (n + 1))
            fy.append(yj ** (m - 1) * tot)
        low.append([F(-(m == n - lam[n - 1])) for n in range(1, p + 1)] + fy)
    size = p + 2
    out = [[F(0)] * (order + 1) for _ in range(order + 1)]
    for a in range(size):
        for b in range(size):
            if a != b:
                rest = [c for c in range(size) if c not in (a, b)]
                mi = determinant([[r[c] for c in rest] for r in low])
                sg = (-1) ** (a + b + (1 if a < b else 0) + (p - 1) + 1 + 1)
                w = sg * mi / (y[0] - y[1])
                if w:
                    for i in range(order + 1):
                        for j in range(order + 1):
                            out[i][j] += w * row[a][i] * row[b][j]
    return out


def long_block(tau, l, y, order):
    """(x1 - x2) prod(x_i - y_j)/(x1 x2)^4 G_{tau+4,l}"""
    h = tau // 2 + 2

    def k(b):               # x^-3 k_b(x) (x - y1)(x - y2)
        return poly1([y[0] * y[1], -y[0] - y[1], F(1)], [F(0)] * (b - 3) + block1d(b)[b:], order) \
            if b >= 3 else None
    a, b = k(h + l), None
    # k_{h-1} with h - 1 >= 3 for tau >= 4; for tau = 2, h - 1 = 2: handled by the caller
    b = k(h - 1)
    return [[a[i] * b[j] - a[j] * b[i] for j in range(order + 1)] for i in range(order + 1)]


Q = 7
YS = [(F(3, 7), F(-5, 4)), (F(9, 5), F(2, 11)), (F(-7, 3), F(8, 3))]
ok = all(superblock(4, (t + l, t), y, Q) == long_block(2 * t, l, y, Q)
         for t in (2, 3, 4) for l in (0, 1, 2) for y in YS)
check("determinant formula for long multiplets = prod(x_i - y_j) G_{tau+4,l}/(x1 x2)^4", ok)
ok = True
for l in (0, 1, 2, 3):
    for y in YS:
        # both sides multiplied by x1 x2 (x1 - x2)
        a, b = superblock(2, (l + 2,), y, Q), superblock(4, (l + 1, 1), y, Q)
        q = [y[0] * y[1], -y[0] - y[1], F(1)]
        kk = lambda n: poly1(q, [F(0)] * (n - 2) + block1d(n)[n:], Q)
        r, s = kk(3 + l), kk(2)
        for i in range(Q + 1):
            for j in range(Q + 1):
                left = y[0] * y[1] * a[i][j] + (b[i - 1][j - 1] if i and j else 0)
                ok &= left == r[i] * s[j] - r[j] * s[i]
check("recombination of two quarter-BPS multiplets into the twist-two long multiplet", ok)


def solve(columns, target):
    """Exact solution of sum x_c column_c = target, None if there is none or
    if it is not unique."""
    rows = [list(r) + [t] for r, t in zip(zip(*columns), target)]
    n, piv = len(columns), 0
    for c in range(n):
        p = next((i for i in range(piv, len(rows)) if rows[i][c]), None)
        if p is None:
            return None
        rows[piv], rows[p] = rows[p], rows[piv]
        inv = 1 / rows[piv][c]
        rows[piv] = [x * inv for x in rows[piv]]
        for i in range(len(rows)):
            if i != piv and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f * z if z else x for x, z in zip(rows[i], rows[piv])]
        piv += 1
    if any(r[n] for r in rows[piv:]):
        return None
    return [rows[i][n] for i in range(n)]


def flat(ms):
    return [m[i][j] for m in ms for i in range(Q + 1) for j in range(i)]


def born(fn):
    """(x1 - x2) (sum of a_n T^n), T = (1-y1)(1-y2)/v"""
    out = []
    for y in YS:
        t = (1 - y[0]) * (1 - y[1])
        g = [[sum(a * t ** n * comb(i + n - 1, i) * comb(j + n - 1, j) if n else a * (i == j == 0)
                  for n, a in enumerate(fn)) for j in range(Q + 1)] for i in range(Q + 1)]
        out.append([[(g[i - 1][j] if i else 0) - (g[i][j - 1] if j else 0) for j in range(Q + 1)]
                    for i in range(Q + 1)])
    return flat(out)


c = C1
lams = [(n,) for n in range(Q + 2)]
sol = solve([flat([superblock(2, la, y, Q) for y in YS]) for la in lams], born([c, c]))
ok = sol is not None and all(sol[l + 2] == (tree_s(1, l, c) if l % 2 == 0 else 0) for l in range(Q))
check("Born level, part with one power of u/(y1 y2): <A^(0)_{2,l}> for l <= %d" % (Q - 1), ok)
lams = [(a, b) for a in range(Q + 2) for b in range(a + 1)]
sol = solve([flat([superblock(4, la, y, Q) for y in YS]) for la in lams], born([1, c, 1]))
ok = sol is not None and all(x == (tree_s(b, a - b, c) if (a - b) % 2 == 0 else 0)
                             for (a, b), x in zip(lams, sol) if b >= 2)
check("Born level, part with (u/(y1 y2))^2: <A^(0)_{tau_0,l}> for all long multiplets with "
      "l + tau_0/2 <= %d" % (Q + 1), ok)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
