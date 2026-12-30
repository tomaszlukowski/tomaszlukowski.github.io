# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:1012.3725
M. de Leeuw, T. Lukowski, "Twist operators in N=4 beta-deformed theory"

Requires Python 3.8+ and mpmath (pip install mpmath).

    python check_1012.3725.py        # next-to-leading wrapping correction for all M of the table, 2..20
    python check_1012.3725.py 8      # the same up to M = 8 (faster)

Notation follows the paper: g^2 = lambda/(4 pi^2), twist J = 2 or 3, M even.
Rapidities are normalised so that the one-loop Bethe equations contain u +- i.
All quantities are kept as series in g^2 to three orders (class Series).
"""
import cmath
import math
import sys
import time
from fractions import Fraction
from mpmath import mp, mpf, polyroots, rf, factorial, zeta, psi, euler, matrix, lu_solve

START = time.time()
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else (20 if len(sys.argv) == 1 else 0)
if NMAX < 2 or NMAX > 20 or NMAX % 2:
    sys.exit("The argument is the largest M for the next-to-leading order: an even number from 2 to 20.")
mp.dps = 40
Z3, Z5, Z7, GAMMA = (float(x) for x in (zeta(3), zeta(5), zeta(7), euler))
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def report(name, ok, detail=""):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print(("  PASS  " if ok else "  FAIL  ") + name, flush=True)
    if detail:
        print("          " + detail)


def S(a, n):
    """Harmonic sum S_a(n), exact."""
    a = a if isinstance(a, tuple) else (a,)
    total = Fraction(0)
    for j in range(1, n + 1):
        term = Fraction((-1) ** j if a[0] < 0 else 1, j ** abs(a[0]))
        total += term * (S_table(a[1:], j) if len(a) > 1 else 1)
    return total


CACHE = {}


def S_table(a, n):
    if (a, n) not in CACHE:
        CACHE[a, n] = S(a, n)
    return CACHE[a, n]


# =====================================================================
# Formulas of the paper

def final_twist2(M):
    """E_LO / (g^6 sin^2 2 pi beta): Section 1 and the final result of Section 4.1"""
    return S(1, M) * (S(2, M - 1) - S(-2, M - 1) - S(-2, M + 1) - S(2, M + 1)) / (M * (M + 1))


def general_twist2(M, A, B):
    """The same with two free constants. The paper has the prefactor 2 S_1 instead of -S_1."""
    return -S(1, M) / (M * (M + 1)) * ((A + B + 2) * S(-2, M) - (A - B) * S(2, M) - A * S(-2, M - 1)
                                       + A * S(2, M - 1) - B * S(-2, M + 1) - B * S(2, M + 1))


def final_twist3(M):
    """E_LO / (g^8 sin^2 3 pi beta): Sections 1 and 4.2"""
    n = M // 2
    return float(S(1, n)) / (M + 1) * (2.5 * Z5 - float(S(2, n)) * Z3 + float(S(5, n)) / 4 - float(S((2, 3), n)) / 2)


def three_loops_twist3(M):
    """gamma_2, gamma_4, gamma_6 printed in Section 2.1; these are the twist-3 values if all sums have argument M/2"""
    s = lambda *a: S(a, M // 2)
    return [2 * s(1), -(s(1) * s(2) + s(3) / 2),
            s(1) * s(2) ** 2 / 2 + s(3) * s(2) * 3 / 4 + s(1) * s(4) / 4 + s(5) * 5 / 8 - s(2, 3) / 2
            + s(1) * s(3, 1) + s(4, 1) / 2 - s(3, 1, 1)]


def three_loops_twist2(M):
    """The twist-2 values, hep-th/0404092"""
    s = lambda *a: S(a, M)
    return [2 * s(1), -(s(3) + s(-3) - 2 * s(-2, 1) + 2 * s(1) * (s(2) + s(-2))),
            -(2 * s(-3) * s(2) - s(5) - 2 * s(-2) * s(3) - 3 * s(-5) + 24 * s(-2, 1, 1, 1)
              + 6 * (s(-4, 1) + s(-3, 2) + s(-2, 3)) - 12 * (s(-3, 1, 1) + s(-2, 1, 2) + s(-2, 2, 1))
              - (s(2) + 2 * s(1) ** 2) * (3 * s(-3) + s(3) - 2 * s(-2, 1))
              - s(1) * (8 * s(-4) + s(-2) ** 2 + 4 * s(2) * s(-2) + 2 * s(2) ** 2 + 3 * s(4) - 12 * s(-3, 1)
                        - 10 * s(-2, 2) + 16 * s(-2, 1, 1)))]


# E_NLO^(beta) / g^8 = a zeta(3) - b
TABLE = {M: (Fraction(a), Fraction(b)) for M, a, b in (
    (2, "3/2", "87/32"), (4, "125/144", "634475/497664"), (6, "343/600", "195848051/259200000"),
    (8, "579121/1411200", "849922576886413/1672847769600000"),
    (10, "4952651/15876000", "187527445351389407/508127510016000000"),
    (12, "569200957/2305195200", "27728787085943160324263/98201332338704179200000"),
    (14, "1372958223289/6817614804000", "143089155610576965157748149667/638075677540603589134848000000"),
    (16, "349224691793/2077749273600", "284957306041515539714929299089/1555689270956138274462105600000"),
    (18, "10723982580979/75058692508800",
     "42226000076368077644613444015013001/276107037648996202745367733862400000"),
    (20, "623512460093645/5057955092526336",
     "16584475828775376357486983395513628316781/127618093832253145076032429417138225152000"))}


# =====================================================================
# Bethe roots

def baxter(M, J):
    """Coefficients of the Baxter polynomial: in y = -i u for J = 2, in u^2 for J = 3."""
    total, product = [Fraction(0)] * (M + 1), [Fraction(1)]
    n = M if J == 2 else M // 2
    for k in range(n + 1):
        c = Fraction(int(rf(-n, k) * rf(n + 1, k)), int(factorial(k)) ** (3 if J == 2 else 4))
        for i, x in enumerate(product):
            total[i] += c * x
        new = [Fraction(0)] * (len(product) + 1)
        for i, x in enumerate(product):
            if J == 2:                              # (1 - i u)/2 + k
                new[i] += x * (Fraction(1, 2) + k)
                new[i + 1] += x / 2
            else:                                   # ((1 - i u)/2 + k)((1 + i u)/2 + k)
                new[i] += x * (Fraction(1, 2) + k) ** 2
                new[i + 1] += x / 4
        product = new
    return total[:n + 1]


def P(M, J, u):
    y = -1j * u if J == 2 else u * u
    out = 0
    for c in reversed(BAXTER[M, J]):
        out = out * y + float(c)
    return out


def one_loop_roots(M, J):
    coeffs = [mpf(c.numerator) / c.denominator for c in reversed(BAXTER[M, J])]
    r = polyroots(coeffs, maxsteps=500, extraprec=400)
    if J == 2:
        return sorted(mp.re(1j * y) for y in r)
    r = [mp.sqrt(mp.re(x)) for x in r]
    return sorted(r + [-x for x in r])


class Series:
    """c_0 + c_1 g^2 + c_2 g^4"""
    __slots__ = ("c",)

    def __init__(self, a, b=0, c=0):
        self.c = (a, b, c)

    def __add__(self, o):
        a = self.c
        if isinstance(o, Series):
            return Series(a[0] + o.c[0], a[1] + o.c[1], a[2] + o.c[2])
        return Series(a[0] + o, a[1], a[2])

    __radd__ = __add__

    def __neg__(self):
        return Series(-self.c[0], -self.c[1], -self.c[2])

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, o):
        a = self.c
        if isinstance(o, Series):
            b = o.c
            return Series(a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[0] * b[2] + a[1] * b[1] + a[2] * b[0])
        return Series(a[0] * o, a[1] * o, a[2] * o)

    __rmul__ = __mul__

    def inverse(self):
        a, b, c = self.c
        r = 1 / a
        s = -b * r * r
        return Series(r, s, -(b * s + c * r) * r)

    def __truediv__(self, o):
        return self * o.inverse() if isinstance(o, Series) else self * (1 / o)

    def shift(self, n=1):
        """multiply by g^(2n)"""
        return Series(0, *self.c[:2]) if n == 1 else Series(0, 0, self.c[0])

    def sqrt(self):
        r = cmath.sqrt(self.c[0])
        s = self.c[1] / (2 * r)
        return Series(r, s, (self.c[2] - s * s) / (2 * r))


def big_x(w):
    """Solution of X + g^2/X = w with X ~ w (X = g x)."""
    r = w.inverse()
    return w - r.shift() - (r * r * r).shift(2)


def jacobian(u, J):
    """d log(Bethe equation k)/d u_l at one loop"""
    M = len(u)
    A = matrix(M, M)
    for k in range(M):
        A[k, k] = J * (1 / (u[k] + 1j) - 1 / (u[k] - 1j))
        for l in range(M):
            if l != k:
                t = 1 / (u[k] - u[l] + 2j) - 1 / (u[k] - u[l] - 2j)
                A[k, k] += t
                A[k, l] = -t
    return A


class State:
    def __init__(self, M, J, orders=2):
        self.M, self.J = M, J
        u = one_loop_roots(M, J)
        A = jacobian(u, J)
        u = [[r, mpf(0), mpf(0)] for r in u]
        for order in range(1, orders + 1):
            delta = lu_solve(A, matrix([-r.c[order] for r in self.bethe([Series(*r) for r in u])]))
            for k in range(M):
                u[k][order] = mp.re(delta[k])
        self.exact = [Series(*r) for r in u]
        self.u = [Series(*(float(x) for x in r)) for r in u]
        self.u0 = [r.c[0] for r in self.u]
        self.xp, self.xm = [big_x(r + 1j) for r in self.u], [big_x(r + (-1j)) for r in self.u]
        self.phase = [(m / p).sqrt() for p, m in zip(self.xp, self.xm)]
        # energy shift: Delta E = sum_k c_k int dq/(2 pi) Y d/dq log(...), the inverse of the Jacobian
        # contracted with d E / d u = -4 u/(1+u^2)^2
        c = lu_solve(A.T, matrix([-4 * r / (1 + r * r) ** 2 for r in [x.c[0] for x in self.exact]]))
        self.weight = [complex(x) for x in c]

    def bethe(self, u):
        """Asymptotic Bethe equations without the dressing phase (which starts at g^6): LHS/RHS - 1."""
        xp, xm = [big_x(r + mp.mpc(0, 1)) for r in u], [big_x(r - mp.mpc(0, 1)) for r in u]
        out = []
        for k in range(self.M):
            r = Series(mpf(1))
            for _ in range(self.J):
                r = r * xp[k] / xm[k]
            for j in range(self.M):
                if j != k:
                    r = r * (xp[k] - xm[j]) / (xm[k] - xp[j])
                    r = r * (1 - (xm[k] * xp[j]).inverse().shift()) / (1 - (xp[k] * xm[j]).inverse().shift())
            out.append(r - 1)
        return out

    def energy(self):
        """sum_k (sqrt(1 + 4 g^2 sin^2(p_k/2)) - 1), orders g^2, g^4, g^6"""
        total = Series(mpf(0))
        for r in self.exact:
            total = total + (big_x(r + mp.mpc(0, 1)).inverse() - big_x(r - mp.mpc(0, 1)).inverse()) * mp.mpc(0, 1)
        return [mp.re(x) for x in total.c]


# =====================================================================
# Transfer matrix (Section 3.1 and Appendix A), Y-function and scalar factor

def rapidity(q, Q):
    """Mirror rapidity for mirror momentum q; the paper's v is this function; Section 5 gives dq/dv."""
    n = q * q + Q * Q
    return Series(q, 2 * q / n, -2 * q / n ** 2)


def transfer(state, Q, vs):
    """Bosonic and fermionic parts: T(alpha) = B - 2 cos(alpha) F. vs: rapidity seen by each particle."""
    last, fermi, plus, minus = Series(1), [Series(1)] * Q, [Series(1)] * Q, [Series(1)] * Q
    for v, u, p, m, s in zip(vs, state.u, state.xp, state.xm, state.phase):
        a = big_x(v + 1j * Q).inverse()             # x^+ = g a
        b = big_x(v + (-1j * Q))                    # x^- = b/g
        d1 = (m - a.shift()).inverse()
        d2 = (a * p - 1).inverse()
        d = a * d1 * d2
        last = last * ((b - m) * (Series(0, 1) - b * p) * d / b)
        f = (p - a.shift()) * d1 * s
        k0 = (v - u + 1j * (Q - 1)).inverse()
        fermi = [t * f * (1 - k0 * (2j * k)) for k, t in enumerate(fermi)]
        c0 = 1 - (m * a - 1) * (a.shift() - p) * d1 * d2
        c1, e = d * (m + p) * 2j, -1 * d * (m - p)
        for k in range(1, Q):
            w = v + (-1j * (2 * k - Q))
            r = w.inverse()
            w = w - (2 * r).shift() - (2 * r * r * r).shift(2)         # sqrt(w^2 - 4 g^2)
            x, y = c0 + c1 * k, e * w
            plus[k] = plus[k] * ((x + y) * 0.5)
            minus[k] = minus[k] * ((x - y) * 0.5)
    F, B = Series(0), last + 1
    for f in fermi:
        F = F + f
    for k in range(1, Q):
        B = B + plus[k] + minus[k]
    return B, F


def digamma(z):
    r = 0
    while z.real < 12:
        r -= 1 / z
        z += 1
    y = 1 / (z * z)
    return r + cmath.log(z) - 0.5 / z - y * (1 / 12 - y * (1 / 120 - y * (1 / 252 - y * (1 / 240 - y / 132))))


def scalar(state, Q, q):
    """exp(-J E) prod S_sl(2)(q, u_i) = g^(2J) (c_0 + c_1 g^2), with the dressing factor."""
    n, out = q * q + Q * Q, Series(1)
    dlog = 0
    for u in state.u:
        v = q - u
        out = out * (u + 1j) * (u + 1j) * (v - 1j * (Q - 1))
        out = out / (v - 1j * (Q + 1)) / (v + 1j * (Q + 1)) / (v + 1j * (Q - 1))
        dlog -= 2 / (q + 1j * (Q + 1) - u.c[0]) + 2 / (q - 1j * (Q + 1) - u.c[0])
    s1 = sum(1 / (1 + u * u) for u in state.u0)
    s2 = sum(((u - 1j) ** -2).real for u in state.u0)
    first = q / n * dlog - 8 * Q * s1 / n - 2 * s2
    first -= 2 * s1 * (2 * GAMMA + digamma((Q - 1j * q) / 2) + digamma((Q + 1j * q) / 2))
    return out * Series(n ** -state.J, (first - 2 * state.J / n) * n ** -state.J)


def y_function(state, Q, q, cos=None):
    """T_l T_r (scalar) / g^(2J). cos = cos(alpha); without it the coefficient of sin^2(alpha/2) is returned."""
    B, F = transfer(state, Q, [-rapidity(q, Q)] * state.M)
    left = B - 2 * F
    return scalar(state, Q, q) * left * (4 * F if cos is None else B - 2 * cos * F)


def contributions(state, Q, q):
    """LO, NLO without and with the shift of the Bethe roots, beta-dependent part;
    the same for the undeformed theory (one order higher)."""
    v = rapidity(q, Q)
    B, F = transfer(state, Q, [-v] * state.M)
    left, pre = B - 2 * F, scalar(state, Q, q)
    y, t = (pre * left * (4 * F)).c, left.c
    y0 = pre.c[0] * t[1] ** 2
    y1 = pre.c[1] * t[1] ** 2 + 2 * pre.c[0] * t[1] * t[2]
    # sum_k c_k d/dq of the k-th factor only: move the rapidity seen by particle k by h c_k
    h = 1e-4 * max(1, abs(q))
    parts = []
    for sign in (1, -1):
        parts.append(transfer(state, Q, [-(v + sign * h * c) for c in state.weight]))
    dT = ((parts[0][0] - 2 * parts[0][1]) - (parts[1][0] - 2 * parts[1][1])).c[1] / (2 * h)
    dF = (parts[0][1] - parts[1][1]).c[0] / (2 * h)
    dlog = 0
    for u, c in zip(state.u0, state.weight):
        w = lambda a: 1 / (q + u + 1j * a)
        dlog += c * (w(1 - Q) - w(-1 - Q) - w(Q - 1) - w(Q + 1))
    dT, dF = dT / t[1], dF / F.c[0]
    return [z.real for z in (y[1], y[2], y[1] * (dlog + dT + dF) * 1j, y0, y1, y0 * (dlog + 2 * dT) * 1j)]


def integrate(f, Q, h, top=7.0):
    """-int dq/(2 pi) f(q) for even f; q = Q sinh(t), midpoint rule."""
    total = None
    for j in range(int(top / h)):
        t = (j + 0.5) * h
        w = -h * Q * math.cosh(t) / math.pi
        values = f(Q * math.sinh(t))
        total = [w * x for x in values] if total is None else [s + w * x for s, x in zip(total, values)]
    return total


def sum_over_q(f, count, last=20, h=0.16, K=8):
    """Sum over bound states; the remainder is a series in 1/Q."""
    total, partial = [0.0] * count, []
    for Q in range(1, last + 1):
        total = [a + b for a, b in zip(total, integrate(lambda q: f(Q, q), Q, h))]
        partial.append(total)
    N = last - K
    c = [(-1) ** (k + K) * (N + k) ** K / (math.factorial(k) * math.factorial(K - k)) for k in range(K + 1)]
    return [sum(x * partial[N + k - 1][i] for k, x in enumerate(c)) for i in range(count)]


def near(a, b, tol):
    return abs(a - b) <= tol * abs(b)


# =====================================================================
BAXTER = {(M, J): baxter(M, J) for J in (2, 3) for M in range(2, 21, 2)}
STATES = {(M, 2): State(M, 2) for M in range(2, max(NMAX, 10) + 1, 2)}
STATES.update({(M, 3): State(M, 3) for M in range(2, 11, 2)})

section("1. Asymptotic Bethe equations")
for J, formula, text in ((2, three_loops_twist2, "the known twist-2 formula"),
                         (3, three_loops_twist3, "formula of Section 2.1 with argument M/2")):
    states = [(M, s) for (M, j), s in STATES.items() if j == J]
    worst = max(abs(r.c[0]) for M, s in states for r in s.bethe([Series(r.c[0]) for r in s.exact]))
    report(f"twist {J}: zeros of the Baxter polynomial solve the one-loop Bethe equations", worst < 1e-25,
           f"M = 2..{states[-1][0]}, largest deviation {mp.nstr(worst, 2)}")
    worst = max(abs(a - mpf(b.numerator) / b.denominator)
                for M, s in states for a, b in zip(s.energy(), formula(M)))
    report(f"twist {J}: anomalous dimension through three loops = {text}", worst < 1e-25,
           f"largest deviation {mp.nstr(worst, 2)}")

section("2. Twisted transfer matrix and Y-functions (Section 3)")
POINTS = [(1, 0.37), (1, 2.3), (2, 0.8), (3, -1.9), (4, 0.6), (6, 3.1)]


def printed_y(M, J, Q, v):
    """The formulas of Section 3 without g^(2J) sin^2(J pi beta), corrected as described on the
    page: arguments of P without the factor 1/2, overall factor 2."""
    p = lambda s: P(M, J, v + 1j * s)
    T = sum((1 / (2 * k - Q - 1j * v) - 1 / (2 * (k + 1) - Q - 1j * v)) * p(2 * k - Q + 1) for k in range(Q))
    Tt = 4 * sum(p(-(2 * k - Q + 1)) for k in range(Q))
    R = p(-Q - 1) * p(1 - Q) * p(Q - 1) * p(Q + 1)
    return 2 * T * Tt / R * float(S(1, M if J == 2 else M // 2)) / (v * v + Q * Q) ** J


worst = largest = 0
for (M, J), s in STATES.items():
    for Q, q in POINTS:
        B, F = transfer(s, Q, [-rapidity(q, Q)] * M)
        size = abs(B.c[0]) + 2 * abs(F.c[0])
        largest = max(largest, abs((B - 2 * F).c[0]) / size)
report("the untwisted transfer matrix vanishes at order g^0 (wrapping is delayed by one loop)", largest < 1e-9,
       f"largest relative remainder {largest:.1e}")
for J in (2, 3):
    worst = max(abs(y_function(s, Q, q).c[1] / printed_y(M, J, Q, q) - 1)
                for (M, j), s in STATES.items() if j == J and M <= 10 for Q, q in POINTS)
    report(f"twist {J}: Y_Q in terms of the Baxter polynomial = product of transfer matrices and scalar factor",
           worst < 1e-7, f"M = 2..10, six points (Q, v), largest relative deviation {worst:.1e}")
worst = 0
for (M, J), s in STATES.items():
    for beta in (0.11, 0.31, 1 / J, 0.77):
        sin2 = math.sin(J * math.pi * beta) ** 2
        for Q, q in POINTS[:4]:
            full = y_function(s, Q, q, math.cos(2 * math.pi * J * beta)).c
            zero, part = y_function(s, Q, q, 1.0).c, y_function(s, Q, q).c
            worst = max(worst, max(abs(full[i] - zero[i] - sin2 * part[i]) / abs(part[i]) for i in (1, 2)),
                        abs(zero[1] / part[1]))
report("Y_Q(beta) = Y_Q(0) + sin^2(J pi beta) Y_Q^(beta), and Y_Q(0) starts one order later", worst < 1e-7,
       f"beta = 0.11, 0.31, 1/J, 0.77, largest relative deviation {worst:.1e}")
worst = 0
for M in (2, 4, 6):
    s = State(M, 2, 0)                                      # one-loop roots
    for Q, v in POINTS:
        F = transfer(s, Q, [Series(v)] * M)[1].c
        worst = max(worst, abs(F[1] / F[0] / (2 * float(S(1, M)) / (Q - 1j * v)) - 1))
report("next order of the twisted transfer matrix: T^NLO = 2 g^2 S_1/(Q - iv) T^LO + T^LO(alpha = 0)", worst < 1e-9,
       f"largest relative deviation {worst:.1e}")

section("3. Leading wrapping correction (Section 4)")
report("twist 2: final formula = -2 S_1 S_-2/(M(M+1)) = form with free constants A, B for even M",
       all(final_twist2(M) == -2 * S(1, M) * S(-2, M) / (M * (M + 1)) == general_twist2(M, A, B)
           for M in range(2, 91, 2) for A, B in ((0, 0), (1, 0), (0, 1), (-1, -1), (3, -7))),
       "exact for M = 2..90 and five choices of (A, B)")
for J, formula in ((2, lambda M: float(final_twist2(M))), (3, final_twist3)):
    for M in range(2, 11, 2):
        s = STATES[M, J]
        value = sum_over_q(lambda Q, q: [y_function(s, Q, q).c[1].real], 1)[0]
        report(f"twist {J}, M = {M}: Luscher integral = final formula", near(value, formula(M), 3e-8),
               f"{value:.10f}   {formula(M):.10f}")

section("4. Properties of the leading correction")
S1 = lambda z: psi(0, z + 1) + euler
SA = lambda a, z: zeta(a) - (-1) ** a * psi(a - 1, z + 1) / factorial(a - 1)
SM2 = lambda z: -zeta(2) / 2 + (psi(1, (z + 1) / 2) - psi(1, (z + 2) / 2)) / 4      # S_-2 from even arguments


def S23(z):
    """S_{2,3}(z) = S_{2,3}(infinity) - sum_j S_3(z+j)/(z+j)^2"""
    N = 30
    f = lambda x: SA(3, x) / x ** 2
    tail = mp.fsum(f(z + j) for j in range(1, N)) + mp.sumem(lambda j: f(z + j), [N, mp.inf], tol=mpf(10) ** -14)
    return zeta(5) * 11 / 2 - 2 * zeta(2) * zeta(3) - tail


def twist2(z):
    return -2 * S1(z) * SM2(z) / (z * (z + 1))


def twist3(z):                                              # z = M/2
    return S1(z) / (2 * z + 1) * (zeta(5) * 5 / 2 - SA(2, z) * zeta(3) + SA(5, z) / 4 - S23(z) / 2)


mp.dps = 25
ok = near(twist2(mpf(8)), float(final_twist2(8)), 1e-12) and near(twist3(mpf(4)), final_twist3(8), 1e-12)
report("the continuations in M used below reproduce the values at even M", ok)
# K -> -K is z -> -1-z, that is complex conjugation on z = -1/2 + iy; K^2 = z(z+1).
# S_1 - log(K^2)/2 must be even, and so must the coefficient of S_1 in the corrections.
odd = {"S_1": lambda z: S1(z) - mp.log(-z * (z + 1)) / 2 - mp.mpc(0, mp.pi / 2) * mp.sign(mp.im(z)),
       "twist 2": lambda z: twist2(z) / S1(z), "twist 3": lambda z: twist3(z) / S1(z)}
odd = {k: [abs(mp.im(f(mp.mpc(-0.5, y))) / f(mp.mpc(-0.5, y))) for y in (6, 9)] for k, f in odd.items()}
for J in (2, 3):
    worst = [max(a, b) for a, b in zip(odd["S_1"], odd[f"twist {J}"])]
    report(f"twist {J}: reciprocity, only even powers of 1/K in the expansion at large M",
           worst[0] < 1e-6 and worst[1] < 1e-10,
           "odd part (exponentially small): " + ", ".join(mp.nstr(x, 2) for x in worst))
M = mpf(10) ** 8
report("large M: (pi^2/6) log M/M^2 (twist 2) and 3 zeta(3) log M/M^2 (twist 3), no change of the cusp dimension",
       near(twist2(M) * M ** 2 / (mp.log(M) + euler), zeta(2), 1e-7)
       and near(twist3(M / 2) * M ** 2 / (mp.log(M / 2) + euler), 3 * zeta(3), 1e-6))
mp.dps = 40

section(f"5. Next-to-leading order (Section 5), M = 2..{NMAX}")
report("zeta(3) part of the table = 4 S_1^2/(M(M+1))",
       all(TABLE[M][0] == 4 * S(1, M) ** 2 / (M * (M + 1)) for M in TABLE), "exact for M = 2..20")
for M in range(2, NMAX + 1, 2):
    s = STATES[M, 2]
    v = sum_over_q(lambda Q, q: contributions(s, Q, q), 6)
    if M == 2:
        known = (324 + 864 * Z3 - 1440 * Z5) / 256
        report("undeformed theory, M = 2: four-loop wrapping correction", near(v[3], known, 1e-7),
               f"{v[3] * 256:.6f}   324 + 864 z3 - 1440 z5 = {known * 256:.6f}   (g^2 = lambda/16 pi^2)")
        known = (-11340 + 2592 * Z3 - 5184 * Z3 ** 2 - 11520 * Z5 + 30240 * Z7) / 1024
        report("undeformed theory, M = 2: five-loop wrapping correction", near(v[4] + v[5], known, 1e-6),
               f"{(v[4] + v[5]) * 1024:.4f}   known value {known * 1024:.4f}")
    a, b = TABLE[M]
    report(f"M = {M}: next-to-leading wrapping correction = table", near(v[1] + v[2], float(a) * Z3 - float(b), 2e-6),
           f"{v[1] + v[2]:.8f}   {float(a) * Z3 - float(b):.8f}")

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - START:.0f} s)")
sys.exit(failed > 0)
