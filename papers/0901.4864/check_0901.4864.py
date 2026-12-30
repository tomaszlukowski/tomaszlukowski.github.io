# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:0901.4864
M. Beccaria, V. Forini, T. Lukowski, S. Zieme, "Twist-three at five loops, Bethe Ansatz and wrapping"

Requires Python 3.8+ and mpmath (pip install mpmath).

    python check_0901.4864.py          # Bethe equations for M = 2, 4, ..., 24
    python check_0901.4864.py 40       # up to M = 40 (slower)

Notation follows the paper: g^2 = g_YM^2 N/(16 pi^2), all harmonic sums have
argument m = M/2, and L = log(m) + gamma_E in the large-M expansions.
"""
import sys
import time
from fractions import Fraction
from mpmath import mp, mpf, mpc, zeta, pi, log, euler, bernoulli, factorial, polyroots, quad, inf

START = time.time()
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 24
if MMAX < 4 or MMAX % 2:
    sys.exit("The largest M must be even and at least 4.")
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


# =====================================================================
# Formulas of the paper.  "c:abc" means c * S_{a,b,c}(M/2).
ABA10 = """
136:9 368:18 2832:27 4272:36 848:45 -3024:54 -2736:63 -1168:72 -496:81 -5376:117 -12352:126
-8832:135 1600:144 3968:153 -64:162 -1344:171 -12352:216 -13760:225 -2112:234 4288:243 -960:252
-5440:261 -9088:315 -2432:324 5120:333 2688:342 -4160:351 1280:414 5824:423 6400:432 2112:441
5120:513 6208:522 5312:531 3904:612 3904:621 1728:711 21504:1116 22784:1125 5632:1134 -1280:1143
6912:1152 11520:1161 22784:1215 9088:1224 -1024:1233 6784:1242 17152:1251 5504:1314 -3456:1323
-1536:1332 7680:1341 -4480:1413 -6272:1422 -3584:1431 -3840:1512 -3840:1521 768:1611 22784:2115
9088:2124 -1024:2133 6784:2142 17152:2151 9088:2214 -2688:2223 640:2232 13440:2241 -3456:2313
-7040:2322 -768:2331 -4480:2412 -4480:2421 2816:2511 6272:3114 -2944:3123 -1536:3132 7936:3141
-2944:3213 -7296:3222 -768:3231 -6656:3312 -6656:3321 -1024:3411 -3968:4113 -6528:4122 -3584:4131
-6528:4212 -6528:4221 -4864:4311 -5376:5112 -5376:5121 -5376:5211 -4608:6111 -32768:11115
-10240:11124 -3072:11133 -17920:11142 -30720:11151 -10240:11214 -8704:11232 -24064:11241 1024:11313
2560:11322 -4096:11331 -512:11412 -512:11421 -10240:11511 -10240:12114 -8704:12132 -24064:12141
3072:12222 -6656:12231 512:12312 512:12321 -10752:12411 1024:13113 3072:13122 -3584:13131 3072:13212
3072:13221 -2560:13311 3072:14112 3072:14121 3072:14211 3072:15111 -10240:21114 -8704:21132
-24064:21141 3072:21222 -6656:21231 512:21312 512:21321 -10752:21411 3072:22122 -6656:22131
3072:22212 3072:22221 -5632:22311 3072:23112 3072:23121 3072:23211 3072:24111 3072:31122 -4096:31131
3072:31212 3072:31221 -2560:31311 3072:32112 3072:32121 3072:32211 4608:33111 3072:41112 3072:41121
3072:41211 3072:42111 3072:51111 16384:111132 32768:111141 8192:111231 4096:111312 4096:111321
20480:111411 8192:112131 12288:112311 8192:121131 12288:121311 8192:211131 12288:211311
-16384:1111311"""
ABA10_Z3 = """
896:6 -2304:15 -1792:24 -768:33 -1792:42 -2304:51 2560:114 512:123 1536:132 3584:141 512:213
1536:231 512:312 512:321 2560:411 -2048:1131 -2048:1311"""
G8 = """
8:7 112:16 240:25 -80:34 -464:43 -336:52 -80:61 -640:115 -512:124 384:133 512:142 -512:214 320:223
640:232 64:241 384:313 704:322 384:331 576:412 576:421 384:511 1280:1114 -256:1132 512:1141
-384:1222 256:1231 -384:1312 -384:1321 -384:1411 -384:2122 256:2131 -384:2212 -384:2221 -384:2311
-384:3112 -384:3121 -384:3211 -384:4111 -1024:11131"""


def parse(text):
    out = {}
    for item in text.split():
        c, idx = item.split(":")
        out[tuple(int(d) for d in idx)] = int(c)
    return out


ABA10, ABA10_Z3, G8 = parse(ABA10), parse(ABA10_Z3), parse(G8)
ABA10_Z5 = {(1, 3): 1280, (3, 1): 1280, (4,): -1280}


def combination(terms, S):
    total = S(1) * 0
    for idx, c in terms.items():
        total = total + S(*idx) * c
    return total


def gamma2(S):
    return S(1) * 8


def gamma4(S):
    return S(1) * S(2) * -16 - S(3) * 8


def gamma6(S):
    return (S(1) * S(2) * S(2) * 32 + S(3) * S(2) * 48 + S(1) * S(4) * 16 + S(5) * 40 - S(2, 3) * 32
            + S(1) * S(3, 1) * 64 + S(4, 1) * 32 - S(3, 1, 1) * 64)


def gamma8(S, z3):
    return combination(G8, S) - S(1) * S(3) * (128 * z3)


def gamma10_aba(S, z3, z5):
    return combination(ABA10, S) + combination(ABA10_Z3, S) * z3 + combination(ABA10_Z5, S) * z5


def wrapping_parts(S):
    """Coefficients of zeta(7), zeta(5), zeta(3) and 1 in the wrapping correction."""
    pre = S(1) * S(1) * -64
    return (pre * 35, pre * S(2) * -40, pre * (S(2, 2) * 16 - S(4) * 8),
            pre * (S(7) * 2 - S(2, 5) * 4 - S(3, 4) * 2 - S(4, 3) * 4 - S(6, 1) * 2 + S(2, 2, 3) * 8
                   + S(3, 3, 1) * 4))


def gamma10_wrapping(S, z3, z5, z7):
    a, b, c, d = wrapping_parts(S)
    return a * z7 + b * z5 + c * z3 + d


# ---------- exact harmonic sums ----------
SUMS = {}


def exact(idx, n):
    """S_idx(n) as a fraction; idx = () gives 1."""
    if not idx:
        return Fraction(1)
    row = SUMS.setdefault(idx, [Fraction(0)])
    while len(row) <= n:
        k = len(row)
        row.append(row[-1] + exact(idx[1:], k) / k ** idx[0])
    return row[n]


def exact_at(n):
    return lambda *idx: exact(idx, n)


def mpq(f):
    return mpf(f.numerator) / f.denominator


def numeric_at(n):
    return lambda *idx: mpq(exact(idx, n))


# ---------- large-m expansions: sum of c[p][j] m^-p L^j, L = log m + gamma_E ----------
PMAX = 18


class Expansion:
    def __init__(self, c=None):
        self.c = {k: v for k, v in (c or {}).items() if v != 0}

    def __add__(self, o):
        c = dict(self.c)
        for k, v in o.c.items():
            c[k] = c.get(k, 0) + v
        return Expansion(c)

    def __sub__(self, o):
        return self + o * -1

    def __mul__(self, o):
        if not isinstance(o, Expansion):
            return Expansion({k: v * o for k, v in self.c.items()})
        c = {}
        for (p, i), v in self.c.items():
            for (q, j), w in o.c.items():
                if p + q <= PMAX:
                    c[p + q, i + j] = c.get((p + q, i + j), 0) + v * w
        return Expansion(c)

    __rmul__ = __mul__

    def shift(self, a):                             # multiply by m^-a
        return Expansion({(p + a, j): v for (p, j), v in self.c.items() if p + a <= PMAX})

    def diff(self):
        c = {}
        for (p, j), v in self.c.items():
            if p + 1 <= PMAX:
                c[p + 1, j] = c.get((p + 1, j), 0) - p * v
                if j:
                    c[p + 1, j - 1] = c.get((p + 1, j - 1), 0) + j * v
        return Expansion(c)

    def integral(self):
        c = {}
        for (p, j), v in self.c.items():
            if p == 1:
                c[0, j + 1] = c.get((0, j + 1), 0) + v / (j + 1)
            else:                                   # integrate by parts until no logarithm is left
                w = v / (1 - p)
                for i in range(j, -1, -1):
                    c[p - 1, i] = c.get((p - 1, i), 0) + w
                    w *= -mpf(i) / (1 - p)
        return Expansion(c)

    def value(self, n):
        L = log(mpf(n)) + euler
        return mp.fsum(v * mpf(n) ** -p * L ** j for (p, j), v in self.c.items())

    def coefficient(self, p, j):
        return self.c.get((p, j), mpf(0))

    def matches(self, table):
        """Compare with {p: [coefficient of L^0, L^1, ...]}; all other powers of L must vanish."""
        bad = []
        for p, row in table.items():
            for j in range(12):
                want = row[j] if j < len(row) else 0
                if not close(self.coefficient(p, j), want):
                    bad.append((p, j, self.coefficient(p, j), mpf(want)))
        return bad


LARGE = {}


def large(*idx):
    """Expansion of S_idx(m) from the Euler-Maclaurin formula; the constant is fixed at m = 60."""
    if not idx:
        return Expansion({(0, 0): mpf(1)})
    if idx not in LARGE:
        f = large(*idx[1:]).shift(idx[0])
        total, d = f.integral() + f * mpf("0.5"), f
        for k in range(1, PMAX // 2 + 1):
            d = d.diff()
            total = total + d * (bernoulli(2 * k) / factorial(2 * k))
            d = d.diff()
        LARGE[idx] = total + Expansion({(0, 0): mpq(exact(idx, 60)) - total.value(60)})
    return LARGE[idx]


def parity(e, nmax=16):
    """Largest coefficients with odd and with even power when m^-p L^j is
    re-expanded in 1/x, x = m + 1/2 (J^2 = x^2 - 1/4), leaving out the constant."""
    logs = [mpf(0)] + [-mpf(1) / (k * mpf(2) ** k) for k in range(1, nmax + 1)]     # log(1 - 1/(2x))
    def mul(a, b):
        return [mp.fsum(a[i] * b[k - i] for i in range(k + 1)) for k in range(nmax + 1)]
    jmax = max(j for _, j in e.c)
    lp = [[mpf(1)] + [mpf(0)] * nmax]
    for _ in range(jmax):
        lp.append(mul(lp[-1], logs))
    out = {}
    for (p, j), v in e.c.items():
        if p > nmax:
            continue
        inv = [mpf(0)] * p + [mp.binomial(p + i - 1, i) / mpf(2) ** i if p else mpf(i == 0)
                              for i in range(nmax + 1 - p)]
        for i in range(j + 1):
            row = mul(inv, lp[i])
            for n, r in enumerate(row):
                out[n, j - i] = out.get((n, j - i), 0) + v * mp.binomial(j, i) * r
    odd = max(abs(v) for (n, j), v in out.items() if n % 2)
    even = max([abs(v) for (n, j), v in out.items() if n % 2 == 0 and (n, j) != (0, 0)] or [mpf(0)])
    return odd, even


# ---------- truncated power series ----------
def ps_mul(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(len(a))]


def ps_inv(a):
    out = [1 / a[0]]
    for k in range(1, len(a)):
        out.append(-sum(a[i] * out[k - i] for i in range(1, k + 1)) / a[0])
    return out


print("arXiv:0901.4864  -  checks")
mp.dps = 50
z2, z3, z4, z5, z7, z9 = (zeta(n) for n in (2, 3, 4, 5, 7, 9))

# =====================================================================
section("1. One-loop Bethe roots")


def wilson(M):
    """Exact coefficients in y^2 of W(y) = P_M(i y) = 4F3(-M/2, M/2+1, 1/2+y, 1/2-y; 1, 1, 1; 1)."""
    m = M // 2
    poly, basis, c = [Fraction(0)] * (m + 1), [Fraction(1)], Fraction(1)
    for k in range(m + 1):
        for i, b in enumerate(basis):
            poly[i] += c * b
        s = Fraction(2 * k + 1, 2) ** 2             # multiply the basis by (k + 1/2)^2 - y^2
        basis = [(basis[i] * s if i < len(basis) else 0) - (basis[i - 1] if i else 0)
                 for i in range(len(basis) + 1)]
        c *= Fraction((k - m) * (m + 1 + k), (k + 1) ** 4)
    return poly


def positive_roots(M):
    c = [mpq(a) for a in wilson(M)]
    return sorted(mp.sqrt(-mp.re(y2)) for y2 in polyroots(c[::-1], maxsteps=500, extraprec=400))


ROOTS = {M: positive_roots(M) for M in range(2, MMAX + 1, 2)}
worst = mpf(0)
for M, half in ROOTS.items():
    us = half + [-u for u in half]
    for k, u in enumerate(us):
        rhs = mp.fprod((u - v - 1j) / (u - v + 1j) for i, v in enumerate(us) if i != k)
        worst = max(worst, abs(((u + 0.5j) / (u - 0.5j)) ** 3 - rhs))
report(f"zeros of the Wilson polynomial solve the one-loop Bethe equations, M = 2..{MMAX}",
       worst < mpf(10) ** -30, f"largest residual {mp.nstr(worst, 2)}")
report("one-loop energy: sum_k 8/(1 + 4 u_k^2) = 8 S_1(M/2)",
       all(close(2 * mp.fsum(8 / (1 + 4 * u * u) for u in r), 8 * mpq(exact((1,), M // 2)))
           for M, r in ROOTS.items()))

# =====================================================================
section(f"2. Asymptotic Bethe equations through five loops, M = 2..{MMAX}")
ORDER = 5                                           # powers g^0 ... g^8 in every series


def x_series(w):
    """x(w) = w/2 (1 + sqrt(1 - 4 h/w^2)), h = g^2, for a series w."""
    iw, out = ps_inv(w), list(w)
    iw2, power = ps_mul(iw, iw), iw
    for k, cat in enumerate((1, 1, 2, 5), start=1):
        for i in range(k, ORDER):
            out[i] -= cat * power[i - k]
        power = ps_mul(power, iw2)
    return out


def bethe_energy(M):
    """gamma_2 ... gamma_10 from the Bethe equations, solved order by order in g^2."""
    n = M // 2
    u = [[mpc(r)] + [mpc(0)] * (ORDER - 1) for r in ROOTS[M]]
    u0 = [s[0] for s in u]

    def dphase(a):                                  # derivative of log((a - i)/(a + i))
        return 2j / (a * a + 1)
    J = mp.matrix(n, n)
    for k in range(n):
        J[k, k] = -3j / (u0[k] ** 2 + mpf(1) / 4) - dphase(2 * u0[k]) * 2
        for l in range(n):
            if l != k:
                J[k, k] -= dphase(u0[k] - u0[l]) + dphase(u0[k] + u0[l])
                J[k, l] = dphase(u0[k] - u0[l]) - dphase(u0[k] + u0[l])

    def data():
        xs = []
        for s in u + [[-c for c in s] for s in u]:
            xs.append((x_series([s[0] + 0.5j] + s[1:]), x_series([s[0] - 0.5j] + s[1:])))
        inv = [(ps_inv(p), ps_inv(m)) for p, m in xs]
        q2 = [[1j * (a - b) for a, b in zip(p, m)] for p, m in inv]
        q3 = [[0.5j * (a - b) for a, b in zip(ps_mul(p, p), ps_mul(m, m))] for p, m in inv]
        return xs, inv, q2, q3

    for order in range(1, ORDER):
        xs, inv, q2, q3 = data()
        res = mp.matrix(n, 1)
        for k in range(n):
            (xp, xm), (ip, im) = xs[k], inv[k]
            num, den, phase = ps_mul(xp, ps_mul(xp, xp)), ps_mul(xm, ps_mul(xm, xm)), [mpc(0)] * ORDER
            for j in range(2 * n):
                if j == k:
                    continue
                (yp, ym), (jp, jm) = xs[j], inv[j]
                a, b = ps_mul(ip, jm), ps_mul(im, jp)
                num = ps_mul(num, [p - q for p, q in zip(xp, ym)])
                num = ps_mul(num, [mpc(1)] + [-c for c in b[:-1]])
                den = ps_mul(den, [p - q for p, q in zip(xm, yp)])
                den = ps_mul(den, [mpc(1)] + [-c for c in a[:-1]])
                q = [s - t for s, t in zip(ps_mul(q2[k], q3[j]), ps_mul(q3[k], q2[j]))]
                phase[3] += 4 * z3 * q[0]
                phase[4] += 4 * z3 * q[1] - 40 * z5 * q[0]
            den = ps_mul(den, [mpc(1)] + [2j * c for c in phase[1:]])
            ratio = ps_mul(num, ps_inv(den))
            res[k] = -ratio[order]
        delta = mp.lu_solve(J, res)
        for k in range(n):
            u[k][order] = delta[k]
    q2 = data()[2]
    return [mp.re(2 * mp.fsum(q[i] for q in q2)) for i in range(ORDER)]


ENERGY = {M: bethe_energy(M) for M in ROOTS}
names = ("gamma_2", "gamma_4", "gamma_6", "gamma_8", "gamma_10^ABA")
for i, name in enumerate(names):
    dev = mpf(0)
    for M, e in ENERGY.items():
        S = numeric_at(M // 2)
        want = (gamma2(S), gamma4(S), gamma6(S), gamma8(S, z3), gamma10_aba(S, z3, z5))[i]
        dev = max(dev, abs(e[i] / want - 1))
    report(f"{name}: closed formula = solution of the Bethe equations", dev < mpf(10) ** -25,
           f"largest relative deviation {mp.nstr(dev, 2)}")

# =====================================================================
section("3. Leading wrapping correction")


def jet(coeffs, y, order=5):
    """Taylor coefficients in t of W(y + t/2)."""
    a, out = list(coeffs), []
    for m in range(order):
        for i in range(len(a) - 2, m - 1, -1):
            a[i] += a[i + 1] * y
        out.append(a[m] / 2 ** m if m < len(a) else 0 * y)
    return out


def full_coefficients(M):
    out = []
    for c in wilson(M):
        out += [mpq(c), mpf(0)]
    return out[:-1]


def residues(M, count):
    """Residues at q = iQ of T^2/R 64/(q^2+Q^2)^3, with q = i(Q + t), Q = 1..count."""
    W, half = full_coefficients(M), mpf(1) / 2
    near, tT = ps_mul(jet(W, half), jet(W, -half)), [mpf(0)] * 5
    for Q in range(1, count + 1):
        j = Q - 1
        pole = [mpf(1)] + [mpf(0)] * 4 if j == 0 else \
            [mpf(0)] + [(-1) ** k / mpf(2 * j) ** (k + 1) for k in range(4)]
        pole2 = [mpf(0)] + [(-1) ** k / mpf(2 * j + 2) ** (k + 1) for k in range(4)]
        term = ps_mul([p - r for p, r in zip(pole, pole2)], jet(W, half + j))
        tT = [a + b for a, b in zip(tT, term)]
        R = ps_mul(near, ps_mul(jet(W, Q - half), jet(W, Q + half)))
        damp = [-64 * (-1) ** k * mpf((k + 1) * (k + 2) // 2) / mpf(2 * Q) ** (k + 3) for k in range(5)]
        yield ps_mul(ps_mul(ps_mul(tT, tT), ps_inv(R)), damp)[4]


def summed(M, N=110, K=36):
    """Sum over Q = 1..infinity; the 1/Q expansion of the tail is extrapolated."""
    total, partial = mpf(0), []
    for r in residues(M, N + K):
        total += r
        partial.append(total)
    return mp.fsum((-1) ** (k + K) * mpf(N + k) ** K / (factorial(k) * factorial(K - k))
                   * partial[N + k - 1] for k in range(K + 1))


def integrand(M, Q):
    W = full_coefficients(M)[::-1]
    P = lambda u: mp.polyval(W, u / 1j)

    def f(q):
        T = mp.fsum((1 / (2 * j - 1j * q - Q) - 1 / (2 * (j + 1) - 1j * q - Q))
                    * P((q - 1j * (Q - 1)) / 2 + 1j * j) for j in range(Q))
        R = P((q - 1j * (Q - 1)) / 2) * P((q + 1j * (Q - 1)) / 2) \
            * P((q + 1j * (Q + 1)) / 2) * P((q - 1j * (Q + 1)) / 2)
        return T ** 2 / R * 64 / (q ** 2 + Q ** 2) ** 3
    return f


def dynamical(M, Q, shift, u):
    f, z0, r, n = integrand(M, Q), 2 * u + 1j * (Q + shift), mpf(1) / 50, 24
    pts = [r * mp.expjpi(mpf(2) * k / n) for k in range(n)]
    return mp.fsum(f(z0 + z) * z for z in pts) / n


mp.dps = 25
ok = True
for M in (2, 4):
    for Q in (1, 2, 3):
        for u in ROOTS[M] + [-u for u in ROOTS[M]]:
            a, b = dynamical(M, Q, 1, u), dynamical(M, Q + 1, -1, u)
            ok &= abs(a + b) < mpf(10) ** -10 * abs(a) and abs(a) > 0
report("dynamical poles cancel between bound states Q and Q+1 (M = 2, 4; Q = 1, 2, 3)", ok)
direct = quad(integrand(2, 1), [-inf, mpf(-23) / 10, mpf(1) / 9, mpf(21) / 10, inf]) / (2 * pi)
by_residues = -next(residues(2, 1)) + 1j * sum(dynamical(2, 1, 1, s * ROOTS[2][0]) for s in (1, -1))
report("numerical integral for M = 2, Q = 1 equals the sum of its residues",
       close(direct, by_residues, mpf(10) ** -10),
       f"{mp.nstr(direct, 12)}   {mp.nstr(mp.chop(by_residues), 12)}")
mp.dps = 80
wz = [zeta(n) for n in (3, 5, 7)]
worst = mpf(0)
WMAX = MMAX * 2 // 3 // 2 * 2
for M in range(2, WMAX + 1, 2):
    S = numeric_at(M // 2)
    worst = max(worst, abs(64 * S(1) ** 2 * summed(M, N=110 + 5 * max(0, M - 10))
                           / gamma10_wrapping(S, *wz) - 1))
report("integral formula = closed formula for the wrapping correction, M = 2, 4, ..., "
       f"{WMAX}",
       worst < mpf(10) ** -20, f"largest relative deviation {mp.nstr(worst, 2)}")
mp.dps = 50
S = exact_at(1)
aba = [combination(t, S) for t in (ABA10, ABA10_Z3, ABA10_Z5)]
w7, w5, w3, w0 = wrapping_parts(S)
report("M = 2: gamma = 8, -24, 136, -(920 + 128 zeta(3)), 8(833 + 144 zeta(3) + 480 zeta(5) - 280 zeta(7))",
       (gamma2(S), gamma4(S), gamma6(S), combination(G8, S), -128 * S(1) * S(3)) == (8, -24, 136, -920, -128)
       and (aba[0] + w0, aba[1] + w3, aba[2] + w5, w7) == (8 * 833, 8 * 144, 8 * 480, -8 * 280))

# =====================================================================
section("4. Large-M expansions (all printed coefficients)")
G2, G4, G6 = gamma2(large), gamma4(large), gamma6(large)
G8x, GA = gamma8(large, z3), gamma10_aba(large, z3, z5)
GW = gamma10_wrapping(large, z3, z5, z7)
p2, p4, p6, p8 = pi ** 2, pi ** 4, pi ** 6, pi ** 8
F = Fraction


def q(a, b=1):
    return mpf(a) / b


def compare(name, e, table):
    bad = e.matches(table)
    report(name, not bad, "; ".join(f"m^-{p} L^{j}: computed {mp.nstr(a, 12)}, printed {mp.nstr(b, 12)}"
                                    for p, j, a, b in bad))


compare("gamma_2", G2, {0: [0, 8], 1: [4], 2: [-q(2, 3)], 3: []})
compare("gamma_4", G4, {0: [-8 * z3, -q(8, 3) * p2], 1: [-q(4, 3) * p2, 16], 2: [q(2, 9) * p2 + 12, -8],
                        3: [-q(28, 3), q(8, 3)]})
compare("gamma_6", G6, {
    0: [-8 * z5 + q(8, 3) * p2 * z3, q(88, 45) * p4],
    1: [-16 * z3 + q(44, 45) * p4, -q(32, 3) * p2],
    2: [8 - q(20, 3) * p2 - q(22, 135) * p4 + 8 * z3, 32 + q(16, 3) * p2, -16],
    3: [16 + q(44, 9) * p2 - q(8, 3) * z3, -64 - q(16, 9) * p2, 16]})
compare("gamma_8", G8x, {
    0: [-q(32, 15) * p4 * z3 + q(8, 3) * p2 * z5 + 440 * z7, -q(584, 315) * p6 - 64 * z3 ** 2],
    1: [-q(292, 315) * p6 + q(32, 3) * p2 * z3 - 32 * z3 ** 2 - 16 * z5, q(48, 5) * p4],
    2: [-128 - q(8, 3) * p2 + q(88, 15) * p4 + q(146, 945) * p6 - 32 * z3 - q(16, 3) * p2 * z3
        + q(16, 3) * z3 ** 2 + 8 * z5, -(64 + 32 * p2 + q(24, 5) * p4 - 64 * z3), 16 * p2],
    3: [112 - q(56, 3) * p2 - q(64, 15) * p4 + 80 * z3 + q(16, 9) * p2 * z3 - q(8, 3) * z5,
        96 + q(176, 3) * p2 + q(8, 5) * p4 - 64 * z3, -(96 + 16 * p2), q(64, 3)]})
cusp = q(28384, 14175) * p8 + q(128, 3) * p2 * z3 ** 2 + 1280 * z3 * z5
B3 = q(2048, 945) * p6 * z3 + 64 * z3 ** 3 + q(8, 45) * p4 * z5 - q(440, 3) * p2 * z7 - 7448 * z9
compare("gamma_10^ABA", GA, {
    0: [B3, cusp],
    1: [q(14192, 14175) * p8 - q(448, 45) * p4 * z3 + q(64, 3) * p2 * z3 ** 2 + q(32, 3) * p2 * z5
        + 640 * z3 * z5 + 880 * z7, -(q(9472, 945) * p6 + 256 * z3 ** 2)],
    2: [1920 + q(128, 3) * p2 + q(64, 45) * p4 - q(128, 21) * p6 - q(7096, 42525) * p8 + 64 * z3
        + 32 * p2 * z3 + q(224, 45) * p4 * z3 - 208 * z3 ** 2 - q(32, 9) * p2 * z3 ** 2 - 32 * z5
        - q(16, 3) * p2 * z5 - q(320, 3) * z3 * z5 - 440 * z7,
        1280 + q(128, 3) * p2 + q(496, 15) * p4 + q(4736, 945) * p6 - 128 * z3 - q(160, 3) * p2 * z3
        + 128 * z3 ** 2 - 288 * z5, 256 - q(272, 15) * p4 - 128 * z3],
    3: [-(1536 + 32 * p2 - q(904, 45) * p4 - q(1792, 405) * p6 + 160 * z3 + q(208, 3) * p2 * z3
          + q(224, 135) * p4 * z3 - q(496, 3) * z3 ** 2 + 96 * z5 - q(16, 9) * p2 * z5 - q(440, 3) * z7),
        -(768 + q(320, 3) * p2 + q(2752, 45) * p4 + q(4736, 2835) * p6 - 320 * z3 - q(160, 3) * p2 * z3
          + q(128, 3) * z3 ** 2 - 288 * z5), 128 * p2 + q(272, 15) * p4 - 64 * z3, -q(256, 9) * p2]})
w = 768 * z3 - q(16, 15) * p4
compare("wrapping correction (starts at log^2 M/M^2)", GW, {0: [], 1: [], 2: [0, 0, -w], 3: [0, -w, w]})

# cusp anomalous dimension from the BES equation, as f = 8 g^2 [1/(1+K)]_11
def bes_cusp(orders=5):
    n = 2 * orders

    def bessel(i, j):                               # J_i(2x) J_j(2x) = sum_k c_k x^(i+j+2k)
        a = [mpf(-1) ** k / (factorial(k) * factorial(k + i)) for k in range(n)]
        b = [mpf(-1) ** k / (factorial(k) * factorial(k + j)) for k in range(n)]
        return ps_mul(a, b)
    size = 2 * orders

    def entry(i, j):                                # i+j can be odd, so this is a series in g
        out = [mpf(0)] * (2 * orders)
        for k, c in enumerate(bessel(i, j)):
            p = i + j + 2 * k
            if p < 2 * orders:
                out[p] += 2 * j * (-1) ** (j * (i + 1)) * c * factorial(p - 1) * zeta(p)
        return out
    K = [[entry(i, j) for j in range(1, size + 1)] for i in range(1, size + 1)]
    vec = [[mpf(i == 0 and p == 0) for p in range(2 * orders)] for i in range(size)]
    total = [list(v) for v in vec]
    while any(any(v) for v in vec):                 # Neumann series for (1+K)^-1 e_1
        new = [[mpf(0)] * (2 * orders) for _ in range(size)]
        for i in range(size):
            for j in range(size):
                if any(K[i][j]) and any(vec[j]):
                    new[i] = [a - b for a, b in zip(new[i], ps_mul(K[i][j], vec[j]))]
        vec = new
        total = [[a + b for a, b in zip(s, t)] for s, t in zip(total, vec)]
    return [8 * c for c in total[0][::2]]


f = bes_cusp()
report("coefficient of log M through five loops = weak-coupling solution of the BES equation",
       all(close(e.coefficient(0, 1), c) for e, c in zip((G2, G4, G6, G8x, GA + GW), f)),
       "  ".join(mp.nstr(c, 10) for c in f))
f3 = [sum(f[a] * f[b] * f[n - a - b] for a in range(n + 1) for b in range(n + 1 - a)) for n in range(3)]
c22 = [4 * e.coefficient(2, 2) for e in (G6, G8x, GA, GW)]
report("log^2 M/M^2: equals -f^3/8 at three and four loops, but not at five loops",
       close(c22[0], -f3[0] / 8) and close(c22[1], -f3[1] / 8) and close(-f3[2] / 8, -6144 * z4)
       and close(c22[2], 1024 - 512 * z3 - 6528 * z4) and close(c22[3], -3072 * z3 + 384 * z4),
       f"-f^3/8 gives {mp.nstr(-f3[2] / 8, 10)}, the full five-loop value is {mp.nstr(c22[2] + c22[3], 10)}")

# =====================================================================
section("5. Reciprocity")


def d(e, n=1):
    for _ in range(n):
        e = e.diff()
    return e


def kernel(g10):
    return (g10 - d(G4 * G6 + G2 * G8x) * q(1, 4) + d(G2 * G4 * G4 + G2 * G2 * G6, 2) * q(1, 32)
            - d(G2 * G2 * G2 * G4, 3) * q(1, 384) + d(G2 * G2 * G2 * G2 * G2, 4) * q(1, 30720))


P4 = G4 - d(G2 * G2) * q(1, 8)
P6 = G6 - d(G2 * G4) * q(1, 4) + d(G2 * G2 * G2, 2) * q(1, 96)
P8 = G8x - d(G4 * G4 + G2 * G6 * 2) * q(1, 8) + d(G2 * G2 * G4, 2) * q(1, 32) - d(G2 * G2 * G2 * G2, 3) * q(1, 1536)
P10, PW = kernel(GA), kernel(GA + GW)
tiny = mpf(10) ** -15


def is_even(e):
    odd, even = parity(e)
    return odd < tiny < even


def is_odd(e):
    odd, even = parity(e)
    return even < tiny < odd


report("P_2, P_4, P_6 and P_8 contain only even powers of 1/J (through 1/M^16)",
       all(is_even(e) for e in (G2, P4, P6, P8)))
report("P_10 from the five-loop Bethe ansatz result is parity invariant", is_even(P10),
       f"largest odd coefficient {mp.nstr(parity(P10)[0], 2)};  for gamma_10 itself {mp.nstr(parity(GA)[0], 5)}")
report("the wrapping correction is parity invariant on its own", is_even(GW))
PZ3 = combination(ABA10_Z3, large) - d(G2 * large(1) * large(3) * -128) * q(1, 4)
report("the terms with zeta(3) and with zeta(5) are parity invariant separately",
       is_even(PZ3) and is_even(combination(ABA10_Z5, large)))
compare("large-M expansion of P_10 including wrapping", PW, {
    0: [B3, cusp],
    1: [q(14192, 14175) * p8 + q(64, 3) * p2 * z3 ** 2 + 640 * z3 * z5],
    2: [1920 + q(128, 3) * p2 + q(64, 45) * p4 - q(1024, 945) * p6 - q(7096, 42525) * p8 + 64 * z3
        - 64 * z3 ** 2 - q(32, 9) * p2 * z3 ** 2 - q(320, 3) * z3 * z5,
        1280 + q(128, 3) * p2 - q(16, 15) * p4 - 128 * z3 - q(64, 3) * p2 * z3 - 320 * z5, 256 - 896 * z3],
    3: [-(1280 + q(64, 3) * p2 + q(88, 45) * p4 - q(1024, 945) * p6 + 128 * z3 + q(32, 3) * p2 * z3
          - 64 * z3 ** 2 + 160 * z5),
        -(1024 + q(128, 3) * p2 - q(16, 15) * p4 + 768 * z3 - q(64, 3) * p2 * z3 - 320 * z5),
        -(256 - 896 * z3)]})

# combinations Omega and underlined Omega
UNDER = {}


def under(idx):
    """Complementary sum; S_1(infinity) is set to zero."""
    if idx not in UNDER:
        e = large(*idx)
        for k in range(1, len(idx)):
            e = e - large(*idx[:k]) * under(idx[k:]).coefficient(0, 0)
        UNDER[idx] = e
    return UNDER[idx]


def omega_terms(idx):
    if len(idx) == 1:
        return {idx: mpf(1)}
    out = {}
    for t, c in omega_terms(idx[1:]).items():
        out[(idx[0],) + t] = out.get((idx[0],) + t, 0) + c
        merged = (idx[0] + t[0],) + t[1:]
        out[merged] = out.get(merged, 0) - c / 2
    return out


def Omega(*idx):
    e = Expansion()
    for t, c in omega_terms(idx).items():
        e = e + large(*t) * c
    return e


def OmegaU(*idx):
    e = Expansion()
    for t, c in omega_terms(idx).items():
        e = e + under(t) * c
    return e


def compositions(n):
    return [(n,)] + [(a,) + c for a in range(1, n) for c in compositions(n - a)]


ok, count = True, 0
for weight in range(1, 7):
    for idx in compositions(weight):
        expected_even = (-1) ** weight == (-1) ** len(idx)
        ok &= is_even(OmegaU(*idx)) if expected_even else is_odd(OmegaU(*idx))
        count += 1
        if all(a % 2 for a in idx):
            ok &= is_even(Omega(*idx))
report(f"parity theorem for the combinations Omega, all {count} index sets up to weight 6", ok)


def same(a, b):
    diff = a - b
    return all(abs(v) < mpf(10) ** -20 for (p, j), v in diff.c.items() if p <= 14)


O1 = Omega(1)
report("wrapping correction in terms of Omega",
       same(GW, O1 * O1 * -64 * (Expansion({(0, 0): 35 * z7}) + Omega(3, 3, 1) * 4 + OmegaU(2, 2, 3) * 8
                                 + OmegaU(2, 2) * (24 * z3) - Omega(7))))
report("P_10 terms with zeta(3) and zeta(5) in terms of Omega",
       same(combination(ABA10_Z5, large), O1 * Omega(3) * 1280)
       and same(PZ3, (O1 * Omega(1, 1, 3) * 8 - O1 * O1 * Omega(1, 3) * 4 + Omega(3, 3) + O1 * Omega(5)
                      + O1 * Omega(3) * (2 * z2) + O1 * O1 * (3 * z4)) * 256))

# =====================================================================
section("6. Continuation to M = -2 + 2w")
KMAX = 10


class Laurent:
    """Series in w starting at w^-LOW."""
    LOW = 14

    def __init__(self, c):
        self.c = c

    def __add__(self, o):
        return Laurent([a + b for a, b in zip(self.c, o.c)])

    def __sub__(self, o):
        return self + o * -1

    def __mul__(self, o):
        n = len(self.c)
        if not isinstance(o, Laurent):
            return Laurent([a * o for a in self.c])
        out = [mpf(0)] * n
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    k = i + j - self.LOW
                    if b and 0 <= k < n:
                        out[k] += a * b
        return Laurent(out)

    def __getitem__(self, power):
        return self.c[power + self.LOW]


TAYLOR = {}


def taylor_table(idx, N=60):
    """Taylor coefficients of S_idx(w + k) at w = 0 for k = 0..N, from the large-m expansion."""
    if idx in TAYLOR:
        return TAYLOR[idx]
    if not idx:
        return [[mpf(1)] + [mpf(0)] * KMAX] * (N + 1)
    lw = [log(mpf(N)) + euler] + [-(-mpf(1) / N) ** k / k for k in range(1, KMAX + 1)]
    lpow = [[mpf(1)] + [mpf(0)] * KMAX]
    top = [mpf(0)] * (KMAX + 1)
    e = large(*idx)
    for _ in range(max(j for _, j in e.c)):
        lpow.append(ps_mul(lpow[-1], lw))
    for j, lp in enumerate(lpow):
        inv = [mp.fsum(v * mp.binomial(-p, k) * mpf(N) ** (-p - k) for (p, i), v in e.c.items() if i == j)
               for k in range(KMAX + 1)]
        top = [a + b for a, b in zip(top, ps_mul(inv, lp))]
    inner, rows = taylor_table(idx[1:], N), [top]
    for k in range(N, 0, -1):
        w = [mp.binomial(-idx[0], i) * mpf(k) ** (-idx[0] - i) for i in range(KMAX + 1)]
        rows.append([a - b for a, b in zip(rows[-1], ps_mul(w, inner[k]))])
    TAYLOR[idx] = rows[::-1]
    return TAYLOR[idx]


def pole(*idx):
    """S_idx(-1 + w) = S_idx(w) - w^-a S_rest(w)."""
    here, rest = taylor_table(idx)[0], taylor_table(idx[1:])[0]
    out = [mpf(0)] * Laurent.LOW + here
    for i, c in enumerate(rest):
        out[Laurent.LOW - idx[0] + i] -= c
    return Laurent(out)


report("all sums vanish at m = 0 after continuation from large m",
       all(abs(taylor_table(i)[0][0]) < mpf(10) ** -25 for i in list(ABA10) + list(G8)))
L2, L4, L6, L8 = gamma2(pole), gamma4(pole), gamma6(pole), gamma8(pole, z3)
LA, LW = gamma10_aba(pole, z3, z5), gamma10_wrapping(pole, z3, z5, z7)


def poles_are(e, start, want):
    return all(close(e[start + i], c) for i, c in enumerate(want)) and \
        all(abs(e[p]) < mpf(10) ** -15 for p in range(-12, start))


report("two- to four-loop poles, and gamma_2 through w^2",
       poles_are(L2, -1, [-8, 0, 8 * z2, -8 * z3]) and poles_are(L4, -3, [-8, 0, 16 * z2, 16 * z3])
       and poles_are(L6, -5, [-8, 0, 48 * z2, 48 * z3]) and poles_are(L8, -7, [-8, 0, 80 * z2, 80 * z3]))
report("gamma_10^ABA = -136/w^9 + 496 zeta(2)/w^7 - 784 zeta(3)/w^6 + ...",
       poles_are(LA, -9, [-136, 0, 496 * z2, -784 * z3]))
report("wrapping     =  128/w^9 - 384 zeta(2)/w^7 - 128 zeta(3)/w^6 + ...",
       poles_are(LW, -9, [128, 0, -384 * z2, -128 * z3]))


def series_t(num, power):                           # num(t)/(1-t)^power through t^4
    return [sum(num[i] * mp.binomial(n - i + power - 1, power - 1) for i in range(min(n, len(num) - 1) + 1))
            for n in range(5)]


lo, nlo, nnlo = series_t([1], 1), series_t([1, 0, 3], 2), series_t([1, -5, 3, 1, 128], 3)
ok = True
for n, e in enumerate((L2, L4, L6, L8, LA + LW)):
    want = [-8 * lo[n], 0, 8 * z2 * nlo[n], -8 * z3 * nnlo[n]]
    ok &= poles_are(e, -1 - 2 * n, want)
report("resummed pole formulas (LO, NLO, NNLO) hold through five loops for the complete result", ok,
       "" if ok else "; ".join(f"loop {n + 1}: {[mp.nstr(e[-1 - 2 * n + i], 8) for i in range(4)]}"
                               for n, e in enumerate((L2, L4, L6, L8, LA + LW))))

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - START:.0f} s)")
sys.exit(1 if failed else 0)
