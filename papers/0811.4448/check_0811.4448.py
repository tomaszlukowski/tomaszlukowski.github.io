# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:0811.4448
Z. Bajnok, R. A. Janik, T. Lukowski, "Four loop twist two, BFKL, wrapping and strings"

Requires Python 3.8+ and mpmath (pip install mpmath).

    python check_0811.4448.py          # wrapping correction for M = 1..12
    python check_0811.4448.py 20       # up to M = 20 (slower)

Notation follows the paper: P_M is Baxter's function, S_{a,b,..} are nested
harmonic sums, g^2 = lambda/(16 pi^2).
"""
import sys
import time
from fractions import Fraction
from mpmath import mp, mpf, mpc, zeta, psi, euler, taylor, sqrt, findroot, quad, pi, inf, polyroots

START = time.time()
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
if MMAX < 2:
    sys.exit("The largest M must be at least 2.")
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def report(name, ok, detail=""):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print(("  PASS  " if ok else "  FAIL  ") + name)
    if detail:
        print("          " + detail)


def close(a, b, tol):
    return abs(a - b) <= tol * max(1, abs(b))


def show(x, n=12):
    return mp.nstr(mp.chop(x), n)


# ---------- harmonic sums ----------
def harmonic(idx, n):
    """List [S_idx(0), ..., S_idx(n)] as exact fractions."""
    inner = [Fraction(1)] * (n + 1) if len(idx) == 1 else harmonic(idx[1:], n)
    a, out, total = idx[0], [Fraction(0)], Fraction(0)
    for k in range(1, n + 1):
        total += Fraction((-1) ** k if a < 0 else 1, k ** abs(a)) * inner[k]
        out.append(total)
    return out


def S(n, *idx):
    return harmonic(idx, n)[n]


# ---------- Baxter function on the imaginary axis: W(y) = P_M(i y), real ----------
def baxter_coeffs(M):
    """Exact coefficients of W(y) = 3F2(-M, M+1, 1/2 + y; 1, 1; 1)."""
    poly, basis, c = [Fraction(0)] * (M + 1), [Fraction(1)], Fraction(1)
    for k in range(M + 1):
        for i, b in enumerate(basis):
            poly[i] += c * b
        shift = Fraction(1, 2) + k                 # multiply basis by (y + 1/2 + k)
        basis = [(basis[i] * shift if i < len(basis) else 0) + (basis[i - 1] if i else 0)
                 for i in range(len(basis) + 1)]
        c *= Fraction((k - M) * (M + 1 + k), (k + 1) ** 3)
    return poly


def jet(coeffs, y, order=4):
    """Taylor coefficients of W(y + t/2) in t."""
    a, out = list(coeffs), []
    for m in range(order):                          # repeated synthetic division
        for i in range(len(a) - 2, m - 1, -1):
            a[i] += a[i + 1] * y
        out.append(a[m] / 2 ** m if m < len(a) else 0 * y)
    return out


def mul(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(len(a))]


def inv(a):
    out = [1 / a[0]]
    for k in range(1, len(a)):
        out.append(-sum(a[i] * out[k - i] for i in range(1, k + 1)) / a[0])
    return out


def residues(M, count):
    """Residue at q = iQ of T^2/R 16/(q^2+Q^2)^2 (times -i) for Q = 1..count.
    With q = i(Q + t), the j-th term of T_M does not depend on Q."""
    sign = -1 if M % 2 == 0 else 1                  # odd M: the T_M^odd of the paper
    W = [mpf(c.numerator) / c.denominator for c in baxter_coeffs(M)]
    half = mpf(1) / 2
    near = mul(jet(W, half), jet(W, -half))
    tT = [mpf(0)] * 4                               # t * T_M
    for Q in range(1, count + 1):
        j = Q - 1
        pole = [mpf(1), mpf(0), mpf(0), mpf(0)] if j == 0 else \
            [mpf(0)] + [(-1) ** k / mpf(2 * j) ** (k + 1) for k in range(3)]
        pole2 = [mpf(0)] + [(-1) ** k / mpf(2 * j + 2) ** (k + 1) for k in range(3)]
        term = mul([p + sign * r for p, r in zip(pole, pole2)], jet(W, half + j))
        tT = [a + b for a, b in zip(tT, term)]
        R = mul(near, mul(jet(W, Q - half), jet(W, Q + half)))
        damp = [(-1) ** k * (k + 1) * 16 / mpf(2 * Q) ** (k + 2) for k in range(4)]
        yield mul(mul(mul(tT, tT), inv(R)), damp)[3]


def summed(M, N=150, K=45):
    """Sum over Q = 1..infinity; the 1/Q expansion of the tail is extrapolated."""
    total, partial = mpf(0), []
    for r in residues(M, N + K):
        total += r
        partial.append(total)
    return sum((-1) ** (k + K) * mpf(N + k) ** K / (mp.factorial(k) * mp.factorial(K - k))
               * partial[N + k - 1] for k in range(K + 1))


def wrapping_formula(M):
    s1 = S(M, 1)
    c7 = 256 * s1 ** 2 * (-S(M, 5) + S(M, -5) + 2 * S(M, 4, 1) - 2 * S(M, 3, -2)
                          + 2 * S(M, -2, -3) - 4 * S(M, -2, -2, 1))
    return c7, -512 * s1 ** 2 * S(M, -2), -640 * s1 ** 2


def mpq(f):
    return mpf(f.numerator) / f.denominator


print("arXiv:0811.4448  -  checks")

# =====================================================================
section("1. Baxter function and one-loop energy")
mp.dps = 30
ok = True
for M in range(1, 13):
    c = baxter_coeffs(M)
    U = lambda y: sum(a * y ** i for i, a in enumerate(c))
    # sum_k 8/(1+4u_k^2) from the logarithmic derivative of P_M at +-i/2
    dU = lambda y: sum(i * a * y ** (i - 1) for i, a in enumerate(c) if i)
    h = Fraction(1, 2)
    ok &= 2 * (dU(h) / U(h) - dU(-h) / U(-h)) == 8 * S(M, 1)
report("sum_k 8/(1+4 u_k^2) = 8 S_1(M), exactly, M = 1..12", ok)

ok = True
for M in range(2, 13, 2):
    j = jet(baxter_coeffs(M), Fraction(1, 2), 3)                               # expansion in t = 2Q
    ok &= (j[0], 2 * j[1], 4 * j[2]) == (1, 2 * S(M, 1), 2 * (S(M, 1) ** 2 + S(M, -2)))
report("Appendix B: U(Q) = 1 + 2 S_1 Q + 2 (S_1^2 + S_-2) Q^2 + ..., even M <= 12", ok)

# =====================================================================
section("2. Scattering matrix at weak coupling")
mp.dps = 60


def zpm(q, Q, g):
    r = sqrt(1 + 16 * g ** 2 / (q ** 2 + Q ** 2))
    return (q + 1j * Q) / (4 * g) * (1 + r), 4 * g / ((q - 1j * Q) * (1 + r))


def xpm(u, g):
    f = lambda w: w / (4 * g) * (1 + sqrt(1 - 16 * g ** 2 / w ** 2))
    return f(2 * u + 1j), f(2 * u - 1j)


def matrix_elements(q, u, Q, g):
    (zp, zm), (xp, xm) = zpm(q, Q, g), xpm(u, g)
    D = (xp - zm) * (1 - xm * zm)
    ph = sqrt(xp / xm)
    a66 = Q * (xm - zm) / (xp - zm) * ph
    a77 = mpf(2) / Q * zm * (xm - zp) * (1 - xm * zp) / (zp * D) * ph
    a22 = -(2 * zm * zp * (Q + xm * zm - (1 + Q) * xm * zp)
            + 2 * xp * (zp + zm * (-1 + Q * (-1 + xm * zp)))) / (Q * (1 + Q) * zp * D)
    return zp, zm, xp, xm, D, a66, a77, a22


def fermion(q, u, Q, j, g):
    e = matrix_elements(q, u, Q, g)
    return mpf(Q - j) / Q ** 2 * e[5] + mpf(j) / 2 * e[6]


def last_boson(q, u, Q, g):
    return mpf(1) / (Q + 1) + mpf(Q) / 2 * matrix_elements(q, u, Q, g)[7]


g0, q0, u0 = mpf(10) ** -20, mpf("0.73"), mpf("0.41")
ok = okb = True
for Q in (1, 2, 3, 5):
    den = (q0 - 1j * (Q - 1)) ** 2 - 4 * u0 ** 2
    for j in range(Q):
        val = fermion(q0, u0, Q, j, g0) * fermion(q0, -u0, Q, j, g0)
        ok &= close(val, ((q0 - 1j * (Q - 1) + 2j * j) ** 2 - 4 * u0 ** 2) / den, mpf(10) ** -30)
    val = last_boson(q0, u0, Q, g0) * last_boson(q0, -u0, Q, g0)
    okb &= close(val, ((q0 + 1j * (Q - 1)) ** 2 - 4 * u0 ** 2) / den, mpf(10) ** -30)
report("fermionic elements for a pair (u,-u) at leading order", ok)
report("last bosonic element for a pair (u,-u) at leading order", okb)

def boson_block(q, u, Q, j, g):
    zp, zm, xp, xm, D, _, _, a22 = matrix_elements(q, u, Q, g)
    a1010 = mpf(2) / (Q - 1) * zm * (xm - zp) * (1 - xp * zp) / (zp * D)
    a42 = -1j * mpf(Q - 1) / Q * zm * (xm - xp) / (zp * D)
    a24 = 1j * mpf(Q - 1) / Q * (zm - zp) ** 2 * (xm - xp) / D
    a44 = -mpf(Q - 1) / (2 * Q * xp * xm * D) * xm * (
        Q * (xm ** 2 * xp * zm - xm * (xp + zm) + xp * zm * (2 - xp * zm))
        - (xm - xp) * xp * zm * (zm - zp))
    return mp.matrix([[mpf(Q + 1 - j) / (Q + 1) + mpf(j) / 2 * a22, mpf(j) * (Q - j) / (Q - 1) * a42],
                      [a24 / (Q - 1), mpf(2) * (Q - j) / (Q - 1) ** 2 * a44 + mpf(j - 1) / 2 * a1010]])


ok = True
for Q in (2, 3, 5):
    for j in range(1, Q):
        B, d = boson_block(q0, u0, Q, j, g0), 1j + q0 - 1j * Q - 2 * u0
        ev = ((d + 2j * j) / d, (d + 2j * (j - 1)) / d * (2 * u0 - 1j) / (2 * u0 + 1j))
        ok &= close(B[0, 0] + B[1, 1], sum(ev), mpf(10) ** -30)
        ok &= close(B[0, 0] * B[1, 1] - B[0, 1] * B[1, 0], ev[0] * ev[1], mpf(10) ** -30)
report("eigenvalues of the 2x2 bosonic blocks at leading order", ok)

ok = True
for M, Q in ((2, 1), (4, 1), (2, 2), (4, 2), (2, 3), (4, 3), (2, 4)):
    W = [mpq(a) for a in baxter_coeffs(M)][::-1]
    roots = [r / 1j for r in polyroots(W, maxsteps=200, extraprec=200)]
    st = 1 + mp.fprod(last_boson(q0, u, Q, g0) for u in roots)
    for j in range(Q):
        st -= 2 * mp.fprod(fermion(q0, u, Q, j, g0) for u in roots)
    for j in range(1, Q):
        B = mp.eye(2)
        for u in roots:
            B = B * boson_block(q0, u, Q, j, g0)
        st += B[0, 0] + B[1, 1]
    P = lambda u: mp.polyval(W, u / 1j)
    base = (q0 - 1j * (Q - 1)) / 2
    exp = 8 * mpq(S(M, 1)) * mp.fsum(
        [(1 / (2 * j - 1j * q0 - Q) - 1 / (2 * (j + 1) - 1j * q0 - Q)) * P(base + 1j * j)
         for j in range(Q)]) / P(base)
    ok &= close(st / g0 ** 2, exp, mpf(10) ** -15)
report("full supertrace: zero at order g^0 and 8 S_1 T_M/P_M at order g^2, Q = 1..4", ok)

# scalar factor: product over the constituents of the bound state
def scalar(q, u, Q, g):
    big = lambda w: w * (1 + sqrt(1 - 4 / w ** 2)) / 2              # z + 1/z = w, |z| > 1
    v = q * sqrt(1 + 16 * g ** 2 / (q ** 2 + Q ** 2))               # rapidity of the bound state
    edge = [big((v - 1j * Q + 2j * i) / (2 * g)) for i in range(Q + 1)]
    xp, xm = xpm(u, g)
    out = mpf(1)
    for i in range(Q):
        zm, zp = (1 / edge[0] if i == 0 else edge[i]), edge[i + 1]
        out *= (zm - xp) / (zp - xm) * (1 - 1 / (zp * xm)) / (1 - 1 / (zm * xp))
    return out


ok = True
for Q in (1, 2, 3, 4):
    d = lambda n: q0 + 1j * n - 2 * u0
    ok &= close(scalar(q0, u0, Q, g0), d(1 - Q) * (2 * u0 + 1j) ** 2 / (d(-Q - 1) * d(Q - 1) * d(Q + 1)),
                mpf(10) ** -30)
report("scalar factor S_{Q-1} from the product over constituents, Q = 1..4", ok)

# =====================================================================
section("3. The integral and its residues")
mp.dps = 20


def integrand(M, Q):
    W = [mpq(a) for a in baxter_coeffs(M)]
    P = lambda u: mp.polyval(W[::-1], u / 1j)

    def f(q):
        T = mp.fsum([(1 / (2 * j - 1j * q - Q) - 1 / (2 * (j + 1) - 1j * q - Q))
                     * P((q - 1j * (Q - 1)) / 2 + 1j * j) for j in range(Q)])
        R = P((q - 1j * (Q - 1)) / 2) * P((q + 1j * (Q - 1)) / 2) \
            * P((q + 1j * (Q + 1)) / 2) * P((q - 1j * (Q + 1)) / 2)
        return T ** 2 / R * 16 / (q ** 2 + Q ** 2) ** 2
    return f


# Dynamical poles in the upper half plane: q = 2u + i(Q-1) and q = 2u + i(Q+1)
def dyn_res(M, Q, shift, u):
    f, z0, r, n = integrand(M, Q), 2 * u + 1j * (Q + shift), mpf(1) / 50, 24
    pts = [r * mp.expjpi(mpf(2) * k / n) for k in range(n)]
    return sum(f(z0 + z) * z for z in pts) / n


ok = True
for M in (2, 4):
    c = [mpq(a) for a in baxter_coeffs(M)]
    roots = [mp.re(r / 1j) for r in polyroots(c[::-1], maxsteps=200, extraprec=100)]
    for Q in (1, 2, 3):
        for u in roots:
            a, b = dyn_res(M, Q, 1, u), dyn_res(M, Q + 1, -1, u)
            ok &= abs(a + b) < mpf(10) ** -10 * abs(a) and abs(a) > 0
report("dynamical poles cancel between neighbouring bound states Q and Q+1 (M = 2, 4)", ok)

direct = quad(integrand(2, 1), [-inf, -2, 0, 2, inf]) / (2 * pi)
mp.dps = 30
u2 = [mp.re(r / 1j) for r in polyroots([mpq(a) for a in baxter_coeffs(2)][::-1])]
kin = -next(residues(2, 1))
full = kin + 1j * sum(dyn_res(2, 1, 1, u) for u in u2)
report("numerical integral for M = 2, Q = 1 equals the sum of its residues",
       close(direct, full, mpf(10) ** -10), f"{show(direct)}   {show(full)}")

# =====================================================================
section(f"4. Four-loop wrapping correction, M = 1..{MMAX}")
mp.dps = 100
c7, c4, c2 = wrapping_formula(2)
report("M = 2 reproduces the Konishi result 324 + 864 zeta(3) - 1440 zeta(5)",
       (c7, c4, c2) == (324, 864, -1440))
worst, values = mpf(0), {}
for M in range(1, MMAX + 1):
    val = 64 * mpq(S(M, 1)) ** 2 * summed(M, N=150 + 10 * max(0, M - 10))
    c7, c4, c2 = wrapping_formula(M)
    exp = mpq(c7) + mpq(c4) * zeta(3) + mpq(c2) * zeta(5)
    values[M] = val
    worst = max(worst, abs(val / exp - 1))
report("sum of residues agrees with C_7 + C_4 zeta(3) + C_2 zeta(5) to 20 digits",
       worst < mpf(10) ** -20, f"largest relative deviation {mp.nstr(worst, 2)}")
for M in (2, 4, 6, 8):
    if M in values:
        print(f"          M = {M}:  {show(values[M], 18)}")

# =====================================================================
section("5. Large M")
mp.dps = 30


def at_infinity(idx, A=11):
    """Nested sum at infinity from partial sums at even N, by solving for the
    coefficients of N^-a and N^-a log(N) in the tail."""
    pts = [100 + 24 * i for i in range(2 * A + 1)]
    inner = [mpf(1)] * (pts[-1] + 1)
    for a in reversed(idx):
        total, out = mpf(0), [mpf(0)]
        for k in range(1, pts[-1] + 1):
            total += (-1 if a < 0 and k % 2 else 1) * inner[k] / mpf(k) ** abs(a)
            out.append(total)
        inner = out
    rows = [[mpf(1)] + [x for a in range(1, A + 1) for x in (mpf(n) ** -a, mp.log(n) * mpf(n) ** -a)]
            for n in pts]
    return mp.lu_solve(mp.matrix(rows), mp.matrix([inner[n] for n in pts]))[0]


def S1c(x):
    return psi(0, 1 + x) + euler


mp.dps = 70
z2, z3, z5 = zeta(2), zeta(3), zeta(5)
targets = {(-2,): -z2 / 2, (-5,): -z5 * 15 / 16, (5,): z5, (4, 1): -z2 * z3 + 3 * z5,
           (3, -2): z2 * z3 / 4 - z5 * 51 / 32, (-2, -3): z2 * z3 * 21 / 8 - z5 * 67 / 16,
           (-2, -2, 1): z2 * z3 * 15 / 16 - z5 * 29 / 32}
report("listed values of the harmonic sums at infinity, to 15 digits",
       all(close(at_infinity(i), t, mpf(10) ** -15) for i, t in targets.items()))
mp.dps = 30
s21 = mp.nsum(lambda k: (-1) ** int(k) * S1c(k) / k ** 2, [1, inf])
z2z3 = 2 * 1 - 4 * 1 - 4 * Fraction(1, 4) + 4 * Fraction(21, 8) - 8 * Fraction(15, 16)
zz5 = -5 - 2 - 2 * Fraction(15, 16) + 4 * 3 + 4 * Fraction(51, 32) - 4 * Fraction(67, 16) \
    + 8 * Fraction(29, 32)
report("coefficient of S_1^2 vanishes at M = infinity, so the cusp dimension is unchanged",
       (z2z3, zz5) == (0, 0))
mp.dps = 30


def bracket(M):
    c7, c4, c2 = wrapping_formula(M)
    return (mpq(c7) + mpq(c4) * z3 + mpq(c2) * z5) / mpq(S(M, 1)) ** 2


print("          coefficient of S_1^2 at M = 10, 50, 250:  "
      + ",  ".join(mp.nstr(bracket(M), 5) for M in (10, 50, 250)))

# =====================================================================
section("6. Continuation to M = -1 + w and BFKL")
mp.dps = 40
za = lambda n: (mpf(2) ** (1 - n) - 1) * zeta(n)                 # zeta(-n) of the paper


def alt(a, x):                                                   # d_{-a}(x)
    return (zeta(a, 1 + x / 2) - zeta(a, (1 + x) / 2)) / mpf(2) ** a


def T(f, n=7):
    return taylor(f, 0, n)


# Laurent coefficients: only the pole parts of the sums matter up to 1/w^3
s1 = T(lambda w: -1 + w * S1c(w))                                # w S_1(-1+w)
inner = {
    "41": T(S1c), "3m2": T(lambda w: za(2) + alt(2, w)), "m2m3": T(lambda w: za(3) + alt(3, w)),
}
s21inf = s21
ds = 2 * mp.nsum(lambda k: (-1) ** int(k) * S1c(k) / k ** 3, [1, inf]) \
    + mp.nsum(lambda k: (-1) ** int(k) * (z2 - psi(1, 1 + k)) / k ** 2, [1, inf]) - za(2) * z2
report("S_{-2,1}(inf) = (5/6) zeta(-3) and 2 S_{-3,1}(inf) + S_{-2,2}(inf) = -(37/16) zeta(4)",
       close(s21, za(3) * 5 / 6, mpf(10) ** -15)
       and close(ds + za(2) * z2, -zeta(4) * 37 / 16, mpf(10) ** -15))
# bracket 2(-S_5 + S_-5 + 2 S_41 - 2 S_3,-2 + 2 S_-2,-3 - 4 S_-2,-2,1), powers w^-5, w^-4, ...
br = [mpf(0)] * 5
br[0] += 4
for k in range(4):
    br[1 + k] += 4 * -inner["41"][k]
for k in range(3):
    br[2 + k] += -4 * -inner["3m2"][k]
for k in range(2):
    br[3 + k] += 4 * inner["m2m3"][k]
br[3] += -8 * 2 * s21inf - 4 * z3                # last term: -4 zeta(3) S_-2, S_-2 ~ 1/w^2
br[4] += -8 * -ds
sq = mul(s1[:5], s1[:5])
wrap = [128 * c / 256 for c in mul(sq, br)]
paper = [2, 0, -8 * z2, 9 * z3, zeta(4) * 59 / 4]
report("poles w^-7 ... w^-3 of the wrapping part: 256 (2, 0, -8 zeta(2), 9 zeta(3), 59/4 zeta(4))",
       all(close(a, b, mpf(10) ** -12) for a, b in zip(wrap, paper)))
bethe = [-2, 0, 8 * z2, -13 * z3, -16 * zeta(4)]
total = [a + b for a, b in zip(wrap, bethe)]
report("adding the Bethe ansatz poles gives the LO and NLO BFKL prediction",
       all(close(a, b, mpf(10) ** -12)
           for a, b in zip(total, [0, 0, 0, -4 * z3, -zeta(4) * 5 / 4])))

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - START:.0f} s)")
sys.exit(1 if failed else 0)
