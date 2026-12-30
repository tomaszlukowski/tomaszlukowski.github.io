#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:1708.00445
M. Bullimore, H.-C. Kim, T. Lukowski, "Expanding the Bethe/Gauge Dictionary"

Run:   python check_1708.00445.py [Nmax]
Nmax   the largest length of the spin chain, 3, 4 or 5 (default 4)

Only the standard library is used (Python 3.8 or newer).  All parameters
(masses m_i, hbar, epsilon) are random (even) integers and the arithmetic with
fractions is exact, except where a line says "numerically".
"""
import cmath
import math
import random
import sys
import time
from fractions import Fraction as F
from itertools import combinations, permutations, product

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
        return 4
    if len(sys.argv) == 2 and sys.argv[1] in ("3", "4", "5"):
        return int(sys.argv[1])
    print("usage: python check_1708.00445.py [Nmax]   with Nmax = 3, 4 or 5")
    sys.exit(2)


NMAX = argument()
random.seed(170800445)


def rnd():
    """A random even integer, never zero (even, so that hbar/2 is an integer)."""
    return F(2 * random.choice((-1, 1)) * random.randint(500, 90000))


def masses(n):
    return [rnd() for _ in range(n)]


def matmul(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c) if x and y) for c in bt] for r in a]


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def subsets(n, k):
    return list(combinations(range(1, n + 1), k))


# --------------------------------------------------------------------------
# The gauge theory
# --------------------------------------------------------------------------

def zchiral(n, x, e):
    """Z^(n)(x): one-loop factor of a chiral multiplet."""
    r = F(1)
    if n < 0:
        for s in range(-n - 1):
            r *= x + (F(n, 2) + 1 + s) * e
    else:
        for s in range(n + 1):
            r /= x + (F(-n, 2) + s) * e
    return r


def stable(I, s, m, h):
    """S_I(sigma) for the unit permutation, with the sum over permutations of
    sigma (no factor 1/k!)."""
    k, n, h2, total = len(I), len(m), h / 2, 0
    if all(isinstance(x, F) and x.denominator == 1 for x in (*s, *m, h2)):
        s, m, h2 = [int(x) for x in s], [int(x) for x in m], int(h2)
    for t in permutations(s):
        num = den = 1
        for a in range(k):
            for i in range(1, n + 1):
                if i < I[a]:
                    num *= t[a] - m[i - 1] + h2
                elif i > I[a]:
                    num *= -t[a] + m[i - 1] + h2
            for b in range(a + 1, k):
                den *= (t[a] - t[b]) * (t[a] - t[b] - 2 * h2)
        total += F(num, den) if isinstance(num, int) and isinstance(den, int) else num / den
    return total


def stable_pi(pi, I, s, m, h):
    """S_I^(pi): S_{pi^-1(I)} with m_j -> m_pi(j)."""
    J = sorted(pi.index(i) + 1 for i in I)
    return stable(J, s, [m[p - 1] for p in pi], h)


def integrand_residue(fl, col, lev, m, h, e):
    """Residue of (-1)^P Z_V Z_Phi Z_X Z_Y for the flux fl at the pole
    sigma_a = m_{col_a} - h/2 - (n_a/2 - lev_a) e.  Returns (residue, sigma)."""
    k, n = len(fl), len(m)
    s = [m[col[a]] - h / 2 - (F(fl[a], 2) - lev[a]) * e for a in range(k)]
    r = F((-1) ** (k * k + n * sum(fl)))     # the sign (-1)^P, see the page
    for a in range(k):
        for b in range(a + 1, k):
            d, nab = s[a] - s[b], fl[a] - fl[b]
            r *= (-1) ** abs(nab + 1) * (d * d - e * e * nab * nab / 4)
    if r == 0:
        return F(0), s
    for a in range(k):
        for b in range(k):
            r *= zchiral(fl[a] - fl[b] - 2, s[a] - s[b] - h, e)
        for i in range(n):
            r *= zchiral(-fl[a], -s[a] + m[i] + h / 2, e)
            x = s[a] - m[i] + h / 2
            for l in range(fl[a] + 1):
                if not (i == col[a] and l == lev[a]):
                    r /= x + (F(-fl[a], 2) + (fl[a] - l)) * e
    return r, s


def fluxes(k, n):
    if k == 0:
        return [()] if n == 0 else []
    return [f for f in product(range(n + 1), repeat=k) if sum(f) == n]


def correlator(f, g, k, m, h, e, n, coincident=True, only=None):
    """Coefficient of q^n in <f, g> on the sphere (f at +, g at -)."""
    total = F(0)
    for fl in fluxes(k, n):
        for col in product(range(len(m)), repeat=k):
            distinct = len(set(col)) == k
            if (not distinct and not coincident) or (only == "coincident" and distinct):
                continue
            for lev in product(*[range(x + 1) for x in fl]):
                r, s = integrand_residue(fl, col, lev, m, h, e)
                if r == 0:
                    continue
                sp = [s[a] - e * fl[a] / 2 for a in range(k)]
                sm = [s[a] + e * fl[a] / 2 for a in range(k)]
                total += r * f(sp) * g(sm)
    return total / math.factorial(k)


one = lambda s: F(1)

# ==========================================================================
print("Checks for arXiv:1708.00445 (Expanding the Bethe/Gauge Dictionary), chains up to length %d" % NMAX)

section("1. The Heisenberg spin chain (Section 2)")
# states of n sites: tuples of 0 (down) and 1 (up); operators as matrices


def rmatrix(n, i, j, x, h):
    """R_ij(x) = (x + h P_ij)/(x + h) on n sites (numbered from 0)."""
    dim = 2 ** n
    mat = [[F(0)] * dim for _ in range(dim)]
    for v in range(dim):
        bi, bj = v >> i & 1, v >> j & 1
        w = v & ~(1 << i) & ~(1 << j) | bj << i | bi << j
        mat[v][v] += x / (x + h)
        mat[w][v] += h / (x + h)
    return mat


m, h = masses(3), abs(rnd())
R = lambda i, j: rmatrix(3, i, j, m[j] - m[i], h)
check("Yang-Baxter equation for R_ij(m_j - m_i)",
      matmul(matmul(R(0, 1), R(0, 2)), R(1, 2)) == matmul(matmul(R(1, 2), R(0, 2)), R(0, 1)))
x = rnd()
check("unitarity R_12(m) R_21(-m) = 1",
      matmul(rmatrix(2, 0, 1, x, h), rmatrix(2, 1, 0, -x, h)) == identity(4))
perm = [[F((v >> 1 | (v & 1) << 1) == w) for v in range(4)] for w in range(4)]
check("regularity: R(0) is the permutation", rmatrix(2, 0, 1, F(0), h) == perm)


def apply_monodromy(vec, s, m, h, row, col):
    """The entry (row, col) of M(s) = R_10(s-m_1) ... R_N0(s-m_N) in the
    auxiliary space, applied to a vector {state: coefficient}."""
    cur = {(st, col): c for st, c in vec.items()}
    for i in reversed(range(len(m))):
        x, new = s - m[i], {}
        for (st, aux), c in cur.items():
            new[(st, aux)] = new.get((st, aux), 0) + c * x / (x + h)
            st2 = st[:i] + (aux,) + st[i + 1:]
            new[(st2, st[i])] = new.get((st2, st[i]), 0) + c * h / (x + h)
        cur = new
    return {st: c for (st, aux), c in cur.items() if aux == row and c != 0}


def state_of(I, n):
    return tuple(int(i in I) for i in range(1, n + 1))


def normalisation(s, m, h):
    k, n = len(s), len(m)
    r = F((-1) ** (k * (k - 1) // 2 + k * n))
    for a in range(k):
        for mi in m:
            r *= s[a] - mi + h / 2
        for b in range(k):
            r /= s[a] - s[b] + h
    return r


ok = plain = True
for n in range(2, NMAX + 1):
    for k in range(1, n + 1):
        m, h, s = masses(n), abs(rnd()), masses(k)
        both = []
        for shift in (h / 2, 0):
            # B(sigma) creates one up spin; the argument of R_i0 is
            # sigma - hbar/2 - m_i (first case) or sigma - m_i (second case)
            vec = {(0,) * n: F(1)}
            for sa in reversed(s):
                vec = apply_monodromy(vec, sa - shift, m, h, 0, 1)
            nn = normalisation(s, m, h)
            both.append(all(stable(I, s, m, h) ==
                            (-1) ** sum(I) * nn * vec.get(state_of(I, n), F(0))
                            for I in subsets(n, k)))
        ok &= both[0]
        plain &= both[1]
check("the overlaps <I|B(s_1)...B(s_k)|Omega>, with R_i0(s - hbar/2 - m_i), give the closed "
      "formula for S_I(s), N <= %d" % NMAX, ok)
check("without the shift by hbar/2 they do not", not plain)

# --- power series in q: lists of coefficients -----------------------------
ORDER = 3                       # powers q^0 ... q^(ORDER-1)


def smul(a, b):
    c = [F(0)] * ORDER
    for i, x in enumerate(a):
        if x:
            for j in range(ORDER - i):
                c[i + j] += x * b[j]
    return c


def sconst(x):
    return [F(x)] + [F(0)] * (ORDER - 1)


def sadd(a, b, cb=1):
    return [x + cb * y for x, y in zip(a, b)]


def sinv(a):
    c = [1 / a[0]]
    for n in range(1, ORDER):
        c.append(-sum(a[j] * c[n - j] for j in range(1, n + 1)) / a[0])
    return c


def bethe_sides(s, m, h, a):
    """Both sides of the Bethe equation number a, multiplied out."""
    left, right = sconst(1), [F(0), F(1)] + [F(0)] * (ORDER - 2)
    for mi in m:
        left = smul(left, sadd(s[a], sconst(-mi + h / 2)))
        right = smul(right, sadd(s[a], sconst(-mi - h / 2)))
    for b in range(len(s)):
        if b != a:
            d = sadd(s[a], s[b], -1)
            left = smul(left, sadd(d, sconst(-h)))
            right = smul(right, sadd(d, sconst(h)))
    return left, right


def bethe_series(J, m, h):
    """The solution sigma^J(q) = m_J - hbar/2 + O(q) as a power series."""
    k = len(J)
    s = [sconst(m[j - 1] - h / 2) for j in J]
    diag = []
    for a in range(k):
        d = F(1)
        for i, mi in enumerate(m):
            if i != J[a] - 1:
                d *= s[a][0] - mi + h / 2
        for b in range(k):
            if b != a:
                d *= s[a][0] - s[b][0] - h
        diag.append(d)
    for n in range(1, ORDER):
        new = []
        for a in range(k):
            l, r = bethe_sides(s, m, h, a)
            new.append(-(l[n] - r[n]) / diag[a])
        for a in range(k):
            s[a][n] = new[a]
    return s


def stable_series(I, s, m, h):
    k, total = len(I), sconst(0)
    for t in permutations(s):
        r = sconst(1)
        for a in range(k):
            for i in range(1, len(m) + 1):
                if i < I[a]:
                    r = smul(r, sadd(t[a], sconst(-m[i - 1] + h / 2)))
                elif i > I[a]:
                    r = smul(r, sadd(sconst(m[i - 1] + h / 2), t[a], -1))
            for b in range(a + 1, k):
                d = sadd(t[a], t[b], -1)
                r = smul(r, sinv(smul(d, sadd(d, sconst(-h)))))
        total = sadd(total, r)
    return total


ok_bethe = ok_eig = True
number = 0
for n in range(2, min(NMAX, 5) + 1):
    for k in range(1, n):
        m, h, u = masses(n), abs(rnd()), rnd()
        states = subsets(n, k)
        # transfer matrix: T(u) = <down|M|down> + q <up|M|up>
        tm = {}
        for I in states:
            for aux, power in ((0, 0), (1, 1)):
                out = apply_monodromy({state_of(I, n): F(1)}, u - h / 2, m, h, aux, aux)
                for J in states:
                    tm[J, I, power] = out.get(state_of(J, n), F(0))
        for J in states if n < 4 else random.sample(states, 2):
            s = bethe_series(J, m, h)
            number += 1
            ok_bethe &= all(x == y for x, y in (bethe_sides(s, m, h, a) for a in range(k)))
            psi = {I: [(-1) ** sum(I) * c for c in stable_series(I, s, m, h)] for I in states}
            image = {}
            for K in states:
                tot = sconst(0)
                for I in states:
                    tot = sadd(tot, [tm[K, I, 0] * c for c in psi[I]])
                    tot = sadd(tot, [F(0)] + [tm[K, I, 1] * c for c in psi[I][:-1]])
                image[K] = tot
            ref = next(K for K in states if any(psi[K]))
            ok_eig &= all(smul(image[K], psi[ref]) == smul(image[ref], psi[K]) for K in states)
check("Bethe equations: a solution m_J - hbar/2 + O(q) for every subset J tried (%d), "
      "as a series up to q^%d" % (number, ORDER - 1), ok_bethe)
check("S_I(sigma^J) are the components of eigenvectors of the twisted transfer matrix, "
      "up to q^%d" % (ORDER - 1), ok_eig)

# --- homogeneous chain, numerically ---------------------------------------


def hamiltonian(n, k, h, q):
    states = [state_of(I, n) for I in subsets(n, k)]
    mat = [[0j] * len(states) for _ in states]
    for c, st in enumerate(states):
        for i in range(n):
            j = (i + 1) % n
            new = list(st)
            new[i], new[j] = st[j], st[i]
            # site N+1 is site 1 with |down> multiplied by q
            w = 1
            if i == n - 1 and st[i] != st[j]:
                w = q if st[i] == 0 else 1 / q
            mat[c][c] += 1 / h
            mat[states.index(tuple(new))][c] -= w / h
    return mat


def newton(n, k, h, q, s):
    """Newton iteration for the logarithmic-free form of the Bethe equations."""
    def eqs(s):
        out = []
        for a in range(k):
            l, r = (s[a] + h / 2) ** n, q * (s[a] - h / 2) ** n
            for b in range(k):
                if b != a:
                    l *= s[a] - s[b] - h
                    r *= s[a] - s[b] + h
            out.append(l - r)
        return out
    for _ in range(80):
        f = eqs(s)
        jac = []
        for b in range(k):
            t = list(s)
            t[b] += 1e-7
            jac.append([(x - y) / 1e-7 for x, y in zip(eqs(t), f)])
        if k == 1:
            step = [f[0] / jac[0][0]]
        else:
            (a, c), (b, d) = jac
            det = a * d - b * c
            if det == 0:
                return None
            step = [(f[0] * d - f[1] * b) / det, (a * f[1] - c * f[0]) / det]
        s = [x - y for x, y in zip(s, step)]
        if max(abs(x) for x in s) > 1e6:
            return None
        if max(abs(y) for y in step) < 1e-12 * max(1, max(abs(x) for x in s)):
            return s
    return None


ok_h = ok_count = True
for n, k in ((3, 1), (4, 1), (3, 2), (4, 2)):
    h, q = 0.83, cmath.exp(0.7j)
    mat = hamiltonian(n, k, h, q)
    found = []
    for _ in range(3000):
        if len(found) == len(mat):
            break
        size = random.choice((1, 2, 5))
        s = newton(n, k, h, q, [complex(random.uniform(-size, size), random.uniform(-size, size))
                                for _ in range(k)])
        if s is None or (k == 2 and abs(s[0] - s[1]) < 1e-6):
            continue
        if min(min(abs(x - h / 2), abs(x + h / 2)) for x in s) < 1e-6:
            continue
        if all(min(max(abs(s[a] - t[p[a]]) for a in range(k))
                   for p in permutations(range(k))) > 1e-5 for t in found):
            found.append(s)
            en = sum(h / (h * h / 4 - x * x) for x in s)
            psi = [(-1) ** sum(I) * stable(I, s, [0.0] * n, h) for I in subsets(n, k)]
            err = max(abs(sum(mat[r][c] * psi[c] for c in range(len(psi))) - en * psi[r])
                      for r in range(len(psi)))
            ok_h &= err < 1e-7 * max(abs(p) for p in psi)
    ok_count &= len(found) == len(mat)
check("homogeneous chain, (N,k) = (3,1), (4,1), (3,2), (4,2): H psi = E psi with "
      "E = sum hbar/(hbar^2/4 - sigma^2) (numerically)", ok_h)
check("the Bethe equations give all binomial(N,k) eigenvectors there (numerically)", ok_count)

section("2. Correlation functions on the sphere (Section 3.2)")


def gamma1_ratio(x, y, e):
    """Gamma_1(x)/Gamma_1(y) for real x, y > 0."""
    return e ** ((x - y) / e) * math.gamma(x / e) / math.gamma(y / e)


ok = True
for n in range(-5, 5):
    x, e = 5.37, 0.71
    ex = zchiral(n, F("5.37"), F("0.71"))
    ok &= abs(gamma1_ratio(x - n * e / 2, x + n * e / 2 + e, e) / float(ex) - 1) < 1e-9
check("Z^(n) as a ratio of Gamma_1 functions is the finite product, -5 <= n <= 4 (numerically)", ok)
ok = True
for n in range(5):
    x, e = rnd(), rnd()
    ok &= (zchiral(-n - 2, x, e) * zchiral(n - 2, -x, e)
           == (-1) ** (n + 1) * (x * x - e * e * n * n / 4))
check("vector multiplet: Z^(-n-2)(s) Z^(n-2)(-s) = (-1)^(n+1) (s^2 - e^2 n^2/4), n <= 4", ok)

m, h, e = masses(3), rnd(), rnd()


def poly(d, c):
    return lambda s: sum(c[j] * sum(x ** j for x in s) for j in range(d + 1)) if s else F(1)


ok = zero = True
for n in range(1, NMAX + 1):
    mm = masses(n)
    for d1 in range(2 * n):
        for d2 in range(2 * n):
            f, g = poly(d1, masses(2 * n)), poly(d2, masses(2 * n))
            if d1 + d2 <= 2 * n - 1:
                v = [correlator(f, g, 1, mm, h, e, fl) for fl in (1, 2)]
                if d1 + d2 < 2 * n - 1:
                    zero &= v == [0, 0]
                else:
                    ok &= 0 not in v
check("k = 1, N <= %d: no instanton corrections (q, q^2) if deg f + deg g < 2N - 1" % NMAX, zero)
check("they are present when deg f + deg g = 2N - 1", ok)
CASES = [(n, 1, 3) for n in range(1, NMAX + 1)] + [(2, 2, 2), (3, 2, 2)]
if NMAX > 3:
    CASES += [(4, 2, 1), (3, 3, 1)]
if NMAX > 4:
    CASES += [(5, 2, 1), (4, 3, 1)]
ok = True
for n, k, qmax in CASES:
    mm = masses(n)
    for fl in range(1, qmax + 1):
        ok &= correlator(one, one, k, mm, h, e, fl) == 0
check("<1> on the sphere is independent of q: (N, k) = %s" %
      ", ".join("(%d,%d)" % c[:2] for c in CASES), ok)
ok = nontrivial = True
for n, k, qmax in ((3, 2, 2), (4, 2, 1)):
    mm = masses(n)
    f = lambda s: s[0] ** 2 * s[1] ** 2 * (s[0] + s[1] + 1)
    for fl in range(1, qmax + 1):
        ok &= correlator(f, f, k, mm, h, e, fl, only="coincident") == 0
        nontrivial &= correlator(f, f, k, mm, h, e, fl) != 0
check("k = 2: poles with coinciding flavours cancel between flux sectors, so the subsets I "
      "suffice", ok and nontrivial)

ok1 = ok2 = True
for n in (1, 2, 3):
    mm = masses(n)

    def up(x):
        r = F(1)
        for mi in mm:
            r *= x - mi + h / 2
        return r

    def down(x):
        r = F(1)
        for mi in mm:
            r *= x - mi - h / 2
        return r
    c1, c2 = masses(8), masses(8)
    f, g = (lambda x: c1[0] + c1[1] * x + c1[2] * x ** 3), (lambda x: c2[0] + c2[1] * x + x ** 4)
    for fl in range(3):
        a = correlator(lambda s: f(s[0]) * up(s[0]), lambda s: g(s[0]), 1, mm, h, e, fl)
        b = correlator(lambda s: f(s[0] - e) * down(s[0]), lambda s: g(s[0]), 1, mm, h, e, fl - 1) if fl else 0
        ok1 &= a == b
        a = correlator(lambda s: f(s[0]), lambda s: g(s[0]) * up(s[0]), 1, mm, h, e, fl)
        b = correlator(lambda s: f(s[0]), lambda s: g(s[0] + e) * down(s[0]), 1, mm, h, e, fl - 1) if fl else 0
        ok2 &= a == b
check("twisted chiral ring relation for the insertion at +, N <= 3, up to q^2", ok1)
check("twisted chiral ring relation for the insertion at -, N <= 3, up to q^2", ok2)

section("3. Quasi-maps and vortex partition functions (Sections 3.2-3.4)")


def euler(weights):
    """Product of w^(-multiplicity): the contribution of a fixed point."""
    r = F(1)
    for w, mult in weights:
        if mult > 0:
            r /= w
        else:
            r *= w
    return r


ok = okm = True
for n in (2, 3):
    mm = masses(n)
    for fl in range(1, 5):
        for i in range(n):
            for r in range(fl + 1):
                w = []
                for j in range(n):
                    w += [(mm[i] - mm[j] + (r - s) * e, 1) for s in range(fl + 1)]
                    w += [(-mm[i] + mm[j] + h - (r - s) * e, -1) for s in range(1, fl)]
                w.append((-h, -1))
                # the weight 0 of the gauge direction cancels the -1
                w.remove((F(0), 1))
                res = integrand_residue((fl,), (i,), (r,), mm, h, e)[0]
                ok &= euler(w) == -(-1) ** (n * fl) * res
                # printed product over s = 1 ... n-2 instead of 0 ... n-2
                sig = mm[i] - h / 2 - (F(fl, 2) - r) * e
                extra = F(1)
                for j in range(n):
                    if fl >= 2:
                        extra *= -sig + mm[j] + h / 2 - F(fl - 2, 2) * e
                okm &= fl < 2 or extra != 1
check("k = 1: the fixed points of CP^(N(n+1)-1) reproduce the residues, up to the sign "
      "-(-1)^(Nn); N = 2, 3, n <= 4", ok)


def index_weights(fl, s, mm, h, e):
    """The virtual tangent space of M_n, weights at sigma = s."""
    k, w = len(fl), []
    for b in range(k):
        for mj in mm:
            w += [(s[b] - mj + h / 2 + (F(fl[b], 2) - t) * e, 1) for t in range(fl[b] + 1)]
            w += [(-s[b] + mj + h / 2 - (F(fl[b], 2) - t - 1) * e, -1) for t in range(fl[b] - 1)]
        for c in range(k):
            nbc, d = fl[b] - fl[c], s[b] - s[c]
            if nbc > 0 or b == c:
                w += [(d - h + (F(nbc, 2) - t - 1) * e, 1) for t in range(nbc - 1)]
                w += [(-d - h + (F(nbc, 2) - t) * e, -1) for t in range(nbc + 1)]
                w += [(d - (F(nbc, 2) - t) * e, -1) for t in range(nbc + 1)]
                w += [(-d - (F(nbc, 2) - t - 1) * e, 1) for t in range(nbc - 1)]
    return w


ok = True
for n, fl in ((2, (1, 2)), (3, (1, 2)), (3, (1, 3)), (3, (2, 4)), (3, (1, 2, 3))):
    mm, k = masses(n), len(fl)
    if k > n:
        continue
    signs = set()
    for col in permutations(range(n), k):
        for _ in range(3):
            lev = tuple(random.randint(0, x) for x in fl)
            res, s = integrand_residue(fl, col, lev, mm, h, e)
            w = index_weights(fl, s, mm, h, e)
            for _ in range(k):          # Cartan directions: +k and -k zero weights
                w.remove((F(0), 1))
                w.remove((F(0), -1))
            ratio = euler(w) / res if res else None
            signs.add(ratio)
    ok &= len(signs) == 1 and signs <= {1, -1}
check("k = 2, 3: the equivariant index of the virtual tangent bundle gives the residues, up to "
      "one sign for each flux", ok)


def vortex_abelian(i, n, mm, h, e):
    r = F(1)
    for mj in mm:
        for l in range(1, n + 1):
            r *= (mm[i] - mj - h - (l - 1) * e) / (mm[i] - mj - l * e)
    return r


def weight(I, mm, h):
    r = F(1)
    for i in I:
        for j in range(len(mm)):
            if j not in I:
                r *= (mm[i] - mm[j]) * (h - mm[i] + mm[j])
    return r


def vortex(I, n, mm, h, e, f=one):
    """Coefficient of q^n of <f>_{v_I}, normalised at q = 0."""
    tot = F(0)
    for fl in fluxes(len(I), n):
        r, s = integrand_residue(fl, I, (0,) * len(I), mm, h, e)
        tot += r * f([s[a] - e * fl[a] / 2 for a in range(len(I))])
    return weight(I, mm, h) * tot


ok = True
for n in range(1, NMAX + 1):
    mm = masses(n)
    ok &= all(vortex((i,), fl, mm, h, e) == vortex_abelian(i, fl, mm, h, e)
              for i in range(n) for fl in range(5))
check("k = 1: V_i(q) from based quasi-maps is the printed hypergeometric series, up to q^4", ok)


def gamma_shift(x, l, e):
    """Gamma_1(x + l e)/Gamma_1(x)."""
    r = F(1)
    for j in range(abs(l)):
        r = r * (x + j * e) if l > 0 else r / (x - (j + 1) * e)
    return r


ok = True
for n, k in ((2, 1), (3, 1), (3, 2), (4, 2), (4, 3)):
    mm = masses(n)
    for I in list(combinations(range(n), k))[:3]:
        for fl in product(range(3), repeat=k):
            # ratio of the residues at sigma_a = m_I - h/2 - n_a e and at n = 0
            s0 = [mm[i] - h / 2 for i in I]
            r = F((-1) ** (n * sum(fl)))
            for a in range(k):
                for i in range(n):
                    x = s0[a] - mm[i] + h / 2
                    if i == I[a]:
                        for j in range(1, fl[a] + 1):
                            r /= -j * e
                    else:
                        r *= gamma_shift(x, -fl[a], e)
                    r *= gamma_shift(-s0[a] + mm[i] + h / 2, fl[a], e)
                for b in range(k):
                    nab = fl[a] - fl[b]
                    if a != b:
                        r *= gamma_shift(s0[a] - s0[b] + e, -nab, e)
                    r /= gamma_shift(s0[b] - s0[a] + h, nab, e)
            res = integrand_residue(fl, I, (0,) * k, mm, h, e)[0]
            ok &= r == weight(I, mm, h) * res
check("the integral with Gamma_1 functions has the same residues, (N,k) = (2,1) ... (4,3)", ok)

ok = okf = True
for n, k, qmax in ((2, 1, 3), (3, 1, 3), (3, 2, 2), (4, 2, 2 if NMAX > 4 else 1)):
    mm = masses(n)
    f = lambda s: math.prod(x ** 3 + 2 for x in s) * (1 + sum(s))
    g = lambda s: math.prod(x * x - 5 for x in s) * (3 + sum(x * x for x in s))
    for fl in range(qmax + 1):
        for ff, gg, plain in ((one, one, True), (f, g, False)):
            tot = F(0)
            for I in combinations(range(n), k):
                for a in range(fl + 1):
                    tot += (vortex(I, a, mm, h, e, ff) * vortex(I, fl - a, mm, h, -e, gg)
                            / weight(I, mm, h))
            same = tot == correlator(ff, gg, k, mm, h, e, fl)
            if plain:
                ok &= same
            else:
                okf &= same
check("factorisation: <1> = sum_I V_I(q,e) V_I(q,-e)/w_I, up to q^3 (k = 1) and q^2 (k = 2)", ok)
check("the same with polynomials inserted at + and -", okf)

section("4. The stable basis and defects (Section 4)")

# --- T*CP^1 ---------------------------------------------------------------
mu, h2 = rnd(), rnd()
mm = [mu, -mu]
S1 = lambda x: stable((1,), [x], mm, h2)
S2 = lambda x: stable((2,), [x], mm, h2)
xs = [rnd() for _ in range(4)]
check("T*CP^1: S_1 = -s - m + h/2, S_2 = s - m + h/2 and [CP^1] = S_1 - S_2 = -2s",
      all(S1(x) == -x - mu + h2 / 2 and S2(x) == x - mu + h2 / 2 and S1(x) - S2(x) == -2 * x
          for x in xs))
D = -2 * mu + h2
lin = lambda x: xs[0] + xs[1] * x
check("expansion f = [f(m - h/2) S_1 + f(-m + h/2) S_2]/(-2m + h) for f of degree 1",
      all(lin(x) == (lin(mu - h2 / 2) * S1(x) + lin(-mu + h2 / 2) * S2(x)) / D for x in xs))

# --- orbifold: count which zero modes are removed or added ----------------


def lowest(shift, start, n, sign):
    """Lowest exponent left by the Z_N projection: modes l >= start with
    shift + sign*l divisible by N."""
    l = start
    while (shift + sign * l) % n:
        l += 1
    return (shift + sign * l) // n * sign


def orbifold(I, s, mm, h, sign):
    """Insertion produced by the orbifold at + (sign 1) or - (sign -1)."""
    n, k, total = len(mm), len(I), F(0)
    for t in permutations(s):
        r = F(1)
        for a in range(k):
            for i in range(1, n + 1):
                r *= (t[a] - mm[i - 1] + h / 2) ** lowest(I[a] - i, 0, n, sign)
                r *= (-t[a] + mm[i - 1] + h / 2) ** lowest(i - I[a], 0, n, sign)
            for b in range(k):
                if a != b:
                    d = t[a] - t[b]
                    r *= (d - h) ** (lowest(I[a] - I[b], 1, n, sign) - 1)
                    r /= d ** lowest(I[a] - I[b], 0, n, sign)
        total += r
    return total


okp = okm = okc = True
for n in range(2, NMAX + 1):
    for k in range(1, n + 1):
        mm, h, s = masses(n), rnd(), masses(k)
        sg = (-1) ** (k * (k - 1) // 2)
        rev = list(range(n, 0, -1))
        for I in subsets(n, k):
            okp &= orbifold(I, s, mm, h, 1) == sg * stable(I, s, mm, h)
            okm &= orbifold(I, s, mm, h, -1) in (stable_pi(rev, I, s, mm, h),
                                                -stable_pi(rev, I, s, mm, h))
            okc &= (stable(I, [-x for x in s], [-x for x in mm], h)
                    == stable_pi(rev, I, s, mm, h))
check("the Z_N orbifold at + inserts S_I(s), up to the sign (-1)^(k(k-1)/2), N <= %d" % NMAX, okp)
check("the Z_N orbifold at - inserts S_I for the reversed permutation, up to a sign", okm)
check("s -> -s, m -> -m turns S_I into S_I for the reversed permutation", okc)

# --- Bethe wavefunctions from the cigar, epsilon -> 0 ----------------------
# Laurent series in epsilon: dictionary-free lists, first power EMIN
EN = 6


class Ser:
    """Truncated Laurent series in epsilon: e^low (c_0 + c_1 e + ...)."""

    def __init__(self, low, c):
        self.low, self.c = low, (c + [F(0)] * EN)[:EN]

    def __mul__(self, o):
        c = [F(0)] * EN
        for i, x in enumerate(self.c):
            if x:
                for j in range(EN - i):
                    c[i + j] += x * o.c[j]
        return Ser(self.low + o.low, c)

    def __add__(self, o):
        low = min(self.low, o.low)
        a = [F(0)] * (self.low - low) + self.c
        b = [F(0)] * (o.low - low) + o.c
        return Ser(low, [x + y for x, y in zip((a + [F(0)] * EN)[:EN], (b + [F(0)] * EN)[:EN])])


def slin(a, b):
    """a + b*epsilon"""
    return Ser(0, [F(a), F(b)]) if a else Ser(1, [F(b)])


def sreciprocal(x):
    c = [1 / x.c[0]]
    for n in range(1, EN):
        c.append(-sum(x.c[j] * c[n - j] for j in range(1, n + 1)) / x.c[0])
    return Ser(-x.low, c)


def cigar(I, J, n, mm, h, extra=0):
    """w_J times the q^n part of <S_I> (I = None: <1>) with vacuum v_J, as a
    series in epsilon.  The sign is P = k^2 + (N + extra) sum_a n_a."""
    k, nn = len(J), len(mm)
    total = Ser(0, [F(0)])
    for fl in fluxes(k, n):
        s0 = [mm[j - 1] - h / 2 for j in J]
        r = Ser(0, [F((-1) ** (k * k + (nn + extra) * n))])

        def chiral(r, c, x0, x1):       # factor Z^(c)(x0 + x1 e)
            if c < 0:
                for l in range(-c - 1):
                    r = r * slin(x0, x1 + F(c, 2) + 1 + l)
            else:
                for l in range(c + 1):
                    w = x1 - F(c, 2) + l
                    if x0 or w:         # the pole itself is dropped
                        r = r * sreciprocal(slin(x0, w))
            return r
        for a in range(k):
            for b in range(k):
                d0, nab = s0[a] - s0[b], fl[a] - fl[b]
                if a < b:
                    r = r * Ser(0, [F((-1) ** abs(nab + 1))]) * slin(d0, 0) * slin(d0, -nab)
                r = chiral(r, nab - 2, d0 - h, F(-nab, 2))
            for i in range(nn):
                r = chiral(r, fl[a], s0[a] - mm[i] + h / 2, F(-fl[a], 2))
                r = chiral(r, -fl[a], -s0[a] + mm[i] + h / 2, F(fl[a], 2))
        if I is not None:
            tot = Ser(0, [F(0)])
            for t in permutations(range(k)):
                p = Ser(0, [F(1)])
                for a in range(k):
                    for i in range(1, nn + 1):
                        if i < I[a]:
                            p = p * slin(s0[t[a]] - mm[i - 1] + h / 2, -fl[t[a]])
                        elif i > I[a]:
                            p = p * slin(-s0[t[a]] + mm[i - 1] + h / 2, fl[t[a]])
                    for b in range(a + 1, k):
                        d0, d1 = s0[t[a]] - s0[t[b]], fl[t[b]] - fl[t[a]]
                        p = p * sreciprocal(slin(d0, d1) * slin(d0 - h, d1))
                tot = tot + p
            r = r * tot
        total = total + r
    w = weight(tuple(j - 1 for j in J), mm, h)
    return total * Ser(0, [w])


ok, number = True, 0
for n, k in ((2, 1), (3, 1), (3, 2)) + (((4, 2),) if NMAX > 3 else ()):
    mm, h = masses(n), rnd()
    for J in subsets(n, k)[:4]:
        den = [cigar(None, J, a, mm, h) for a in range(ORDER)]
        roots = bethe_series(J, mm, h)
        for I in subsets(n, k)[:4]:
            num = [cigar(I, J, a, mm, h) for a in range(ORDER)]
            quot = []                   # num/den as a series in q (den_0 = 1)
            for a in range(ORDER):
                t = num[a]
                for b in range(1, a + 1):
                    t = t + Ser(0, [F(-1)]) * den[b] * quot[a - b]
                quot.append(t)
            want = stable_series(I, roots, mm, h)
            for a in range(ORDER):
                x = quot[a]
                coeff = dict((x.low + j, c) for j, c in enumerate(x.c))
                ok &= all(c == 0 for p, c in coeff.items() if p < 0)
                ok &= coeff.get(0, F(0)) == want[a]
            number += 1
check("epsilon -> 0: <S_I>_{v_J}/<1>_{v_J} is finite and equals S_I on the solution sigma^J(q) of "
      "the Bethe equations, up to q^%d (%d pairs I, J)" % (ORDER - 1, number), ok)

mm, h = masses(3), rnd()
roots = bethe_series((1, 2), mm, h)
val = {}
for extra in (0, 3):
    x = cigar((1, 2), (1, 2), 1, mm, h, extra) + (
        Ser(0, [F(-1)]) * cigar(None, (1, 2), 1, mm, h, extra) * cigar((1, 2), (1, 2), 0, mm, h))
    val[extra] = dict((x.low + j, c) for j, c in enumerate(x.c)).get(0, F(0))
want = stable_series((1, 2), roots, mm, h)[1]
check("k = 2: this needs the sign P = k^2 + N sum n; with k + N + 1 in place of N one gets q -> -q",
      want != 0 and val[0] == want and val[3] == -want)

section("5. The R-matrix from the stable basis (Section 6)")


def inner(p1, I, p2, J, mm, h, n, e):
    """The q^n part of < S_I^(p1), S_J^(p2) > = < S_I^(p1), S_J^(reversed p2) >."""
    f = lambda s: stable_pi(p1, I, s, mm, h)
    g = lambda s: stable_pi(p2[::-1], J, s, mm, h)
    return correlator(f, g, len(I), mm, h, e, n, coincident=False)


def gram(p1, p2, k, mm, h):
    """The matrix of all <S_I^(p1), S_J^(p2)> at zero flux: a sum over the vacua."""
    st = subsets(len(mm), k)
    left, right = [[] for _ in st], [[] for _ in st]
    for col in combinations(range(len(mm)), k):
        r, s = integrand_residue((0,) * k, col, (0,) * k, mm, h, F(1))
        for a, I in enumerate(st):
            left[a].append(r * stable_pi(p1, I, s, mm, h))
            right[a].append(stable_pi(p2[::-1], I, s, mm, h))
    return [[sum(x * y for x, y in zip(f, g)) for g in right] for f in left]


ok = True
for n in range(1, NMAX + 1):
    mm, h = masses(n), rnd()
    for k in range(n + 1):
        for _ in range(2):
            p = random.sample(range(1, n + 1), n)
            ok &= gram(p, p, k, mm, h) == identity(math.comb(n, k))
check("orthonormality <S_I^(pi), S_J^(pi)> = delta_IJ, N <= %d, all k, random pi" % NMAX, ok)

ok = True
for n, k, qmax in ((2, 1, 3), (3, 1, 2), (3, 2, 1)) + (((4, 2, 1),) if NMAX > 4 else ()):
    mm, h, e = masses(n), rnd(), rnd()
    for _ in range(4):
        p1, p2 = (random.sample(range(1, n + 1), n) for _ in range(2))
        I, J = random.choice(subsets(n, k)), random.choice(subsets(n, k))
        ok &= all(inner(p1, I, p2, J, mm, h, a, e) == 0 for a in range(1, qmax + 1))
check("these correlation functions do not depend on q (random I, J, pi, pi')", ok)

mm, h = masses(2), rnd()
d = mm[1] - mm[0] + h
check("the table for N = 2: 1, (m1-m2)/(m2-m1+h), h/(m2-m1+h), 1",
      gram([2, 1], [1, 2], 0, mm, h) == [[1]] and gram([2, 1], [1, 2], 2, mm, h) == [[1]]
      and gram([2, 1], [1, 2], 1, mm, h) == [[(mm[0] - mm[1]) / d, h / d],
                                             [h / d, (mm[0] - mm[1]) / d]])


def elementary(i, j, mm, h, k):
    """R_ij(m_j - m_i) on the states |I>, |I| = k; i, j label the masses."""
    st, x = subsets(len(mm), k), mm[j - 1] - mm[i - 1]
    mat = [[F(0)] * len(st) for _ in st]
    for a, I in enumerate(st):
        J = tuple(sorted({i: j, j: i}.get(c, c) for c in I))
        mat[a][a] += x / (x + h)
        mat[st.index(J)][a] += h / (x + h)
    return mat


def compose(p, q):
    return [p[x - 1] for x in q]


def inverse(p):
    return [p.index(i + 1) + 1 for i in range(len(p))]


def transposition(i, j, n):
    t = list(range(1, n + 1))
    t[i - 1], t[j - 1] = j, i
    return t


def adjacent_word(p, rng):
    """Positions a such that p = s_{a1} s_{a2} ..., a random reduced word."""
    p, word = list(p), []
    while True:
        des = [a for a in range(1, len(p)) if p[a - 1] > p[a]]
        if not des:
            return word[::-1]
        a = rng.choice(des)
        p[a - 1], p[a] = p[a], p[a - 1]
        word.append(a)


def weyl(p1, p2, k, mm, h, rng):
    """R^(p1,p2): walk from the ordering p2 to the ordering p1 by exchanging
    neighbours; exchanging the masses x, y (x on the left) gives R_xy(m_y - m_x)."""
    order, mat = list(p2), identity(math.comb(len(mm), k))
    for a in adjacent_word(compose(inverse(p2), p1), rng):
        x, y = order[a - 1], order[a]
        mat = matmul(elementary(x, y, mm, h, k), mat)
        order[a - 1], order[a] = y, x
    assert order == list(p1)
    return mat


def signed(p1, p2, k, mm, h):
    st = subsets(len(mm), k)
    g = gram(p1, p2, k, mm, h)
    s1 = [sum(p1.index(i) + 1 for i in I) for I in st]
    s2 = [sum(p2.index(i) + 1 for i in I) for I in st]
    return [[(-1) ** (s1[a] + s2[b]) * g[a][b] for b in range(len(st))] for a in range(len(st))]


ok, number = True, 0
for n in range(2, NMAX + 1):
    mm, h = masses(n), rnd()
    allp = [list(p) for p in permutations(range(1, n + 1))]
    pairs = [(a, b) for a in allp for b in allp]
    for p1, p2 in pairs if n < 4 else random.sample(pairs, 25):
        for k in range(n + 1):
            number += 1
            ok &= signed(p1, p2, k, mm, h) == weyl(p1, p2, k, mm, h, random)
check("signs (-1)^(|pi+^-1(I)| + |pi-^-1(J)|) times <S_I^(pi+), S_J^(pi-)> = Weyl R-matrix, "
      "N <= %d (%d matrices, all pairs for N <= 3)" % (NMAX, number), ok)

# the example of the paper
word = ((2, 5), (3, 4), (2, 4), (2, 3))
target, idp = [1, 4, 3, 5, 2], [1, 2, 3, 4, 5]
p = idp
for t in word:
    p = compose(p, transposition(t[0], t[1], 5))
check("(25)(34)(24)(23) = {1,4,3,5,2}", p == target)
mm, h = masses(5), rnd()
ok = True
for k in range(6):
    mat = identity(math.comb(5, k))
    for i, j in word:
        mat = matmul(mat, elementary(i, j, mm, h, k))
    ok &= mat == signed(target, idp, k, mm, h)
check("the example for N = 5: R_25 R_34 R_24 R_23 equals the matrix of correlation functions, "
      "k = 0, ..., 5", ok)

okj = oku = oky = True
for n in range(3, NMAX + 1):
    mm, h = masses(n), rnd()
    for k in range(1, n):
        a, b, c = (random.sample(range(1, n + 1), n) for _ in range(3))
        okj &= matmul(gram(a, b, k, mm, h), gram(b, c, k, mm, h)) == gram(a, c, k, mm, h)
        oku &= matmul(gram(a, b, k, mm, h), gram(b, a, k, mm, h)) == identity(math.comb(n, k))
        E = lambda i, j: elementary(i, j, mm, h, k)
        oky &= (matmul(matmul(E(1, 2), E(1, 3)), E(2, 3))
                == matmul(matmul(E(2, 3), E(1, 3)), E(1, 2)))
check("composition of Janus interfaces: inserting the complete set S_I^(pi) gives "
      "J_ab J_bc = J_ac", okj)
check("unitarity J_ab J_ba = 1", oku)
check("Yang-Baxter equation for J_12, J_13, J_23", oky)

section("6. Supports of the thimble boundary conditions (Section 5)")


def leq(I, J, p):
    """v_I <= v_J for the ordering m^3_p(1) < m^3_p(2) < ...: componentwise."""
    a, b = (sorted(p.index(i) for i in X) for X in (I, J))
    return all(x <= y for x, y in zip(a, b))


ok = okd = True
for n in range(2, NMAX + 1):
    for k in range(1, n + 1):
        mm, h = masses(n), rnd()
        p = random.sample(range(1, n + 1), n)
        for I in subsets(n, k):
            for J in subsets(n, k):
                val = stable_pi(p, I, [mm[j - 1] - h / 2 for j in J], mm, h)
                ok &= (val != 0) == leq(I, J, p)
                if I == J:
                    # half of the tangent weights: directions flowing into v_I
                    w = F(1)
                    for i in I:
                        for j in range(1, n + 1):
                            if j not in I:
                                x = mm[i - 1] - mm[j - 1]
                                w *= x if p.index(j) < p.index(i) else h - x
                    okd &= val in (w, -w)
check("S_I^(pi) at the vacuum v_J is non-zero exactly for v_I <=_pi v_J, N <= %d" % NMAX, ok)
check("at v_I it is, up to a sign, the product of the weights of half of the tangent space", okd)


def flow_test(n, p):
    """k = 1: a point of T*CP^(N-1) comes from v_i (tau -> -infinity) if and only if
    X_j = 0 for j before i, X_i != 0 and Y_j = 0 for j after or equal to i."""
    m3 = [0] * n
    for pos, j in enumerate(p):
        m3[j - 1] = pos
    for i in range(1, n + 1):
        for _ in range(20):
            X = [random.choice((0, 0, 1, 2, -3)) for _ in range(n)]
            Y = [random.choice((0, 0, 1, 2, -3)) for _ in range(n)]
            if not any(X) or sum(x * y for x, y in zip(X, Y)):
                continue
            # X_j -> X_j e^(m_j tau) up to a common factor; X_j Y_l -> e^((m_j - m_l) tau)
            first = min(m3[j] for j in range(n) if X[j])
            limit = p[first]
            finite = all(m3[l] <= first - 1 for l in range(n) if Y[l])
            flows = finite and limit == i
            before, after = p[:p.index(i)], p[p.index(i):]
            described = (X[i - 1] != 0 and all(X[j - 1] == 0 for j in before)
                         and all(Y[j - 1] == 0 for j in after))
            if flows != described:
                return False
            if described and any(X[j - 1] for j in before) | any(Y[j - 1] for j in after[1:]):
                return False
    return True


check("k = 1: points flowing out of v_i have X_j = 0 (j before i) and Y_j = 0 (j after i), the "
      "support of S_i", all(flow_test(n, random.sample(range(1, n + 1), n))
                             for n in range(2, NMAX + 1) for _ in range(5)))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
