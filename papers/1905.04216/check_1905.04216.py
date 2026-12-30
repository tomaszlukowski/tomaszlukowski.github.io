#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:1905.04216
D. Damgaard, L. Ferro, T. Lukowski, M. Parisi, "The Momentum Amplituhedron"

Run:   python check_1905.04216.py [nmax]
nmax   the largest n for which positive Mandelstam variables are proved on the whole
       momentum amplituhedron with data on the moment curve, 6, 7 or 8 (default 7)

Only the standard library is used (Python 3.8 or newer).  Identities and differential
forms are tested at random points modulo the prime 2^61-1.  Signs and inequalities are
tested with exact rational numbers.
"""
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations

T0 = time.time()
passed = failed = 0
P = (1 << 61) - 1            # generic ranks are computed modulo this prime
RND = random.Random(2019)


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
        return 7
    if len(sys.argv) == 2 and sys.argv[1] in ("6", "7", "8"):
        return int(sys.argv[1])
    print("usage: python check_1905.04216.py [nmax]   with nmax = 6, 7 or 8")
    sys.exit(2)


NMAX = argument()


# ---------------------------------------------------------------- positroid cells
# A cell of G_+(k,n) is labelled by a decorated permutation: a tuple
# f = (f(1),...,f(n)) with a <= f(a) <= a+n, different modulo n, where c_f(a) is
# the first column after c_a such that c_a is in the span of c_a+1,...,c_f(a).

def cells(k, n):
    """All decorated permutations of G_+(k,n)."""
    out = []

    def extend(a, used, total, f):
        if total > k * n:
            return
        if a > n:
            if total == k * n:
                out.append(tuple(f))
            return
        for b in range(a, a + n + 1):
            r = (b - 1) % n
            if not used >> r & 1:
                extend(a + 1, used | 1 << r, total + b - a, f + [b])
    extend(1, 0, 0, [])
    return out


def helicity(f):
    n = len(f)
    return (sum(f) - n * (n + 1) // 2) // n


def dim_C(f):
    """Dimension of the cell: k(n-k) minus the number of inversions."""
    n, k = len(f), helicity(f)
    g = [f[i % n] + n * (i // n) for i in range(2 * n)]
    return k * (n - k) - sum(g[i] > g[j] for i in range(n) for j in range(i + 1, 2 * n))


_subsets = {}


def subsets(k, n):
    if (k, n) not in _subsets:
        _subsets[k, n] = list(combinations(range(1, n + 1), k))
    return _subsets[k, n]


def minors_of_cell(f):
    """The minors that do not vanish on the cell, as a bit mask over subsets(k,n).
    They follow from the Grassmann necklace of f (theorem of S. Oh)."""
    n, k = len(f), helicity(f)
    mask = (1 << len(subsets(k, n))) - 1
    for i in range(1, n + 1):
        necklace = sorted((f[a - 1] - i) % n for a in range(1, n + 1) for s in (0, -n)
                          if a + s < i <= f[a - 1] + s)
        for q, J in enumerate(subsets(k, n)):
            if mask >> q & 1 and any(x < y for x, y in
                                     zip(sorted((j - i) % n for j in J), necklace)):
                mask &= ~(1 << q)
    return mask


def bridges(f):
    """Decomposition into transpositions (BCFW bridges).  Returns the columns of the
    zero-dimensional cell and the list of (i, j, sign): column j += sign*alpha*column i."""
    n, g, out = len(f), list(f), []
    while True:
        for i in range(n):
            if g[i] % n == (i + 1) % n:
                continue
            j = i + 1
            while j < n and g[j] % n == (j + 1) % n:
                j += 1
            if j < n and g[i] < g[j]:
                out.append((i, j, (-1) ** sum(g[q] == q + 1 + n for q in range(i + 1, j))))
                g[i], g[j] = g[j], g[i]
                break
        else:
            return [i for i in range(n) if g[i] > n], out[::-1]


def point(f, alphas=None):
    """A matrix C in the cell and its derivatives with respect to the parameters.
    Without given parameters they are random, and the arithmetic is modulo P."""
    pivots, br = bridges(f)
    n, red = len(f), (lambda x: x % P) if alphas is None else (lambda x: x)
    C = [[int(p == c) for c in range(n)] for p in pivots]
    dC = []
    for (i, j, s), a in zip(br, alphas or [RND.randrange(1, P) for _ in br]):
        for M in dC:
            for row in M:
                row[j] = red(row[j] + s * a * row[i])
        dC.append([[s * row[i] if c == j else 0 for c in range(n)] for row in C])
        for row in C:
            row[j] = red(row[j] + s * a * row[i])
    return C, dC


# ---------------------------------------------------------------- linear algebra modulo P

def reduce_rows(M):
    M, r, pivots = [[x % P for x in row] for row in M], 0, []
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], -1, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                q = M[i][c]
                M[i] = [(x - q * y) % P for x, y in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == len(M):
            break
    return M, pivots


def rank(M):
    return len(reduce_rows(M)[1])


def kernel(M, n):
    """Basis of the vectors w with M.w = 0."""
    M, pivots = reduce_rows(M)
    out = []
    for c in range(n):
        if c not in pivots:
            w = [0] * n
            w[c] = 1
            for row, p in zip(M, pivots):
                w[p] = -row[c] % P
            out.append(w)
    return out


def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) % P for c in Bt] for r in A]


def tr(A):
    return [list(r) for r in zip(*A)]


def random_matrix(a, b):
    return [[RND.randrange(P) for _ in range(b)] for _ in range(a)]


def det(M, exact=False):
    """Determinant modulo P, or of rational numbers."""
    M, d = [[x if exact else x % P for x in row] for row in M], 1
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d = d * M[c][c] if exact else d * M[c][c] % P
        inv = 1 / F(M[c][c]) if exact else pow(M[c][c], -1, P)
        for r in range(c + 1, len(M)):
            if M[r][c]:
                q = M[r][c] * inv
                M[r] = [x - q * y if exact else (x - q * y) % P for x, y in zip(M[r], M[c])]
    return d if exact else d % P


def minor(M, J, exact=False):
    return det([[r[j - 1] for j in J] for r in M], exact)


def sgn(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


def top_cell(k, n):
    return tuple(range(k + 1, k + n + 1))


def times(A, B):
    """Matrix product without reduction."""
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) for c in Bt] for r in A]


def solve_right(A, B):
    """X with X.A = B modulo P for an invertible matrix A."""
    n = len(A)
    M, _ = reduce_rows([a + b for a, b in zip(tr(A), tr(B))])
    return tr([row[n:] for row in M])


def complement(B):
    """Orthogonal complement modulo P.  Its minors are g*eps(I,J)*(J)_B with
    g = (-1)^(k(n-k)), as in Appendix A."""
    k, n = len(B), len(B[0]) if B else 0
    M, piv = reduce_rows(B)
    free = [c for c in range(n) if c not in piv]
    out = []
    for c in free:
        w = [0] * n
        w[c] = 1
        for row, p in zip(M, piv):
            w[p] = -row[c] % P
        out.append(w)
    J = [p + 1 for p in piv]
    scale = (-1) ** (k * (n - k)) * sgn([c + 1 for c in free] + J) * minor(B, J)
    out[0] = [x * scale % P for x in out[0]]
    return out


class Point:
    """Kinematic data and a point of the momentum amplituhedron, Y = Cperp.L and
    Yt = C.Lt, in the chart Y = (y | 1), Yt = (yt | 1).  All numbers are modulo P."""

    def __init__(self, k, n, f=None, data=None):
        self.k, self.n = k, n
        f = f or top_cell(k, n)
        self.Lp, self.Lt = data or (random_matrix(k - 2, n), random_matrix(k + 2, n))
        self.L = complement(self.Lp) if k > 2 else [[int(i == j) for j in range(n)] for i in range(n)]
        self.params = [RND.randrange(1, P) for _ in bridges(f)[1]]
        C, dC = point(f, self.params)
        self.C = [[x % P for x in r] for r in C]
        self.dC = [[[x % P for x in r] for r in M] for M in dC]
        self.Cp = complement(self.C)
        self.Y0, self.Yt0 = mul(self.Cp, tr(self.L)), mul(self.C, tr(self.Lt))
        self.h, self.ht = [r[2:] for r in self.Y0], [r[2:] for r in self.Yt0]
        self.Y = tr(solve_right(tr(self.h), tr(self.Y0)))
        self.Yt = tr(solve_right(tr(self.ht), tr(self.Yt0)))
        self.density = 1                     # the canonical form of the cell in the parameters
        for a in self.params:
            self.density = self.density * pow(a, -1, P) % P
        self.memo = {}

    def a(self, *J):
        """<Y i j> or <i1 ... i(n-k+2)>"""
        if ("a", J) not in self.memo:
            rows = self.Y if len(J) == 2 else []
            self.memo["a", J] = det(rows + [[r[j - 1] for r in self.L] for j in J])
        return self.memo["a", J]

    def s(self, *J):
        """[Yt i j] or [i1 ... i(k+2)]"""
        if ("s", J) not in self.memo:
            rows = self.Yt if len(J) == 2 else []
            self.memo["s", J] = det(rows + [[r[j - 1] for r in self.Lt] for j in J])
        return self.memo["s", J]

    def S(self, I):
        return sum(self.a(i, j) * self.s(i, j) for i, j in combinations(I, 2)) % P

    def tangent(self):
        """Derivatives of (y, yt) with respect to the parameters of the cell."""
        k, n = self.k, self.n
        piv = reduce_rows(self.C)[1]
        inv = solve_right(tr([[r[p] for p in piv] for r in self.C]),
                          [[int(i == j) for j in range(k)] for i in range(k)])
        Rt = [[0] * n for _ in range(k)]     # C.R = 1
        for i in range(k):
            for q, p in enumerate(piv):
                Rt[i][p] = inv[i][q]
        rows = []
        for d in self.dC:
            dCp = [[-x % P for x in r] for r in mul(mul(self.Cp, tr(d)), Rt)]
            row = []
            for dY, Y, h in ((mul(dCp, tr(self.L)), self.Y, self.h),
                             (mul(d, tr(self.Lt)), self.Yt, self.ht)):
                # Y0 = h.Y, so dY = h^-1 (dY0 - dh.Y)
                rest = [[(u - v) % P for u, v in zip(p, q)]
                        for p, q in zip(dY, mul([r[2:] for r in dY], Y))]
                row += sum(tr(solve_right(tr(h), tr([r[:2] for r in rest]))), [])
            rows.append(row)
        return rows

    def lambdas(self):
        """Yperp.L and Ytperp.Lt with Yperp = (1 | -y^T)."""
        return [[[(L[a][i] - sum(Y[b][a] * L[2 + b][i] for b in range(len(Y)))) % P
                  for i in range(self.n)] for a in (0, 1)]
                for Y, L in ((self.Y, self.L), (self.Yt, self.Lt))]

    def volume(self):
        """The volume function Omega: (form of the cell) ^ d^4P = Omega * (measure) at P = 0."""
        k, n = self.k, self.n
        lam, lt = self.lambdas()
        grad = []
        for a in (0, 1):
            for b in (0, 1):
                g = []
                for al in range(n - k):
                    for c in (0, 1):
                        g.append(-sum(map(int.__mul__, self.L[2 + al], lt[b])) % P if c == a else 0)
                for al in range(k):
                    for c in (0, 1):
                        g.append(-sum(map(int.__mul__, self.Lt[2 + al], lam[a])) % P if c == b else 0)
                grad.append(g)
        N = random_matrix(4, 2 * n)
        return self.density * det(mul(grad, tr(N))) * pow(det(self.tangent() + N), -1, P) % P


def same(a, b):
    """Equal up to the sign, which depends on the order of the differentials."""
    return (a - b) % P == 0 or (a + b) % P == 0


def quotient(a, b):
    return a * pow(b, -1, P) % P


# ---------------------------------------------------------------- exact rational points

def positive_matrix(k, n, spread=6):
    """A random k x n matrix with positive maximal minors; a large spread gives points
    close to boundaries."""
    if k == 0:
        return []
    if k == n:
        k, extra = n - 1, 1
        M = positive_matrix(k, n, spread)
        return M + [[0] * (n - 1) + [1]] if minor(M, range(1, n), True) > 0 else M
    return point(top_cell(k, n), [F(2) ** RND.randint(-spread, spread) * RND.randint(1, 9)
                                  for _ in range(k * (n - k))])[0]


def moment_curve(rows, n):
    return [[F(i ** a) for i in range(1, n + 1)] for a in range(rows)]


def two_brackets(rows, columns):
    """The function (i,j) -> det(rows, column_i, column_j) for m rows with m+2 entries."""
    m = len(rows)
    M, piv, r = [[F(x) for x in row] for row in rows], [], 0
    for c in range(m + 2):
        p = next((i for i in range(r, m) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(m):
            if i != r and M[i][c]:
                M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(m + 2) if c not in piv]
    w = []
    for c in free:
        v = [F(0)] * (m + 2)
        v[c] = F(1)
        for row, p in zip(M, piv):
            v[p] = -row[c]
        w.append([sum(x * y for x, y in zip(v, col)) for col in columns])
    unit = [[F(int(i == c)) for i in range(m + 2)] for c in free]
    scale = det([list(map(F, row)) for row in rows] + unit, True)
    return lambda i, j: scale * (w[0][i - 1] * w[1][j - 1] - w[1][i - 1] * w[0][j - 1])


class RationalPoint:
    def __init__(self, C, Lp, Lt):
        self.n = len(C[0])
        self.a = two_brackets(times(Lp, tr(C)) if Lp else [], tr(C))       # (X i j) = <Y i j>
        self.s = two_brackets(times(C, tr(Lt)), tr(Lt))

    def S(self, I):
        return sum(self.a(i, j) * self.s(i, j) for i, j in combinations(sorted(I), 2))


def cyclic(i, length, n):
    return [(i - 1 + x) % n + 1 for x in range(length)]


# ---------------------------------------------------------------- 1. definition

section("1. The definition")
ok = True
for n in range(2, 8):
    for k in range(1, n):
        b = random_matrix(k, n - k)
        B = [[int(i == j) for j in range(k)] + b[i] for i in range(k)]
        Bp = [[-b[a][i] % P for a in range(k)] + [int(i == j) for j in range(n - k)] for i in range(n - k)]
        for J in subsets(k, n):
            I = tuple(x for x in range(1, n + 1) if x not in J)
            ok = ok and (minor(Bp, I) - (-1) ** (k * (n - k)) * sgn(I + J) * minor(B, J)) % P == 0
            ok = ok and (minor(B, J) - sgn(J + I) * minor(Bp, I)) % P == 0
        ok = ok and Bp == complement(B)
check("Appendix A: minors of an orthogonal complement, g = (-1)^(k(n-k)) and g~ = 1", ok)


def mixed_signs(k, n):
    B = positive_matrix(k, n)
    J = subsets(k, n)
    signs = {sgn(j + tuple(x for x in range(1, n + 1) if x not in j)) for j in J}
    return all(minor(B, j, True) > 0 for j in J) and signs == {1, -1}


check("the complement of a positive matrix has minors of both signs",
      all(mixed_signs(k, n) for n in range(4, 7) for k in range(1, n)))
GENERAL = [(k, n) for n in range(4, 9) for k in range(2, n - 1)]
ok = True
for k, n in GENERAL:
    p = Point(k, n)
    X = mul(p.Lp, tr(p.C)) if k > 2 else []
    for i, j in combinations(range(1, n + 1), 2):
        direct = det(p.Y0 + [[r[i - 1] for r in p.L], [r[j - 1] for r in p.L]])
        via_X = det(X + [[r[i - 1] for r in p.C], [r[j - 1] for r in p.C]])
        ok = ok and (direct - via_X) % P == 0
check("Appendix B: <Y i j> = (X i j) with X = Lperp.C^T, all k and n <= 8", ok)
ok = True
for k, n in GENERAL:
    p = Point(k, n)
    lam, lt = p.lambdas()
    ok = ok and not any(map(any, mul(lam, tr(lt))))
    ok = ok and rank(p.Y0) == n - k and rank(p.Yt0) == k and rank(p.tangent()) == 2 * n - 4
check("Appendix C: P = 0; Y has rank n-k; the image has dimension 2n-4", ok)


def flips(values):
    signs = [v > 0 for v in values if v]
    return sum(x != y for x, y in zip(signs, signs[1:]))


SAMPLE = []
for k, n in GENERAL + [(3, 9), (5, 9)]:
    for q in range(6):
        Lp, Lt = positive_matrix(k - 2, n, 3), positive_matrix(k + 2, n, 3) if k + 2 < n else moment_curve(n, n)
        SAMPLE.append((k, n, RationalPoint(positive_matrix(k, n, 2 + 3 * q), Lp, Lt)))
check("sign flips: k-2 for <Y 1 i> and k for [Yt 1 i] (%d random points)" % len(SAMPLE),
      all(flips([p.a(1, i) for i in range(2, n + 1)]) == k - 2
          and flips([p.s(1, i) for i in range(2, n + 1)]) == k for k, n, p in SAMPLE))
check("<Y i i+1> > 0, [Yt i i+1] > 0; for the pair n,1 the common sign is (-1)^(k+1)",
      all(all(p.a(i, i + 1) > 0 and p.s(i, i + 1) > 0 for i in range(1, n))
          and (-1) ** (k + 1) * p.a(n, 1) > 0 and (-1) ** (k + 1) * p.s(n, 1) > 0
          for k, n, p in SAMPLE))

# ---------------------------------------------------------------- 2. MHV

section("2. MHV and anti-MHV amplitudes")


class Dual:
    """A number modulo P with its derivatives."""

    def __init__(self, x, d):
        self.x, self.d = x % P, d

    def __add__(self, o):
        return Dual(self.x + o.x, [(a + b) % P for a, b in zip(self.d, o.d)])

    def __sub__(self, o):
        return Dual(self.x - o.x, [(a - b) % P for a, b in zip(self.d, o.d)])

    def __mul__(self, o):
        return Dual(self.x * o.x, [(a * o.x + self.x * b) % P for a, b in zip(self.d, o.d)])

    def __truediv__(self, o):
        i = pow(o.x, -1, P)
        return self * Dual(i, [-b * i * i % P for b in o.d])


def dual_brackets(p):
    """<Y i j> and [Yt i j] (up to common factors) with derivatives along the cell."""
    T, out, start = p.tangent(), [], 0
    for lam, L, m in zip(p.lambdas(), (p.L, p.Lt), (p.n - p.k, p.k)):
        z = [[Dual(lam[a][i], [-sum(t[start + 2 * al + a] * L[2 + al][i] for al in range(m)) % P
                               for t in T]) for i in range(p.n)] for a in (0, 1)]
        out.append(lambda i, j, z=z: z[0][i - 1] * z[1][j - 1] - z[1][i - 1] * z[0][j - 1])
        start += 2 * m
    return out


def dlog(p, alphas):
    """dlog alpha_1 ^ dlog alpha_2 ^ ... in the parameters of the cell."""
    return det([[d * pow(a.x, -1, P) for d in a.d] for a in alphas])


p = Point(2, 4)
al = [quotient(p.a(1, 2), p.a(1, 3)), quotient(p.a(2, 3), p.a(1, 3)),
      quotient(p.a(3, 4), p.a(1, 3)), quotient(p.a(1, 4), p.a(1, 3))]
check("n = 4: the matrix C with alpha_1,...,alpha_4 from <Y i j> is the given point of G(2,4)",
      rank([[1, al[1], 0, -al[2]], [0, al[0], 1, al[3]]] + p.C) == 2)


def form_in(p, start, m):
    """Density of dy (or dyt) in the parameters of the cell."""
    return det([t[start:start + 2 * m] for t in p.tangent()])


def ring(b, n):
    out = 1
    for i in range(1, n + 1):
        out = out * b(i, i % n + 1) % P
    return out


a, s = dual_brackets(p)
check("n = 4: the dlog form equals the form of G_+(2,4) and <1234>^2/(<Y12>...<Y41>) d^2Y_1 d^2Y_2",
      same(dlog(p, [a(1, 2) / a(1, 3), a(2, 3) / a(1, 3), a(3, 4) / a(1, 3), a(1, 4) / a(1, 3)]), p.density)
      and same(p.a(1, 2, 3, 4) ** 2 * form_in(p, 0, 2), p.density * ring(p.a, 4)))
check("n = 4: the same form in terms of Yt",
      same(p.s(1, 2, 3, 4) ** 2 * form_in(p, 4, 2), p.density * ring(p.s, 4)))
check("n = 4: the parity symmetric volume function",
      same(p.volume() * p.a(1, 2) * p.a(2, 3) * p.s(1, 2) * p.s(2, 3),
           p.a(1, 2, 3, 4) ** 2 * p.s(1, 2, 3, 4) ** 2))


def mhv_form(n):
    p = Point(2, n)
    a, _ = dual_brackets(p)
    al = []
    for i in range(2, n):
        al += [a(i, i + 1) / a(1, i + 1), a(1, i + 1) / a(1, 2)]
    full = tuple(range(1, n + 1))
    return (same(dlog(p, al), p.density)
            and same(p.a(*full) ** 2 * form_in(p, 0, n - 2), p.density * ring(p.a, n)))


check("MHV: the dlog form for n points and <1...n>^2/(<Y12>...<Y1n>) (n <= 8)",
      all(mhv_form(n) for n in range(4, 9)))


def mhv_volume(n, conjugate=False):
    p = Point(n - 2 if conjugate else 2, n)
    a, s = (p.s, p.a) if conjugate else (p.a, p.s)
    num = a(*range(1, n + 1)) * sum(s(1, 2, i, j) * a(i, j) for i, j in combinations(range(3, n + 1), 2))
    return same(p.volume() * s(1, 2) ** 2 * ring(a, n), num * num)


check("the MHV volume function (n <= 8)", all(mhv_volume(n) for n in range(4, 9)))
check("the anti-MHV volume function by parity (n <= 8)",
      all(mhv_volume(n, True) for n in range(4, 9)))


def schouten():
    M = random_matrix(2, 4)
    m = lambda i, j: minor(M, (i, j))
    a, j1, b, j2 = 1, 2, 3, 4                        # a < j1 < b < j2
    e = lambda *J: sgn(J)
    first = (m(j1, j2) * m(a, b) * e(a, b, j1, j2) + m(b, j2) * m(a, j1) * e(a, j1, b, j2)
             + m(j1, b) * m(a, j2) * e(a, j2, j1, b))
    j1, a, j2, b = 1, 2, 3, 4                        # j1 < a < j2 < b
    second = (m(j1, j2) * m(a, b) * e(a, b, j1, j2) + m(a, j2) * m(j1, b) * e(j1, b, a, j2)
              + m(j1, a) * m(j2, b) * e(j2, b, j1, a))
    return first % P == 0, second % P == 0


check("Appendix D: the two Schouten identities that cancel the negative terms", schouten() == (True, True))


def mhv_mandelstam(n):
    """S_I = <1...n> sum (j1 j2)(a b)[a b j1 j2] with j1 < j2 in I and a < b not in I."""
    p = Point(2, n)
    c = lambda i, j: minor(p.C, (i, j))
    scale = quotient(p.a(1, 2), c(1, 2)) * quotient(p.s(1, 2), sum(
        c(a, b) * p.s(a, b, 1, 2) for a, b in combinations(range(3, n + 1), 2)) % P) % P
    for i in range(1, n + 1):
        for r in range(2, n - 1):
            I = sorted(cyclic(i, r, n))
            rest = [x for x in range(1, n + 1) if x not in I]
            total = sum(c(*j) * c(*ab) * p.s(*ab, *j) for j in combinations(I, 2) for ab in combinations(rest, 2))
            if (p.S(I) - scale * total) % P:
                return False
            if any(sgn(ab + j) < 0 for j in combinations(I, 2) for ab in combinations(rest, 2)):
                return False
    return True


check("k = 2: after the cancellation S_I is a sum of positive terms, for any positive data (n <= 8)",
      all(mhv_mandelstam(n) for n in range(4, 9)))

# ---------------------------------------------------------------- 3. NMHV_6

section("3. The NMHV amplitude for n = 6")
SUB63 = subsets(3, 6)
CELL = {}
for f in cells(3, 6):
    if dim_C(f) == 8:
        m = minors_of_cell(f)
        gone = [J for q, J in enumerate(SUB63) if not m >> q & 1]
        if len(gone) == 1:
            CELL[gone[0]] = f
SHIFT = {0: (1, 2, 3), 1: (2, 3, 4), 2: (3, 4, 5), 3: (4, 5, 6), 4: (1, 5, 6), 5: (1, 2, 6)}
check("the six cells (i i+1 i+2) = 0 of dimension 8", set(CELL) == set(SHIFT.values()))


def alphas_63(a, s, r):
    """The printed alpha_1,...,alpha_8 with the labels shifted by r."""
    i = lambda x: (x - 1 + r) % 6 + 1
    A, B = (lambda x, y: a(i(x), i(y))), (lambda x, y: s(i(x), i(y)))
    u, v = A(2, 3) / A(1, 3), A(1, 2) / A(1, 3)
    h1 = lambda y: B(1, y) + u * B(2, y)             # [Yt 1^ y]
    h3 = lambda y: B(3, y) + v * B(2, y)             # [Yt 3^ y]
    h13 = B(1, 3) + v * B(1, 2) + u * B(2, 3)        # [Yt 1^ 3^]
    zero = h13 - h13
    return [v, u, h3(4) / h13, B(6, 4) / h13,
            (zero - h1(6)) / h13, (zero - h1(4)) / h13,       # [Yt 6 1^], [Yt 4 1^]
            B(4, 5) / B(6, 4), B(5, 6) / B(6, 4)]


ok = True
for r in range(6):
    p = Point(3, 6, CELL[SHIFT[r]])
    a, s = dual_brackets(p)
    ok = ok and same(dlog(p, alphas_63(a, s, r)), p.density)
check("the printed alpha_1,...,alpha_8 give the form of the cell (123) = 0, and of its shifts", ok)


def pieces(p, r):
    """Factors of the printed volume function of the cell (123), shifted by r."""
    i = lambda *J: tuple((x - 1 + r) % 6 + 1 for x in J)
    a, s = (lambda *J: p.a(*i(*J))), (lambda *J: p.s(*i(*J)))
    n1 = a(1, 2) * s(1, 2, 4, 5, 6) + a(1, 3) * s(1, 3, 4, 5, 6) + a(2, 3) * s(2, 3, 4, 5, 6)
    n2 = s(4, 5) * a(1, 2, 3, 4, 5) + s(4, 6) * a(1, 2, 3, 4, 6) + s(5, 6) * a(1, 2, 3, 5, 6)
    spurious = ((a(1, 5) * s(5, 4) + a(1, 6) * s(6, 4)) % P, (a(3, 4) * s(4, 6) + a(3, 5) * s(5, 6)) % P)
    good = a(1, 2) * a(2, 3) * s(4, 5) * s(5, 6) * sum(a(*j) * s(*j) for j in ((1, 2), (1, 3), (2, 3))) % P
    return n1 * n1 * n2 * n2 % P, good, spurious


def omega_63(p, r):
    num, good, (u, v) = pieces(p, r)
    return quotient(num, good * u * v % P)


check("the printed volume function of the cell (123) = 0, and of its shifts",
      all(same(p.volume(), omega_63(p, r)) for r in range(6) for p in [Point(3, 6, CELL[SHIFT[r]])]))
POINTS = [Point(3, 6) for _ in range(3)]
check("(123) + (345) + (561) = (234) + (456) + (612)",
      all((sum(omega_63(p, r) for r in (0, 2, 4)) - sum(omega_63(p, r) for r in (1, 3, 5))) % P == 0
          for p in POINTS))


def spurious_classes(p):
    """Spurious factors are equal up to the sign by momentum conservation."""
    return [[min(x, P - x) for x in pieces(p, r)[2]] for r in range(6)]


ok = True
for p in POINTS:
    c = spurious_classes(p)
    odd, even = Counter(c[0] + c[2] + c[4]), Counter(c[1] + c[3] + c[5])
    ok = ok and sorted(odd.values()) == sorted(even.values()) == [2, 2, 2] and not set(odd) & set(even)
check("each spurious pole is in two terms of one sum and is absent from the other sum", ok)


def rational_omega(q, r):
    i = lambda *J: tuple((x - 1 + r) % 6 + 1 for x in J)
    a, s = (lambda x, y: q.a(*i(x, y))), (lambda x, y: q.s(*i(x, y)))
    A, B = (lambda *J: q.A(i(*J))), (lambda *J: q.B(i(*J)))
    n1 = a(1, 2) * B(1, 2, 4, 5, 6) + a(1, 3) * B(1, 3, 4, 5, 6) + a(2, 3) * B(2, 3, 4, 5, 6)
    n2 = s(4, 5) * A(1, 2, 3, 4, 5) + s(4, 6) * A(1, 2, 3, 4, 6) + s(5, 6) * A(1, 2, 3, 5, 6)
    return (n1 * n2) ** 2 / (q.S(i(1, 2, 3)) * a(1, 2) * a(2, 3) * s(4, 5) * s(5, 6)
                             * (a(1, 5) * s(5, 4) + a(1, 6) * s(6, 4)) * (a(3, 4) * s(4, 6) + a(3, 5) * s(5, 6)))


LP63, LT63 = moment_curve(1, 6), moment_curve(5, 6)


def rational_63(C):
    q = RationalPoint(C, LP63, LT63)
    q.B = lambda J: minor(LT63, J, True)
    # <i1...i5> = eps(m,i1...i5) <m>^perp for the missing label m
    q.A = lambda J: sum((sgn((m,) + tuple(J)) * LP63[0][m - 1] for m in range(1, 7) if m not in J), F(0))
    return q


def boundary_cells():
    """Cells of dimension 7 for the 15 boundaries, found from the vanishing brackets."""
    out = {}
    for f in cells(3, 6):
        if dim_C(f) == 7:
            C = point(f, [F(RND.randint(1, 30)) for _ in range(7)])[0]
            q = RationalPoint(C, LP63, LT63)
            zero = [("a", i) for i in range(1, 7) if q.a(i, i % 6 + 1) == 0]
            zero += [("s", i) for i in range(1, 7) if q.s(i, i % 6 + 1) == 0]
            zero += [("S", i) for i in (1, 2, 3) if q.S(cyclic(i, 3, 6)) == 0]
            if len(zero) == 1:
                out.setdefault(zero[0], C)
    return out


BOUNDARY = boundary_cells()
check("the 15 boundaries: <Y i i+1> = 0, [Yt i i+1] = 0 and S_{i,i+1,i+2} = 0, each from a cell",
      len(BOUNDARY) == 15)


def simple_pole(name, C0):
    kind, i = name
    C1, values = positive_matrix(3, 6, 1), []
    for eps in (F(1, 10 ** 18), F(1, 10 ** 21)):
        q = rational_63([[x + eps * y for x, y in zip(u, v)] for u, v in zip(C0, C1)])
        b = q.S(cyclic(i, 3, 6)) if kind == "S" else (q.a if kind == "a" else q.s)(i, i % 6 + 1)
        values.append(b * sum(rational_omega(q, r) for r in (0, 2, 4)))
    return values[0] != 0 and abs(values[1] / values[0] - 1) < F(1, 10 ** 6)


check("the sum has a simple pole on each of the 15 boundaries",
      all(simple_pole(name, C) for name, C in BOUNDARY.items()))


def covered(q):
    """How many cells of the two triangulations contain the point (all alpha > 0)."""
    hit = [all(x > 0 for x in alphas_63(q.a, q.s, r)) for r in range(6)]
    return hit[0] + hit[2] + hit[4], hit[1] + hit[3] + hit[5]


INSIDE = [RationalPoint(positive_matrix(3, 6, 1 + q % 8), positive_matrix(1, 6, 3), positive_matrix(5, 6, 3))
          for q in range(60)]
GOOD = [q for q in INSIDE if all(q.S(cyclic(i, 3, 6)) > 0 for i in (1, 2, 3))]
check("each of %d random points lies in one cell of T_1 and in one cell of T_2" % len(GOOD),
      len(GOOD) > 40 and all(covered(q) == (1, 1) for q in GOOD))

# ---------------------------------------------------------------- amplitudes

section("4. Extraction of the amplitude")
# A Grassmann algebra: {bit mask of generators: coefficient}, generators in increasing order.


def gmul(x, y):
    out = Counter()
    for m, c in x.items():
        for w, d in y.items():
            if not m & w:
                swaps, t = 0, m >> 1
                while t:
                    swaps += bin(t & w).count("1")
                    t >>= 1
                out[m | w] += -c * d if swaps & 1 else c * d
    return {m: c % P for m, c in out.items() if c % P}


def gsum(terms):
    out = Counter()
    for x, c in terms:
        for m, d in x.items():
            out[m] += c * d
    return {m: c % P for m, c in out.items() if c % P}


def conserved_spinors(n):
    """lambda and lambda-tilde with momentum conservation."""
    lam = random_matrix(2, n)
    K = kernel(lam, n)
    return lam, mul(random_matrix(2, n - 2), K)


def two_minor(z, i, j):
    return (z[0][i - 1] * z[1][j - 1] - z[1][i - 1] * z[0][j - 1]) % P


def integrated_square(form, k, n):
    """Integral over phi of the square of sum_I form(I) det(theta_I), theta^al_i =
    sum_a phi^al_a eta^a_i.  Generators: 2k phi's (the highest bits), then eta^a_i."""
    phi = lambda al, a: 1 << (2 * n + 2 * al + a)
    eta = lambda i, a: 1 << (a * n + i - 1)
    theta = {(al, i): gsum([(gmul({phi(al, a): 1}, {eta(i, a): 1}), 1) for a in (0, 1)])
             for al in range(k) for i in range(1, n + 1)}
    terms = []
    for I in combinations(range(1, n + 1), k):
        for q in permutations(I):
            x = {0: 1}
            for al, i in enumerate(q):
                x = gmul(x, theta[al, i])
            terms.append((x, form(I) * sgn(q)))
    B = gsum(terms)
    allphi = sum(phi(al, a) for al in range(k) for a in (0, 1))
    # only pairs with complementary phi's contribute
    groups = {}
    for m, c in B.items():
        groups.setdefault(m & allphi, {})[m] = c
    out = Counter()
    for g, x in groups.items():
        if allphi ^ g in groups:
            for m, c in gmul(x, groups[allphi ^ g]).items():
                out[m ^ allphi] += c
    return {m: c % P for m, c in out.items() if c % P}


def delta_product(vectors, n):
    """Product over r = 1, 2 of the linear forms sum_i v_i eta^r_i, v in vectors."""
    x = {0: 1}
    for r in (0, 1):
        for v in vectors:
            x = gmul(x, {1 << (r * n + i): v[i] for i in range(n) if v[i] % P})
    return x


def ratio(x, y):
    """c with x = c*y, or None."""
    if set(x) != set(y) or not x:
        return None
    c = {x[m] * pow(y[m], -1, P) % P for m in x}
    return c.pop() if len(c) == 1 else None


def extract_42():
    lam, lt = conserved_spinors(4)
    rest = lambda I: tuple(x for x in range(1, 5) if x not in I)
    # [1234] with rows lambda-tilde (2) and theta (2), and the same for <1234>
    s = integrated_square(lambda I: sgn(rest(I) + I) * two_minor(lt, *rest(I)), 2, 4)
    a = integrated_square(lambda I: sgn(rest(I) + I) * two_minor(lam, *rest(I)), 2, 4)
    c, d = ratio(s, delta_product(lam, 4)), ratio(a, delta_product(lt, 4))
    return c * d % P if c and d else None


v1, v2 = extract_42(), extract_42()
check("n = 4, k = 2: the numerator gives delta^4(q) delta^4(q~) with a constant factor (%s)" % v1,
      v1 is not None and v1 == v2)


def extract_63():
    lam, lt = conserved_spinors(6)

    def first(I):               # <Y12>[12456] + <Y13>[13456] + <Y23>[23456]
        total = 0
        for x, y in ((1, 2), (1, 3), (2, 3)):
            five = (x, y, 4, 5, 6)
            if set(I) <= set(five):
                two = tuple(z for z in five if z not in I)
                total += two_minor(lam, x, y) * sgn(two + I) * two_minor(lt, *two)
        return total % P

    def second(I):              # [Yt45]<12345> + [Yt46]<12346> + [Yt56]<12356>
        total = 0
        for x, y in ((4, 5), (4, 6), (5, 6)):
            five = (1, 2, 3, x, y)
            if set(I) <= set(five):
                two = tuple(z for z in five if z not in I)
                total += two_minor(lt, x, y) * sgn(two + I) * two_minor(lam, *two)
        return total % P
    v = [0, 0, 0, two_minor(lt, 5, 6), two_minor(lt, 6, 4), two_minor(lt, 4, 5)]
    w = [two_minor(lam, 2, 3), two_minor(lam, 3, 1), two_minor(lam, 1, 2), 0, 0, 0]
    return (ratio(integrated_square(first, 3, 6), delta_product(lam + [v], 6)),
            ratio(integrated_square(second, 3, 6), delta_product(lt + [w], 6)))


u1, u2 = extract_63(), extract_63()
check("n = 6, k = 3: the first bracket gives delta^4(q) (eta~_4 [56] + eta~_5 [64] + eta~_6 [45])^2",
      u1[0] is not None and u1[0] == u2[0])
check("n = 6, k = 3: the second gives delta^4(q~) (eta_1 <23> + eta_2 <31> + eta_3 <12>)^2",
      u1[1] is not None and u1[1] == u2[1])

# ---------------------------------------------------------------- factorization

section("5. Factorization for n = 6, k = 3")


def boundary_matrix(kind, x):
    a1, a2, a3, a4, a5, a6, a7 = x
    if kind == "S":
        return [[1, a5 + a7, a5 * a6, 0, 0, 0], [0, 1, a6, a2 + a4, a2 * a3, 0], [0, 0, 0, 1, a3, a1]]
    if kind == "s":
        return [[1, a3 + a5 + a7, (a3 + a5) * a6, a3 * a4, 0, 0], [0, 1, a6, a4, a2, 0], [0, 0, 0, 0, 1, a1]]
    return [[1, a5 + a7, a5 * a6, 0, 0, 0], [0, 1, a3 + a6, a3 * a4, 0, 0], [0, 0, 1, a4, a2, a1]]


def seven_dimensional(kind):
    """Rank of the derivatives of the minors, by exact differences (the matrix is
    linear in each parameter)."""
    x = [RND.randrange(1, P) for _ in range(7)]
    base = boundary_matrix(kind, x)
    m0 = [minor(base, J) for J in SUB63]
    rows = [m0]
    for i in range(7):
        y = x[:]
        y[i] += 1
        up = boundary_matrix(kind, y)
        d = [[u - v for u, v in zip(p, q)] for p, q in zip(up, base)]
        rows.append([sum(minor(base[:r] + [d[r]] + base[r + 1:], J) for r in range(3)) % P for J in SUB63])
    return rank(rows) == 8


def all_minors(M, k, strict):
    v = [minor(M, J, True) for J in combinations(range(1, len(M[0]) + 1), k)]
    return all(x > 0 for x in v) if strict else all(x >= 0 for x in v)


def on_boundary(kind):
    x = [F(RND.randint(1, 40), RND.randint(1, 40)) for _ in range(7)]
    C = boundary_matrix(kind, x)
    q = rational_63(C)
    zero = {("a", i) for i in range(1, 7) if q.a(i, i % 6 + 1) == 0}
    zero |= {("s", i) for i in range(1, 7) if q.s(i, i % 6 + 1) == 0}
    zero |= {("S", i) for i in (1, 2, 3) if q.S(cyclic(i, 3, 6)) == 0}
    if not all_minors(C, 3, False) or not seven_dimensional(kind):
        return False
    if kind == "S":
        gone = {J for J in SUB63 if minor(C, J, True) == 0}
        return (zero == {("S", 1)} and gone == {(1, 2, 3), (4, 5, 6)}
                and all_minors([r[:4] for r in C[:2]], 2, True)
                and all_minors([r[2:] for r in C[1:]], 2, True))
    if kind == "s":
        return zero == {("s", 5)} and all_minors([r[:5] for r in C[:2]], 2, True)
    return zero == {("a", 5)} and all_minors([r[:5] for r in C], 3, True)


check("S_123 = 0: (123) = (456) = 0, with two positive 2 x 4 blocks", all(on_boundary("S") for _ in range(5)))
check("[Yt 56] = 0: the block of M_{5,2} is a positive 2 x 5 matrix", all(on_boundary("s") for _ in range(5)))
check("<Y 56> = 0: the block of M_{5,3} is a positive 3 x 5 matrix", all(on_boundary("a") for _ in range(5)))

# ---------------------------------------------------------------- Mandelstam variables

section("6. Positive Mandelstam variables")


def s123_expansion():
    p = Point(3, 6)
    c, s, w = (lambda *J: minor(p.C, J)), p.s, lambda i: p.Lp[0][i - 1]
    five = lambda x: s(*[y for y in range(1, 7) if y != x])
    total = 0
    for i, sign in ((1, 1), (2, -1), (3, 1)):
        total += c(1, 2, 3) * w(i) * (c(i, 4, 5) * five(6) + c(i, 4, 6) * five(5) + c(i, 5, 6) * five(4)
                                      + sign * c(4, 5, 6) * five(i))
    for i, sign in ((4, 1), (5, -1), (6, 1)):
        total += c(4, 5, 6) * w(i) * (c(1, 2, i) * five(3) + c(2, 3, i) * five(1) + c(1, 3, i) * five(2)
                                      + sign * c(1, 2, 3) * five(i))
    # without the chart: S = sum (X i j) [Yt i j]
    X = mul(p.Lp, tr(p.C))
    direct = sum(det(X + [[r[i - 1] for r in p.C], [r[j - 1] for r in p.C]])
                 * det(p.Yt0 + [[r[i - 1] for r in p.Lt], [r[j - 1] for r in p.Lt]])
                 for i, j in ((1, 2), (1, 3), (2, 3)))
    return (total - direct) % P == 0


check("the expansion of S_123 in minors", s123_expansion())

# Polynomials in the bridge parameters: {packed exponents: coefficient}


def padd(a, b, c=1):
    for m, x in b.items():
        a[m] = a.get(m, 0) + c * x


def pmul(a, b):
    out = {}
    for m, x in a.items():
        for q, y in b.items():
            out[m + q] = out.get(m + q, 0) + x * y
    return out


_plucker = {}


def plucker(k, n):
    """The minors of the top cell as polynomials in its positive parameters."""
    if (k, n) not in _plucker:
        piv, br = bridges(top_cell(k, n))
        C = [[{0: 1} if p == c else {} for c in range(n)] for p in piv]
        for q, (i, j, sign) in enumerate(br):
            for row in C:
                new = dict(row[j])
                padd(new, {m + (1 << 4 * q): x for m, x in row[i].items()}, sign)
                row[j] = new

        def expand(r, J):
            if r == k:
                return {0: 1}
            out = {}
            for q, j in enumerate(J):
                if C[r][j - 1]:
                    padd(out, pmul(C[r][j - 1], expand(r + 1, J[:q] + J[q + 1:])), (-1) ** q)
            return {m: x for m, x in out.items() if x}
        _plucker[k, n] = {J: expand(0, J) for J in subsets(k, n)}
    return _plucker[k, n]


def channels(n):
    """One Mandelstam variable from each pair I, complement of I."""
    return [tuple(range(i, j)) for i, j in combinations(range(1, n + 1), 2) if 3 <= j - i <= n - 3]


def negative_coefficients(k, n, Lp, Lt):
    """For each S_I the number of negative coefficients as a polynomial."""
    pl = plucker(k, n)
    wl = {I: minor(Lp, I, True) for I in combinations(range(1, n + 1), k - 2)} if k > 2 else {(): 1}
    wt = {I: minor(Lt, I, True) for I in combinations(range(1, n + 1), k + 2)}
    ang, sq = {}, {}
    for i, j in combinations(range(1, n + 1), 2):
        ang[i, j], sq[i, j] = {}, {}
        for I, w in wl.items():
            if i not in I and j not in I:
                J = I + (i, j)
                padd(ang[i, j], pl[tuple(sorted(J))], sgn(J) * w)
        for J in pl:
            if i not in J and j not in J:
                K = J + (i, j)
                padd(sq[i, j], pl[J], sgn(K) * wt[tuple(sorted(K))])
    out = {}
    for I in channels(n):
        total = {}
        for ij in combinations(I, 2):
            padd(total, pmul(ang[ij], sq[ij]))
        out[I] = sum(x < 0 for x in total.values())
    return out


proved = [(k, n) for n in range(5, NMAX + 1) for k in range(2, n - 1) if channels(n)]
ok = all(not any(negative_coefficients(k, n, [[int(x) for x in r] for r in moment_curve(k - 2, n)],
                                       [[int(x) for x in r] for r in moment_curve(k + 2, n)]).values())
         for k, n in proved)
check("moment curve: S_I has no negative coefficient in the parameters of the cell (all k, n <= %d)"
      % NMAX, ok)
count, ok = 0, True
for n in range(5, 11):
    for k in range(2, n - 1):
        for q in range(4):
            r = RationalPoint(positive_matrix(k, n, 2 + 4 * q), moment_curve(k - 2, n), moment_curve(k + 2, n))
            for i in range(1, n + 1):
                for length in range(2, n - 1):
                    I = cyclic(i, length, n)
                    count += 1
                    ok = ok and r.S(I) > 0
check("moment curve: S_I > 0 for all k and n <= 10 (%d values at random points)" % count, ok)


def condition(I, n, Lp, Lt):
    """P_{i1i2i3,j1j2j3} + P_{j1j2j3,i1i2i3} > 0 for all i in I and j not in I."""
    start = I[0]
    order = cyclic(start, n, n)
    inside, outside = order[:len(I)], order[len(I):]
    w = lambda i: Lp[0][i - 1]
    b = lambda *J: minor(Lt, J, True)

    def term(i, j):
        return (w(i[0]) * b(i[1], i[2], *j) - w(i[1]) * b(i[0], i[2], *j) + w(i[2]) * b(i[0], i[1], *j))
    return all(term(i, j) + term(j, i) > 0 for i in combinations(inside, 3) for j in combinations(outside, 3))


stat = Counter()
for n in (6, 7):
    for q in range(25 if n == 6 else 8):
        Lp, Lt = positive_matrix(1, n, 3), positive_matrix(5, n, 2)
        neg = negative_coefficients(3, n, Lp, Lt)
        for I in channels(n):
            stat[condition(I, n, Lp, Lt), neg[I] == 0] += 1
check("k = 3, n = 6 and 7: with the printed condition S_I has no negative coefficient (%d cases)"
      % stat[True, True], stat[True, True] > 20 and stat[True, False] == 0)
check("without the condition there are negative coefficients (%d cases)" % stat[False, False],
      stat[False, False] > 0)


def rel_63(Lp, Lt, shift):
    five = lambda x: minor(Lt, [y for y in range(1, 7) if y != x], True)
    signs = (1, -1, 1, 1, -1, 1)
    return sum(signs[(i - 1 - shift) % 6] * Lp[0][i - 1] * five(i) for i in range(1, 7)) > 0


ok = True
for q in range(40):
    Lp, Lt = positive_matrix(1, 6, 3), positive_matrix(5, 6, 3)
    ok = ok and all(rel_63(Lp, Lt, i - 1) == condition(tuple(range(i, i + 3)), 6, Lp, Lt) for i in (1, 2, 3))
check("n = 6: the condition with the six terms, and its cyclic shifts, is the same", ok)
found = None
for q in range(3000):
    Lp, Lt = positive_matrix(1, 6, 5), positive_matrix(5, 6, 3)
    if not rel_63(Lp, Lt, 0):
        r = RationalPoint(positive_matrix(3, 6, 8), Lp, Lt)
        if r.S((1, 2, 3)) < 0:
            found = q
            break
check("for some positive data S_123 < 0 at a point of the momentum amplituhedron", found is not None)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
