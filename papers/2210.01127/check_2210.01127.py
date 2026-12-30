#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2210.01127
L. Ferro, T. Lukowski, "The Loop Momentum Amplituhedron"

Run:   python check_2210.01127.py [n]
n   largest number of particles: 6, 7 or 8 (default 7)

Only the standard library is needed (Python 3.8 or newer).  Identities are checked with exact
numbers modulo the prime 2^61-1 at random points, positivity statements with exact fractions
for random points of the positive Grassmannians.  A check marked "sample" supports a statement
for the points that were tried; it does not prove it.
"""
import random
import sys
import time
from fractions import Fraction
from itertools import combinations

T0 = time.time()
passed = failed = 0
P = (1 << 61) - 1
RND = random.Random(2210)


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
    print("usage: python check_2210.01127.py [n]   with n = 6, 7 or 8")
    sys.exit(2)


NMAX = argument()


class Mod:
    """Numbers modulo P with exact first derivatives in a few directions."""
    __slots__ = ("x", "d")

    def __init__(self, x, d=()):
        self.x, self.d = x % P, d

    @staticmethod
    def lift(a):
        return a if isinstance(a, Mod) else Mod(a)

    def _pair(self, o):
        n = max(len(self.d), len(o.d))
        return zip(self.d or (0,) * n, o.d or (0,) * n)

    def __add__(self, o):
        o = Mod.lift(o)
        return Mod(self.x + o.x, tuple((a + b) % P for a, b in self._pair(o)))

    def __neg__(self):
        return Mod(-self.x, tuple(-a % P for a in self.d))

    def __sub__(self, o):
        return self + (-Mod.lift(o))

    def __rsub__(self, o):
        return Mod.lift(o) - self

    def __mul__(self, o):
        o = Mod.lift(o)
        return Mod(self.x * o.x, tuple((a * o.x + b * self.x) % P for a, b in self._pair(o)))

    def __truediv__(self, o):
        o = Mod.lift(o)
        if o.x == 0:
            raise ZeroDivisionError
        i = pow(o.x, P - 2, P)
        q = self.x * i % P
        return Mod(q, tuple((a - q * b) * i % P for a, b in self._pair(o)))

    def __rtruediv__(self, o):
        return Mod.lift(o) / self

    def __eq__(self, o):
        return self.x == Mod.lift(o).x

    __radd__, __rmul__ = __add__, __mul__


def rnd():
    return Mod(RND.randrange(2, P))


def det(M):
    """Determinant for entries of any field."""
    M, d = [list(r) for r in M], 1
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if not M[r][c] == 0), None)
        if p is None:
            return 0 * M[0][0]
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d = d * M[c][c]
        for r in range(c + 1, len(M)):
            if not M[r][c] == 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


def row_reduce(M):
    M, r = [list(x) for x in M], 0
    pivots = []
    for c in range(len(M[0])):
        p = next((q for q in range(r, len(M)) if not M[q][c] == 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        f = M[r][c]
        M[r] = [x / f for x in M[r]]
        for q in range(len(M)):
            if q != r and not M[q][c] == 0:
                f = M[q][c]
                M[q] = [x - f * y for x, y in zip(M[q], M[r])]
        pivots.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], pivots


def kernel(M):
    """Rows that span the orthogonal complement of the rows of M."""
    R, piv = row_reduce(M)
    n, out = len(M[0]), []
    one = R[0][piv[0]]
    for c in range(n):
        if c not in piv:
            v = [0 * one] * n
            v[c] = one
            for r, p in zip(R, piv):
                v[p] = -r[c]
            out.append(v)
    return out


def rank(M):
    return len(row_reduce(M)[0])


def mul(A, B):
    return [[total(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def total(terms):
    s = 0
    for t in terms:
        s = t + s
    return s


def tr(A):
    return [list(c) for c in zip(*A)]


# ---------------------------------------------------------------- kinematics
# lam, lt: 2 x n matrices; a momentum is the 2 x 2 matrix lambda^a lambda-tilde^b.
def br(M, i, j):
    return M[0][i] * M[1][j] - M[1][i] * M[0][j]


def outer(u, v):
    return [[a * b for b in v] for a in u]


def add(*Ms):
    return [[total(M[a][b] for M in Ms) for b in range(2)] for a in range(2)]


def scale(c, M):
    return [[c * x for x in r] for r in M]


def sq(M):
    """p^2: for p = p_i + p_j this is <ij>[ij]"""
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def apply(M, u):
    """x lambda, with (lambda_j lambda-tilde_j) lambda_i = <ji> lambda-tilde_j"""
    return [M[0][b] * u[1] - M[1][b] * u[0] for b in range(2)]


def col(M, i):
    return [r[i] for r in M]


ZERO = [[0, 0], [0, 0]]


class Kinematics:
    def __init__(self, lam, lt, x1=ZERO):
        self.lam, self.lt, self.n = lam, lt, len(lam[0])
        self.p = [outer(col(lam, i), col(lt, i)) for i in range(self.n)]
        self.x = [x1]                                       # x_i = x_1 - p_1 - ... - p_i-1
        for p in self.p:
            self.x.append(add(self.x[-1], scale(-1, p)))
        self.z = [col(lam, i) + apply(self.x[i], col(lam, i)) for i in range(self.n)]

    def a(self, i, j):
        return br(self.lam, i, j)

    def b(self, i, j):
        return br(self.lt, i, j)

    def sum_p(self, i, j):
        return add(ZERO, *self.p[i:j])

    def loop(self, D):
        """lambda_A, lambda_B, <AB> and l = x - x_1 from the printed global formula"""
        lA, lB = [[total(d * v for d, v in zip(row, self.lam[a])) for a in range(2)] for row in D]
        ab = lA[0] * lB[1] - lA[1] * lB[0]
        tA, tB = [[total(row[i] * self.a(i, j) / ab * self.lt[a][j] for i in range(self.n) for j in range(i)) for a in range(2)] for row in D]
        return lA, lB, ab, add(outer(lA, tB), scale(-1, outer(lB, tA)))

    def star(self, i, j):
        """the point x - x_1 of the line (i, j)"""
        u = [total(self.a(j, m) * self.lt[a][m] for m in range(j)) for a in range(2)]
        v = [total(self.a(i, m) * self.lt[a][m] for m in range(i)) for a in range(2)]
        return scale(1 / self.a(i, j), add(outer(col(self.lam, i), u), scale(-1, outer(col(self.lam, j), v))))


def generic(n):
    lam = [[rnd() for _ in range(n)] for _ in range(2)]
    K = kernel(lam)
    lt = mul([[rnd() for _ in K] for _ in range(2)], K)
    return lam, lt


def four(*rows):
    return det(rows)


section("1. Spinor helicity variables and momentum twistors")
ok_c = ok_x = ok_tilde = ok_four = True
for n in range(4, 9):
    lam, lt = generic(n)
    x1 = [[rnd(), rnd()], [rnd(), rnd()]]
    k = Kinematics(lam, lt, x1)
    ok_c = ok_c and all(a == b for r, s in zip(k.x[n], x1) for a, b in zip(r, s))
    ok_c = ok_c and all(sq(add(k.p[i], k.p[j])) == k.a(i, j) * k.b(i, j) for i, j in combinations(range(n), 2))
    # x_ij^2 = <i-1 i j-1 j> / (<i-1 i> <j-1 j>)
    for i, j in combinations(range(n), 2):
        left = sq(add(k.x[i], scale(-1, k.x[j]))) * k.a(i - 1, i) * k.a(j - 1, j)
        ok_x = ok_x and left == four(k.z[i - 1], k.z[i], k.z[j - 1], k.z[j])
    for i in range(n):
        u, v = k.a(i - 1, i), k.a(i, (i + 1) % n)
        w = k.a((i + 1) % n, i - 1)
        for a in range(2):
            val = (u * k.z[(i + 1) % n][2 + a] + w * k.z[i][2 + a] + v * k.z[i - 1][2 + a]) / (u * v)
            ok_tilde = ok_tilde and val == -k.lt[a][i]
        q = [(i + s) % n for s in range(4)]
        ok_four = ok_four and four(*[k.z[r] for r in q]) == k.a(q[0], q[1]) * k.a(q[1], q[2]) * k.a(q[2], q[3]) * k.b(q[1], q[2])
check("momentum conservation closes the polygon x_i, and (p_i + p_j)^2 = <ij>[ij]", ok_c)
check("x_ij^2 = <i-1 i j-1 j> / (<i-1 i><j-1 j>)", ok_x)
check("lambda-tilde from three neighbouring momentum twistors; with x_i+1 = x_i - p_i it appears with the sign -1", ok_tilde)
check("<i i+1 i+2 i+3> = <i i+1><i+1 i+2><i+2 i+3>[i+1 i+2]", ok_four)


def frac(a=1, b=12):
    return Fraction(RND.randint(a, b), RND.randint(1, 5))


def positive(k, n):
    """A generic point of G_+(k,n): k rows times a totally positive matrix"""
    M = [[Fraction(int(i == j)) for j in range(n)] for i in range(k)]
    for _ in range(2):
        for s in range(n - 1, 0, -1):
            for c in range(s, n):
                t = frac()
                for r in M:
                    r[c] += t * r[c - 1]
        for c in range(n):
            t = frac()
            for r in M:
                r[c] *= t
    return M


def minors(M):
    return [det([[r[c] for c in cc] for r in M]) for cc in combinations(range(len(M[0])), len(M))]


def moment(k, n):
    return [[Fraction(i + 1) ** a for i in range(n)] for a in range(k)]


def oriented_complement(M):
    """a basis of the complement of the rows of M (r x (r+2)), with det(M, i, j) = <ij> of the basis"""
    K = kernel(M)
    m = len(K[0])
    for i, j in combinations(range(m), 2):
        d = br(K, i, j)
        if d != 0:
            full = det([list(r) for r in M] + [[Fraction(int(q == s)) for q in range(m)] for s in (i, j)])
            return [K[0], [x * full / d for x in K[1]]]


def flips(seq):
    s = [x > 0 for x in seq if x != 0]
    return sum(a != b for a, b in zip(s, s[1:]))


class Tree:
    def __init__(self, k, n, curve):
        self.k, self.n = k, n
        self.C = positive(k, n)
        self.Lt = moment(k + 2, n) if curve else positive(k + 2, n)
        self.Lp = (moment(k - 2, n) if curve else positive(k - 2, n)) if k > 2 else []
        self.Yt = mul(self.C, tr(self.Lt))
        self.X = mul(self.Lp, tr(self.C)) if k > 2 else []
        Xp = oriented_complement(self.X) if k > 2 else [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        self.Xp = Xp
        self.lam = mul(Xp, self.C)
        self.lt = mul(oriented_complement(self.Yt), self.Lt)
        self.kin = Kinematics(self.lam, self.lt)

    def rest(self):
        """k-2 rows c such that (lambda, c) spans C, by the matrix G; None if G is singular"""
        G = [list(r) for r in self.Xp] + [[Fraction(int(j == i + 2)) for j in range(self.k)] for i in range(self.k - 2)]
        if det(G) == 0:
            return None
        return mul(G, self.C)[2:], det(G)

    def Q(self):
        return q_matrix(self.lam)


def q_matrix(lam):
    n = len(lam[0])
    a = lambda i, j: br(lam, i % n, j % n)
    Q = [[0 * lam[0][0]] * n for _ in range(n)]
    for i in range(n):
        d = a(i - 1, i) * a(i, i + 1)
        Q[i][(i + 1) % n] += a(i - 1, i) / d
        Q[i][i - 1] += a(i, i + 1) / d
        Q[i][i] += a(i + 1, i - 1) / d
    return Q


section("2. The momentum amplituhedron at tree level")
ok = {q: True for q in ("adj", "flip", "s", "conserve", "span", "same", "G", "Q", "cone", "z", "zflip", "ann")}
SAMPLES = 10
bad_s = tested = 0
TREES = {}
for n in range(4, NMAX + 1):
    for k in range(2, n - 1):
        for q in range(SAMPLES):
            t = Tree(k, n, curve=q % 2 == 0)
            kin = t.kin
            TREES.setdefault((k, n), []).append(t)
            ok["adj"] = ok["adj"] and all(kin.a(i, i + 1) > 0 and kin.b(i, i + 1) > 0 for i in range(n - 1))
            ok["flip"] = ok["flip"] and flips([kin.a(0, i) for i in range(1, n)]) == k - 2 and flips([kin.b(0, i) for i in range(1, n)]) == k
            mand = [sq(kin.sum_p(i, j)) for i in range(n) for j in range(i + 2, n + 1) if j - i <= n - 2]
            if q % 2 == 0:
                ok["s"] = ok["s"] and min(mand) > 0
            else:
                tested += 1
                bad_s += min(mand) <= 0
            ok["conserve"] = ok["conserve"] and all(x == 0 for r in mul(t.lam, tr(t.lt)) + mul(t.C, tr(t.lt)) for x in r)
            ok["span"] = ok["span"] and rank(t.C + t.lam) == k
            if k > 2:
                Lam, Cp = kernel(t.Lp), kernel(t.C)
                Y = mul(Cp, tr(Lam))
                ratio = {det(Y + [col(Lam, i), col(Lam, j)]) / det(t.X + [col(t.C, i), col(t.C, j)]) for i, j in combinations(range(n), 2)
                         if det(t.X + [col(t.C, i), col(t.C, j)]) != 0}
                ok["same"] = ok["same"] and len(ratio) == 1
                c, g = t.rest()
                ok["G"] = ok["G"] and rank(t.lam + c) == k and rank(t.lam + c + t.C) == k
                cc = mul(c, tr(t.Q()))
                m = minors(cc)
                ok["Q"] = ok["Q"] and (min(m) > 0 or max(m) < 0)
                ok["ann"] = ok["ann"] and all(x == 0 for r in mul(cc, kin.z) for x in r)
            facets = [det([kin.z[i], kin.z[i + 1], kin.z[j], kin.z[j + 1]]) for i in range(n - 1) for j in range(i + 2, n - 1)]
            if q % 2 == 0:
                ok["z"] = ok["z"] and min(facets) > 0
                ok["zflip"] = ok["zflip"] and flips([det(kin.z[:3] + [kin.z[i]]) for i in range(3, n)]) == k - 2
check("momentum conservation, lambda-tilde C^T = 0 and lambda inside the span of C", ok["conserve"] and ok["span"])
check("<Y i j> and (X i j)_C agree up to a common factor: the two definitions of lambda are the same", ok["same"])
check("<i i+1> > 0 and [i i+1] > 0 (sample: 2 <= k <= n-2, n <= %d)" % NMAX, ok["adj"])
check("<1 i> has k-2 sign flips and [1 i] has k (sample)", ok["flip"])
check("planar Mandelstam variables are positive if both external matrices lie on the moment curve (sample)", ok["s"])
print("        for other positive matrices a planar Mandelstam variable was <= 0 in %d of %d points" % (bad_s, tested))
check("G C = (lambda, c): lambda can be chosen as the first two rows of C", ok["G"])
check("the conjecture c-check = Q c in G_+(k-2,n) (sample, all k <= n-2, n <= %d)" % NMAX, ok["Q"])
check("c-check is orthogonal to the momentum twistors", ok["ann"])
check("momentum twistors for the moment curve: <i i+1 j j+1> > 0 and <1 2 3 i> has k-2 sign flips (sample)", ok["z"] and ok["zflip"])
good = True
for n in range(4, 9):
    lam, _ = generic(n)
    Q = q_matrix(lam)
    good = good and rank(Q) == n - 2 and all(x == 0 for r in mul(lam, tr(Q)) for x in r) and all(Q[i][j] == Q[j][i] for i in range(n) for j in range(n))
check("Q is symmetric, has rank n-2, and its kernel is lambda", good)

section("3. The loop momentum")
ok = {q: True for q in ("x", "gl", "phys", "two", "star", "wrap")}
for n in range(4, 8):
    lam, lt = generic(n)
    k = Kinematics(lam, lt)
    D, E = [[[rnd() for _ in range(n)] for _ in range(2)] for _ in range(2)]
    lA, lB, ab, l = k.loop(D)
    zA, zB = mul(D, k.z)
    ok["x"] = ok["x"] and all(u == v for z, s in ((zA, lA), (zB, lB)) for u, v in zip(z, s + apply(l, s)))
    g = [[rnd(), rnd()], [rnd(), rnd()]]
    l2 = k.loop(mul(g, D))[3]
    ok["gl"] = ok["gl"] and all(l[a][b] == l2[a][b] for a in range(2) for b in range(2))
    for i in range(n):
        i2 = (i + 1) % n
        ok["phys"] = ok["phys"] and four(zA, zB, k.z[i], k.z[i2]) == ab * k.a(i, i2) * sq(add(l, k.sum_p(0, i + 1)))
    _, _, cd, m = k.loop(E)
    zC, zD = mul(E, k.z)
    ok["two"] = ok["two"] and four(zA, zB, zC, zD) == ab * cd * sq(add(l, scale(-1, m)))
    for i, j in combinations(range(n), 2):
        ok["star"] = ok["star"] and four(zA, zB, k.z[i], k.z[j]) == ab * k.a(i, j) * sq(add(l, scale(-1, k.star(i, j))))
    ok["wrap"] = ok["wrap"] and all(x == 0 for r in k.star(0, n - 1) for x in r)
check("the printed formula for l solves z_A = sum d_Ai z_i, z_B = sum d_Bi z_i with l = x - x_1", ok["x"])
check("l does not change under GL(2) transformations of D", ok["gl"])
check("<AB i i+1> = <AB><i i+1> (l + p_1 + ... + p_i)^2", ok["phys"])
check("<(AB)_1 (AB)_2> = <AB>_1 <AB>_2 (l_1 - l_2)^2", ok["two"])
check("<AB i j> = <AB><ij> (l - l*_ij)^2, with l*_ij = (lambda_i sum_{m<j} <jm> lt_m - lambda_j sum_{m<i} <im> lt_m)/<ij>", ok["star"])
check("l*_1n = 0", ok["wrap"])


def loop_signs(t, D):
    """<AB i i+1>, and <AB 1 i>, from the spinor formulas"""
    kin, n = t.kin, t.n
    _, _, ab, l = kin.loop(D)
    phys = [ab * kin.a(i, i + 1) * sq(add(l, kin.sum_p(0, i + 1))) for i in range(n - 1)]
    row = [ab * kin.a(0, i) * sq(add(l, scale(-1, kin.star(0, i)))) for i in range(1, n) if kin.a(0, i) != 0]
    return phys, row


def stacked(cc):
    """D such that D and D over c-check are as in the definition, for one row c-check > 0"""
    n = len(cc)
    s, pts, slope = Fraction(0), [], Fraction(-RND.randint(0, 9))
    y = Fraction(0)
    for _ in range(n):
        pts.append((s, y))
        d = frac()
        slope += frac()
        s, y = s + d, y + slope * d
    return [[c * p[0] for c, p in zip(cc, pts)], [c * p[1] for c, p in zip(cc, pts)]]


ok = {q: True for q in ("mhv", "mhvflip", "nmhv", "nmhvflip", "one")}
for (k, n), trees in TREES.items():
    for t in trees[::2]:
        if k == 2:
            D = positive(2, n)
            phys, row = loop_signs(t, D)
            ok["mhv"] = ok["mhv"] and min(phys) > 0 and row[-1] > 0
            ok["mhvflip"] = ok["mhvflip"] and flips(row) == 2
            inside = [(i, j) for i in range(2, n) for j in range(i + 1, n)
                      if row[i - 2] > 0 > row[i - 1] and row[j - 2] < 0 < row[j - 1]]
            ok["one"] = ok["one"] and len(inside) == 1
        elif k == 3:
            c = mul(t.rest()[0], tr(t.Q()))[0]
            c = [abs(x) for x in c]
            D = stacked(c)
            assert min(minors(D + [c])) > 0
            phys, row = loop_signs(t, D)
            ok["nmhv"] = ok["nmhv"] and min(phys) > 0
            ok["nmhvflip"] = ok["nmhvflip"] and flips(row) == 3
check("MHV, one loop: all <AB i i+1> are positive and <AB 1 i> has 2 sign flips (sample, n <= %d)" % NMAX, ok["mhv"] and ok["mhvflip"])
check("NMHV, one loop: D over c-check positive gives <AB i i+1> > 0 (sample, moment curve)", ok["nmhv"])
check("NMHV, one loop: <AB 1 i> has k'+2 = 3 sign flips (sample)", ok["nmhvflip"])

section("4. MHV amplitudes at one loop")
check("every sampled point lies in exactly one kermit K_ij, 1 < i < j < n", ok["one"])
good = True
for n in range(4, 9):
    for i, j in combinations(range(1, n - 1), 2):
        row1, row2 = [Fraction(0)] * n, [Fraction(0)] * n
        row1[0], row2[0] = Fraction(1), Fraction(-1)
        row1[i] += frac(); row1[i + 1] += frac(); row2[j] += frac(); row2[j + 1] += frac()
        good = good and min(minors([row1, row2])) >= 0
check("the matrices K_ij with entries 1 and -1 in the first column are positive for positive parameters", good)


def gradient_matrix(logs):
    """each entry is a list of (sign, number with derivatives); returns the determinant of the dlogs"""
    rows = []
    for terms in logs:
        rows.append([Mod(sum(s * v.d[q] * pow(v.x, P - 2, P) for s, v in terms)) for q in range(4)])
    return det(rows)


def kermit_logs(k, l, i, j, r=0):
    """dlogs of Omega_K, labels relative to the reference point r; l = x - x_1"""
    n = k.n
    at = lambda q: (r + q) % n
    spur = lambda q: sq(add(l, scale(-1, k.star(*sorted((r, at(q)))))))
    phys = lambda q: sq(add(l, k.sum_p(0, at(q) + 1)))
    return [[(1, spur(i)), (-1, spur(i + 1))], [(1, phys(i)), (-1, spur(i + 1))],
            [(1, spur(j)), (-1, spur(j + 1))], [(1, phys(j)), (-1, spur(j + 1))]]


def variable_loop():
    unit = lambda q: tuple(int(q == s) for s in range(4))
    return [[Mod(RND.randrange(2, P), unit(2 * a + b)) for b in range(2)] for a in range(2)]


ok_k = ok_ref = True
box = None
for n in range(4, NMAX + 1):
    lam, lt = generic(n)
    k = Kinematics(lam, lt)
    for i, j in combinations(range(1, n - 1), 2):
        par = [Mod(RND.randrange(2, P), tuple(int(q == s) for s in range(4))) for q in range(4)]
        D = [[Mod(0)] * n for _ in range(2)]
        D[0][0], D[1][0] = Mod(1), Mod(-1)
        D[0][i] = D[0][i] + par[0]
        D[0][i + 1] = D[0][i + 1] + par[1]
        D[1][j] = D[1][j] + par[2]
        D[1][j + 1] = D[1][j + 1] + par[3]
        l = k.loop(D)[3]
        value = gradient_matrix(kermit_logs(k, l, i, j))
        want = 1 / (par[0] * par[1] * par[2] * par[3])
        ok_k = ok_k and value == want
    l = variable_loop()
    sums = [total(gradient_matrix(kermit_logs(k, l, i, j, r)) for i, j in combinations(range(1, n - 1), 2)) for r in range(n)]
    ok_ref = ok_ref and all(s == sums[0] for s in sums)
    if n == 4:
        s, t_ = sq(k.sum_p(0, 2)), sq(k.sum_p(1, 3))
        want = s * t_ / (sq(l) * sq(add(l, k.p[0])) * sq(add(l, k.p[0], k.p[1])) * sq(add(l, scale(-1, k.p[3]))))
        box = sums[0] == want or sums[0] == -want
check("Omega_K_ij in momentum space is dlog a dlog b dlog c dlog d in the parameters of the kermit (n <= %d)" % NMAX, ok_k)
check("the sum over kermits does not depend on the reference point, so only the poles (l + p_1 + ... + p_i)^2 remain", ok_ref)
check("n = 4: the sum is the box s t d^4l / (l^2 (l+p_1)^2 (l+p_1+p_2)^2 (l-p_4)^2), up to a sign", box)

section("5. Four points at two loops")


def region_form(v):
    """Canonical form of the region of D_1 = (1, x1, 0, -w1; 0, y1, 1, z1), D_2 with x2, ..., where all
    parameters are positive and det(D_1, D_2) > 0, i.e. (x1-x2)(z1-z2) + (y1-y2)(w1-w2) < 0.
    It is the sum over the orderings; in each of them w1 and w2 run over intervals."""
    x1, y1, z1, w1, x2, y2, z2, w2 = v
    pair = lambda a, b, first: 1 / (b * (a - b)) if first else 1 / (a * (b - a))      # first: a > b
    ray = lambda w, lo: 1 / (w - lo)
    interval = lambda w, lo, hi: (hi - lo) / ((w - lo) * (hi - w))
    out = 0
    for bx in (True, False):
        for bz in (True, False):
            for by in (True, False):
                r = (x1 - x2) * (z1 - z2) / (y1 - y2)             # condition: w1 - w2 < -r or > -r
                c = w2 - r
                if by:                                            # 0 < w1 < c, so w2 > r
                    ws = interval(w1, 0, c) * ray(w2, r if bx == bz else 0)
                elif bx == bz:                                    # r < 0: w1 > c > 0
                    ws = ray(w1, c) * ray(w2, 0)
                else:                                             # r > 0
                    ws = ray(w1, 0) * interval(w2, 0, r) + ray(w1, c) * ray(w2, r)
                out = pair(x1, x2, bx) * pair(z1, z2, bz) * pair(y1, y2, by) * ws + out
    return out


good = True
for _ in range(300):
    v = [frac() for _ in range(8)]
    D = [[1, v[0], 0, -v[3]], [0, v[1], 1, v[2]], [1, v[4], 0, -v[7]], [0, v[5], 1, v[6]]]
    D = [[Fraction(x) for x in r] for r in D]
    good = good and min(minors(D[:2])) >= 0 and (det(D) > 0) == ((v[0] - v[4]) * (v[2] - v[6]) + (v[1] - v[5]) * (v[3] - v[7]) < 0)
check("D_1 and D_2 are positive for positive parameters; det(D_1, D_2) > 0 is one quadratic condition", good)
hits, positive_all = 0, True
for t in [t for t in TREES[2, 4] for _ in range(12)]:
    v = [frac() for _ in range(8)]
    if (v[0] - v[4]) * (v[2] - v[6]) + (v[1] - v[5]) * (v[3] - v[7]) < 0:
        hits += 1
        D1, D2 = [[1, v[0], 0, -v[3]], [0, v[1], 1, v[2]]], [[1, v[4], 0, -v[7]], [0, v[5], 1, v[6]]]
        a, b = t.kin.loop(D1), t.kin.loop(D2)
        positive_all = positive_all and a[2] * b[2] * sq(add(a[3], scale(-1, b[3]))) > 0 and min(loop_signs(t, D1)[0] + loop_signs(t, D2)[0]) > 0
check("... and then <(AB)_1 (AB)_2> > 0 and all <(AB)_l i i+1> > 0 (sample of %d points)" % hits, positive_all and hits > 10)
signs = set()
for _ in range(4):
    lam, lt = generic(4)
    k = Kinematics(lam, lt)
    s, t_ = sq(k.sum_p(0, 2)), sq(k.sum_p(1, 3))
    vals, loops, jac = [], [], 1
    for _ in range(2):
        par = [Mod(RND.randrange(2, P), tuple(int(q == r) for r in range(4))) for q in range(4)]
        D = [[Mod(1), par[0], Mod(0), -par[3]], [Mod(0), par[1], Mod(1), par[2]]]
        l = k.loop(D)[3]
        jac = det([[Mod(l[a][b].d[q]) for q in range(4)] for a in range(2) for b in range(2)]) * jac
        loops.append([[Mod(e.x) for e in r] for r in l])
        vals += [Mod(p.x) for p in par]

    def integrand(u, v):
        m4, p12 = scale(-1, k.p[3]), add(k.p[0], k.p[1])
        d = sq(add(u, scale(-1, v)))
        first = s * t_ * t_ / (sq(u) * sq(add(u, k.p[0])) * sq(add(u, m4)) * d * sq(add(v, k.p[0])) * sq(add(v, p12)) * sq(add(v, m4)))
        second = s * s * t_ / (sq(u) * sq(add(u, k.p[0])) * sq(add(u, p12)) * d * sq(v) * sq(add(v, p12)) * sq(add(v, m4)))
        return first + second
    printed = integrand(*loops) + integrand(*loops[::-1])
    signs.add((printed * jac / region_form(vals)).x)
check("the canonical form of this region is the two-loop integrand, with s t^2 in the first and s^2 t in the second term,\n        s = (p_1+p_2)^2 and t = (p_2+p_3)^2", signs in ({1}, {P - 1}))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
