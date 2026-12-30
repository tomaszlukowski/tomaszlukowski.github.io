#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2308.02438
L. Ferro, R. Glew, T. Lukowski, J. Stalknecht, "Prescriptive Unitarity from Positive Geometries"

Run:   python check_2308.02438.py [n]
n   largest number of particles for the count of NMHV chambers: 8, 9 or 10 (default 9)

Only the standard library is needed (Python 3.8 or newer).  Counts and identities between
differential forms are checked exactly, with integers; the geometry is checked with
floating-point numbers for random points of the momentum amplituhedron.  A check marked
"sample" supports a statement for the points that were tried; it does not prove it.
"""
import math
import random
import sys
import time
from itertools import combinations, permutations, product

T0 = time.time()
passed = failed = 0
RND = random.Random(2308)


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
        return 9
    if len(sys.argv) == 2 and sys.argv[1] in ("8", "9", "10"):
        return int(sys.argv[1])
    print("usage: python check_2308.02438.py [n]   with n = 8, 9 or 10")
    sys.exit(2)


NMAX = argument()


# ---------------------------------------------------------------- linear algebra
def det(M):
    M, d = [list(r) for r in M], 1.0
    for c in range(len(M)):
        p = max(range(c, len(M)), key=lambda r: abs(M[r][c]))
        if M[p][c] == 0:
            return 0.0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


def kernel(M):
    """rows that span the orthogonal complement of the (independent) rows of M"""
    M, m, piv = [list(r) for r in M], len(M[0]), []
    for r in range(len(M)):
        q, c = max(((q, c) for q in range(r, len(M)) for c in range(m) if c not in piv), key=lambda t: abs(M[t[0]][t[1]]))
        M[r], M[q] = M[q], M[r]
        f = M[r][c]
        M[r] = [x / f for x in M[r]]
        for q in range(len(M)):
            if q != r:
                f = M[q][c]
                M[q] = [x - f * y for x, y in zip(M[q], M[r])]
        piv.append(c)
    out = []
    for c in range(m):
        if c not in piv:
            v = [0.0] * m
            v[c] = 1.0
            for r, p in zip(M, piv):
                v[p] = -r[c]
            out.append(v)
    return out


def rank(M, eps=1e-7):
    M = [[x / (math.sqrt(sum(y * y for y in r)) or 1.0) for x in r] for r in M]
    r = 0
    while r < len(M):
        q, c = max(((q, c) for q in range(r, len(M)) for c in range(len(M[0]))), key=lambda t: abs(M[t[0]][t[1]]))
        if abs(M[q][c]) < eps:
            break
        M[r], M[q] = M[q], M[r]
        for q in range(r + 1, len(M)):
            f = M[q][c] / M[r][c]
            M[q] = [x - f * y for x, y in zip(M[q], M[r])]
        r += 1
    return r


def mul(A, B):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def tr(A):
    return [list(c) for c in zip(*A)]


def br(M, i, j):
    return M[0][i] * M[1][j] - M[1][i] * M[0][j]


def flips(seq):
    s = [x > 0 for x in seq]
    return sum(a != b for a, b in zip(s, s[1:]))


close = lambda a, b, eps=1e-6: abs(a - b) <= eps * max(1e-9, abs(a), abs(b))


# ---------------------------------------------------------------- the space R^{2,2}
def vec(M):
    """x^mu from the matrix ((x0+x2, x1+x3), (-x1+x3, x0-x2))"""
    return ((M[0][0] + M[1][1]) / 2, (M[0][1] - M[1][0]) / 2, (M[0][0] - M[1][1]) / 2, (M[0][1] + M[1][0]) / 2)


def mat(v):
    return [[v[0] + v[2], v[1] + v[3]], [-v[1] + v[3], v[0] - v[2]]]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] - u[2] * v[2] - u[3] * v[3]


def low(v):
    return [v[0], v[1], -v[2], -v[3]]


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def dist(u, v):
    w = sub(u, v)
    return dot(w, w)


def orient(pts, q):
    """the determinant D_ijkl(q)"""
    pts = list(pts) + [q]
    return det([[1.0] * 5] + [[p[m] for p in pts] for m in range(4)])


def quad(a, b, c, d):
    """the points q^+ and q^- on the null-cones of a, b, c, d; None if they are complex"""
    rows = []
    for p in (b, c, d):
        w = sub(p, a)
        rows.append([2 * x for x in low(w)] + [-dot(w, w)])
    K = sorted(kernel(rows), key=lambda v: -abs(v[4]))
    u = [c / K[0][4] for c in K[0]]
    w = [y - K[1][4] * x for x, y in zip(u, K[1])]
    A, B, C = dot(w, w), dot(u, w), dot(u, u)
    disc = B * B - A * C
    if disc < 0:
        return None
    t = -B - math.copysign(math.sqrt(disc), B)
    out = [tuple(x + m + s * y for x, m, y in zip(a, u, w)) for s in (t / A, C / t)]
    return sorted(out, key=lambda q: -orient((a, b, c, d), q))


def trig(K, n):
    """a positive K x n matrix: points of a closed trigonometric curve"""
    th = sorted((i + RND.uniform(-0.45, 0.45)) * 2 * math.pi / n for i in range(n))
    rows = [[1.0] * n] if K % 2 else []
    for j in range(1, K // 2 + 1):
        f = j if K % 2 else j - 0.5
        rows += [[math.cos(f * t) for t in th], [math.sin(f * t) for t in th]]
    return rows


def complement(M):
    """a basis of the complement of the rows of M (r x (r+2)), oriented so that <ij> = det(M, i, j)"""
    K = kernel(M)
    m = len(K[0])
    i, j = max(combinations(range(m), 2), key=lambda t: abs(br(K, *t)))
    full = det([list(r) for r in M] + [[float(q == s) for q in range(m)] for s in (i, j)])
    return [K[0], [x * full / br(K, i, j) for x in K[1]]]


class Polygon:
    """a null polygon from (lambda, lambda-tilde), with x_1 = 0 and x_i+1 = x_i + p_i, scaled to size one"""

    def __init__(self, k, lam, lt):
        self.k, self.lam, self.n = k, lam, len(lam[0])
        X = [[[0.0, 0.0], [0.0, 0.0]]]
        for i in range(self.n):
            X.append([[X[-1][a][b] + lam[a][i] * lt[b][i] for b in range(2)] for a in range(2)])
        x = [vec(m) for m in X]
        self.size = max(max(map(abs, v)) for v in x)
        x = [tuple(c / self.size for c in v) for v in x]
        self.closed = max(map(abs, x[-1])) < 1e-9
        self.x = x[:-1]
        self.lt = [[c / self.size for c in r] for r in lt]
        self.z = [(lam[0][i], lam[1][i]) + self.twist(i, (0, 0, 0, 0)) for i in range(self.n)]

    def twist(self, i, y):
        """(x_i - y) lambda_i"""
        m, l = mat(sub(self.x[i], y)), (self.lam[0][i], self.lam[1][i])
        return (m[0][0] * l[1] - m[1][0] * l[0], m[0][1] * l[1] - m[1][1] * l[0])

    def pairs(self, y):
        """the matrix <i j> (y - l*_ij)^2"""
        w = [self.twist(i, y) for i in range(self.n)]
        return [[a[0] * b[1] - a[1] * b[0] for b in w] for a in w]

    def star(self, i, j):
        """l*_ij from the printed formula, labels 0, ..., n-1"""
        lam, lt = self.lam, self.lt
        M = [[sum(br(lam, l, j) * lam[a][i] * lt[b][l] for l in range(j)) - sum(br(lam, l, i) * lam[a][j] * lt[b][l] for l in range(i))
              for b in range(2)] for a in range(2)]
        return vec([[v / br(lam, i, j) for v in r] for r in M])

    def inside(self, y):
        """the definition of the one-loop geometry: (y-x_i)^2 >= 0 and k sign flips in each sequence"""
        if min(dist(y, p) for p in self.x) < 0:
            return False
        P, g, n = self.pairs(y), (-1) ** (self.k - 1), self.n
        return all(flips([P[i][j] for j in range(i + 1, n)] + [g * P[i][j] for j in range(i)]) == self.k for i in range(n))


def tree_ok(k, lam, lt, margin=0.0):
    """the positivity conditions of the tree-level momentum amplituhedron; margin excludes nearly degenerate points"""
    n = len(lam[0])
    if min(min(br(M, i, i + 1) for i in range(n - 1)) for M in (lam, lt)) <= 0:
        return False
    if flips([br(lam, 0, i) for i in range(1, n)]) != k - 2 or flips([br(lt, 0, i) for i in range(1, n)]) != k:
        return False
    x = Polygon(k, lam, lt).x
    return min(dist(x[i], x[j]) for i, j in combinations(range(n), 2) if j - i not in (1, n - 1)) > margin


def balanced(lam, lt):
    """the same configuration in a frame where lambda and lambda-tilde have similar size in all directions"""
    for _ in range(4):
        t = [math.sqrt(math.hypot(lt[0][i], lt[1][i]) / math.hypot(lam[0][i], lam[1][i])) for i in range(len(lam[0]))]
        out = []
        for M, s in ((lam, 1), (lt, -1)):
            M = [[x * u ** s for x, u in zip(r, t)] for r in M]
            a = math.sqrt(sum(x * x for x in M[0]))
            u = [x / a for x in M[0]]
            c = sum(x * y for x, y in zip(u, M[1]))
            v = [y - c * x for x, y in zip(u, M[1])]
            b = math.sqrt(sum(x * x for x in v))
            out.append([u, [x / b for x in v]])
        lam, lt = out
    return lam, lt


def sample(k, n, spread=None):
    """a random point of M_n,k,0: the image of a positive matrix C"""
    while True:
        C, Lt = trig(k, n), trig(k + 2, n)
        s = RND.choice((0.0, 0.7, 1.5, 2.5)) if spread is None else spread
        f = [math.exp(RND.gauss(0, s)) for _ in range(n)]
        C = [[x * y for x, y in zip(r, f)] for r in C]
        lt = mul(complement(mul(C, tr(Lt))), Lt)
        X = complement(mul(trig(k - 2, n), tr(C))) if k > 2 else [[1.0, 0.0], [0.0, 1.0]]
        lam, lt = balanced(mul(X, C), lt)
        if tree_ok(k, lam, lt, 1e-3):
            return Polygon(k, lam, lt)


section("1. Null polygons and momentum twistors")
ok = {q: True for q in ("null", "tw", "lt", "l", "l2", "seq", "map")}
for n in range(4, 9):
    for k in range(2, n - 1):
        for _ in range(4):
            P = sample(k, n, 0.5)
            x, z, lam = P.x, P.z, P.lam
            ok["null"] = ok["null"] and P.closed and all(abs(dist(x[i], x[i - 1])) < 1e-9 for i in range(n))
            a4 = lambda *t: det([z[i % n] for i in t])
            sg = (-1) ** (k - 1)
            for i, j in combinations(range(1, n), 2):
                ok["tw"] = ok["tw"] and close(dist(x[i], x[j]) * br(lam, i - 1, i) * br(lam, j - 1, j) + 1.0, a4(i - 1, i, j - 1, j) + 1.0)
            for i in range(1, n - 1):
                u, v, w = br(lam, i - 1, i), br(lam, i, i + 1), br(lam, i + 1, i - 1)
                for b in (2, 3):
                    ok["lt"] = ok["lt"] and close((u * z[i + 1][b] + w * z[i][b] + v * z[i - 1][b]) / (u * v) + 1.0, P.lt[b - 2][i] + 1.0)
            for i, j in combinations(range(n), 2):
                s = P.star(i, j)
                y = tuple(RND.uniform(-1, 1) for _ in range(4))
                if j == i + 1:
                    ok["l"] = ok["l"] and max(map(abs, sub(s, x[j]))) < 1e-7
                ok["l2"] = ok["l2"] and abs(br(lam, i, j) * dist(y, s) - P.pairs(y)[i][j]) < 1e-6 * (1 + abs(br(lam, i, j) * max(map(abs, s)) ** 2))
            for i in range(1, n - 2):
                for j in range(i + 2, n):
                    val = a4(i - 1, i, i + 1, j) / br(lam, i - 1, i)
                    ok["l2"] = ok["l2"] and close(br(lam, i + 1, j) * dist(x[i], P.star(i + 1, j)) + 1.0, val + 1.0, 1e-5)
            for i in range(n):
                q = P.pairs(x[i])
                seq = [q[(i + 1) % n][(i + 1 + s) % n] * (sg if i + 1 + s >= n > i + 1 else 1) for s in range(1, n - 2)]
                ok["seq"] = ok["seq"] and flips(seq) == k - 2
            D = [[RND.uniform(-1, 1) for _ in range(n)] for _ in range(2)]
            num, den = [0.0] * 4, 0.0
            for i, j in combinations(range(n), 2):
                m = (D[0][i] * D[1][j] - D[0][j] * D[1][i]) * br(lam, i, j)
                den += m
                num = [u + m * v for u, v in zip(num, P.star(i, j))]
            y, lines = [u / den for u in num], mul(D, z)
            for l in lines:
                m = mat(y)
                got = (m[0][0] * l[1] - m[1][0] * l[0], m[0][1] * l[1] - m[1][1] * l[0])
                ok["map"] = ok["map"] and all(abs(u - v) < 1e-6 * (1 + max(map(abs, y))) * (1 + max(map(abs, l))) for u, v in zip(got, l[2:]))
check("momentum conservation closes the polygon; neighbouring points are null-separated", ok["null"])
check("x_ij^2 = <i-1 i j-1 j> / (<i-1 i><j-1 j>), with z_i = (lambda_i, x_i lambda_i)", ok["tw"])
check("lambda-tilde from three neighbouring momentum twistors", ok["lt"])
check("l*_i,i+1 = x_i+1", ok["l"])
check("<ij> (y - l*_ij)^2 is the bracket of the line y with z_i, z_j; the printed special case for y = x_i", ok["l2"])
check("the sequences <i+1 j> (x_i - l*_i+1,j)^2 have k-2 sign flips for every i (sample, n <= 8)", ok["seq"])
check("the map D -> y gives the point whose twistor line is spanned by the rows of D z", ok["map"])


# ---------------------------------------------------------------- chambers
def cells(n):
    return list(combinations(range(1, n + 1), 5))


def incompatible(n, closed=True):
    """bit sets of incompatible NMHV cells from the sign rule; closed: i, j, k, l may themselves be labels"""
    C = cells(n)
    ix = {c: i for i, c in enumerate(C)}
    bad = [0] * len(C)
    for q in combinations(range(1, n + 1), 4):
        halves = []
        for parity in (0, 1):
            labels = [a for a in range(1, n + 1) if (a in q and closed) or (a not in q and sum(a > b for b in q) % 2 == parity)]
            halves.append([ix[c] for c in combinations(labels, 5)])
        for one, two in (halves, halves[::-1]):
            m = sum(1 << i for i in two)
            for i in one:
                bad[i] |= m
    return C, bad


def cliques(adj, collect=None):
    """number of maximal cliques (Bron and Kerbosch, with pivots)"""
    count = 0
    ones = (lambda v: v.bit_count()) if hasattr(int, "bit_count") else (lambda v: bin(v).count("1"))

    def extend(R, Q, X):
        nonlocal count
        if not Q:
            if not X:
                count += 1
                if collect is not None:
                    collect.append(R)
            return
        best, u, Y = -1, 0, Q | X
        while Y:
            b = Y & -Y
            i = b.bit_length() - 1
            Y ^= b
            c = ones(Q & adj[i])
            if c > best:
                best, u = c, i
        Y = Q & ~adj[u]
        while Y:
            b = Y & -Y
            i = b.bit_length() - 1
            Y ^= b
            extend(R + (i,) if collect is not None else R, Q & adj[i], X & adj[i])
            Q ^= b
            X |= b
    extend((), (1 << len(adj)) - 1, 0)
    return count


def missing(c, n):
    return tuple(a for a in range(1, n + 1) if a not in c)


section("2. Chambers")
CHAMBERS = {5: 1, 6: 9, 7: 71, 8: 728, 9: 15979, 10: 1144061}
TRIANGULATIONS = {5: 1, 6: 2, 7: 7, 8: 40, 9: 357, 10: 4824}
LIST, found_c, found_t = {}, {}, {}
for n in range(5, 11):
    C, bad = incompatible(n)
    N = len(C)
    good = [((1 << N) - 1) & ~b & ~(1 << i) for i, b in enumerate(bad)]
    if n <= NMAX:
        collect = [] if n <= 8 else None
        found_c[n] = cliques(good, collect)
        if n <= 8:
            LIST[n] = {frozenset(missing(C[i], n) for i in R) for R in collect}
    collect = []
    found_t[n] = cliques(bad, collect)
    if n == 6:
        two = {frozenset(missing(C[i], n) for i in R) for R in collect}
check("numbers of NMHV chambers for n = 5, ..., %d, as maximal sets of compatible cells: %s" % (NMAX, ", ".join(str(found_c[n]) for n in found_c)),
      all(CHAMBERS[n] == v for n, v in found_c.items()))
check("numbers of BCFW triangulations for n = 5, ..., 10, as maximal sets of incompatible cells: " + ", ".join(str(v) for v in found_t.values()),
      found_t == TRIANGULATIONS)
check("n = 6: the triangulations are {1},{3},{5} and {2},{4},{6}; the chambers are the nine intersections of an odd and an even cell",
      two == {frozenset({(1,), (3,), (5,)}), frozenset({(2,), (4,), (6,)})} and LIST[6] == {frozenset({(i,), (j,)}) for i in (1, 3, 5) for j in (2, 4, 6)})
FAMILIES = """12 13 23|12 15 25|12 13 25 35|12 13 27 37|13 14 37 47|12 15 27 57|12 13 27 35 57|13 14 24 25 35|13 14 35 47 57|
13 14 24 27 35 57|13 16 24 27 35 46 57""".replace("\n", "").split("|")


def rotate(c, r, n):
    return tuple(sorted((a - 1 + r) % n + 1 for a in c))


orbits = [{frozenset(rotate(tuple(map(int, c)), r, 7) for c in f.split()) for r in range(7)} for f in FAMILIES]
check("n = 7: the 71 chambers are the 11 printed families and their cyclic rotations", set().union(*orbits) == LIST[7] and sum(map(len, orbits)) == 71)
strict = incompatible(6, closed=False)[1]
check("the sign rule needs the labels i, j, k, l in both sets [n]^+ and [n]^-; without them no two cells for n = 6 are incompatible", not any(strict))


def nmhv_cells(P):
    """k = 3: the BCFW cells whose images contain the point: five momentum twistors with a positive relation"""
    n = P.n
    B = {t: det([P.z[i] for i in t]) for t in combinations(range(n), 4)}
    out = set()
    for t in combinations(range(n), 5):
        if len({(-1) ** j * B[t[:j] + t[j + 1:]] > 0 for j in range(5)}) == 1:
            out.add(tuple(i + 1 for i in range(n) if i not in t))
    return frozenset(out)


POINTS, seen, ok = {}, {}, True
families = lambda: sum(any(c in o for c in seen[7]) for o in orbits)
for n, number in ((6, 250), (7, 1500), (8, 500)):
    POINTS[n], seen[n] = [], set()
    for q in range(4 * number):
        if q >= number and (n != 7 or families() == 11):
            break
        P = sample(3, n)
        c = nmhv_cells(P)
        POINTS[n].append((P, c))
        seen[n].add(c)
    ok = ok and seen[n] <= LIST[n]
check("random points of M_n,3,0 lie in cells that form one of these chambers (sample: %s of 9, %d of 71, %d of 728 seen)" % tuple(len(seen[n]) for n in (6, 7, 8)), ok)
check("all nine chambers for n = 6 and all 11 families for n = 7 occur (sample)", len(seen[6]) == 9 and families() == 11)

lam = [[-96, -576, -960, -814, -526, 150, 1302, 0], [152, 478, 652, -194, -216, -780, 0, 434]]
lt = [[-62294, -9962, 7736, 6858, 0, -3704, 1418, 17576], [56248, -5774, -11716, 0, 6858, 2248, -4534, 11714]]
X8 = [[0, 7264960, 8754030, 1221334, -1569872, -2310536, -3465056, -2541938], [0, 2034440, 6078270, 9180014, 9845240, 8041586, 6765626, 3813992],
      [0, -1284736, 2964306, 3070442, 279236, 1019900, 1618820, 2541938], [0, -7434248, -8152254, -6638, -671864, -2475518, -862358, -3813992]]
EX = Polygon(3, lam, lt)
check("the printed example for n = 8, k = 3 conserves momentum and gives the printed points x_i",
      all(v == 0 for r in mul(lam, tr(lt)) for v in r) and tree_ok(3, lam, lt)
      and all(abs(EX.x[i][m] * EX.size - X8[m][i]) < 1e-3 for i in range(8) for m in range(4)))


def permutation(C):
    """affine permutation of the columns: v_i lies in the span of v_i+1, ..., v_sigma(i)"""
    n, out = len(C[0]), []
    col = tr(C)
    for i in range(n):
        j = i
        while j < i + n:
            span = [col[q % n] for q in range(i + 1, j + 1)]
            if rank(span) == rank(span + [col[i]]) if span else rank([col[i]]) == 0:
                break
            j += 1
        out.append(j + 1)
    return tuple(out)


def nmhv_matrix(label, n):
    """generic 3 x n matrix with (i-1 i i+1) = 0 for the labels i: runs of labels are planes"""
    planes, i = [], None
    start = next(a for a in range(1, n + 1) if a not in label)
    for s in range(n):
        a = (start - 1 + s) % n + 1
        if a in label:
            if i is None:
                i = [RND.uniform(-1, 1) for _ in range(3)]
                planes.append((i, set()))
            planes[-1][1].update({(a - 2) % n + 1, a, a % n + 1})
        else:
            i = None
    cols = []
    for a in range(1, n + 1):
        on = [p for p, s in planes if a in s]
        v = [RND.uniform(-1, 1) for _ in range(3)]
        if len(on) == 1:
            t = sum(x * y for x, y in zip(v, on[0])) / sum(x * x for x in on[0])
            v = [x - t * y for x, y in zip(v, on[0])]
        elif len(on) == 2:
            p, q = on
            v = [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]]
        cols.append(v)
    return tr(cols)


PRINTED = {(3, 5, 7, 6, 8, 9, 12, 10), (3, 6, 5, 7, 8, 9, 12, 10), (5, 4, 7, 6, 8, 9, 11, 10), (6, 4, 5, 7, 8, 9, 11, 10),
           (3, 4, 7, 6, 8, 9, 10, 13), (3, 4, 5, 7, 8, 9, 10, 14)}
example_cells = nmhv_cells(EX)
check("this point lies in six cells: " + " ".join("{%s}" % ",".join(map(str, c)) for c in sorted(example_cells)) + ", with the printed permutations",
      {permutation(nmhv_matrix(c, 8)) for c in example_cells} == PRINTED and example_cells in LIST[8])

section("3. Null-cones and the vertices of the one-loop geometry")
ok_two = ok_perm = ok_plane = True
for _ in range(60):
    n = RND.randint(4, 8)
    P = sample(RND.randint(2, n - 2), n, 0.5)
    t = sorted(RND.sample(range(n), 4))
    pts = [P.x[i] for i in t]
    Q = quad(*pts)
    if Q:
        ok_two = ok_two and orient(pts, Q[0]) > 0 > orient(pts, Q[1]) and all(abs(dist(q, p)) < 1e-6 * (1 + max(map(abs, q))) ** 2 for q in Q for p in pts)
        for s in permutations(range(4)):
            sign = (-1) ** sum(s[a] > s[b] for a, b in combinations(range(4), 2))
            q = quad(*[pts[i] for i in s])
            ok_perm = ok_perm and max(map(abs, sub(q[0 if sign > 0 else 1], Q[0]))) < 1e-5 * (1 + max(map(abs, Q[0])))
    # the cones of x_1 and x_2 meet in two planes: x_1 + lambda_1 (anything) and x_1 + (anything) lambda-tilde_1
    a, b = [RND.uniform(-1, 1) for _ in range(2)], [RND.uniform(-1, 1) for _ in range(2)]
    for M in ([[P.lam[i][0] * a[j] for j in range(2)] for i in range(2)], [[b[i] * P.lt[j][0] for j in range(2)] for i in range(2)]):
        y = tuple(u + v for u, v in zip(P.x[0], vec(M)))
        ok_plane = ok_plane and abs(dist(y, P.x[0])) < 1e-9 and abs(dist(y, P.x[1])) < 1e-9 * (1 + max(map(abs, y))) ** 2
check("four null-cones meet in two points, one on each side of the hyperplane through x_i, x_j, x_k, x_l", ok_two)
check("a permutation tau of the labels exchanges q^+ and q^- if tau is odd", ok_perm)
check("the null-cones of x_i and x_i+1 meet in two planes: fixed lambda_i and fixed lambda-tilde_i", ok_plane)


def near(q, pts):
    """a point next to q with random small positive (y - p)^2 for the four points p"""
    rows = [[2 * c for c in low(sub(q, p))] + [RND.uniform(0.5, 1)] for p in pts]
    d = det([r[:4] for r in rows])
    v = [det([r[:i] + [r[4]] + r[i + 1:4] for r in rows]) / d for i in range(4)]
    m = max(map(abs, v))
    return tuple(a + 1e-6 * b / m for a, b in zip(q, v))


def vertices(P):
    """the quadruple intersections q^+-_ijkl that are vertices of the one-loop geometry, e.g. '1234+'"""
    out = set()
    for t in combinations(range(P.n), 4):
        pts = [P.x[i] for i in t]
        for q, s in zip(quad(*pts) or (), "+-"):
            if all(dist(q, P.x[i]) > 0 for i in range(P.n) if i not in t) and P.inside(near(q, pts)):
                out.add("".join(str(i + 1) for i in t) + s)
    return frozenset(out)


def resolvable(P, q, eps=1e-9):
    """the printed criterion: can the zeros among the signs be replaced so that every row has k sign flips?"""
    n, k = P.n, P.k
    V = P.pairs(q)
    big = max(abs(v) for r in V for v in r)
    if min(dist(q, p) for p in P.x) < -eps:
        return False
    sign = {(i, j): 0 if abs(V[i][j]) < eps * big else (1 if V[i][j] > 0 else -1) for i, j in combinations(range(n), 2)}
    # <i i+1> (y - x_i+1)^2 cannot become negative
    for i in range(n - 1):
        sign[i, i + 1] = 1
    sign[0, n - 1] = (-1) ** k
    zeros = [p for p, s in sign.items() if s == 0]
    get = lambda i, j: sign[i, j] if i < j else (-1) ** k * sign[j, i]

    def rows():
        return all(flips([get(i, (i + s) % n) if i + s < n else get(i, i + s - n) for s in range(1, n)]) == k for i in range(n))
    for choice in product((1, -1), repeat=len(zeros)):
        sign.update(zip(zeros, choice))
        if rows():
            return True
    return False


ok = True
for k, n in ((2, 4), (2, 5), (3, 5), (2, 6), (3, 6), (4, 6)):
    for _ in range(3):
        P = sample(k, n, 0.5)
        V = vertices(P)
        for t in combinations(range(n), 4):
            for q, s in zip(quad(*[P.x[i] for i in t]) or (), "+-"):
                ok = ok and resolvable(P, q) == ("".join(str(i + 1) for i in t) + s in V)
check("replacing the zeros in the sign table of q^+-_ijkl gives the same vertices as a point next to q^+-_ijkl (sample, n <= 6)", ok)


def name(labels, sign, n):
    """the vertex q^sign_labels with the labels brought into increasing order"""
    l = [(a - 1) % n + 1 for a in labels]
    odd = sum(l[a] > l[b] for a, b in combinations(range(4), 2)) % 2
    return "".join(map(str, sorted(l))) + (sign if not odd else "-" if sign == "+" else "+")


def mhv(n, sign="+"):
    return frozenset(name((i, i + 1, j, j + 1), sign, n) for i, j in combinations(range(1, n + 1), 2) if j - i not in (1, n - 1))


ok = ok2 = True
for n in range(4, 9):
    for _ in range(12):
        ok = ok and vertices(sample(2, n)) == mhv(n)
        ok2 = ok2 and vertices(sample(n - 2, n)) == mhv(n, "-")
check("MHV: the vertices are q^+_i,i+1,j,j+1 (sample, n <= 8)", ok and mhv(5) == {"1234+", "2345+", "1345-", "1245+", "1235-"}
      and mhv(6) == {"1234+", "2345+", "3456+", "1456-", "1256+", "1236-", "1245+", "2356+", "1346-"})
check("MHV-bar: the vertices are q^-_i,i+1,j,j+1 (sample, n <= 8)", ok2)

ATTACH = {6: {(1,): "6123+ 3456- 2346+ 5613-"},
          7: {(1, 2): "1347- 1467- 4567- 3457+", (1, 3): "2357+", (1, 4): "1367- 3567-", (1,): "1237-"},
          8: {(1, 2, 3): "1458- 1578- 4568+ 5678-", (1, 2, 4): "3468+", (1, 3, 4): "2368+", (1, 4, 5): "1378- 3678-", (1, 2, 5): "1478- 4678-",
              (1, 4, 6): "3568-", (1, 2): "1348-", (1,): "1238-"}}
CELLV = {}
for n, table in ATTACH.items():
    CELLV[n] = {}
    for c, names in table.items():
        for r in range(n):
            s = frozenset(name([int(a) + r for a in v[:4]], v[4], n) for v in names.split())
            CELLV[n].setdefault(rotate(c, r, n), set()).update(s)


def from_cells(c, n):
    """union of the vertices attached to the cells of a chamber and to the larger images that contain them"""
    out = set()
    for label, vs in CELLV[n].items():
        if any(set(label) <= set(cell) for cell in c):
            out |= vs
    return frozenset(out)


ok = {n: all(vertices(P) == from_cells(c, n) for P, c in POINTS[n][:m]) for n, m in ((6, 120), (7, 220), (8, 90))}
number = {n: len({c for _, c in POINTS[n][:m]}) for n, m in ((6, 120), (7, 220), (8, 90))}
check("NMHV_6: the vertices in the chamber {i},{j} are Q^i and Q^j as defined in the text (sample, %d chambers)" % number[6], ok[6])
check("NMHV_7: the printed assignment of vertices to cells (sample, %d chambers)" % number[7], ok[7])
check("NMHV_8: the assignment of vertices to cells, with omega^-_3678 instead of the printed omega^+_3678 for {1,4,5} (sample, %d chambers)" % number[8], ok[8])
EXV = frozenset("1234+ 1245+ 1256+ 1268+ 2345+ 2356+ 2368+ 3456+ 3468+ 4567+ 1678+ 1238- 1348- 1457- 1478- 1567- 4678-".split())
check("the example for n = 8 has the 17 printed vertices", vertices(EX) == EXV == from_cells(example_cells, 8))
twice = lambda V, n: all(sum({(i - 2) % n + 1, i, i % n + 1} <= set(map(int, v[:4])) for v in V) == 2 for i in range(1, n + 1))
check("in every one of the 9, 71 and 728 chambers exactly two vertices have the form q_i-1,i,i+1,j for each i", all(twice(from_cells(c, n), n) for n in (6, 7, 8) for c in LIST[n]))
check("every NMHV vertex has two neighbouring labels", all(any((int(b) - int(a)) % n in (1, n - 1) for a, b in combinations(v[:4], 2))
                                                         for n in (6, 7, 8) for c in LIST[n] for v in from_cells(c, n)))


# ---------------------------------------------------------------- on-shell diagrams of quadruple cuts
def rank_one(m):
    c = max((0, 1), key=lambda c: m[0][c] ** 2 + m[1][c] ** 2)
    l = (m[0][c], m[1][c])
    r = 0 if abs(l[0]) > abs(l[1]) else 1
    return l, (m[r][0] / l[r], m[r][1] / l[r])


def diagrams(P, t, q):
    """the graphs of a quadruple cut: helicities of the four polygons and the matrix C glued from them
    (C is None if a polygon is neither MHV nor MHV-bar)"""
    n, legs, parts = P.n, {a: rank_one(mat(sub(P.x[a], q))) for a in t}, []
    for a, b in zip(t, t[1:] + t[:1]):
        ext = [(a + s) % n for s in range((b - a) % n)]
        spin = [((P.lam[0][i], P.lam[1][i]), (P.lt[0][i], P.lt[1][i])) for i in ext]
        spin += [(legs[b][0], tuple(-v for v in legs[b][1])), legs[a]]
        names, m = ext + [n + t.index(b), n + t.index(a)], len(spin)
        if m == 3:
            size = lambda s: abs(spin[0][s][0] * spin[1][s][1] - spin[0][s][1] * spin[1][s][0]) / math.hypot(*spin[0][s]) / math.hypot(*spin[1][s])
            if size(0) < size(1):
                r = max((0, 1), key=lambda r: abs(spin[0][0][r]))
                kinds = [(1, [[l[0][r] for l in spin]])]
            else:
                kinds = [(2, [[l[0][r] for l in spin] for r in (0, 1)])]
        else:
            kinds = [(2, [[l[0][r] for l in spin] for r in (0, 1)])]
            if m > 4:
                kinds.append((m - 2, kernel([[l[1][r] for l in spin] for r in (0, 1)])))
            kinds += [(h, None) for h in range(3, m - 2)]
        parts.append((names, kinds))
    out = []
    for pick in product(*[kinds for _, kinds in parts]):
        h = tuple(v for v, _ in pick)
        if sum(h) - 4 != P.k:
            continue
        if any(M is None for _, M in pick):
            out.append((h, None))
            continue
        rows = [(j, dict(zip(parts[j][0], r))) for j, (_, M) in enumerate(pick) for r in M]
        glue = []
        for leg in range(n, n + 4):
            first = next(j for j in range(4) if leg in parts[j][0])
            glue.append([d.get(leg, 0.0) * (1 if j == first else -1) for j, d in rows])
        C = [[sum(c * d.get(i, 0.0) for c, (_, d) in zip(v, rows)) for i in range(n)] for v in kernel(glue)]
        out.append((h, C))
    return out


def positive(C):
    C = tr([[v / (max(map(abs, c)) or 1.0) for v in c] for c in tr(C)])
    m = [det([[r[c] for c in cc] for r in C]) for cc in combinations(range(len(C[0])), len(C))]
    top = max(map(abs, m))
    return min(m) > -1e-7 * top or max(m) < 1e-7 * top


ok, ok_span, inside_count, outside, open_cases = True, True, 0, 0, 0
for k, n, number in ((2, 6, 4), (3, 6, 14), (3, 7, 10), (4, 7, 10), (3, 8, 5), (4, 8, 16), (5, 8, 5)):
    for _ in range(number):
        P = sample(k, n, RND.choice((0.0, 0.7)))
        V = vertices(P)
        for t in combinations(range(n), 4):
            for q, s in zip(quad(*[P.x[i] for i in t]) or (), "+-"):
                D = diagrams(P, t, q)
                if any(C is None for _, C in D):
                    open_cases += 1
                    continue
                vertex = "".join(str(i + 1) for i in t) + s in V
                ok = ok and vertex == any(positive(C) for _, C in D)
                inside_count += vertex
                outside += not vertex
                for _, C in D[:1] if vertex else ():
                    ok_span = ok_span and rank(C + P.lam, 1e-6) == k and max(abs(v) for r in mul(C, tr(P.lt)) for v in r) < 1e-6 * max(abs(v) for r in C for v in r)
check("main statement: q^+-_ijkl is a vertex exactly if the matrix C glued from its graph is positive (sample, k = 2, ..., 5, n <= 8:\n"
      "        %d vertices, %d other points; %d graphs with an NMHV hexagon or larger are not decided this way)" % (inside_count, outside, open_cases), ok)
check("these matrices satisfy C lambda-tilde^T = 0 and contain lambda", ok_span)
perms, ok_mhv = set(), True
for t in combinations(range(8), 4):
    for q, s in zip(quad(*[EX.x[i] for i in t]) or (), "+-"):
        if "".join(str(i + 1) for i in t) + s in EXV:
            D = [(h, C) for h, C in diagrams(EX, t, q) if C is not None and positive(C)]
            perms |= {permutation(C) for _, C in D}
            if t == (0, 1, 4, 5):
                example = D
check("the example: the graphs of its vertices give permutations from the printed chamber; q^+_1256 has helicities 1, 2, 1, 3 and\n"
      "        permutation {3,4,5,7,8,9,10,14}", perms <= PRINTED and [h for h, _ in example] == [(1, 2, 1, 3)] and permutation(example[0][1]) == (3, 4, 5, 7, 8, 9, 10, 14))
P = sample(2, 7, 0.5)
for t in combinations(range(7), 4):
    q = quad(*[P.x[i] for i in t])
    if q and "".join(str(i + 1) for i in t) + "+" in mhv(7):
        ok_mhv = ok_mhv and all(permutation(C) == tuple(range(3, 10)) for _, C in diagrams(P, t, q[0]))
check("MHV_7: every vertex q^+ has the permutation sigma(i) = i + 2", ok_mhv)
kinds, ok = set(), True
FOUR = {(1, 3, 5, 7): (6, 5, 8, 7, 10, 9, 12, 11), (0, 2, 4, 6): (4, 7, 6, 9, 8, 11, 10, 13)}
V84 = []
for q in range(420):
    P = sample(4, 8, 1.0)
    if q < 60:
        V84.append(vertices(P))
    for t, sigma in FOUR.items():
        pts = [P.x[i] for i in t]
        Q = quad(*pts)
        state = tuple(all(dist(p, x) > -1e-9 for x in P.x) and P.inside(near(p, pts)) for p in Q) if Q else (False, False)
        kinds.add(state)
        if Q and any(state) and q < 60:
            ok = ok and all(permutation(diagrams(P, t, p)[0][1]) == sigma for p in Q)
check("N^2MHV_8: neither, one or both of the points q^+- of a four-mass cut are vertices; all cases occur (sample)", len(kinds) == 4)
check("the cuts 2468 and 1357 belong to the cells {6,5,8,7,10,9,12,11} and {4,7,6,9,8,11,10,13}", ok)

counts = {}
for f in product(*[range(i, i + 5) for i in range(1, 5)]):
    if sorted(v % 4 for v in f) == [0, 1, 2, 3] and sum(f) - 10 == 8:
        F = lambda i: f[(i - 1) % 4] + (i - 1) // 4 * 4
        inversions = sum(F(i) > F(j) for i in range(1, 5) for j in range(i + 1, i + 5))
        counts[4 - inversions] = counts.get(4 - inversions, 0) + 1
graphs = {4: 1, 3: 4, 2: 4 + 4 + 2, 1: 4 + 8, 0: 4 + 2}
check("n = 4: G_+(2,4) has 1, 4, 10, 12, 6 cells of dimension 4, ..., 0, as many as the graphs in the table", counts == graphs)

section("4. Differential forms")


def jac(y, pts):
    """the Jacobian of the four functions (y - p)^2; omega_ijkl = jac / (product of the (y - p)^2) d^4y"""
    return det([[2 * c for c in low(sub(y, p))] for p in pts])


def box_numerator(a, b, c, d):
    e = dist(a, c) * dist(b, d)
    u, v = dist(a, b) * dist(c, d) / e, dist(b, c) * dist(a, d) / e
    r = (1 - u - v) ** 2 - 4 * u * v
    return 4 * math.sqrt(max(r, 0.0)) * e


ok_box = ok_log = ok_comp = ok_pent = ok_cyc = True
for q in range(40):
    n = RND.randint(5, 8)
    P = sample(RND.randint(2, n - 2), n, 0.5)
    t = sorted(RND.sample(range(n), 4))
    pts = [P.x[i] for i in t]
    Q = quad(*pts)
    y = tuple(RND.uniform(-1, 1) for _ in range(4))
    if Q:
        N = box_numerator(*pts)
        ok_box = ok_box and all(abs(jac(p, pts) - s * N) < 1e-5 * (abs(N) + max(1.0, max(map(abs, p)) ** 4)) for p, s in zip(Q, (1, -1)))
        for p, s in zip(Q, (1, -1)):
            if max(map(abs, p)) < 5 and abs(dist(y, p)) > 1e-2:
                rows = [[2 * (u / dist(y, x) - v / dist(y, p)) for u, v in zip(low(sub(y, x)), low(sub(y, p)))] for x in pts]
                scale = math.prod(max(map(abs, r)) for r in rows)
                ok_log = ok_log and abs(det(rows) + s * N / math.prod(dist(y, x) for x in pts)) < 1e-6 * scale
    i = RND.randint(1, n - 2)
    j = RND.choice([a for a in range(n) if abs(a - i) > 1])
    a, m, b, c = P.x[i - 1], P.x[i], P.x[i + 1], P.x[j]
    N = box_numerator(a, m, b, c)
    # the cones of a, m, b meet in two lines through m; the Jacobian on these lines vanishes linearly at m
    for M in ([[P.lam[u][i] * P.lt[v][i - 1] for v in range(2)] for u in range(2)], [[P.lam[u][i - 1] * P.lt[v][i] for v in range(2)] for u in range(2)]):
        w = vec(M)
        on = tuple(u + v for u, v in zip(m, w))
        J = det([[2 * e for e in low(sub(on, p))] for p in (a, m, b)] + [[e / sum(f * f for f in w) for e in w]])
        ok_comp = ok_comp and max(abs(dist(on, p)) for p in (a, m, b)) < 1e-9 * (1 + max(map(abs, on))) ** 2 and close(abs(N / (J * dist(m, c))), 1.0, 1e-4)
    five = [P.x[u] for u in RND.sample(range(n), 5)]
    rows = [[2 * (u / dist(y, x) - v / dist(y, five[4])) for u, v in zip(low(sub(y, x)), low(sub(y, five[4])))] for x in five[:4]]
    eps = det([[0.0] + [dist(y, x) for x in five], [1.0] * 6] + [[y[m]] + [x[m] for x in five] for m in range(4)])
    D = math.prod(dist(y, x) for x in five)
    big = math.prod(max(map(abs, r)) for r in rows)
    ok_pent = ok_pent and abs(det(rows) + 16 * eps / D) < 1e-6 * big
    total = sum((-1) ** (4 - u) * jac(y, five[:u] + five[u + 1:]) * dist(y, five[u]) for u in range(5)) / D
    ok_pent = ok_pent and abs(det(rows) - total) < 1e-6 * big
    turn = five[1:] + five[:1]
    ok_cyc = ok_cyc and abs(eps - det([[0.0] + [dist(y, x) for x in turn], [1.0] * 6] + [[y[m]] + [x[m] for x in turn] for m in range(4)])) < 1e-8 * (1 + abs(eps))
check("the Jacobian of the four cones is +-4 Delta x_ik^2 x_jl^2 at q^+-: omega_ijkl has unit residues, the box has residues +1 at q^+ and\n"
      "        -1 at q^-; so omega^+ and omega^- have residue +1 at q^+ and -1 at q^-, and 0 at the other point", ok_box)
check("the box is the d log form of the ratios with (x - q^+)^2 or with (x - q^-)^2, up to a sign", ok_log)
check("the composite residue of the box i-1,i,i+1,j at x_i is +-1, hence +-1/2 for omega^+-", ok_comp)
check("the pentagon form equals the printed sum of five omega_ijkl, and is -16 epsilon(x,i,j,k,l,m) / (five distances)", ok_pent)
check("the pentagon form is cyclically symmetric", ok_cyc)


# forms are written in the basis omega_ijkl (odd part) and boxes (even part), with doubled coefficients
def add(form, key, c):
    form[key] = form.get(key, 0) + c
    if form[key] == 0:
        del form[key]


def ordered(labels):
    s = tuple(sorted(labels))
    return s, (-1) ** sum(labels[a] > labels[b] for a, b in combinations(range(len(labels)), 2))


def from_vertices(V):
    """twice the sum of the omega^+- over the vertices"""
    form = {}
    for v in V:
        t = tuple(map(int, v[:4]))
        add(form, ("box", t), 1)
        add(form, ("odd", t), 1 if v[4] == "+" else -1)
    return form


def combine(boxes, pentagons, n):
    """twice (half the sum of boxes + half the sum of c * pentagon)"""
    form = {}
    for b in boxes:
        add(form, ("box", ordered([(a - 1) % n + 1 for a in b])[0]), 1)
    for p, c in pentagons:
        p = [(a - 1) % n + 1 for a in p]
        if len(set(p)) < 5:
            continue
        for u in range(5):
            t, s = ordered(p[:u] + p[u + 1:])
            add(form, ("odd", t), c * s * (-1) ** (4 - u))
    return form


def projective(form):
    """sum_l c_ijkl = 0 for all i, j, k: the odd part does not change if all (x-x_i)^2 are rescaled"""
    edge = {}
    for (kind, t), c in form.items():
        if kind == "odd":
            for u in range(4):
                add(edge, t[:u] + t[u + 1:], c * (-1) ** u)
    return not edge


digits = lambda text: [tuple(map(int, w)) for w in text.split()]
B6 = digits("1234 2345 3456 1456 1256 1236 1245 2356 1346")
check("MHV_5: five boxes and one pentagon", from_vertices(mhv(5)) == combine(digits("1234 2345 1345 1245 1235"), [((1, 2, 3, 4, 5), 1)], 5))
F6 = from_vertices(mhv(6))
check("MHV_6: nine boxes (the second box 2345 of the printed formula has to be 2356) and three pentagons, in both printed versions",
      F6 == combine(B6, [(p, 1) for p in digits("12345 12356 13456")], 6) == combine(B6, [(p, 1) for p in digits("12346 12456 23456")], 6)
      and F6 != combine(digits("1234 2345 3456 1456 1256 1236 1245 2345 1346"), [(p, 1) for p in digits("12345 12356 13456")], 6))
ok = True
for n in range(4, 12):
    for s in (1, -1):
        form = {}
        for i, j in combinations(range(1, n + 1), 2):
            if j - i not in (1, n - 1):
                t, o = ordered([(a - 1) % n + 1 for a in (i, i + 1, j, j + 1)])
                add(form, ("box", t), 1)
                add(form, ("odd", t), s * o)
        boxes = [(i, i + 1, j, j + 1) for i, j in combinations(range(1, n + 1), 2) if j - i not in (1, n - 1)]
        ok = ok and projective(form) and form == combine(boxes, [((1, i, i + 1, j, j + 1), s) for i, j in combinations(range(2, n + 1), 2)], n)
check("MHV and MHV-bar for all n <= 11: half the boxes i,i+1,j,j+1 plus or minus half the pentagons 1,i,i+1,j,j+1", ok)
Q6 = {i: frozenset(CELLV[6][(i,)]) for i in range(1, 7)}
BOX12, PENT12 = digits("1236 3456 2346 1356 1234 1456 1345 1246"), [((1, 3, 4, 5, 6), 1), ((1, 2, 3, 4, 6), -1)]
twelve = frozenset(name(tuple(map(int, v[:4])), v[4], 6) for v in "6123- 3456+ 2346- 1356+ 1234- 4561+ 3451- 2461+".split())
check("NMHV_6: the form printed for the chamber {1},{2} belongs to the chamber {4},{5}; for {1},{2} all signs + and - are exchanged",
      from_vertices(twelve) == combine(BOX12, PENT12, 6) and twelve == Q6[4] | Q6[5]
      and from_vertices(Q6[1] | Q6[2]) == combine(BOX12, [(p, -c) for p, c in PENT12], 6))
ok = {n: all(projective(from_vertices(from_cells(c, n))) for c in LIST[n]) for n in (6, 7, 8)}
check("the forms of all 9, 71 and 728 NMHV chambers are projectively invariant with all signs +1", all(ok.values()))
check("the form of a single cell {i} for n = 6 is not projectively invariant", not any(projective(from_vertices(Q6[i])) for i in Q6))


def tensor(terms):
    """sum of (tree form) ^ (loop form), with I_6 eliminated by I_1 + I_3 + I_5 = I_2 + I_4 + I_6"""
    out = {}
    for tree, form in terms:
        for i, c in tree.items():
            parts = ((i, c),) if i != 6 else ((1, c), (3, c), (5, c), (2, -c), (4, -c))
            for a, b in parts:
                for key, d in form.items():
                    add(out, (a, key), b * d)
    return out


lhs = tensor([({i: 1}, from_vertices(Q6[i])) for i in Q6])
boxes = [({1: 1, 4: 1}, combine(digits("1236 3456 2346 1356"), [], 6)), ({2: 1, 5: 1}, combine(digits("1234 1456 1345 1246"), [], 6)),
         ({3: 1, 6: 1}, combine(digits("1256 2345 1235 2456"), [], 6))]
first = ({1: 1, 4: -1}, combine([], [((1, 2, 3, 5, 6), 1), ((2, 3, 4, 5, 6), -1)], 6))
right = ({2: 1, 5: -1}, combine([], [((1, 2, 3, 4, 5), 1), ((1, 2, 4, 5, 6), -1)], 6))
wrong = ({2: 1, 5: -1}, combine([], [((1, 2, 3, 4, 5), 1), ((2, 3, 4, 5, 6), -1)], 6))
check("NMHV_6 in terms of boxes and pentagons: the printed formula holds if its last pentagon is 12456 instead of 23456",
      lhs == tensor(boxes + [first, right]) and lhs != tensor(boxes + [first, wrong]))
check("the sum over chambers equals the sum over cells: {1} = {1,2}+{1,4}+{1,6} = {1,3}+{1,5}+{1,7} for n = 7 (sample)",
      all(sum((1, j) in c for j in (2, 4, 6)) == sum((1, j) in c for j in (3, 5, 7)) <= 1 for _, c in POINTS[7]))
check("N^2MHV_8: the sampled forms are projectively invariant and have two vertices i-1,i,i+1,j for each i (%d vertex sets)" % len(set(V84)),
      all(projective(from_vertices(V)) and twice(V, 8) for V in V84))


def value(P, V, y):
    """the coefficient of d^4y in the canonical form"""
    out = 0.0
    for v in V:
        pts = [P.x[int(a) - 1] for a in v[:4]]
        out += (box_numerator(*pts) + (1 if v[4] == "+" else -1) * jac(y, pts)) / 2 / math.prod(dist(y, p) for p in pts)
    return out


def kermits(P, y):
    """the one-loop MHV integrand as a sum of kermits [1 i i+1; 1 j j+1], on the line of y"""
    n, W, out = P.n, P.pairs(y), 0.0
    for i in range(1, n - 1):
        for j in range(i + 1, n - 1):
            # <AB (1 i i+1) n (1 j j+1)> = <A 1 i i+1><B 1 j j+1> - <B 1 i i+1><A 1 j j+1>
            A, B = [1.0, 0.0] + line(y, (1.0, 0.0)), [0.0, 1.0] + line(y, (0.0, 1.0))
            f = lambda X, a: det([X, P.z[0], P.z[a], P.z[a + 1]])
            num = f(A, i) * f(B, j) - f(B, i) * f(A, j)
            out += num * num / (W[0][i] * W[i][i + 1] * W[0][i + 1] * W[0][j] * W[j][j + 1] * W[0][j + 1])
    return out


def line(y, l):
    m = mat(y)
    return [m[0][0] * l[1] - m[1][0] * l[0], m[0][1] * l[1] - m[1][1] * l[0]]


ratios, signs, conf = [], True, True
for n in range(4, 8):
    for _ in range(6):
        P = sample(2, n, 0.3)
        y = tuple(RND.uniform(-1, 1) for _ in range(4))
        ratios.append(value(P, mhv(n), y) / kermits(P, y))
check("MHV: the form agrees with the sum of kermits [1 i i+1; 1 j j+1] up to one common constant (n <= 7; constant %.4f)" % ratios[0], all(close(r, ratios[0], 1e-4) for r in ratios))


def inner(P, V):
    """points of the one-loop geometry between its vertices"""
    pts = P.x + [quad(*[P.x[int(a) - 1] for a in v[:4]])[0 if v[4] == "+" else 1] for v in V]
    out = []
    for _ in range(200):
        w = [RND.random() ** 3 for _ in pts]
        y = tuple(sum(a * p[m] for a, p in zip(w, pts)) / sum(w) for m in range(4))
        if P.inside(y) and min(dist(y, p) for p in P.x) > 1e-6:
            out.append(y)
            if len(out) == 12:
                break
    return out


count = 0
for k, n in ((2, 4), (2, 5), (2, 6), (3, 6), (3, 7), (4, 8)):
    for _ in range(5):
        P = sample(k, n, 0.3)
        V = vertices(P)
        vals = [value(P, V, y) for y in inner(P, V)]
        count += len(vals)
        signs = signs and len({v > 0 for v in vals}) <= 1
        b = tuple(RND.uniform(-0.04, 0.04) for _ in range(4))
        f = lambda x: 1 - 2 * dot(b, x) + dot(b, b) * dot(x, x)
        move = lambda x: tuple((u - w * dot(x, x)) / f(x) for u, w in zip(x, b))
        y = tuple(RND.uniform(-1, 1) for _ in range(4))
        M = Polygon.__new__(Polygon)
        M.x, M.n = [move(x) for x in P.x], n
        conf = conf and min(f(x) for x in P.x) > 0 and close(value(M, V, move(y)), value(P, V, y) * f(y) ** 4, 1e-4)
check("the canonical forms have a fixed sign inside the geometry (sample of %d points, k <= 4, n <= 8)" % count, signs and count > 200)
check("they are invariant under special conformal transformations", conf)

section("5. Exchange relations between the points")
ok = ok_all = True
for n in range(4, 9):
    P = sample(2, n, 0.4)
    points, chord = {}, lambda i, j: (min(i, j), max(i, j))
    for i in range(n):
        points[chord(i, (i + 1) % n)] = P.x[(i + 1) % n]
    direct = {chord(i, j): quad(P.x[i], P.x[i + 1], P.x[j], P.x[(j + 1) % n])[0] for i, j in combinations(range(n), 2) if j - i not in (1, n - 1)}
    current = {(0, j) for j in range(2, n - 1)}
    for c in current:
        points[c] = direct[c]
    seen_t, todo = {frozenset(current)}, [frozenset(current)]
    while todo:
        T = todo.pop()
        sides = T | {chord(i, (i + 1) % n) for i in range(n)}
        for d in T:
            a, c = d
            b, e = [v for v in range(n) if v not in d and chord(a, v) in sides and chord(c, v) in sides]
            x1, x2, x3, x4 = (points[chord(*s)] for s in ((a, b), (b, c), (c, e), (e, a)))
            u, v = dist(x2, x4), dist(x1, x3)
            new = tuple((u * (p + r) + v * (q + s)) / (u + v) - o for p, q, r, s, o in zip(x1, x2, x3, x4, points[d]))
            f = chord(b, e)
            if f in points:
                ok = ok and max(map(abs, sub(points[f], new))) < 1e-4
            points[f] = new
            T2 = frozenset(T - {d} | {f})
            if T2 not in seen_t:
                seen_t.add(T2)
                todo.append(T2)
    ok_all = ok_all and len(seen_t) == math.comb(2 * n - 4, n - 2) // (n - 1) and all(max(map(abs, sub(points[c], direct[c]))) < 1e-4 for c in direct)
    if n == 5:
        five = {frozenset(name((i + 1, i + 2, j + 1, j + 2), "+", 5) for i, j in T) for T in seen_t}
check("the exchange relation for q^+ + q^- holds in every flip of a triangulation of the n-gon (n <= 8)", ok)
check("starting from q^+_12j,j+1, flips and the exchange relation give all points q^+_i,i+1,j,j+1 (n <= 8)", ok_all)
check("n = 5: the five triangulations are the printed ones", five == {frozenset(s.split()) for s in ("1245+ 1234+", "1234+ 1345-", "1345- 1235-", "1235- 2345+", "2345+ 1245+")})

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
