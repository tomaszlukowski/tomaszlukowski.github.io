#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2407.12906
L. Ferro, R. Glew, T. Lukowski, J. Stalknecht, "The Two-loop MHV Momentum Amplituhedron
from Fibrations of Fibrations"

Run:   python check_2407.12906.py [n]
n   largest number of particles: 6, 7 or 8 (default 8)

Only the standard library is needed (Python 3.8 or newer).  Forms are compared as numbers at
random points; the geometry is checked for random null polygons.  A check marked "sample"
supports a statement for the points that were tried; it does not prove it.
"""
import math
import random
import sys
import time
from itertools import combinations, permutations, product

T0 = time.time()
passed = failed = 0
RND = random.Random(2407)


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
        return 8
    if len(sys.argv) == 2 and sys.argv[1] in ("6", "7", "8"):
        return int(sys.argv[1])
    print("usage: python check_2407.12906.py [n]   with n = 6, 7 or 8")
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
    """a null polygon for MHV kinematics: x_1 = 0, x_i+1 = x_i + lambda_i lambda-tilde_i, scaled to size one, with the
    quadruple cuts l*_ij = q^+_i,i+1,j,j+1 (star) and q^-_i,i+1,j,j+1 (other); labels run from 0 to n-1"""

    def __init__(self, lam, lt):
        self.lam, self.n = lam, len(lam[0])
        X = [[[0.0, 0.0], [0.0, 0.0]]]
        for i in range(self.n):
            X.append([[X[-1][a][b] + lam[a][i] * lt[b][i] for b in range(2)] for a in range(2)])
        x = [vec(m) for m in X[:-1]]
        size = max(max(map(abs, v)) for v in x)
        self.x = [tuple(c / size for c in v) for v in x]
        n = self.n
        self.chords = [(i, j) for i, j in combinations(range(n), 2) if j - i not in (1, n - 1)]
        self.star, self.other = {}, {}
        for i, j in self.chords:
            self.star[i, j], self.other[i, j] = quad(*self.corners(i, j))

    def corners(self, i, j):
        return [self.x[a % self.n] for a in (i, i + 1, j, j + 1)]

    def pairs(self, y):
        """the matrix <i j> (y - l*_ij)^2"""
        w = []
        for i in range(self.n):
            m, a, b = mat(sub(self.x[i], y)), self.lam[0][i], self.lam[1][i]
            w.append((m[0][0] * b - m[1][0] * a, m[0][1] * b - m[1][1] * a))
        return [[a[0] * b[1] - a[1] * b[0] for b in w] for a in w]

    def inside(self, y):
        """the definition of the one-loop fiber for k = 2"""
        if min(dist(y, p) for p in self.x) < 0:
            return False
        P, n = self.pairs(y), self.n
        return all(flips([P[i][j] for j in range(i + 1, n)] + [-P[i][j] for j in range(i)]) == 2 for i in range(n))

    def points(self, number, power=3):
        """random points of the one-loop fiber: combinations of its vertices"""
        V = self.x + list(self.star.values())
        out = []
        while len(out) < number:
            p = RND.choice((1, power, 2 * power))
            w = [RND.random() ** p for _ in V]
            y = tuple(sum(a * v[m] for a, v in zip(w, V)) / sum(w) for m in range(4))
            if min(dist(y, x) for x in self.x) > 1e-5 and self.inside(y):
                out.append(y)
        return out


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


def sample(n, spread=None):
    """a random null polygon from the image of G_+(2,n)"""
    while True:
        lam, Lt = trig(2, n), trig(4, n)
        s = RND.choice((0.0, 0.5, 1.0)) if spread is None else spread
        f = [math.exp(RND.gauss(0, s)) for _ in range(n)]
        lam = [[x * y for x, y in zip(r, f)] for r in lam]
        lam, lt = balanced(lam, mul(complement(mul(lam, tr(Lt))), Lt))
        P = Polygon(lam, lt)
        if min(dist(P.x[i], P.x[j]) for i, j in P.chords) > 1e-3:
            return P


anywhere = lambda: tuple(RND.uniform(-1, 1) for _ in range(4))


def generic(P, others=()):
    """a random point that is not close to a null-cone of the x_i, the l*_ij or the other points"""
    while True:
        y = anywhere()
        if min(abs(dist(y, p)) for p in P.x + list(P.star.values()) + list(others)) > 0.01:
            return y


# ---------------------------------------------------------------- differential forms: coefficients of d^4y
def jac(y, pts):
    """the Jacobian of the four functions (y - p)^2; omega_ijkl = jac / (product of the (y - p)^2) d^4y"""
    return det([[2 * c for c in low(sub(y, p))] for p in pts])


def box_numerator(a, b, c, d):
    """4 Delta (a-c)^2 (b-d)^2"""
    e, f, g = dist(a, c) * dist(b, d), dist(a, b) * dist(c, d), dist(b, c) * dist(a, d)
    return 4 * math.sqrt(max((e - f - g) ** 2 - 4 * f * g, 0.0))


def box(y, pts):
    return box_numerator(*pts) / math.prod(dist(y, p) for p in pts)


def omega(y, pts, sign):
    """omega^+ or omega^- for four points"""
    return (box_numerator(*pts) + sign * jac(y, pts)) / 2 / math.prod(dist(y, p) for p in pts)


def one_loop(y, x):
    """the canonical form of the one-loop fiber of the polygon with corners x"""
    n = len(x)
    return sum(omega(y, [x[i], x[i + 1], x[j], x[(j + 1) % n]], 1) for i, j in combinations(range(n), 2) if j - i not in (1, n - 1))


def S(a, b, c, d):
    return dist(a, d) + dist(b, c) - dist(a, c) - dist(b, d)


def corner_box(P, i, y, x):
    """the box with the corners x_i-1, x_i, x_i+1 and the point x, with the signed numerator 4 (x_i-1 - x_i+1)^2 (x_i - x)^2"""
    a, b, c = P.x[i - 1], P.x[i], P.x[(i + 1) % P.n]
    return 4 * dist(a, c) * dist(b, x) / math.prod(dist(y, p) for p in (a, b, c, x))


def chiral(P, c, y, x):
    """the chiral pentagon for the chord c = (i, j) and the point x"""
    p = P.corners(*c)
    return 4 * S(*p) * dist(y, P.other[c]) * dist(P.star[c], x) / math.prod(dist(y, q) for q in p + [x])


def halves(P, c):
    """the polygons x_ij and x_ji into which l*_ij cuts the null polygon"""
    i, j = c
    return P.x[i + 1:j + 1] + [P.star[c]], P.x[j + 1:] + P.x[:i + 1] + [P.star[c]]


def positive_part(P, c, y):
    """the printed form of the region (y - l*_ij)^2 > 0"""
    return sum(one_loop(y, h) for h in halves(P, c))


def near(q, pts):
    """a point next to q with random small positive (y - p)^2 for the four points p"""
    rows = [[2 * c for c in low(sub(q, p))] + [RND.uniform(0.5, 1)] for p in pts]
    d = det([r[:4] for r in rows])
    v = [det([r[:i] + [r[4]] + r[i + 1:4] for r in rows]) / d for i in range(4)]
    m = max(map(abs, v))
    return tuple(a + 1e-6 * b / m for a, b in zip(q, v))


section("1. Null polygons and the one-loop fiber")
SIZES = range(4, NMAX + 1)
ok = {q: True for q in ("null", "pos", "seq", "star", "v")}
for n in SIZES:
    for _ in range(6):
        P = sample(n)
        x, lam = P.x, P.lam
        ok["null"] = ok["null"] and all(abs(dist(x[i], x[i - 1])) < 1e-9 for i in range(n))
        ok["pos"] = ok["pos"] and all(lam[0][i] * lam[1][j] > lam[1][i] * lam[0][j] for i, j in combinations(range(n), 2))
        ok["pos"] = ok["pos"] and all(dist(x[i], P.star[c]) > -1e-9 for i in range(n) for c in P.chords)
        for i in range(n):
            q = P.pairs(x[i])
            seq = [q[(i + 1) % n][(i + 1 + s) % n] * (-1 if i + 1 + s >= n > i + 1 else 1) for s in range(1, n - 2)]
            ok["seq"] = ok["seq"] and flips(seq) == 0
        y = anywhere()
        W = P.pairs(y)
        for i, j in P.chords:
            b = lam[0][i] * lam[1][j] - lam[1][i] * lam[0][j]
            ok["star"] = ok["star"] and close(b * dist(y, P.star[i, j]) + 1, W[i][j] + 1)
        inside = set()
        for t in combinations(range(n), 4):
            pts = [x[i] for i in t]
            for q, s in zip(quad(*pts) or (), (1, -1)):
                if all(dist(q, x[i]) > 0 for i in range(n) if i not in t) and P.inside(near(q, pts)):
                    inside.add((t, s))
        want = set()
        for i, j in P.chords:
            t = [i, i + 1, j, (j + 1) % n]
            want.add((tuple(sorted(t)), -1 if j + 1 == n else 1))
        ok["v"] = ok["v"] and inside == want
check("sampled polygons are null; all <ij> > 0; the x_i and l*_ij are not negatively separated from the x_i (n <= %d)" % NMAX, ok["null"] and ok["pos"])
check("the sequences <a+1 b> (x_a - l*_a+1,b)^2 have no sign flips for k = 2", ok["seq"])
check("q^+_a,a+1,b,b+1 is the point l*_ab with <ab> (y - l*_ab)^2 = bracket of y with z_a and z_b", ok["star"])
check("the vertices of the one-loop fiber are the x_a and l*_ab = q^+_a,a+1,b,b+1 (sample, n <= %d)" % NMAX, ok["v"])
ok_res = ok_corner = ok_simple = ok_pent = True
for n in SIZES:
    P = sample(n, 0.3)
    x = P.x
    t = sorted(RND.sample(range(n), 4))
    pts = [x[i] for i in t]
    for q, s in zip(quad(*pts) or (), (1, -1)):
        N, J = box_numerator(*pts), jac(q, pts)
        ok_res = ok_res and close(J, s * N, 1e-5)
    for i in range(n):
        three = (x[i - 1], x[i], x[(i + 1) % n])
        if n > 4:
            ok_corner = ok_corner and sum(all(p in P.corners(*c) for p in three) for c in P.chords) == 2
    y, p = anywhere(), anywhere()
    for a in range(n):
        b, c = RND.sample([q for q in range(n) if q not in (a, (a + 1) % n)], 2)
        u = [x[a], x[(a + 1) % n], x[b], x[c]]
        ok_simple = ok_simple and close(box_numerator(*u) + 1, 4 * abs(dist(u[0], u[2]) * dist(u[1], u[3]) - dist(u[0], u[3]) * dist(u[1], u[2])) + 1)
    for c in P.chords:
        f = P.corners(*c) + [p]
        odd = sum((-1) ** (4 - u) * jac(y, f[:u] + f[u + 1:]) / math.prod(dist(y, q) for q in f[:u] + f[u + 1:]) for u in range(5))
        four = [box(y, f[:u] + f[u + 1:]) for u in range(5)]
        val = chiral(P, c, y, p)
        ok_pent = ok_pent and any(abs(val - (odd + sum(a * b for a, b in zip(s, four))) / 2) < 1e-6 * (abs(val) + max(map(abs, four))) for s in product((1, -1), repeat=5))
check("residues: omega^+ has +1 at q^+ and omega^- has -1 at q^-, both vanish at the other point", ok_res)
check("every corner x_a belongs to exactly two vertices q^+-_a-1,a,a+1,b for n > 4", ok_corner)
check("the numerator of the box for null-separated x_a, x_a+1 is 4 |x_ab^2 x_a+1,c^2 - x_ac^2 x_a+1,b^2|", ok_simple)
check("the chiral pentagon is half the pentagon plus or minus half of each of the five boxes", ok_pent)
ok = True
for n in SIZES:
    P = sample(n, 0.3)
    y, p = anywhere(), anywhere()
    ok = ok and close(one_loop(y, P.x), sum(corner_box(P, i, y, p) for i in range(n)) + sum(chiral(P, c, y, p) for c in P.chords), 1e-5)
check("one loop: corner boxes and chiral pentagons with an arbitrary point x add up to the sum over the vertices", ok)

section("2. One-loop chambers")


def signs(P, y):
    return tuple(dist(y, P.star[c]) > 0 for c in P.chords)


def descents(w):
    """cyclic descents: i stands to the left of i-1 (of n for i = 1)"""
    n, at = len(w), {v: q for q, v in enumerate(w)}
    return {i for i in w if at[i] < at[i - 1 if i > 1 else n]}


def index_sets(w):
    n, out = len(w), {}
    for r in range(1, n + 1):
        last = r - 1 if r > 1 else n
        q = w.index(last)
        out[r] = descents(w[q + 1:] + w[:q + 1])
    return out


def pattern(w):
    """the signs sgn_ij of the chamber of a permutation"""
    n, I = len(w), index_sets(w)
    sgn = {(i, j): (-1) ** (len([a for a in I[i] if i <= a <= j - 1]) - 1) for i, j in combinations(range(1, n + 1), 2)}
    return sgn


EULER = {4: 1, 5: 11, 6: 66, 7: 302, 8: 1191}
RULE, PERMS, ok_count, ok_wall = {}, {}, True, True
for n in SIZES:
    PERMS[n] = {}
    for q in permutations(range(1, n)):
        w = q + (n,)
        if len(descents(w)) == 3:
            sgn = pattern(w)
            ok_wall = ok_wall and all(sgn[i, i + 1] == 1 for i in range(1, n)) and sgn[1, n] == 1
            PERMS[n][w] = tuple(sgn[i + 1, j + 1] > 0 for i, j in combinations(range(n), 2) if j - i not in (1, n - 1))
    RULE[n] = set(PERMS[n].values())
    ok_count = ok_count and len(PERMS[n]) == len(RULE[n]) == EULER[n]
check("permutations with w_n = n and three cyclic descents: %s, each with its own sign pattern" % ", ".join(str(len(RULE[n])) for n in SIZES), ok_count)
check("the sign rule gives + for all distances to the corners x_a", ok_wall)
A = [[1]]
for n in range(2, 9):
    A.append([(m + 1) * (A[-1][m] if m < n - 1 else 0) + (n - m) * (A[-1][m - 1] if m else 0) for m in range(n)])
check("these are the Eulerian numbers E_3,n-1", all(A[n - 2][2] == EULER[n] for n in SIZES))
SEEN, ok, YS = {}, True, {}
for n in SIZES:
    SEEN[n], YS[n] = set(), []
    least, most = {4: (5, 5), 5: (12, 100), 6: (40, 400), 7: (60, 60), 8: (40, 40)}[n]
    for q in range(most):
        if q >= least and len(SEEN[n]) == EULER[n]:
            break
        P = sample(n)
        for y in P.points({4: 10, 5: 40, 6: 60, 7: 40, 8: 20}[n]):
            if min(abs(dist(y, v)) for v in P.star.values()) > 1e-6:
                s = signs(P, y)
                ok = ok and s in RULE[n]
                if s not in SEEN[n] or RND.random() < 0.01:
                    YS[n].append((P, y, s))
                SEEN[n].add(s)
check("points of the one-loop fiber only have the sign patterns of these permutations (sample; seen: %s)" % ", ".join("%d of %d" % (len(SEEN[n]), EULER[n]) for n in SIZES), ok)
check("all 1, 11 and 66 patterns for n = 4, 5, 6 occur", all(SEEN[n] == RULE[n] for n in (4, 5, 6)))
#         l13 l24 l35 l14 l25 in chambers 1, ..., 11
TABLE = ("+---++-----", "++----+----", "-++----+---", "--++----+--", "---++----+-")
order = [(0, 2), (1, 3), (2, 4), (0, 3), (1, 4)]
columns = [{c: TABLE[r][q] == "+" for r, c in enumerate(order)} for q in range(11)]
chords5 = [(i, j) for i, j in combinations(range(5), 2) if j - i not in (1, 4)]
CH5 = [tuple(col[c] for c in chords5) for col in columns]
check("n = 5: the 11 printed columns of signs", set(CH5) == RULE[5] and len(set(CH5)) == 11)
SETS = {(4, 3, 1, 2, 5): "134 245 345 145 135", (4, 1, 3, 2, 5): "134 235 345 245 135", (2, 4, 1, 3, 5): "124 235 134 245 135"}
check("n = 5: the printed sets I_r of the permutations 43125, 41325 and 24135; they belong to the chambers 1, 6 and 11",
      all([index_sets(w)[r] for r in range(1, 6)] == [set(map(int, t)) for t in v.split()] for w, v in SETS.items())
      and [PERMS[5][w] for w in SETS] == [CH5[0], CH5[5], CH5[10]])
ok = True
for n in (5, 6, 7):
    if n > NMAX:
        continue
    back = {v: w for w, v in PERMS[n].items()}

    def normal(w):
        q = w.index(n)
        return w[q + 1:] + w[:q + 1]
    for w, s in PERMS[n].items():
        a = {t for t in (s[:q] + (not s[q],) + s[q + 1:] for q in range(len(s))) if t in back}
        b = set()
        for q in range(n):
            v = list(w)
            v[q], v[(q + 1) % n] = v[(q + 1) % n], v[q]
            v = normal(tuple(v))
            if v in PERMS[n]:
                b.add(PERMS[n][v])
        ok = ok and a == b and len(a) <= n
check("two chambers differ in one sign exactly if their permutations differ by a swap of cyclic neighbours (n <= %d)" % min(7, NMAX), ok)


def subpolygon(P, c, which):
    """the polygon x_ij or x_ji with its spinors: the new corner l*_ij lies on the edges of particles j and i"""
    i, j = c
    if which == 0:
        labels = list(range(i + 1, j)) + [j, i]
    else:
        labels = [a % P.n for a in range(j + 1, i + P.n)] + [i, j]
    lam = [[P.lam[0][a], P.lam[1][a]] for a in labels]
    for q in range(1, len(lam)):
        if lam[q - 1][0] * lam[q][1] < lam[q - 1][1] * lam[q][0]:
            lam[q] = [-v for v in lam[q]]
    R = Polygon.__new__(Polygon)
    R.lam, R.n, R.x = tr(lam), len(lam), halves(P, c)[which]
    return R


ok, count = True, [0, 0, 0]
for n in range(5, NMAX + 1):
    for P, y, s in YS[n][:60]:
        for c, plus in zip(P.chords, s):
            here = [subpolygon(P, c, w).inside(y) for w in (0, 1)]
            count[sum(here)] += 1
            ok = ok and sum(here) == (1 if plus else 0)
check("the points with (y - l*_ab)^2 > 0 lie in exactly one of the fibers of x_ab and x_ba, the others in none (sample: %d and %d)" % (count[1], count[0]), ok)

section("3. Two-loop fibers")


def fiber_vertices(P, y1):
    """all vertices of the two-loop fiber among the quadruple cuts of the x_a and y_1; y_1 has the label n"""
    n, A, out = P.n, P.x + [y1], set()
    for t in combinations(range(n + 1), 4):
        pts = [A[i] for i in t]
        for q, s in zip(quad(*pts) or (), "+-"):
            if all(dist(q, A[i]) > 0 for i in range(n + 1) if i not in t) and P.inside(near(q, pts)):
                out.add((t, s))
    return out


def text(names):
    """'123y-' -> labels and sign"""
    return {(tuple(5 if a == "y" else int(a) - 1 for a in v[:4]), v[4]) for v in names.split()}


V5 = {0: "1234+ 2345+ 123y- 125y+ 125y- 145y+ 145y- 345y+ 245y- 235y+ 124y+ 134y-",
      5: "1234+ 123y- 125y+ 125y- 145y+ 145y- 345y+ 345y- 234y+ 124y+ 134y-",
      10: "123y+ 123y- 125y+ 125y- 145y+ 145y- 345y+ 345y- 234y+ 234y-"}
hits, ok = {q: 0 for q in V5}, True
for q in range(300):
    if min(hits.values()) > 4 and q >= 20:
        break
    P = sample(5)
    for y in P.points(12):
        s = signs(P, y)
        for q in V5:
            if s == CH5[q] and min(abs(dist(y, v)) for v in P.star.values()) > 1e-4:
                hits[q] += 1
                ok = ok and fiber_vertices(P, y) == text(V5[q])
check("n = 5: the printed vertices for the chambers 1, 6 and 11 (sample: %d, %d and %d points y_1)" % tuple(hits.values()), ok and min(hits.values()) > 2)


def fiber_form(P, y1, y):
    """boxes with the corners x_a-1, x_a, x_a+1, y_1 and chiral pentagons for the l*_ab with (y_1 - l*_ab)^2 > 0"""
    return sum(corner_box(P, i, y, y1) for i in range(P.n)) + sum(chiral(P, c, y, y1) for c in P.chords if dist(y1, P.star[c]) > 0)


ok_type = ok_form = ok_sign = True
count = [0, 0]
for n in SIZES:
    for P, y1, _ in YS[n][:{4: 5, 5: 25, 6: 30, 7: 16, 8: 8}[n]]:
        V, A = fiber_vertices(P, y1), P.x + [y1]
        good = set()
        for a in range(n):
            for b in range(n):
                good.add(tuple(sorted({a, (a + 1) % n, b, (b + 1) % n})))
                good.add(tuple(sorted({a, (a + 1) % n, b, n})))
        ok_type = ok_type and all(t in good for t, _ in V)
        for _ in range(2):
            y = anywhere()
            direct = sum(omega(y, [A[i] for i in t], 1 if s == "+" else -1) for t, s in V)
            ok_form = ok_form and close(direct, fiber_form(P, y1, y), 1e-5)
            count[0] += 1
        vals = [fiber_form(P, y1, y) for y in P.points(12) if dist(y, y1) > 1e-5]
        count[1] += len(vals)
        ok_sign = ok_sign and len({v > 0 for v in vals}) <= 1
check("all vertices are of the type x_a, q^+_a,a+1,b,b+1 or q^+-_a,a+1,b,y1 (sample, n <= %d)" % NMAX, ok_type)
check("the sum over the vertices equals corner boxes plus chiral pentagons for all l*_ab with (y_1 - l*_ab)^2 > 0 (sample of %d)" % count[0], ok_form)
check("this form has a fixed sign inside the two-loop fiber (sample of %d points)" % count[1], ok_sign)

section("4. The forms of the one-loop chambers for n = 5")


def named(P, names, r):
    out = []
    for q in names.split():
        a = [(int(v) - 1 + r) % 5 for v in q[1:]]
        out.append(P.x[a[0]] if q[0] == "x" else P.star[tuple(sorted(a))])
    return out


ok_sum = ok_half = ok_cp = ok_bar = ok_label = True
for _ in range(8):
    P, y = sample(5, 0.3), anywhere()
    c1 = [box(y, named(P, "l13 x1 x5 l24", r)) for r in range(5)]
    c6 = [omega(y, named(P, "x1 l24 l25 x4", r), -1) - omega(y, named(P, "l13 x1 l25 x4", r), 1) - omega(y, named(P, "l13 x1 l24 x4", r), -1)
          + omega(y, named(P, "l13 x1 l24 l25", r), -1) + omega(y, named(P, "l13 l24 l25 x4", r), 1) for r in range(5)]
    c11 = sum(omega(y, named(P, s, 0), -1) for s in ("l13 l14 l25 l35", "l24 l25 l13 l14", "l35 l13 l24 l25", "l14 l24 l35 l13", "l25 l35 l14 l24"))
    ok_sum = ok_sum and close(one_loop(y, P.x), sum(c1) + sum(c6) + c11, 1e-5)
    ok_half = ok_half and close(positive_part(P, (0, 2), y), c1[0] + c1[4] + c6[0], 1e-5)

    def pentagon(a, b, c, d, x):
        q = quad(a, b, c, d)
        return 4 * S(a, b, c, d) * dist(y, q[1]) * dist(q[0], x) / math.prod(dist(y, u) for u in (a, b, c, d, x))
    ok_cp = ok_cp and close(c6[0], pentagon(*named(P, "x1 l25 l24 x4 l13", 0)), 1e-5)
    ok_label = ok_label and not close(abs(c6[0]), abs(pentagon(*named(P, "l13 x1 l24 x4 l25", 0))), 1e-3)
    five = named(P, "l13 l35 l25 l24 l14", 0)
    bar = [abs(sum(omega(y, [five[(i + q) % 5] for q in range(4)], s) for i in range(5))) for s in (1, -1)]
    ok_bar = ok_bar and any(close(abs(c11), v, 1e-5) for v in bar) and all(abs(dist(five[i], five[i - 1])) < 1e-9 for i in range(5))
check("the printed forms of the 11 chambers add up to the one-loop form", ok_sum)
check("the chambers 1, 5 and 6 with (y - l*_13)^2 > 0 add up to the one-loop form of the four points x_4, x_5, x_1, l*_13", ok_half)
check("the form of chamber 6 is the chiral pentagon for x_1, l*_25, l*_24, x_4 and the point l*_13;\n"
      "        with the printed order l*_13, x_1, l*_24, x_4; l*_25 of the labels the definition gives something else", ok_cp and ok_label)
check("the points l*_a,a+2 form a null pentagon, and the form of chamber 11 is its one-loop form of MHV-bar type", ok_bar)

section("5. The two-loop integrand")


def two_loop(P, y1, y2):
    return one_loop(y1, P.x) * sum(corner_box(P, i, y2, y1) for i in range(P.n)) + sum(positive_part(P, c, y1) * chiral(P, c, y2, y1) for c in P.chords)


def double_pentagons(P, y1, y2):
    """sum over i < j < k < l < i of the double pentagons of Arkani-Hamed, Bourjaily, Cachazo and Trnka, with y_1 <-> y_2 added"""
    n = P.n
    Z = []
    for i in range(3 * n):
        a, b = P.lam[0][i % n], P.lam[1][i % n]
        m = mat(P.x[i % n])
        Z.append([(-1) ** (i // n) * v for v in (a, b, m[0][0] * b - m[1][0] * a, m[0][1] * b - m[1][1] * a)])
    lines = []
    for y in (y1, y2):
        m = mat(y)
        lines.append(([1.0, 0.0, -m[1][0], -m[1][1]], [0.0, 1.0, m[0][0], m[0][1]]))
    total = 0.0
    for L, M in (lines, lines[::-1]):
        p = {(q, i): det([X[0], X[1], Z[i], Z[i + 1]]) for q, X in enumerate((L, M)) for i in range(n - 1, 3 * n - 1)}
        f = {(q, e, i): det([X[e], Z[i - 1], Z[i], Z[i + 1]]) for q, X in enumerate((L, M)) for e in (0, 1) for i in range(n, 3 * n - 1)}
        cap = lambda q, i, j: f[q, 0, i] * f[q, 1, j] - f[q, 1, i] * f[q, 0, j]
        for i in range(n, 2 * n):
            for j, k, l in combinations(range(i + 1, i + n), 3):
                total += cap(0, i, j) * det([Z[i], Z[j], Z[k], Z[l]]) * cap(1, k, l) / (
                    p[0, i - 1] * p[0, i] * p[0, j - 1] * p[0, j] * p[1, k - 1] * p[1, k] * p[1, l - 1] * p[1, l])
    return total / det([*lines[0], *lines[1]])


ok_sym = ok_known = ok_alone = True
for n in SIZES:
    for _ in range(3 if n < 8 else 2):
        P = sample(n, 0.3)
        a = generic(P)
        b = generic(P, [a])
        v = two_loop(P, a, b)
        ok_sym = ok_sym and close(v, two_loop(P, b, a), 1e-4)
        ok_known = ok_known and close(v, 8 * double_pentagons(P, a, b), 1e-4)
        first = lambda s, t: one_loop(s, P.x) * sum(corner_box(P, i, t, s) for i in range(n))
        ok_alone = ok_alone and (n == 4 or not close(first(a, b), first(b, a), 1e-3))
check("main formula: the two-loop form is symmetric in y_1 and y_2 (n <= %d); its first term alone is not for n > 4" % NMAX, ok_sym and ok_alone)
check("main formula: it equals the known sum of double pentagons, with one constant (8) for all n <= %d" % NMAX, ok_known)
ok = True
for P, y1, s in YS[5]:
    y2 = anywhere()
    total = one_loop(y1, P.x) * sum(corner_box(P, i, y2, y1) for i in range(5)) + sum(one_loop(y1, max(halves(P, c), key=len)) * chiral(P, c, y2, y1) for c in P.chords)
    ok = ok and close(total, two_loop(P, y1, y2), 1e-5)
check("n = 5: the printed formula with the four-point forms of x_4, x_5, x_1, l*_13 and cyclic", ok)

section("6. The remark on three loops")
best = 0
for q in range(3):
    P = sample(4, 0.4)
    y1 = P.points(1, 1)[0]
    cuts = [v for t in combinations(range(4), 3) for v in quad(*[P.x[i] for i in t], y1)]
    found = set()
    T1 = time.time()
    while time.time() - T1 < 15 and len(found) < 68:
        for y in P.points(50, RND.choice((2, 4))):
            if dist(y, y1) > 0:
                found.add(tuple(dist(y, v) > 0 for v in cuts))
    best = max(best, len(found))
    if best == 68:
        break
P2 = P.points(8000)
more = {tuple(dist(y, v) > 0 for v in cuts) for y in P2 if dist(y, y1) > 0}
check("n = 4: the two-loop fiber splits into 68 regions by the signs of the distances to its eight vertices q^+-_abc,y1 (sample: %d)" % len(found | more), len(found | more) == 68)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
