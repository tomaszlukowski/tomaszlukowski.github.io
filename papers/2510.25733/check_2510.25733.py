#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2510.25733
L. Ferro, R. Glew, T. Lukowski, J. Stalknecht, "The geometry of BCFW for ABJM loop integrands"

Run:   python check_2510.25733.py [n]
n   largest number of particles in the geometric checks: 6, 8 or 10 (default 10)

Only the standard library is needed (Python 3.8 or newer).  The null polygons are built from random
points of the positive orthogonal Grassmannian; the loop momenta are random points of the compact
region.  A check marked "sample" supports a statement for the points that were tried; it does not
prove it.  Signature (-,+,+) as in the paper: positive distances are space-like.
"""
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations

T0 = time.time()
passed = failed = 0
RND = random.Random(2510)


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
        return 10
    if len(sys.argv) == 2 and sys.argv[1] in ("6", "8", "10"):
        return int(sys.argv[1])
    print("usage: python check_2510.25733.py [n]   with n = 6, 8 or 10")
    sys.exit(2)


NMAX = argument()


# ---------------------------------------------------------------- linear algebra
def mul(A, B):
    cols = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in A]


def tr(A):
    return [list(c) for c in zip(*A)]


def det(M):
    M, d = [list(r) for r in M], 1
    for c in range(len(M)):
        p = max(range(c, len(M)), key=lambda r: abs(M[r][c]))
        if M[p][c] == 0:
            return 0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


def kernel(M):
    M, piv, r = [list(x) for x in M], [], 0
    for c in range(len(M[0])):
        p = next((q for q in range(r, len(M)) if M[q][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for q in range(len(M)):
            if q != r and M[q][c] != 0:
                M[q] = [x - M[q][c] * y for x, y in zip(M[q], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    out = []
    for c in range(len(M[0])):
        if c not in piv:
            v = [Fr(0)] * len(M[0])
            v[c] = Fr(1)
            for row, p in zip(M, piv):
                v[p] = -row[c]
            out.append(v)
    return out


def flips(seq):
    s = [x > 0 for x in seq]
    return sum(a != b for a, b in zip(s, s[1:]))


# ---------------------------------------------------------------- external data
def number():
    return RND.randint(1, 9) / RND.randint(1, 5)


def positive_matrix(K, n):
    """A random positive K x n matrix: points on a closed trigonometric curve, times a totally positive matrix"""
    th = sorted((i + RND.uniform(-0.49, 0.49)) * 2 * math.pi / n for i in range(n))
    rows = [[1.0] * n] if K % 2 else []
    for j in range(1, K // 2 + 1):
        f = j if K % 2 else j - 0.5
        rows += [[math.cos(f * t) for t in th], [math.sin(f * t) for t in th]]
    M = [[Fr(x).limit_denominator(1000) for x in r] for r in rows]
    for order in (range(n - 1, 0, -1), range(1, n)):
        for s in order:
            t = Fr(RND.choice((0, 0, 1, 3, 9)), 5)
            for r in M:
                r[s] += t * r[s - 1]
    return M


def eta(M):
    return [[(-1) ** i * x for i, x in enumerate(r)] for r in M]


def orthogonal_positive(k):
    """A random point of OG_+(k,2k), built with one hyperbolic rotation of neighbouring
    columns for each crossing of the top cell."""
    n = 2 * k
    C = [[Fr(int(i in (2 * r, 2 * r + 1))) for i in range(n)] for r in range(k)]
    for layer in range(k + 1):
        for i in range(1 - layer % 2, n - 1, 2):
            t = Fr(RND.randint(1, 8), 11)
            c, s = (1 + t * t) / (1 - t * t), 2 * t / (1 - t * t)
            for r in C:
                r[i], r[i + 1] = c * r[i] + s * r[i + 1], s * r[i] + c * r[i + 1]
    return C


def symmetric_point(M):
    return ((-M[0][0] - M[1][1]) / 2, (M[0][1] + M[1][0]) / 2, (M[0][0] - M[1][1]) / 2)


def dot(u, v):
    return -u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def plus(u, v, s=1):
    return tuple(a + s * b for a, b in zip(u, v))


def dist(u, v):
    w = sub(u, v)
    return dot(w, w)


class Data:
    """lambda = (C eta Lambda)^perp Lambda and the points x_1 = 0, x_a+1 - x_a = (-1)^a p_a"""

    def __init__(self, k, C=None):
        self.k, self.n = k, 2 * k
        self.C = C or orthogonal_positive(k)
        Lam = eta(positive_matrix(k + 2, 2 * k))
        lam = mul(kernel(mul(eta(self.C), tr(Lam))), Lam)
        if self.br(lam, 0, 1) < 0:
            lam[0] = [-x for x in lam[0]]
        # a frame in which the sum of all lambda_a lambda_a is close to the unit matrix
        g = [[float(sum(x * y for x, y in zip(u, v))) for v in lam] for u in lam]
        a = 1 / math.sqrt(g[0][0])
        b = -g[0][1] / g[0][0]
        c = 1 / math.sqrt(g[1][1] - g[0][1] ** 2 / g[0][0])
        a, b, c = (Fr(v).limit_denominator(1000) if abs(v) > 1e-6 else Fr(v) for v in (a, b, c))
        lam = [[a * x for x in lam[0]], [c * (y + b * x) for x, y in zip(*lam)]]
        # relabel a -> a + 2q: the definition does not depend on where the labels start
        q = 2 * RND.randrange(k)
        lam, self.C = ([r[q:] + r[:q] for r in M] for M in (lam, self.C))
        for a in range(self.n - 1):
            if self.br(lam, a, a + 1) < 0:
                for r in lam + self.C:
                    r[a + 1] = -r[a + 1]
        self.lam = lam
        x = [[[Fr(0), Fr(0)], [Fr(0), Fr(0)]]]
        for a in range(self.n):
            s = (-1) ** (a + 1)
            x.append([[x[-1][i][j] + s * lam[i][a] * lam[j][a] for j in range(2)] for i in range(2)])
        self.mat = x
        self.x = [symmetric_point(m) for m in x[:-1]]
        self.f = [tuple(map(float, p)) for p in self.x]
        size = max(max(map(abs, p)) for p in self.f)
        self.f = [tuple(c / size for c in p) for p in self.f]

    @staticmethod
    def br(lam, a, b):
        return lam[0][a] * lam[1][b] - lam[1][a] * lam[0][b]


def cone(a, b, c):
    """the two points that are light-like to a, b, c; the later one first"""
    u, v = sub(b, a), sub(c, a)
    # 2 q.u = u^2, 2 q.v = v^2, q^2 = 0; the direction w is orthogonal to u and v
    w = (u[1] * v[2] - u[2] * v[1], u[0] * v[2] - u[2] * v[0], -(u[0] * v[1] - u[1] * v[0]))
    guu, guv, gvv = dot(u, u), dot(u, v), dot(v, v)
    d = guu * gvv - guv * guv
    al, be = (guu * gvv - guv * gvv) / (2 * d), (guu * gvv - guv * guu) / (2 * d)
    q = tuple(al * x + be * y for x, y in zip(u, v))
    r = -dot(q, q) / dot(w, w)
    r = math.sqrt(max(r, 0.0))
    out = [plus(a, plus(q, w, s * r)) for s in (1, -1)]
    return max(out), min(out)


def winding(x, pts):
    """number of times the closed polygon runs around x, seen from above"""
    total = 0.0
    for p, q in zip(pts, pts[1:] + pts[:1]):
        a, b = (p[1] - x[1], p[2] - x[2]), (q[1] - x[1], q[2] - x[2])
        total += math.atan2(a[0] * b[1] - a[1] * b[0], a[0] * b[0] + a[1] * b[1])
    return round(total / (2 * math.pi))


def spacelike(x, pts, eps=0.0):
    """x is space-like (or light-like) to all points; a positive eps allows for rounding errors"""
    return all(dist(x, p) >= -eps for p in pts)


def triangulations(v):
    if len(v) < 3:
        return [()]
    out = []
    for q in range(1, len(v) - 1):
        for a in triangulations(v[:q + 1]):
            for b in triangulations(v[q:]):
                out.append(tuple(sorted(a + b + (tuple(sorted((v[0], v[q], v[-1]))),))))
    return out


def catalan(p):
    return math.comb(2 * p, p) // (p + 1)


# Labels: the cusps are 1..n, the loop momenta are "y1", "y2".
def envelope(D, parity, loops=()):
    """Vertices of the loop fiber on three light cones of one kind: for parity 1 (odd cusps and the
    loop momenta) the points in the future of their three cones, for parity 0 (even cusps) the
    points in the past.  Returns a list of (sorted labels, point)."""
    side = 1 if parity else -1
    sites = {a: D.f[a - 1] for a in range(2 - parity, D.n + 1, 2)}
    sites.update({"y%d" % (i + 1): y for i, y in enumerate(loops)})
    others = [D.f[a - 1] for a in range(1 + parity, D.n + 1, 2)]
    out = []
    for t in combinations(sites, 3):
        rest = [p for a, p in sites.items() if a not in t]
        for p in cone(*[sites[a] for a in t]):
            if side * (p[0] - sites[t[0]][0]) > 0 and spacelike(p, rest) and spacelike(p, others) and winding(p, D.f):
                out.append((t, p))
    return out


def inside(D, count, corners):
    """Random points of the compact region, as combinations of its vertices."""
    V = D.f + corners
    out = []
    for _ in range(40 * count):
        power = RND.choice((1, 3, 8))
        w = [RND.random() ** power for _ in V]
        s = sum(w)
        x = tuple(sum(a * v[i] for a, v in zip(w, V)) / s for i in range(3))
        if spacelike(x, D.f, -1e-9) and winding(x, D.f):
            out.append(x)
            if len(out) == count:
                break
    return out


def half_label(D, parity, y):
    """One loop: (cusps joined to the puncture, triangles without it) from the vertices of the
    two-loop fiber, or None if they do not form a triangulation of the punctured polygon."""
    V = [t for t, _ in envelope(D, parity, (y,))]
    loop, rest = [t for t in V if "y1" in t], tuple(sorted(t for t in V if "y1" not in t))
    ring = tuple(sorted({a for t in loop for a in t if a != "y1"}))
    m = len(ring)
    pairs = Counter(tuple(a for a in t if a != "y1") for t in loop)
    want = Counter(tuple(sorted((ring[i], ring[(i + 1) % m]))) for i in range(m)) if m > 1 else Counter({None: 1})
    return (ring, rest) if pairs == want and len(rest) == D.k - m else None


def punctured(k, parity):
    """All tadpole-free triangulations of the k-gon of odd (even) cusps with one puncture."""
    v = tuple(range(2 - parity, 2 * k + 1, 2))
    out = set()
    for m in range(2, k + 1):
        for ring in combinations(range(k), m):
            parts = [()]
            for i in range(m):
                a, b = ring[i], ring[(i + 1) % m]
                arc = [v[j % k] for j in range(a, b + 1 if b > a else b + k + 1)]
                parts = [p + t for p in parts for t in triangulations(arc)]
            for p in parts:
                out.add((tuple(v[i] for i in ring), tuple(sorted(p))))
    return out


def sub_polygon(D, i, j, q):
    """The null polygon x_i, x_i+1, ..., x_j, q (labels modulo n)."""
    j = j if j > i else j + D.n
    return [D.f[(a - 1) % D.n] for a in range(i, j + 1)] + [q]


def region_type(D, t, q, y, eps=0.0):
    """None if y is time-like from the vertex q = q_ijk, else the edge (i, j) with y in the fiber of the
    polygon x_i, ..., x_j, q; "?" if none or several fit."""
    if dist(y, q) < 0:
        return None
    hits = []
    for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
        poly = sub_polygon(D, a, b, q)
        if spacelike(y, poly, eps) and winding(y, poly):
            hits.append(tuple(sorted((a, b))))
    return hits[0] if len(hits) == 1 else "?"


def predicted_label(tri, types):
    """The general rule: remove the triangles with a time-like vertex and join their corners to the
    puncture; without such triangles the puncture sits on the edge at which the regions point."""
    Q = [t for t in tri if types[t] is None]
    if Q:
        return tuple(sorted({a for t in Q for a in t})), tuple(t for t in tri if t not in Q)
    for t in tri:
        e = types[t]
        if all(types[s] == e for s in tri if set(e) <= set(s)):
            return e, tri
    return None


section("1. Null polygons, tree-level chambers and one-loop fibers")
AMOUNT = {4: 12, 6: 40, 8: 60, 10: 130}
DATA, CHAMBER, QPOS = {}, {}, {}
ok_flip, ok_null, ok_tri, tried = True, True, True, 0
for k in range(2, NMAX // 2 + 1):
    n = 2 * k
    DATA[n] = []
    T = [set(triangulations(tuple(range(2 - par, n + 1, 2)))) for par in (1, 0)]
    count = Counter()
    while len(DATA[n]) < AMOUNT[n] or (n == 8 and (len(count) < 4 or min(count.values()) < 12)):
        D = Data(k)
        if min(dist(D.f[a], D.f[b]) for a, b in combinations(range(n), 2) if b - a not in (1, n - 1)) < 1e-4:
            continue
        ok_flip = ok_flip and flips([D.br(D.lam, 0, a) for a in range(1, n)]) == k - 2
        ok_null = ok_null and all(x == 0 for r in D.mat[n] for x in r) and all(
            dist(D.x[a], D.x[a - 1]) == 0 for a in range(n))
        tried += 1
        V = [envelope(D, par) for par in (1, 0)]
        c = tuple(tuple(sorted(t for t, _ in v)) for v in V)
        ok_tri = ok_tri and c[0] in T[0] and c[1] in T[1]
        if n == 8 and count[c] >= 25:
            continue
        count[c] += 1
        DATA[n].append(D)
        CHAMBER[id(D)] = c
        QPOS[id(D)] = {t: p for v in V for t, p in v}
SIZES = "n = " + ", ".join(map(str, DATA))
check("p_a = (-1)^a (x_a+1 - x_a) is null and the polygon closes, <a a+1> > 0 and k-2 sign flips of <1 a> (%d points, %s)"
      % (tried, SIZES), ok_flip and ok_null)
check("the vertices q_ijk of the one-loop fiber are an odd and an even triangulation (sample)", ok_tri)
seen = {n: {CHAMBER[id(D)] for D in DATA[n]} for n in DATA}
check("numbers of tree-level chambers: 1, 1%s" % (", 4 for n = 4, 6, 8" if NMAX > 6 else " for n = 4, 6"),
      all(len(seen[n]) == catalan(n // 2 - 2) ** 2 for n in seen if n <= 8))
if NMAX > 6:
    want = {(o, e) for o in (((1, 3, 5), (1, 5, 7)), ((1, 3, 7), (3, 5, 7)))
            for e in (((2, 4, 6), (2, 6, 8)), ((2, 4, 8), (4, 6, 8)))}
    check("n = 8: the four printed pairs of triangulations", seen[8] == want)
same = all(dist(QPOS[id(D)][s], QPOS[id(D)][t]) > 0 for n in DATA for D in DATA[n] for part in CHAMBER[id(D)]
           for s, t in combinations(part, 2))
check("two vertices q of the same parity are always positively separated (sample)", same)
section("2. One-loop half-chambers")
POINTS = {4: 10, 6: 60, 8: 45, 10: 15}
LOOP = {}
for n in DATA:
    for D in DATA[n]:
        LOOP[id(D)] = inside(D, POINTS[n], list(QPOS[id(D)].values()))
found = {}
ok_label = ok_rule = ok_four = ok_comp = True
total = 0
PAIRS = {}
for n in DATA:
    legal = [punctured(n // 2, par) for par in (1, 0)]
    for D in DATA[n]:
        c, q = CHAMBER[id(D)], QPOS[id(D)]
        for y in LOOP[id(D)]:
            lab = []
            for i, par in enumerate((1, 0)):
                L = half_label(D, par, y)
                ok_label = ok_label and L in legal[i]
                types = {t: region_type(D, t, q[t], y) for t in c[i]}
                ok_four = ok_four and "?" not in types.values()
                if n > 4:
                    ok_rule = ok_rule and predicted_label(c[i], types) == L
                ok_comp = ok_comp and L is not None and set(L[1]) <= set(c[i])
                found.setdefault((n, par), set()).add(L)
                lab.append(L)
            PAIRS.setdefault((n, c), Counter())[tuple(lab)] += 1
            total += 1
check("the cone of q_ijk divides the one-loop fiber into 4 regions: one time-like, three fibers of smaller polygons\n"
      "        (sample of %d points y_1)" % total, ok_four)
check("the vertices of the two-loop fiber are a triangulation, without tadpoles, of the once-punctured k-gon (sample)", ok_label)
check("the general rule: the regions that contain y_1 give this triangulation, n = 6 to %d (sample)" % NMAX, ok_rule)
check("only triangles of the tree-level triangulation appear outside the puncture (sample)", ok_comp)
check("n = 6: 4 odd and 4 even half-chambers", all(len(found[6, p]) == 4 for p in (0, 1)))
if NMAX > 6:
    check("n = 8: 15 odd and 15 even half-chambers, all triangulations of the punctured 4-gon",
          all(found[8, p] == punctured(4, p) and len(found[8, p]) == 15 for p in (0, 1)))
    each = all(len({l[i] for (n, c), P in PAIRS.items() if n == 8 and c[i] == tri for l in P}) == 8
               for i in (0, 1) for tri in {c[i] for n, c in PAIRS if n == 8})
    check("n = 8: 8 of them for each tree-level half-chamber", each)

    def named(*ring_and_rest):
        return tuple(sorted(ring_and_rest[0])), tuple(sorted(ring_and_rest[1]))

    a, b = (1, 3, 7), (3, 5, 7)
    HC = {1: named((1, 3), (a, b)), 2: named((3, 5), (a, b)), 3: named((5, 7), (a, b)), 4: named((1, 7), (a, b)),
          5: named((3, 7), (a, b)), 6: named(a, (b,)), 7: named(b, (a,)), 8: named((1, 3, 5, 7), ())}
    odd_1 = {l[0] for (n, c), P in PAIRS.items() if n == 8 and c[0] == (a, b) for l in P}
    check("n = 8: the 8 printed regions for the vertices q_137 and q_357", odd_1 == set(HC.values()))
if NMAX > 8:
    print("        n = 10: %d odd and %d even half-chambers found in the sample, of %d" % (
        len(found[10, 1]), len(found[10, 0]), len(punctured(5, 1))))


# ---------------------------------------------------------------- forms
def grad(y, p):
    d = dist(y, p)
    w = sub(y, p)
    return (-2 * w[0] / d, 2 * w[1] / d, 2 * w[2] / d)


def wedge(y, *pairs):
    """d log (y-a)^2/(y-b)^2 ^ ... for three pairs (a, b); b may be None."""
    rows = []
    for a, b in pairs:
        g = grad(y, a)
        rows.append(list(g) if b is None else [u - v for u, v in zip(g, grad(y, b))])
    return det(rows)


def om(y, a, b, c):
    return wedge(y, (a, None), (b, None), (c, None))


def om_minus(y, a, b, c, p, s=-1):
    """omega^triangle + s omega, with the triangle built from the past point p = q^-."""
    return wedge(y, (a, p), (b, p), (c, p)) + s * om(y, a, b, c)


def past_point(a, b, c, q):
    """q^-: the second point light-like to a, b, c, if q is the first."""
    return max(cone(a, b, c), key=lambda p: max(abs(u - v) for u, v in zip(p, q)))


def close(a, b, sizes):
    return abs(a - b) <= 1e-7 * max(1e-3, abs(a), abs(b), *map(abs, sizes))


def random_y(D):
    c = [sum(p[i] for p in D.f) / D.n for i in range(3)]
    return tuple(v + RND.uniform(-1, 1) for v in c)


def ratio_at(f, g, p):
    """Limit of f / g at the point p."""
    y = tuple(u + RND.gauss(0, 1e-6) for u in p)
    return f(y) / g(y)


section("3. Six points, one loop: canonical forms and chambers")
ok_sum = ok_c = ok_part = ok_pole = ok_corner = True
differ = [0, 0, 0]
used = 0
for D in DATA[6]:
    q, r = QPOS[id(D)][1, 3, 5], QPOS[id(D)][2, 4, 6]
    x = {i + 1: p for i, p in enumerate(D.f)}
    qm = past_point(x[1], x[3], x[5], q)
    nx = lambda i: x[(i - 1) % 6 + 1]
    # the light-like points of x_2, x_4 and q etc. in the time-like region are x_3, x_5, x_1
    ok_corner = ok_corner and all(abs(dist(x[i], q)) < 1e-8 and x[i][0] < q[0] for i in (1, 3, 5))

    def fiber(y, a=qm):
        """Omega[Delta(x)] from its vertices; a is the point in omega^triangle_135."""
        return (sum((-1) ** i * om(y, nx(i - 1), x[i], nx(i + 1)) for i in range(1, 7))
                + om_minus(y, x[1], x[3], x[5], a, 1) + om_minus(y, x[2], x[4], x[6], r))

    w = lambda y: om(y, x[1], x[3], x[5])
    ok_pole = ok_pole and abs(ratio_at(fiber, w, q) - 2) < 0.02 and abs(ratio_at(fiber, w, qm)) < 0.02
    for _ in range(4):
        y = random_y(D)
        four = {}
        for i, j, m in ((1, 2, 3), (3, 4, 5), (5, 6, 1), (5, 1, 2)):
            four[i, j] = om(y, x[i], x[j], x[m]) - om(y, x[j], x[m], q) + om(y, x[m], q, x[i]) - om(y, q, x[i], x[j])
        bad = four.pop((5, 1))
        minus = (om_minus(y, x[2], x[4], x[6], r) - om_minus(y, x[2], x[4], q, x[3])
                 + om_minus(y, x[4], q, x[6], x[5]) - om_minus(y, q, x[6], x[2], x[1]))
        full = fiber(y)
        size = list(four.values()) + [minus]
        ok_sum = ok_sum and close(sum(size), full, size)
        differ[0] += not close(sum(size) - four[5, 6] + bad, full, size)
        differ[1] += not close(fiber(y, q), sum(size), size)
        # forms of the chambers c_i^+ and c_i^0
        cp = {i: -wedge(y, (x[i], r), (nx(i + 1), r), (q, r)) for i in x}
        c0 = {i: wedge(y, (nx(i - 1), q), (nx(i + 1), q), (x[i], r)) if i % 2 else
              -wedge(y, (nx(i - 1), r), (nx(i + 1), r), (x[i], q)) for i in x}
        c0p = {i: wedge(y, (nx(i - 1), r), (nx(i + 1), r), (x[i], q)) if i % 2 else
               -wedge(y, (nx(i - 1), q), (nx(i + 1), q), (x[i], r)) for i in x}
        size = list(cp.values()) + list(c0.values()) + list(c0p.values())
        ok_c = ok_c and close(sum(cp.values()) + sum(c0.values()), full, size)
        ok_part = (ok_part and all(close(cp[i] + cp[i + 1] + c0[i + 1], four[i, i + 1], size) for i in (1, 3, 5))
                   and close(c0[1] + c0[3] + c0[5], minus, size))
        printed = sum(c0p.values())
        differ[2] += not any(close(s * sum(cp.values()) + t * printed, full, size) for s in (1, -1) for t in (1, -1))
        used += 1
check("the form of the one-loop fiber has a residue at the vertex q+_135 and none at q-_135, which is not a vertex;\n"
      "        omega^triangle must be built from the past point q-", ok_pole and differ[1] == used)
check("the forms of the four regions add up to it, if the third is that of the polygon x_5, x_6, x_1, q (%d points y);\n"
      "        with the printed x_5, x_1, x_2, q they do not" % used, ok_sum and ok_corner and differ[0] == used)
check("the forms of c_i^+ and c_i^0 add up to it, up to an overall sign and with q_135 and q_246 exchanged in c_i^0;\n"
      "        as printed they do not", ok_c and differ[2] == used)
check("the same for each odd region: c_i^+ + c_(i+1)^+ + c_(i+1)^0, and c_1^0 + c_3^0 + c_5^0 (so the form of c^- is 0)", ok_part)
ok_v = True
touch = Counter()
for D in DATA[6]:
    q, r = QPOS[id(D)][1, 3, 5], QPOS[id(D)][2, 4, 6]
    x = {i + 1: p for i, p in enumerate(D.f)}
    B = {}
    for i in range(1, 7):
        # x_i is light-like to q_135 (i odd) or to q_246 (i even): b_i lies on this line
        start, end, other = D.f[i - 1], (q if i % 2 else r), (r if i % 2 else q)
        t = dist(start, other) / (dist(start, other) - dist(end, other))
        B[i] = tuple(u + t * v for u, v in zip(start, sub(end, start)))
        ok_v = ok_v and 0 < t < 1 and max(abs(dist(B[i], p)) for p in (start, q, r)) < 1e-8

    polys = {}
    for i in range(1, 7):
        # c_i^+ is the intersection of the fibers of x_i, x_i+1, x_i+2, q and x_i-1, x_i, x_i+1, q'
        m = lambda c_: (c_ - 1) % 6 + 1
        polys[i] = (sub_polygon(D, i, m(i + 2), q if i % 2 else r), sub_polygon(D, m(i - 1), m(i + 1), r if i % 2 else q))
    # which corners do the points of c_i^+ in small neighbourhoods of the corners belong to
    for name, corners in (("x", x), ("b", B)):
        for j, p in corners.items():
            for _ in range(200 if name == "b" else 40):
                y = tuple(u + RND.gauss(0, 1e-3) for u in p)
                for i, PP in polys.items():
                    if all(spacelike(y, Q) and winding(y, Q) for Q in PP):
                        s, own = (j - i) % 6, (x[i], x[i % 6 + 1], B[i], B[i % 6 + 1])
                        # a corner that nearly coincides with one of the four is not counted
                        if s < 2 or min(math.dist(p, z) for z in own) > 0.02:
                            touch[s, name] += 1
check("vertices of c_i^+: x_i, x_i+1, b_i, b_i+1, with b_i on the light-like line from x_i to its vertex q, light-like to the\n"
      "        other q; points of c_i^+ are found near these corners and not near x_i-1, b_i-1 or others",
      ok_v and set(touch) == {(0, "x"), (1, "x"), (0, "b"), (1, "b")} and min(touch.values()) > 5)
six = [P for (n, c), P in PAIRS.items() if n == 6][0]
edges = {1: ((1, 3), (4, 6)), 2: ((3, 5), (2, 6)), 3: ((1, 5), (2, 4))}
never = {(named_[0], named_[1]) for named_ in edges.values()}
rings = {(l[0][0], l[1][0]) for l in six}
check("13 of the 16 pairs of half-chambers occur; the three missing ones are the printed ones (sample of %d)" % sum(six.values()),
      len(rings) == 13 and not rings & never)

section("4. Eight points: one-loop chambers")
if NMAX > 6:
    E1, E2 = (2, 4, 6), (2, 6, 8)
    EV = {1: ((2, 4), (E1, E2)), 2: ((2, 8), (E1, E2)), 3: ((6, 8), (E1, E2)), 4: ((4, 6), (E1, E2)),
          5: ((2, 6), (E1, E2)), 6: (E1, (E2,)), 7: (E2, (E1,)), 8: ((2, 4, 6, 8), ())}
    ORDER = (8, 7, 6, 3, 1, 4, 2, 5)
    TABLE = {8: "11111111", 7: "11111101", 6: "11111011", 3: "11110101", 1: "11101011", 4: "11010010",
             2: "10101100", 5: "11111000"}
    printed = {(HC[r], EV[c]) for r in ORDER for c, bit in zip(ORDER, TABLE[r]) if bit == "1"}
    extra = (HC[5], EV[5])
    main = ((a, b), (E1, E2))
    # the symmetries of the 8-gon that keep odd and even labels apart
    MOVES = [lambda i, s=s, f=f: (f * i + s - 1) % 8 + 1 for s in (0, 2, 4, 6) for f in (1, -1)]

    def move(g, tri):
        return tuple(sorted(tuple(sorted(map(g, t))) for t in tri))

    def image(g, pair):
        return tuple((tuple(sorted(map(g, ring))), move(g, rest)) for ring, rest in pair)

    def total(pairs):
        """Number of different labels in all four tree-level chambers."""
        return len({image(g, p) for p in pairs for g in MOVES})

    # One example for each pair: numbers of the odd and even half-chamber, seed of the 8-gon, y_1
    EXAMPLES = [
        (1, 1, 2200046, 0.31613, -0.26722, -0.52128), (1, 2, 3100809, 0.33962, -0.43152, -0.1325),
        (1, 5, 2800617, 0.12632, -0.46425, 0.19432), (1, 6, 3200564, 0.44464, 0.5074, -0.17872),
        (1, 7, 2900248, 0.25946, -0.35005, 0.12777), (1, 8, 2100284, 0.40593, -0.6177, -0.05267),
        (2, 1, 2100769, -0.09872, 0.53284, 0.21859), (2, 4, 3000475, -0.04065, -0.58613, 0.52723),
        (2, 6, 2700020, -0.27353, 0.67298, 0.22275), (2, 8, 2700020, -0.25766, 0.4795, 0.26245),
        (3, 3, 3200373, 0.64715, -0.75861, 0.58354), (3, 4, 3200019, 0.09913, 0.30934, 0.57748),
        (3, 5, 2700454, 0.19289, 0.27076, 0.66187), (3, 6, 3000037, 0.21015, 0.10009, -0.58988),
        (3, 7, 2300029, -0.16836, 0.18278, 0.51543), (3, 8, 2600026, -0.00332, -0.4595, 0.47755),
        (4, 2, 2700306, 0.17637, 0.22905, 0.24858), (4, 3, 3000778, 0.25342, -0.13332, -0.54292),
        (4, 7, 3000778, 0.3713, -0.05033, -0.43673), (4, 8, 2900426, 0.10623, 0.46688, -0.02426),
        (5, 1, 2300323, 0.38044, -0.03675, -0.56712), (5, 3, 2200462, 0.05447, -0.45093, -0.36512),
        (5, 5, 2800617, -0.03387, -0.60283, -0.09792), (5, 6, 2100347, 0.08298, 0.19176, -0.61961),
        (5, 7, 2200397, 0.02615, -0.43143, 0.25038), (5, 8, 2300371, 0.00668, 0.2698, -0.40549),
        (6, 1, 2300770, 0.21592, 0.18696, -0.41393), (6, 2, 3000240, 0.19691, -0.22047, 0.31351),
        (6, 3, 3000778, 0.11915, -0.28952, -0.45308), (6, 5, 2500487, -0.01284, -0.59574, 0.05466),
        (6, 6, 3200555, -0.02865, -0.43243, -0.09349), (6, 7, 2200158, 0.18992, -0.35463, -0.15266),
        (6, 8, 3100506, 0.07536, -0.3311, -0.27375), (7, 1, 2900591, 0.00922, 0.45071, -0.30809),
        (7, 3, 2300757, 0.02974, -0.68344, 0.12829), (7, 4, 2300514, 0.24441, 0.50572, 0.69599),
        (7, 5, 2700454, 0.092, 0.27595, 0.51996), (7, 6, 2700231, 0.01762, 0.45811, 0.56658),
        (7, 7, 3200555, -0.05752, -0.37811, -0.36886), (7, 8, 3100506, 0.05381, -0.54505, -0.36828),
        (8, 1, 2900338, 0.33369, 0.33134, -0.56271), (8, 2, 2700476, 0.02578, -0.15502, -0.27179),
        (8, 3, 2700219, 0.02987, -0.21713, -0.37743), (8, 4, 2300139, 0.02951, 0.35054, -0.20075),
        (8, 5, 2700231, -0.23301, 0.15019, 0.55449), (8, 6, 2200139, 0.08717, -0.01674, -0.41931),
        (8, 7, 2800627, 0.43208, -0.1673, -0.64271), (8, 8, 2600026, 0.05179, -0.23151, 0.37609),
    ]
    ok_w = ok_c = True
    shown, margin = set(), 1.0
    state = RND.getstate()
    for o, e, seed, *y in EXAMPLES:
        RND.seed(seed)
        D = Data(4)
        V = [envelope(D, par) for par in (1, 0)]
        ok_w = (ok_w and tuple(tuple(sorted(t for t, _ in v)) for v in V) == main and spacelike(y, D.f) and winding(y, D.f)
                and flips([D.br(D.lam, 0, a_) for a_ in range(1, 8)]) == 2
                and min(dist(D.f[i], D.f[j]) for i, j in combinations(range(8), 2) if j - i not in (1, 7)) > 0.01)
        pair = half_label(D, 1, y), half_label(D, 0, y)
        ok_c = ok_c and pair == (HC[o], EV[e])
        shown.add(pair)
        margin = min(margin, *(abs(dist(y, p)) for p in D.f + [p for v in V for _, p in v]))
    RND.setstate(state)
    check("examples of y_1 for the 47 pairs in the table (q_137, q_357 and q_246, q_268), all at least %.3f from the\n"
          "        light cones of the vertices" % margin, ok_w and ok_c and len(printed) == 47 and printed <= shown and margin > 0.008)
    check("one more example: the pair with the diagonals 3-7 and 2-6 (hc_5, hc_5-even), which the table excludes",
          shown - printed == {extra})
    pooled = Counter()
    pool = [D for D in DATA[8] if len(set(D.f)) == 8]
    for D in pool:
        c, q = CHAMBER[id(D)], list(QPOS[id(D)].values())
        near = [tuple(u + 10 ** e * RND.gauss(0, 1) for u in p) for p in D.f for e in [RND.uniform(-2.5, -0.7) for _ in range(12)]]
        ys = [y for y in near if spacelike(y, D.f) and winding(y, D.f) and min(abs(dist(y, p)) for p in D.f + q) > 1e-6]
        new = Counter((half_label(D, 1, y), half_label(D, 0, y)) for y in ys)
        PAIRS[8, c].update(new)
        for g in MOVES:
            if tuple(move(g, t) for t in c) == main:
                for pair, m in new.items():
                    pooled[image(g, pair)] += m
    for (n, c), P in PAIRS.items():
        for g in MOVES:
            if n == 8 and tuple(move(g, t) for t in c) == main:
                for pair, m in P.items():
                    pooled[image(g, pair)] += m
    check("no other pair occurs in a sample of the four tree-level chambers (%d points, %d of the 48 pairs)" % (
        sum(sum(P.values()) for (n, c), P in PAIRS.items() if n == 8), len(pooled)), set(pooled) <= shown and len(pooled) > 36)
    check("all chambers together: the 47 printed pairs give the printed total 157, the 48 pairs give 161",
          (total(printed), total(shown)) == (157, 161))
else:
    print("  skipped for n = 6")

section("5. Four points, two loops")


def two_loop_label(D, parity, ys):
    """(vertices, order of the loop momenta along the line where the two cones of cusps meet)."""
    V = envelope(D, parity, ys)
    u, v = ((1, 3), (2, 4))[1 - parity]
    a, b = D.f[u - 1], D.f[v - 1]
    start, end = (D.f[1], D.f[3]) if parity else (D.f[0], D.f[2])
    side = lambda p: (b[1] - a[1]) * (p[2] - a[2]) - (b[2] - a[2]) * (p[1] - a[1])
    line = sorted((side(p), t[2]) for t, p in V if t[:2] == (u, v))
    if side(start) > side(end):
        line.reverse()
    return tuple(sorted("".join(str(s) for s in t) for t, _ in V)), "".join(s[1] for _, s in line)


# y1 is the red and y2 the blue point of the figures
def picture(cusps, *rest):
    """Vertices of one of the 8 diagrams, written with u, v for the two cusps."""
    u, v = cusps
    words, order = rest[:-1], rest[-1]
    return tuple(sorted(w.replace("u", u).replace("v", v) for w in words)), order


KINDS = {"A": ("uvy1", "uvy1", "uvy2", "uvy2", "1122"), "B": ("uvy1", "uvy1", "uvy2", "uvy2", "2211"),
         "C": ("uvy1", "uvy1", "vy1y2", "vy1y2", "11"), "D": ("uvy1", "uvy1", "uy1y2", "uy1y2", "11"),
         "E": ("uvy2", "uvy2", "vy1y2", "vy1y2", "22"), "F": ("uvy2", "uvy2", "uy1y2", "uy1y2", "22"),
         "G": ("uvy1", "uy1y2", "vy1y2", "uvy2", "12"), "H": ("uvy1", "uy1y2", "vy1y2", "uvy2", "21")}
ODD4 = {name: picture("13", *KINDS[z]) for name, z in zip(
    ("31", "13", "3y", "1y", "13y3", "1y13", "1y3", "13y"), "ABCDEFGH")}
EVEN4 = {name: picture("24", *KINDS[z]) for name, z in zip(
    ("42", "24", "4y", "2y", "24y4", "2y24", "24y", "2y4"), "ABDCFEGH")}
# The printed table has the rows 24y4 and 2y24 interchanged.
TABLE4 = {"42": "11100111", "24": "11011011", "4y": "01001101", "2y": "10001110", "24y4": "10110010",
          "2y24": "01110001", "24y": "11100111", "2y4": "11011011"}
printed4 = {(ODD4[o], EVEN4[e]) for e, row in TABLE4.items() for o, bit in zip(ODD4, row) if bit == "1"}
pairs4 = Counter()
for _ in range(400):
    D = RND.choice(DATA[4])
    ys = inside(D, 14, [])
    for y, z in combinations(ys, 2):
        if dist(y, z) > 1e-9:
            pairs4[two_loop_label(D, 1, (y, z)), two_loop_label(D, 0, (y, z))] += 1
check("8 odd and 8 even two-loop half-chambers: the printed diagrams (sample of %d)" % sum(pairs4.values()),
      {o for o, _ in pairs4} == set(ODD4.values()) and {e for _, e in pairs4} == set(EVEN4.values()))
check("the pairs that occur are those of the 8 x 8 table (%d of 64), if its rows 5 and 6 are interchanged" % len(printed4),
      set(pairs4) == printed4)

section("6. Counting BCFW terms")


@lru_cache(None)
def recursion(k, L):
    """Triangulations without tadpoles of a k-gon with L punctures that are not distinguished: remove
    the triangle at a marked edge.  Its third corner is another corner (factorisation) or a
    puncture (forward limit)."""
    if k < 2 or L < 0:
        return 0
    if (k, L) == (2, 0):
        return 1
    total = recursion(k + 1, L - 1)
    for j in range(2, k):
        for l in range(L + 1):
            total += recursion(j, l) * recursion(k + 1 - j, L - l)
    return total


def pochhammer(x, a):
    out = Fr(1)
    for i in range(abs(a)):
        out = out * (x + i) if a > 0 else out / (x - 1 - i)
    return out


def n_bcfw(k, L):
    return Fr(2 ** L, math.factorial(L)) * math.comb(2 * k - 2, k - 1) * (k - 1) * pochhammer(2 * L + 2 * k - 1, L - 2)


check("the recursion with factorisation and forward-limit terms gives the closed formula, k = 2 to 12, L = 0 to 10",
      all(recursion(k, L) == n_bcfw(k, L) for k in range(2, 13) for L in range(11)))
check("special cases: Catalan numbers, C(2k-2,k-2) and 4(k-1) C(2k-3,k-2) for L = 0, 1, 2",
      all(n_bcfw(k, 0) == catalan(k - 2) and n_bcfw(k, 1) == math.comb(2 * k - 2, k - 2) and
          n_bcfw(k, 2) == 4 * (k - 1) * math.comb(2 * k - 3, k - 2) for k in range(2, 20)))
check("the triangulations of the once-punctured k-gon, listed explicitly, k = 2 to 8",
      all(len(punctured(k, 1)) == n_bcfw(k, 1) for k in range(2, 9)))
check("four points: 8 two-loop half-chambers = 2! n_BCFW(2,2); six points: 4 = n_BCFW(3,1)",
      2 * n_bcfw(2, 2) == 8 and n_bcfw(3, 1) == 4)

section("7. Refinement of the tree-level chambers")


def side(t, s):
    """The arc between neighbouring corners of t that contains the triangle s; None if they intersect."""
    a, b, c = t
    if all(a <= x <= b for x in s):
        return 0
    if all(b <= x <= c for x in s):
        return 1
    return 2 if all(x <= a or x >= c for x in s) else None


def compatible(O, E):
    return [(o, e) for o in O for e in E if side(e, o) is not None]


def consequences(O, E):
    """For each compatible pair the pairs that are positive if it is positive: for q_o and q_e the triangles
    of E on the other sides of e, and in the same way the triangles of O on the other sides of o."""
    P = compatible(O, E)
    return P, [{(o, f) for f in E if f != e and side(e, f) != side(e, o)} |
               {(p, e) for p in O if p != o and side(o, p) != side(o, e)} for o, e in P]


@lru_cache(None)
def count_closed(up):
    """Number of sets of positive pairs that contain the consequences of their members."""
    n = len(up)
    full = []
    for i in range(n):
        seen_, todo = {i}, [i]
        while todo:
            new = set(up[todo.pop()]) - seen_
            seen_ |= new
            todo += new
        full.append(seen_)
    down = [{j for j in range(n) if i in full[j]} for i in range(n)]

    def count(left):
        if not left:
            return 1
        i = max(left, key=lambda i: len((full[i] | down[i]) & left))
        return count(left - full[i]) + count(left - down[i])

    return count(frozenset(range(n)))


def with_rule(O, E):
    P, up = consequences(O, E)
    pos = {p: i for i, p in enumerate(P)}
    return count_closed(tuple(tuple(sorted(pos[s] for s in u)) for u in up))


def pair_numbers(k):
    """Distribution of the number of compatible pairs over all tree-level chambers."""
    evens = list(combinations(range(2, 2 * k + 1, 2), 3))
    bit = {t: 1 << i for i, t in enumerate(evens)}
    mask = {t: sum(bit[e] for e in evens if side(e, t) is not None) for t in combinations(range(1, 2 * k, 2), 3)}
    E = [sum(bit[t] for t in e) for e in triangulations(tuple(range(2, 2 * k + 1, 2)))]
    out = Counter()
    for O in triangulations(tuple(range(1, 2 * k, 2))):
        m = [mask[t] for t in O]
        out.update(sum(bin(u & e).count("1") for u in m) for e in E)
    return out


KMAX = 9
NP = {k: pair_numbers(k) for k in range(2, KMAX + 1)}
check("numbers of tree-level chambers 1, 1, 4, 25, 196, 1764, 17424, 184041 for n = 4 to 18, and 2044900 for n = 20",
      [sum(NP[k].values()) for k in range(2, 10)] == [1, 1, 4, 25, 196, 1764, 17424, 184041] and catalan(8) ** 2 == 2044900)
check("n = 10: 10 chambers have no compatible pair (q_ijk, q_abc), 10 have one and 5 have two; 50 refined chambers",
      NP[5] == {0: 10, 1: 10, 2: 5})
check("the printed numbers of refined chambers for n = 4 to 18 are the sums of 2^(number of compatible pairs)",
      [sum(m << p for p, m in NP[k].items()) for k in range(2, 10)] ==
      [1, 1, 4, 50, 2252, 396312, 278970752, 788553663360])
RULE = [sum(with_rule(O, E) for O in triangulations(tuple(range(1, 2 * k, 2)))
            for E in triangulations(tuple(range(2, 2 * k + 1, 2)))) for k in range(2, 7)]
check("they do not contain the rule in the text (one positive sign makes others positive): with it 50 stays, 2252 becomes 1286",
      RULE == [1, 1, 4, 50, 1286])
if NMAX > 8:
    ok_neg = ok_up = True
    cases = 0
    kinds = {}
    twelve = []
    while len(twelve) < 200:
        D = Data(6)
        if min(dist(D.f[i], D.f[j]) for i, j in combinations(range(12), 2) if j - i not in (1, 11)) < 1e-4:
            continue
        V = [envelope(D, par) for par in (1, 0)]
        twelve.append((tuple(tuple(sorted(t for t, _ in v)) for v in V), {t: p for v in V for t, p in v}))
    for c, q in [(CHAMBER[id(D)], QPOS[id(D)]) for D in DATA[10]] + twelve:
        P, up = consequences(*c)
        plus = {(o, e) for o in c[0] for e in c[1] if dist(q[o], q[e]) > 0}
        ok_neg = ok_neg and plus <= set(P)
        for p, u in zip(P, up):
            if p in plus:
                cases += len(u)
                ok_up = ok_up and u <= plus
        if len(c[0]) == 3:
            kinds.setdefault(c, set()).add(frozenset(plus))
    check("q_ijk and q_abc are negatively separated if the triangles intersect (sample of %d for n = 10 and %d for n = 12)" % (
        len(DATA[10]), len(twelve)), ok_neg)
    check("the rule holds for n = 12 (%d implications in the sample)" % cases, ok_up and cases > 20)
    print("        refined chambers of n = 10 found in the sample: %d of 50, in %d of 25 chambers" % (
        sum(map(len, kinds.values())), len(kinds)))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
