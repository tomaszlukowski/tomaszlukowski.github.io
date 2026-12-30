#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2306.07312
T. Lukowski, J. Stalknecht, "Momentum Amplituhedron for N=6 Chern-Simons-Matter Theory:
Scattering Amplitudes from Configurations of Points in Minkowski Space"

Run:   python check_2306.07312.py [n]
n   largest number of particles: 6, 8 or 10 (default 10)

Only the standard library is needed (Python 3.8 or newer).  External data are exact fractions:
random points of the positive orthogonal Grassmannian.  Triple intersections of lightcones need
square roots and are computed with floating point numbers.  Points are written (t, x, y) with
signature (+,-,-).  A check marked "sample" supports a statement for the points that were tried.
"""
import math
import random
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations

T0 = time.time()
passed = failed = 0
RND = random.Random(2306)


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
    print("usage: python check_2306.07312.py [n]   with n = 6, 8 or 10")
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
    return u[0] * v[0] - u[1] * v[1] - u[2] * v[2]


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


def dist2(u, v):
    return sum((a - b) ** 2 for a, b in zip(u, v))


def spacelike(x, pts, eps=0.0):
    return all(dist(x, p) <= eps for p in pts)


section("1. Points in Minkowski space from the positive orthogonal Grassmannian")
SAMPLES = {4: 30, 6: 60, 8: 150, 10: 500}
DATA, kept = {}, []
ok = {q: True for q in ("C", "poly", "flip", "future")}
for k in range(2, NMAX // 2 + 1):
    n = 2 * k
    DATA[n], total, negative = [], 0, 0
    while len(DATA[n]) < SAMPLES[n]:
        D = Data(k)
        total += 1
        if total <= 40:
            ok["flip"] = ok["flip"] and flips([D.br(D.lam, 0, a) for a in range(1, n)]) == k - 2
        largest = max(dist(D.f[a], D.f[b]) for a, b in combinations(range(n), 2) if b - a not in (1, n - 1))
        negative += largest < 0
        if largest < -1e-4:
            DATA[n].append(D)
    kept.append("n = %d: %d of %d" % (n, negative, total))
    for q, D in enumerate(DATA[n]):
        if q < 25:
            ok["C"] = ok["C"] and all(x == 0 for r in mul(eta(D.C), tr(D.C)) for x in r)
            ok["C"] = ok["C"] and (k > 4 or all(det([[r[c] for c in cc] for r in D.C]) > 0 for cc in combinations(range(n), k)))
        ok["poly"] = ok["poly"] and all(x == 0 for r in D.mat[n] for x in r) and all(dist(D.x[a], D.x[a - 1]) == 0 for a in range(n))
        ok["flip"] = ok["flip"] and all(D.br(D.lam, a, a + 1) > 0 for a in range(n - 1)) and flips([D.br(D.lam, 0, a) for a in range(1, n)]) == k - 2
        ok["future"] = ok["future"] and all(D.x[a][0] > D.x[a - 1][0] and D.x[a][0] > D.x[(a + 1) % n][0] for a in range(1, n, 2))
check("the matrices C are orthogonal and positive (positivity for n <= 8)", ok["C"])
check("x_a+1 - x_a = (-1)^a p_a is light-like and the polygon closes", ok["poly"])
check("twisted positive Lambda: <i i+1> > 0 and <1 i> has k-2 sign flips (sample, n <= %d)" % NMAX, ok["flip"])
print("        points where also all planar Mandelstam variables (x_a - x_b)^2 are negative: " + ", ".join(kept))
print("        The definition asks for this as well; only such points are used below, without the nearly degenerate ones.")
check("points with even labels are in the future of their neighbours (sample)", ok["future"])


# ---------------------------------------------------------------- the region Delta_n
def triangulations(v):
    if len(v) < 3:
        return [()]
    out = []
    for q in range(1, len(v) - 1):
        for a in triangulations(v[:q + 1]):
            for b in triangulations(v[q:]):
                out.append(tuple(sorted(a + b + ((v[0], v[q], v[-1]),))))
    return out


def vertices(D):
    """the vertices of the compact region on three cones: {(a,b,c): p} for odd labels (p in the future of
    x_a, x_b, x_c) and for even labels (p in the past), and the number of such points for each triple"""
    out, most = [], 0
    for parity, side in ((0, 1), (1, -1)):
        found = {}
        for t in combinations(range(parity, D.n, 2), 3):
            tri, rest = [D.f[a] for a in t], [D.f[a] for a in range(D.n) if a not in t]
            good = [p for p in cone(*tri) if side * (p[0] - tri[0][0]) > 0 and spacelike(p, rest) and winding(p, D.f)]
            most = max(most, len(good))
            if good:
                found[t] = good[0]
        out.append(found)
    return out, most


section("2. The compact region Delta_n and its chambers")
CHAMBER, VERT, ok_t, ok_one, seen, same_side, triples = {}, {}, True, True, {}, 0, 0
for n, sample in DATA.items():
    k = n // 2
    T = [set(triangulations(tuple(range(parity, n, 2)))) for parity in (0, 1)]
    for D in sample:
        VERT[id(D)], most = vertices(D)
        c = CHAMBER[id(D)] = tuple(tuple(sorted(v)) for v in VERT[id(D)])
        ok_one = ok_one and most <= 1
        ok_t = ok_t and c[0] in T[0] and c[1] in T[1]
        seen.setdefault(n, set()).add(c)
        for part in c:
            for t in part:
                u = [p[0] > D.f[t[0]][0] for p in cone(*[D.f[a] for a in t])]
                triples += 1
                same_side += u[0] == u[1]
check("the vertices p_abc of the compact part with odd labels form a triangulation of the k-gon of odd labels; the same for\n"
      "        even labels (sample, n <= %d)" % NMAX, ok_t)
check("at most one of the two intersection points of three cones is a vertex", ok_one)
print("        In %d of %d cases the two intersection points of the cones are both in the future or both in the past." % (same_side, triples))
CAT = lambda p: math.comb(2 * p, p) // (p + 1)
print("        chambers found: " + ", ".join("n = %d: %d of %d" % (n, len(s), CAT(n // 2 - 2) ** 2) for n, s in seen.items()))
check("numbers of chambers: C_(k-2)^2 = 1, 1, 4 for n = 4, 6, 8", all(len(seen[n]) == CAT(n // 2 - 2) ** 2 for n in seen if n <= 8))
if NMAX >= 8:
    want = {(a, b) for a in (((1, 3, 5), (1, 5, 7)), ((1, 3, 7), (3, 5, 7))) for b in (((2, 4, 6), (2, 6, 8)), ((2, 4, 8), (4, 6, 8)))}
    shift = {tuple(tuple(tuple(a + 1 for a in t) for t in part) for part in c) for c in seen[8]}
    check("n = 8: the four chambers have the printed vertices", shift == want)
ok = True
for k in range(2, 8):
    T1, T2 = triangulations(tuple(range(0, 2 * k, 2))), triangulations(tuple(range(1, 2 * k, 2)))
    for a, b in ([(x, y) for x in T1 for y in T2] if k < 6 else [(RND.choice(T1), RND.choice(T2)) for _ in range(40)]):
        faces = [((q - 1) % (2 * k), q, (q + 1) % (2 * k)) for q in range(2 * k)] + list(a) + list(b)
        edges = {}
        for f in faces:
            for e in combinations(sorted(f), 2):
                edges[e] = edges.get(e, 0) + 1
        ok = ok and set(edges.values()) == {2} and 2 * k - len(edges) + len(faces) == 2
check("Delta_n is simple: the n triangles (a-1,a,a+1) and the two triangulations form the surface of a sphere (n <= 14)", ok)


def inside(D, count):
    """random points of Delta_n: combinations of vertices, accepted if they are space-like and wound around"""
    V = D.f + [p for part in VERT[id(D)] for p in part.values()]
    out = []
    for _ in range(60 * count):
        w = [RND.random() ** 3 for _ in V]
        s = sum(w)
        x = tuple(sum(a * v[i] for a, v in zip(w, V)) / s for i in range(3))
        if spacelike(x, D.f, -1e-9) and winding(x, D.f):
            out.append(x)
            if len(out) == count:
                break
    return out


section("3. The loop momentum map")


def star(D, a, b):
    lam, n = D.lam, D.n
    out = [[Fr(0)] * 2 for _ in range(2)]
    for s, u, v in ((1, a, b), (-1, b, a)):
        for c in range(v + 1, n):
            f = s * (-1) ** (c + 1) * D.br(lam, v, c)
            for i in range(2):
                for j in range(2):
                    out[i][j] += f * lam[i][u] * lam[j][c]
    return out


def loop(D, M, stars):
    """the matrix l for D_l = M"""
    num, den = [[0, 0], [0, 0]], 0
    for (a, b), st in stars.items():
        m = M[0][a] * M[1][b] - M[0][b] * M[1][a]
        den += m * D.br(D.lam, a, b)
        for i in range(2):
            for j in range(2):
                num[i][j] += m * st[i][j]
    return num, den


def skew(D, M, stars):
    return sum((M[0][a] * M[1][b] - M[0][b] * M[1][a]) * (st[0][1] - st[1][0]) for (a, b), st in stars.items())


def all_stars(D):
    """all l*_ab as floating-point numbers"""
    return {(a, b): [[float(v) for v in r] for r in star(D, a, b)] for a, b in combinations(range(D.n), 2)}


ok = True
for n in DATA:
    for D in DATA[n][:3]:
        for a in range(n - 1):
            s, b = star(D, a, a + 1), D.br(D.lam, a, a + 1)
            ok = ok and [[v / b for v in r] for r in s] == D.mat[a + 1]
        ok = ok and all(v == 0 for r in star(D, 0, n - 1) for v in r)
check("l*_a,a+1 / <a a+1> = x_a+1 and l*_1,n = 0 = x_1", ok)


def solve_symmetric(D, M, stars, r, c):
    """change the entry M[r][c] so that l is a symmetric matrix"""
    M = [list(x) for x in M]
    M[r][c] = 0.0
    f0 = skew(D, M, stars)
    M[r][c] = 1.0
    f1 = skew(D, M, stars)
    if f1 == f0:
        return None
    M[r][c] = f0 / (f0 - f1)
    return M


ok_in, ok_wind, tried = True, True, 0
for D in DATA[4]:
    stars, xs = all_stars(D), [tuple(map(float, p)) for p in D.x]
    for _ in range(12):
        M = solve_symmetric(D, [[1.0, number(), 0.0, 0.0], [0.0, number(), 1.0, number()]], stars, 0, 3)
        if M and M[0][3] < 0:
            tried += 1
            num, den = loop(D, M, stars)
            x = symmetric_point([[v / den for v in r] for r in num])
            ok_in = ok_in and spacelike(x, xs)
            ok_wind = ok_wind and abs(winding(x, xs)) == 1
check("n = 4: matrices D in G_+(2,4) with symmetric l give points of Delta_4 (sample of %d)" % tried, ok_in and ok_wind and tried > 50)


def t_dual(D):
    """c-check = c Q for n = 6: one row"""
    lam, n = D.lam, D.n
    row = D.C[0]
    b = lambda i, j: D.br(lam, i % n, j % n)
    out = []
    for i in range(n):
        u, v, w = b(i - 1, i), b(i, i + 1), b(i + 1, i - 1)
        out.append(row[(i + 1) % n] / v + row[i - 1] / u + row[i] * w / (u * v))
    return out


ok_c, ok_in, ok_wind, tried = True, True, True, 0
for D in DATA[6]:
    cc = t_dual(D)
    ok_c = ok_c and (min(cc) > 0 or max(cc) < 0)
    cc = [abs(float(c)) for c in cc]
    stars, xs = all_stars(D), [tuple(map(float, p)) for p in D.x]
    for _ in range(25):
        s, y, slope, pts = 0.0, 0.0, -RND.uniform(0, 9), []
        for _ in range(6):
            pts.append((s, y))
            d = number()
            slope += number()
            s, y = s + d, y + slope * d
        M = [[c * p[0] for c, p in zip(cc, pts)], [c * p[1] for c, p in zip(cc, pts)]]
        M = solve_symmetric(D, M, stars, 1, RND.randrange(6))
        if M and all(det([[r[i] for i in t] for r in M + [cc]]) > 0 for t in combinations(range(6), 3)):
            tried += 1
            num, den = loop(D, M, stars)
            x = symmetric_point([[v / den for v in r] for r in num])
            ok_in = ok_in and spacelike(x, xs)
            ok_wind = ok_wind and abs(winding(x, xs)) == 1
check("n = 6: the T-dual matrix C-check is positive (sample)", ok_c)
check("n = 6: D and D over C-check positive, l symmetric: l lies in Delta_6, not in the non-compact part (sample of %d)" % tried,
      ok_in and ok_wind and tried > 50)


def line_matrix(D, x):
    """n = 4: the matrix D with l = x; four momentum twistors span the space, so it is unique"""
    lam = D.lam
    Z = [[Fr(lam[0][a]), Fr(lam[1][a])] + [D.mat[a][0][j] * lam[1][a] - D.mat[a][1][j] * lam[0][a] for j in range(2)] for a in range(4)]
    X = [[-x[0] + x[2], x[1]], [x[1], -x[0] - x[2]]]
    rows = []
    for u in ((Fr(1), Fr(0)), (Fr(0), Fr(1))):
        target = [u[0], u[1]] + [X[0][j] * u[1] - X[1][j] * u[0] for j in range(2)]
        full = det(Z)
        rows.append([det([target if q == a else Z[q] for q in range(4)]) / full for a in range(4)])
    return rows


ok, tried = True, 0
for D in DATA[4][:12]:
    size = max(max(map(abs, map(float, p))) for p in D.x)
    for x in inside(D, 6):
        M = line_matrix(D, tuple(Fr(c * size) for c in x))
        m = [M[0][a] * M[1][b] - M[0][b] * M[1][a] for a, b in combinations(range(4), 2)]
        tried += 1
        ok = ok and (min(m) > 0 or max(m) < 0)
check("n = 4: every point of Delta_4 comes from a matrix in G_+(2,4) (sample of %d)" % tried, ok and tried > 50)

section("4. One loop")


def jac(x, a, b, c):
    """d(x-a)^2 ^ d(x-b)^2 ^ d(x-c)^2 / d^3x"""
    return 8 * det([sub(x, a), sub(x, b), sub(x, c)])


def omega(x, a, b, c, p=None):
    """coefficient of d^3x in omega_abc, or in omega_abc plus the triangle that makes the residue at the
    other intersection point vanish, if the vertex p is given"""
    den = dist(x, a) * dist(x, b) * dist(x, c)
    return (jac(x, a, b, c) + (jac(p, a, b, c) if p else 0)) / den


def one_loop(x, pts, V1, V2):
    n = len(pts)
    out = sum((-1) ** (a + 1) * omega(x, pts[a - 1], pts[a], pts[(a + 1) % n]) for a in range(n))
    for s, V in ((1, V1), (-1, V2)):
        for t, p in V.items():
            out += s * omega(x, *[pts[a] for a in t], p=p)
    return out


close = lambda a, b, eps=1e-6: abs(a - b) <= eps * max(1.0, abs(a), abs(b))
ok_gram = ok_dlog = True
for n in DATA:
    for D in DATA[n][:15]:
        for parity in (0, 1):
            for t in CHAMBER[id(D)][parity]:
                a, b, c = [D.f[q] for q in t]
                pp, pm = cone(a, b, c)
                g = 4 * math.sqrt(-dist(a, b) * dist(b, c) * dist(a, c))
                jp, jm = jac(pp, a, b, c), jac(pm, a, b, c)
                ok_gram = ok_gram and close(abs(jp), g, 1e-5) and close(jp, -jm, 1e-5)
                x = tuple(RND.uniform(-1, 1) for _ in range(3))
                for p, j in ((pp, jp), (pm, jm)):
                    if max(map(abs, p)) > 20:
                        continue
                    rows = []
                    for q in (a, b, c):
                        rows.append([2 * s * (u / dist(x, q) - v / dist(x, p)) for s, u, v in zip((1, -1, -1), sub(x, q), sub(x, p))])
                    den = dist(x, a) * dist(x, b) * dist(x, c)
                    ok_dlog = ok_dlog and abs(det(rows) + j / den) <= 1e-6 * max(abs(rows[0][i] * rows[1][j2] * rows[2][k2]) for i in range(3) for j2 in range(3) for k2 in range(3))
check("at p^+ and p^-, the Jacobian of the three cones is +- 4 sqrt(-x_ab^2 x_bc^2 x_ac^2): omega and the triangle have unit residues", ok_gram)
check("the triangle is d log of the three ratios with (x - p)^2, for both p = p^+ and p = p^-", ok_dlog)


def special(x, b):
    d = 1 - 2 * dot(b, x) + dot(b, b) * dot(x, x)
    return tuple((u - v * dot(x, x)) / d for u, v in zip(x, b)), d


ok_dci, ok_part, ok_sign, count = True, False, True, 0
for n in DATA:
    for D in DATA[n][:15]:
        V1, V2 = VERT[id(D)]
        b = tuple(RND.uniform(-0.05, 0.05) for _ in range(3))
        moved = [special(p, b)[0] for p in D.f]
        W1, W2 = ({t: special(p, b)[0] for t, p in V.items()} for V in (V1, V2))
        for _ in range(3):
            x = tuple(RND.uniform(-1, 1) for _ in range(3))
            y, d = special(x, b)
            ok_dci = ok_dci and close(one_loop(y, moved, W1, W2), one_loop(x, D.f, V1, V2) * d ** 3, 1e-5)
            w = lambda z, q: omega(z, q[0], q[1], q[2])
            ok_part = ok_part or not close(w(y, moved), w(x, D.f) * d ** 3, 1e-3)
        values = [one_loop(x, D.f, V1, V2) for x in inside(D, 15)]
        count += len(values)
        ok_sign = ok_sign and len({v > 0 for v in values}) <= 1    # no points if Delta_n is very thin
check("the one-loop form is invariant under special conformal transformations; single terms omega_abc are not (n <= %d)" % NMAX, ok_dci and ok_part)
check("it does not change sign inside Delta_n (sample of %d points)" % count, ok_sign and count >= 200)
if NMAX >= 8:
    # four points on one lightcone: all of them light-like to p
    ok_flip = ok_off = True
    for side in (0, 1):
        p = (0.0, 0.0, 0.0)
        for _ in range(20):
            angles = sorted(RND.uniform(0, 2 * math.pi) for _ in range(4))
            q = [tuple((-1) ** (side + 1) * r * v for v in (1, math.cos(t), math.sin(t))) for t, r in zip(angles, (1.1, 0.8, 1.3, 0.9))]
            x = tuple(RND.uniform(-1, 1) for _ in range(3))
            terms = [omega(x, q[a], q[b], q[c], p) for a, b, c in ((0, 1, 2), (0, 2, 3), (0, 1, 3), (1, 2, 3))]
            ok_flip = ok_flip and close(terms[0] + terms[1], terms[2] + terms[3], 1e-6)
            q2 = [plus(q[0], (0.1, 0, 0))] + q[1:]
            terms = [omega(x, *[q2[i] for i in t], p=cone(*[q2[i] for i in t])[side]) for t in ((0, 1, 2), (0, 2, 3), (0, 1, 3), (1, 2, 3))]
            ok_off = ok_off and not close(terms[0] + terms[1], terms[2] + terms[3], 1e-6)
    check("on the wall between two chambers, where four lightcones meet, both forms agree; away from it they differ", ok_flip and ok_off)

section("5. Two loops")


def timelike_pairs(points):
    return [(u, v) for u, v in combinations(sorted(points), 2) if dist(u, v) > 0]


ok_cone, ok_order = True, True
for D in DATA[4][:15] + DATA[6][:15]:
    # points of Delta_n on the cone of an odd (even) point lie in its future (past)
    for x in inside(D, 12):
        th = RND.uniform(0, 2 * math.pi)
        for s in (1, -1):
            d = (s, math.cos(th), math.sin(th))
            hits = []
            for a, q in enumerate(D.f):
                w = sub(x, q)
                e = dot(w, d)
                if e > 0:
                    hits.append((-dot(w, w) / (2 * e), a))
            if hits:
                r, a = min(hits)
                ok_order = ok_order and (a % 2 == 0) == (s == 1)
                y = plus(x, d, r)
                ok_cone = ok_cone and (y[0] > D.f[a][0]) == (a % 2 == 0)
check("a light ray from a point of Delta_n to the future leaves it through the cone of an odd point, to the past\n"
      "        through the cone of an even point (sample)", ok_order and ok_cone)


def edge_point(a, c, s, t):
    """a point on the cones of a and c, in the future (s = 1) or in the past (s = -1) of both"""
    d = (s, math.cos(t), math.sin(t))
    w = sub(a, c)
    e = 2 * dot(w, d)
    return plus(a, d, -dot(w, w) / e) if dot(w, w) / e < 0 else None


def edge_jacobian(a, c, s, t):
    """d(x-a)^2 ^ d(x-c)^2 ^ dt / d^3x along this curve"""
    h = 1e-5
    q = edge_point(a, c, s, t)
    dq = [(u - v) / (2 * h) for u, v in zip(edge_point(a, c, s, t + h), edge_point(a, c, s, t - h))]
    norm = sum(v * v for v in dq)
    low = lambda v: (2 * v[0], -2 * v[1], -2 * v[2])
    return det([low(sub(q, a)), low(sub(q, c)), [v / norm for v in dq]])


# l_1 on the edge between x_1 and x_3 (cones of x_2, x_4), l_2 on the edge between x_2 and x_4
ok_time, ratios = True, []
for D in DATA[4]:
    x = D.f
    for _ in range(120):
        t1, t2 = RND.uniform(0, 2 * math.pi), RND.uniform(0, 2 * math.pi)
        l1, l2 = edge_point(x[1], x[3], -1, t1), edge_point(x[0], x[2], 1, t2)
        if l1 and l2 and spacelike(l1, (x[0], x[2])) and spacelike(l2, (x[1], x[3])) and winding(l1, x) and winding(l2, x):
            ok_time = ok_time and dist(l1, l2) > 0 and l1[0] < l2[0]
            j = edge_jacobian(x[1], x[3], -1, t1) * edge_jacobian(x[0], x[2], 1, t2)
            negative = dist(x[0], x[2]) * dist(x[1], x[3]) / dist(l1, l2) / j
            # the residues of the one-loop form: only omega_412, omega_234 (for l_1), omega_123, omega_341 (for l_2)
            r1 = -jac(l1, x[3], x[0], x[1]) / dist(l1, x[0]) - jac(l1, x[1], x[2], x[3]) / dist(l1, x[2])
            r2 = jac(l2, x[0], x[1], x[2]) / dist(l2, x[1]) + jac(l2, x[2], x[3], x[0]) / dist(l2, x[3])
            ratios.append(r1 * r2 / j / negative)
check("n = 4: points on the edge x_1 x_3 are always in the past of points on the edge x_2 x_4 (%d pairs)" % len(ratios), ok_time and len(ratios) > 100)
check("so the residue of the two-loop form on these edges must vanish. The product of the one-loop forms cancels 32 times the\n"
      "        printed form for l_1 < l_2, with d^3l normalized as in the triangle form", all(close(q, 32, 1e-3) for q in ratios))
ok = True
for D in DATA[4]:
    for tri, s in (((3, 0, 1), -1), ((0, 1, 2), 1)):
        a, m, c = (D.f[q] for q in tri)
        f = lambda u: edge_point(a, c, s, u) or (9.0, 9.0, 9.0)
        best = min((dist2(f(u * math.pi / 180), m), u * math.pi / 180) for u in range(360))[1]
        step = 0.02
        for _ in range(80):
            best = min((dist2(f(best + d), m), best + d) for d in (-step, 0, step))[1]
            step *= 0.7
        y = [abs(dist(f(best + h), m)) for h in (0.001, 0.002)]
        ok = ok and 3.7 < y[1] / y[0] < 4.3
check("(x-x_a)^2 has a double zero at x_a along the edges: the residues of the one-loop form at all vertices are +-2", ok)

regions = set()
SCAN = [(math.cos(t), math.sin(t)) for t in [2 * math.pi * (i + 0.5) / 240 for i in range(240)]]


def neighbours(x, pts, s):
    """the cones through which light rays from x to the future (s = 1) or to the past leave the region"""
    data = []
    for a in range(0 if s == 1 else 1, len(pts), 2):
        w = sub(x, pts[a])
        data.append((-dot(w, w) / 2, s * w[0], w[1], w[2], a + 1))
    out = set()
    for c, d in SCAN:
        best, label = 1e99, 0
        for num, t, u, v, a in data:
            e = t - c * u - d * v
            if e > 0 and num < best * e:
                best, label = num / e, a
        out.add(label)
    return tuple(sorted(out))


for q in range(20 * len(DATA[6])):
    if q >= 2 * len(DATA[6]) and len(regions) >= 13:
        break
    D, known = DATA[6][q % len(DATA[6])], {}
    for u, v in timelike_pairs(inside(D, 60)):
        for z, s in ((u, 1), (v, -1)):
            if (z, s) not in known:
                known[z, s] = neighbours(z, D.f, s)
        regions.add((known[v, -1], known[u, 1]))
every = {(a, b) for a in ((2, 4), (2, 6), (4, 6), (2, 4, 6)) for b in ((1, 3), (1, 5), (3, 5), (1, 3, 5))}
check("n = 6: 13 of the 16 combinations of cones occur, all but ({2,4},{1,5}), ({4,6},{1,3}) and ({2,6},{3,5})",
      every - regions == {((2, 4), (1, 5)), ((4, 6), (1, 3)), ((2, 6), (3, 5))} and regions <= every)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
