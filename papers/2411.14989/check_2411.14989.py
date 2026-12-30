#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2411.14989
R. Glew, T. Lukowski, "Positive and Negative Ladders in Loop Space"

Run:   python check_2411.14989.py [n]
n   largest number of particles: 5, 6 or 7 (default 7)

Only the standard library is needed (Python 3.8 or newer).  Forms are compared as numbers at
random points; the geometry is checked for random null polygons.  A check marked "sample"
supports a statement for the points that were tried; it does not prove it.
"""
import math
import random
import sys
import time
from itertools import combinations, product

T0 = time.time()
passed = failed = 0
RND = random.Random(2411)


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
    if len(sys.argv) == 2 and sys.argv[1] in ("5", "6", "7"):
        return int(sys.argv[1])
    print("usage: python check_2411.14989.py [n]   with n = 5, 6 or 7")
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


section("1. Null polygons, the one-loop fiber and its expansions")
SIZES = range(4, NMAX + 1)
ok = {q: True for q in ("null", "seq", "kermit", "cb", "S")}
DATA = {n: [sample(n) for _ in range({4: 6, 5: 12, 6: 14, 7: 12}[n])] for n in SIZES}
while True:                                              # n = 5: enough polygons to meet all chambers
    five = {tuple(dist(y, P.star[c]) > 0 for c in P.chords) for P in DATA[5] for y in P.points(40)}
    if len(five) >= 11 or len(DATA[5]) > 200:
        break
    DATA[5].append(sample(5))
FIBER = {n: [(P, P.points(16)) for P in DATA[n]] for n in SIZES}
for n in SIZES:
    for P, pts in FIBER[n]:
        x = P.x
        ok["null"] = ok["null"] and all(abs(dist(x[i], x[i - 1])) < 1e-9 for i in range(n)) and all(dist(x[i], P.star[c]) > -1e-9 for i in range(n) for c in P.chords)
        ok["null"] = ok["null"] and all(abs(dist(q[c], p)) < 1e-7 for q in (P.star, P.other) for c in P.chords for p in P.corners(*c))
        for i in range(n):
            q = P.pairs(x[i])
            ok["seq"] = ok["seq"] and flips([q[(i + 1) % n][(i + 1 + s) % n] * (-1 if i + 1 + s >= n > i + 1 else 1) for s in range(1, n - 2)]) == 0
        for y in pts:
            plus = [True, True] + [dist(y, P.star[0, m]) > 0 for m in range(2, n - 1)] + [True]
            # Kermit (1, i, j): l*_1m positive for m <= i and m > j, negative for i < m <= j (labels 1, ..., n)
            kermits = sum(all(plus[m - 1] == (m <= i or m > j) for m in range(2, n + 1)) for i, j in combinations(range(2, n), 2))
            ok["kermit"] = ok["kermit"] and kermits == 1
        for c in P.chords:
            a, b, d, e = P.corners(*c)
            total = [q - p + s - r for p, q, r, s in zip(a, b, d, e)]
            ok["S"] = ok["S"] and close(S(a, b, d, e) + 1, dot(total, total) + 1)
    P = DATA[n][0]
    y, p, q = anywhere(), anywhere(), anywhere()
    full = lambda x: sum(corner_box(P, i, y, x) for i in range(n)) + sum(chiral(P, c, y, x) for c in P.chords)
    ok["cb"] = ok["cb"] and close(one_loop(y, P.x), full(p), 1e-5) and close(full(p), full(q), 1e-5)
check("sampled polygons are null; the points l*_ij and their partners lie on four null-cones; (x_i - l*_jk)^2 >= 0 (n <= %d)" % NMAX, ok["null"])
check("the sequences <i+1 j> (x_i - l*_i+1,j)^2 have no sign flips for k = 2", ok["seq"])
check("every point of the one-loop fiber satisfies the signs K^+_1ij, K^-_1ij of exactly one Kermit cell (sample)", ok["kermit"])
check("S = (x_i - x_j+1)^2 + (x_i+1 - x_j)^2 - (x_i - x_j)^2 - (x_i+1 - x_j+1)^2 is (p_i + p_j)^2", ok["S"])
check("one loop: the chiral box expansion does not depend on the point * and equals the sum over the vertices", ok["cb"])
ok4 = all(dist(y, P.star[c]) < 0 for P, pts in FIBER[4] for y in pts for c in P.chords)
check("n = 4: all points of the one-loop fiber are negatively separated from l*_13 and l*_24 (sample)", ok4)
five |= {tuple(dist(y, P.star[c]) > 0 for c in P.chords) for P, pts in FIBER[5] for y in pts}
size = {q: sum(sum(s) == q for s in five) for q in range(6)}
check("n = 5: 11 sign patterns: five with two positive distances, five with one and one with none (sample)", size == {0: 1, 1: 5, 2: 5, 3: 0, 4: 0, 5: 0})

section("2. Two loops")


def negative_part(P, c, y):
    """the printed form of the region (y - l*_ij)^2 < 0"""
    return one_loop(y, P.x) - positive_part(P, c, y)


ok_sum = ok_pos = ok_neg = ok_region = True
count = [0, 0]
for n in SIZES:
    for P, pts in FIBER[n][:6]:
        inner = P.points(12)
        for y1 in pts[:4]:
            plus = lambda y: sum(corner_box(P, i, y, y1) for i in range(n)) + sum(chiral(P, c, y, y1) for c in P.chords if dist(y1, P.star[c]) > 0)
            minus = lambda y: sum(chiral(P, c, y, y1) for c in P.chords if dist(y1, P.star[c]) < 0)
            y = anywhere()
            ok_sum = ok_sum and close(plus(y) + minus(y), one_loop(y, P.x), 1e-5)
            A = [plus(y) for y in inner if dist(y, y1) > 1e-6]
            B = [minus(y) for y in inner if dist(y, y1) < -1e-6]
            count[0] += len(A)
            count[1] += len(B)
            ok_pos = ok_pos and len({v > 0 for v in A}) <= 1
            ok_neg = ok_neg and len({v > 0 for v in B}) <= 1
        for c in P.chords[:4]:
            A = [positive_part(P, c, y) for y in inner if dist(y, P.star[c]) > 1e-6]
            B = [negative_part(P, c, y) for y in inner if dist(y, P.star[c]) < -1e-6]
            ok_region = ok_region and len({v > 0 for v in A}) <= 1 and len({v > 0 for v in B}) <= 1
check("the positive and the negative two-loop fiber add up to the one-loop form in y_2", ok_sum)
check("the form of the positive fiber (green vertices) has a fixed sign inside it, and so has the negative one (red vertices)\n"
      "        (sample: %d and %d points)" % tuple(count), ok_pos and ok_neg)
check("the same for the regions with (y - l*_ij)^2 > 0 or < 0", ok_region)

section("3. Splitting the chiral boxes")


def crossing(a, b):
    return len(set(a) | set(b)) == 4 and (a[0] < b[0] < a[1]) != (a[0] < b[1] < a[1])


def split(P, first, second, y, s, sign):
    """chiral box of the chord `first`, with y_a = s and y_b = y: its part with (y - l*_second)^2 of the given sign"""
    n, x, l, top = P.n, P.x, P.star[second], dist(s, P.star[first])
    if first == second:
        i, j = first
        t = lambda a, b: 4 * dist(a, b) * top / (dist(y, a) * dist(y, l) * dist(y, b) * dist(y, s))
        if sign > 0:
            return t(x[i], x[(j + 1) % n]) + t(x[i + 1], x[j])
        return -t(x[i], x[j]) - t(x[i + 1], x[(j + 1) % n])
    common = set(first) & set(second)
    if not common:
        return chiral(P, first, y, s) if crossing(first, second) == (sign < 0) else 0.0
    j = common.pop()
    i, k = sum(first) - j, sum(second) - j
    jki = (k - j) % n < (i - j) % n                      # cyclic order j, k, i
    if jki == (sign > 0):
        p = [x[i], x[(i + 1) % n], x[j], l]
    else:
        p = [x[i], x[(i + 1) % n], l, x[(j + 1) % n]]
    q = quad(*p)[1 if sign > 0 else 0]                   # q^- for the positive part, q^+ for the negative one
    return 4 * S(*p) * dist(y, q) * top / math.prod(dist(y, u) for u in p + [s])


def split_corner(P, i, second, y, s, sign):
    """the same for the box at the corner x_i; this case is not printed in the paper"""
    n, x, l = P.n, P.x, P.star[second]
    if i not in {second[0], second[1], second[0] + 1, (second[1] + 1) % n}:
        return corner_box(P, i, y, s) if sign > 0 else 0.0
    a = l if i in (second[0] + 1, (second[1] + 1) % n) else x[i - 1]
    c = l if i in second else x[(i + 1) % n]
    part = 4 * dist(a, c) * dist(x[i], s) / math.prod(dist(y, u) for u in (a, x[i], c, s))
    return part if sign > 0 else corner_box(P, i, y, s) - part


kinds = {"crossing": True, "non-crossing": True, "common end, order jki": True, "common end, order jik": True, "equal": True}
used = {q: 0 for q in kinds}
ok_plus = ok_minus = ok_fiber = True
for n in SIZES:
    for P in DATA[n][:3]:
        y, s = anywhere(), anywhere()
        for a in P.chords:
            for b in P.chords:
                common = set(a) & set(b)
                if a == b:
                    q = "equal"
                elif not common:
                    q = "crossing" if crossing(a, b) else "non-crossing"
                else:
                    j = min(common)
                    q = "common end, order " + ("jki" if (sum(b) - 2 * j) % n < (sum(a) - 2 * j) % n else "jik")
                used[q] += 1
                kinds[q] = kinds[q] and close(split(P, a, b, y, s, 1) + split(P, a, b, y, s, -1), chiral(P, a, y, s), 1e-4)
        for b in P.chords:
            up, down = ([split(P, a, b, y, s, v) for a in P.chords] + [split_corner(P, i, b, y, s, v) for i in range(n)] for v in (1, -1))
            size = max(map(abs, up + down))              # for n = 4 the positive region is empty and its form vanishes
            ok_plus = ok_plus and abs(sum(up) - positive_part(P, b, y)) < 1e-5 * size
            ok_minus = ok_minus and abs(sum(down) - negative_part(P, b, y)) < 1e-5 * size
for q in kinds:
    check("the two parts add up to the chiral box: %s (%d cases)" % (q, used[q]), kinds[q])
check("all positive parts, with those of the corner boxes, add up to the form of (y - l*_ij)^2 > 0 for any point *; the negative\n"
      "        parts to the form of (y - l*_ij)^2 < 0", ok_plus and ok_minus)
count = 0
for n in SIZES:
    for P, pts in FIBER[n][:6]:
        inner = P.points(16)
        for y1 in pts[:4]:
            for b in P.chords[:5]:
                for u, v in product((1, -1), repeat=2):
                    where = [y for y in inner if u * dist(y, y1) > 1e-5 and v * dist(y, P.star[b]) > 1e-5]
                    form = lambda y: sum(split(P, a, b, y, y1, v) for a in P.chords if u * dist(y1, P.star[a]) > 0) + (
                        sum(split_corner(P, i, b, y, y1, v) for i in range(n)) if u > 0 else 0.0)
                    count += len(where)
                    ok_fiber = ok_fiber and len({form(y) > 0 for y in where}) <= 1
check("the forms of the four regions with fixed signs of (y_2 - y_1)^2 and (y_2 - l*_ij)^2 have a fixed sign inside them\n"
      "        (sample of %d points)" % count, ok_fiber)

section("4. Ladders")


def vertices(P, sign):
    """V^- : the l*_ij;  V^+ : the l*_ij and the corners x_i"""
    return P.chords + (list(range(P.n)) if sign > 0 else [])


def start(P, v, y, sign):
    if isinstance(v, int):                               # (y - x_i)^2 > 0 holds everywhere; occurs for sign > 0 only
        return one_loop(y, P.x)
    return positive_part(P, v, y) if sign > 0 else negative_part(P, v, y)


def whole(P, v, y, s):
    return corner_box(P, v, y, s) if isinstance(v, int) else chiral(P, v, y, s)


def part(P, v, w, y, s, sign):
    """the box of the vertex v, restricted by the sign of (y - w)^2"""
    if isinstance(w, int):
        return whole(P, v, y, s)
    return split_corner(P, v, w, y, s, sign) if isinstance(v, int) else split(P, v, w, y, s, sign)


def ladder(P, ys, links):
    """main formula: links[a] is the sign of (y_a+1 - y_a)^2"""
    V = vertices(P, links[0])
    row = [start(P, v, ys[0], links[0]) for v in V]
    for a in range(1, len(links)):
        W = vertices(P, links[a])
        row = [sum(r * part(P, v, w, ys[a], ys[a - 1], links[a]) for r, v in zip(row, V)) for w in W]
        V = W
    return sum(r * whole(P, v, ys[-1], ys[-2]) for r, v in zip(row, V))


def chain(P, number):
    ys = []
    for _ in range(number):
        ys.append(generic(P, ys))
    return ys


ok_neg = ok_mixed = ok_all = ok_not = True
for n in SIZES:
    for links in ((-1,), (-1, -1), (-1, -1, -1), (-1, -1, -1, -1)):
        P = sample(n, 0.3)
        ys = chain(P, len(links) + 1)
        ok_neg = ok_neg and close(ladder(P, ys, links), ladder(P, ys[::-1], links), 1e-3)
    for links in ((1,), (1, 1), (1, -1), (1, -1, -1), (1, -1, 1), (-1, 1, 1)):
        P = sample(n, 0.3)
        ys = chain(P, len(links) + 1)
        ok_mixed = ok_mixed and close(ladder(P, ys, links), ladder(P, ys[::-1], links[::-1]), 1e-3)
    P = sample(n, 0.3)
    ys = chain(P, 3)
    ok_all = ok_all and close(sum(ladder(P, ys, s) for s in product((1, -1), repeat=2)), math.prod(one_loop(y, P.x) for y in ys), 1e-3)
    if n > 4:
        keep = split
        split = lambda P, a, b, y, s, sign: keep(P, a, b, y, s, -sign) if len(set(a) & set(b)) == 1 else keep(P, a, b, y, s, sign)
        v = ladder(P, ys, (-1, -1)), ladder(P, ys[::-1], (-1, -1))
        ok_not = ok_not and not close(*v, 1e-3)
        split = keep
check("main formula: negative ladders with 2, 3, 4 and 5 loops do not change if the loops are read backwards (n <= %d)" % NMAX, ok_neg)
check("this fails if the two parts of the boxes with a common end are exchanged", ok_not)
check("the same for ladders with positive and mixed links, with the corner terms found here", ok_mixed)
check("the four ladders with three loops add up to the product of three one-loop forms", ok_all)
ok = True
for _ in range(4):
    P = sample(4, 0.3)
    ys = chain(P, 5)
    v = one_loop(ys[0], P.x) * math.prod(sum(chiral(P, c, b, a) for c in P.chords) for a, b in zip(ys, ys[1:]))
    ok = ok and close(v, ladder(P, ys, (-1,) * 4), 1e-4)
    a, b = ys[:2]
    two = one_loop(a, P.x) * sum(chiral(P, c, b, a) for c in P.chords)
    x = P.x
    s, t = dist(x[0], x[2]), dist(x[1], x[3])
    boxes = s * (dist(a, x[1]) * dist(b, x[3]) + dist(a, x[3]) * dist(b, x[1])) + t * (dist(a, x[0]) * dist(b, x[2]) + dist(a, x[2]) * dist(b, x[0]))
    known = 16 * s * t * (s * t * dist(a, b) - boxes) / (math.prod(dist(a, p) * dist(b, p) for p in x) * dist(a, b))
    ok = ok and close(two, known, 1e-5)
check("n = 4: the ladder is a one-loop form times one sum of two chiral pentagons for each link; with two loops it is the product of\n"
      "        two boxes minus the double boxes of the known two-loop amplitude", ok)


def alternative(P, ys, links, a):
    """expansion from both ends, meeting at y_a (0 < a < number of loops - 1), for negative links"""
    V = P.chords

    def side(seq):
        # seq runs from the middle to one end: coefficients of the vertex attached to the middle point
        row = [whole(P, v, seq[-1], seq[-2]) for v in V]
        for q in range(len(seq) - 2, 0, -1):
            row = [sum(part(P, v, w, seq[q], seq[q - 1], -1) * r for w, r in zip(V, row)) for v in V]
        return row
    left, right = side(ys[a::-1]), side(ys[a:])
    total = 0.0
    for u, l in zip(V, left):
        for v, r in zip(V, right):
            total += l * r * middle(P, u, v, ys[a])
    return total


def middle(P, u, v, y):
    """the printed form of the region with (y - l*_u)^2 < 0 and (y - l*_v)^2 < 0: chords that cross u"""
    return sum(split(P, w, v, y, P.star[u], -1) for w in P.chords if crossing(w, u))


ok = ok_mid = ok_two = True
for n in SIZES:
    P = sample(n, 0.3)
    ys = chain(P, 4)
    ok = ok and all(close(alternative(P, ys, (-1,) * 3, a), ladder(P, ys, (-1,) * 3), 1e-3) for a in (1, 2))
    for P, pts in FIBER[n][:5]:
        y, inner = anywhere(), P.points(20)
        for u in P.chords:
            ok_two = ok_two and close(middle(P, u, u, y), negative_part(P, u, y), 1e-4)
            for v in P.chords:
                ok_mid = ok_mid and close(middle(P, u, v, y), middle(P, v, u, y), 1e-4)
                there = [q for q in inner if dist(q, P.star[u]) < -1e-5 and dist(q, P.star[v]) < -1e-5]
                ok_mid = ok_mid and len({middle(P, u, v, q) > 0 for q in there}) <= 1
check("the factor at the middle point, the sum over the chords that cross kl, is symmetric in kl and ij and has a fixed sign in its\n"
      "        region (sample); for ij = kl it is the form of (y - l*_ij)^2 < 0", ok_mid and ok_two)
check("alternative expansion from both ends, meeting at y_2 or y_3 of four loops, gives the same form (n <= %d)" % NMAX, ok)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
