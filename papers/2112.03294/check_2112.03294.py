#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2112.03294
T. Lukowski, R. Moerman, J. Stalknecht, "On the geometry of the orthogonal momentum
amplituhedron"

Run:   python check_2112.03294.py [k]
k   the largest k for which the boundaries are derived from the definition: 4 or 5 (default 5)

Only the standard library is needed (Python 3.8 or newer).  Orthitroid cells are labelled by
permutations of 1, ..., 2k that are products of k disjoint two-cycles (pairs).  Dimensions are
ranks of exact Jacobians modulo the prime 2^61-1; positivity is tested with fractions.
"""
import random
import sys
import time
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations
from math import comb

T0 = time.time()
passed = failed = 0
P = (1 << 61) - 1
RND = random.Random(2112)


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
        return 5
    if len(sys.argv) == 2 and sys.argv[1] in ("4", "5"):
        return int(sys.argv[1])
    print("usage: python check_2112.03294.py [k]   with k = 4 or 5")
    sys.exit(2)


KMAX = argument()


def inv(a):
    return pow(a % P, P - 2, P)


def rank(M):
    M, r = [[x % P for x in row] for row in M], 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        iv = inv(M[r][c])
        for i in range(r + 1, len(M)):
            f = M[i][c] * iv % P
            if f:
                M[i] = [(x - f * y) % P for x, y in zip(M[i], M[r])]
        r += 1
    return r


def det(M):
    """Exact determinant for fractions or integers."""
    M, d = [list(map(Fr, r)) for r in M], Fr(1)
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


# ---------------------------------------------------------------- orthitroid cells
def matchings(points):
    if not points:
        return [()]
    a, rest = points[0], points[1:]
    return [((a, b),) + m for i, b in enumerate(rest) for m in matchings(rest[:i] + rest[i + 1:])]


def normal(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))


def crosses(p, q):
    return p[0] < q[0] < p[1] < q[1] or q[0] < p[0] < q[1] < p[1]


@lru_cache(None)
def crossings(m):
    return sum(crosses(p, q) for p, q in combinations(m, 2))


@lru_cache(None)
def boundary(m):
    """Open one crossing in both ways; keep the results with exactly one crossing less."""
    out = set()
    for p, q in combinations(m, 2):
        if crosses(p, q):
            a, b, c, d = sorted(p + q)
            rest = [r for r in m if r not in (p, q)]
            for new in ([(a, b), (c, d)], [(a, d), (b, c)]):
                x = normal(rest + new)
                if crossings(x) == crossings(m) - 1:
                    out.add(x)
    return frozenset(out)


CELLS = {k: matchings(tuple(range(1, 2 * k + 1))) for k in range(1, KMAX + 1)}
ABOVE = {}
for k in CELLS:
    for m in CELLS[k]:
        ABOVE.setdefault(m, set())
        for x in boundary(m):
            ABOVE.setdefault(x, set()).add(m)


def swap(m, i, j):
    """The product (i j) o m, conjugated: exchange the ends i and j."""
    f = {i: j, j: i}
    return normal([(f.get(a, a), f.get(b, b)) for a, b in m])


def pivots(m):
    return tuple(a for a, b in m)


def zero_cell(m):
    """The matching without crossings that has the same pivots."""
    stack, out, first = [], [], set(pivots(m))
    for i in range(1, 2 * len(m) + 1):
        if i in first:
            stack.append(i)
        else:
            out.append((stack.pop(), i))
    return normal(out)


@lru_cache(None)
def bridges(m):
    """tau_1, ..., tau_d: exchanges of sinks j1, j2 with j1 + j2 odd such that the line j1-j2
    crosses no line of the cell that is built."""
    if not crossings(m):
        return ()
    sinks = [b for a, b in m]
    for i, j in combinations(sorted(sinks), 2):
        if (i + j) % 2:
            x = swap(m, i, j)
            if x in boundary(m) and pivots(x) == pivots(m) and not any(crosses((i, j), p) for p in m if i not in p and j not in p):
                return bridges(x) + ((i, j),)
    return None


def cell_matrix(m, hyperbolic):
    """C(sigma) = C(sigma_0) R(tau_1) ... R(tau_d).  hyperbolic: list of (cosh, sinh)."""
    n = 2 * len(m)
    C = [[0] * n for _ in m]
    for r, (i, j) in enumerate(zero_cell(m)):
        C[r][i - 1], C[r][j - 1] = 1, (-1) ** ((j - i - 1) // 2)
    for (i, j), (c, s) in zip(bridges(m), hyperbolic):
        s *= (-1) ** ((j - i - 1) // 2)
        for row in C:
            row[i - 1], row[j - 1] = c * row[i - 1] + s * row[j - 1], s * row[i - 1] + c * row[j - 1]
    return C


def random_angles(d):
    out = []
    for _ in range(d):
        t = Fr(RND.randrange(1, 9), 9)            # t = tanh(theta/2)
        out.append(((1 + t * t) / (1 - t * t), 2 * t / (1 - t * t)))
    return out


def tangent(m):
    """A random point of the cell modulo P and its derivatives with respect to theta."""
    n, c = 2 * len(m), []
    for _ in bridges(m):
        t = RND.randrange(2, P)
        c.append(((1 + t * t) * inv(1 - t * t) % P, 2 * t * inv(1 - t * t) % P))
    C = [[0] * n for _ in m]
    for r, (i, j) in enumerate(zero_cell(m)):
        C[r][i - 1], C[r][j - 1] = 1, (-1) ** ((j - i - 1) // 2)
    dC = []
    for (i, j), (ch, sh) in zip(bridges(m), c):
        s = (-1) ** ((j - i - 1) // 2)

        def rotate(M, x, y):
            return [[(x * r[i - 1] + s * y * r[j - 1]) % P if q == i - 1 else
                     (s * y * r[i - 1] + x * r[j - 1]) % P if q == j - 1 else r[q] for q in range(n)] for r in M]
        new = [[[v if q in (i - 1, j - 1) else 0 for q, v in enumerate(r)] for r in rotate(C, sh, ch)]]
        dC = [rotate(M, ch, sh) for M in dC] + new
        C = rotate(C, ch, sh)
    return C, dC


section("1. The positive orthogonal Grassmannian")
check("numbers of cells (2k-1)!! = 1, 3, 15, 105, ... and top cell (1,k+1)(2,k+2)...(k,2k) of dimension k(k-1)/2",
      [len(CELLS[k]) for k in CELLS] == [1, 3, 15, 105, 945][:KMAX]
      and all([m for m in CELLS[k] if crossings(m) == k * (k - 1) // 2] == [tuple((i, k + i) for i in range(1, k + 1))] for k in CELLS))
EX = ((1, 3), (2, 7), (4, 6), (5, 8))
B_PRINTED = [((1, 2), (3, 7), (4, 6), (5, 8)), ((1, 3), (2, 5), (4, 6), (7, 8)), ((1, 3), (2, 7), (4, 5), (6, 8)),
             ((1, 7), (2, 3), (4, 6), (5, 8)), ((1, 3), (2, 8), (4, 6), (5, 7)), ((1, 3), (2, 7), (4, 8), (5, 6))]
UP_PRINTED = [((1, 4), (2, 7), (3, 6), (5, 8)), ((1, 5), (2, 7), (3, 8), (4, 6)), ((1, 3), (2, 6), (4, 7), (5, 8))]
check("example (1 3)(2 7)(4 6)(5 8) of the appendix: dimension 3 and the six printed boundaries",
      crossings(EX) == 3 and set(boundary(EX)) == set(B_PRINTED))
check("... and the three printed cells that have it as a boundary", ABOVE[EX] == set(UP_PRINTED))
check("every cell can be built with bridges on sinks, j1 + j2 odd, that cross no other line (k <= %d)" % KMAX,
      all(bridges(m) is not None and len(bridges(m)) == crossings(m) for k in CELLS for m in CELLS[k]))
FIG = ((1, 3), (2, 6), (4, 8), (5, 7))
check("the example of the construction: (1 3)(2 6)(4 8)(5 7) from (1 8)(2 3)(4 7)(5 6) by (3 8), (7 8), (6 7)",
      zero_cell(FIG) == ((1, 8), (2, 3), (4, 7), (5, 6)) and swap(swap(swap(zero_cell(FIG), 3, 8), 7, 8), 6, 7) == FIG)
ok_o = ok_p = ok_d = ok_b = True
for k in CELLS:
    eta = [(-1) ** (i + 1) for i in range(2 * k)]
    patterns = {}
    for m in CELLS[k]:
        C = cell_matrix(m, random_angles(crossings(m)))
        ok_o = ok_o and all(sum(x * y * e for x, y, e in zip(a, b, eta)) == 0 for a in C for b in C)
        if k <= 4:
            minors = {I: det([[r[i] for i in I] for r in C]) for I in combinations(range(2 * k), k)}
            ok_p = ok_p and all(v >= 0 for v in minors.values())
            patterns[m] = frozenset(I for I, v in minors.items() if v)
        C, dC = tangent(m)
        if dC:              # variations of the k-plane: rows of dC modulo the rows of C
            # C eta C^T = 0, so C eta annihilates C: a projection onto the quotient
            ok_d = ok_d and rank(
                [[sum(M[a][q] * eta[q] * C[b][q] for q in range(2 * k)) for a in range(k) for b in range(k)] for M in dC]) == crossings(m)
    if k <= 4:
        ok_b = ok_b and len(set(patterns.values())) == len(patterns) and all(patterns[x] < patterns[m] for m in CELLS[k] for x in boundary(m))
check("the matrices C(sigma) satisfy C eta C^T = 0 (k <= %d)" % KMAX, ok_o)
check("they are positive for theta_i > 0: all minors are >= 0 (k <= 4)", ok_p)
check("the dimension of every cell is its number of crossings (k <= %d)" % KMAX, ok_d)
check("different cells have different non-vanishing minors, and boundaries have fewer of them (k <= 4)", ok_b)
s, c = {}, {}
for i, (x, y) in enumerate(random_angles(3), 1):
    c[i], s[i] = x, y
PRINTED = [[1, 0, -s[3], 0, 0, 0, -c[3] * s[1], -c[1] * c[3]], [0, 1, c[3], 0, 0, 0, s[1] * s[3], c[1] * s[3]],
           [0, 0, 0, 1, 0, -s[2], -c[1] * c[2], -c[2] * s[1]], [0, 0, 0, 0, 1, c[2], c[1] * s[2], s[1] * s[2]]]
own = {frozenset(I) for I in combinations(range(8), 4) if det([[r[i] for i in I] for r in cell_matrix(EX, random_angles(3))])}
pm = {frozenset(I): det([[r[i] for i in I] for r in PRINTED]) for I in combinations(range(8), 4)}
check("the printed matrix for (1 3)(2 7)(4 6)(5 8) is orthogonal and positive, and lies in this cell",
      all(sum((-1) ** q * a[q] * b[q] for q in range(8)) == 0 for a in PRINTED for b in PRINTED)
      and min(pm.values()) >= 0 and {I for I, v in pm.items() if v} == own)

section("2. Boundaries of O_k from the definition")


def moment_curve(k, field=None):
    x = sorted(RND.sample(range(1, 200), 2 * k)) if field else [RND.randrange(1, P) for _ in range(2 * k)]
    return [[Fr(a, 40) ** e if field else pow(a, e, P) for e in range(k + 2)] for a in x]


def spinors(C, L, k):
    """The two rows (Y-perp Lambda^T)_i for Y = C Lambda, modulo P.  Their minors are <Y i j>."""
    Y = [[sum(C[a][i] * L[i][A] for i in range(2 * k)) % P for A in range(k + 2)] for a in range(k)]
    return [[sum(v[A] * L[i][A] for A in range(k + 2)) % P for i in range(2 * k)] for v in kernel(Y, k + 2)]


def kernel(M, n):
    A, piv = [r[:] for r in M], []
    for c in range(n):
        r = len(piv)
        p = next((i for i in range(r, len(A)) if A[i][c] % P), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        iv = inv(A[r][c])
        A[r] = [x * iv % P for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % P for x, y in zip(A[i], A[r])]
        piv.append(c)
    out = []
    for free in (c for c in range(n) if c not in piv):
        v = [0] * n
        v[free] = 1
        for i, c in enumerate(piv):
            v[c] = -A[i][free] % P
        out.append(v)
    return out


LAMBDA = {k: moment_curve(k) for k in range(2, KMAX + 1)}


def image_data(m):
    """Dimension of the image of the cell in G(k,k+2), a test of momentum conservation, and
    the planar Mandelstam variables that vanish on the image."""
    k = len(m)
    L = LAMBDA[k]
    C, dC = tangent(m)
    z = spinors(C, L, k)                  # z[a][i] = (Y-perp Lambda^T)
    # a variation of Y changes the plane by dC . Lambda . Y-perp
    J = [[sum(M[a][i] * z[b][i] for i in range(2 * k)) % P for a in range(k) for b in range(2)] for M in dC]
    d = rank(J) if J else 0
    momentum = all(sum((-1) ** i * z[a][i] * z[b][i] for i in range(2 * k)) % P == 0 for a in range(2) for b in range(2))
    zero = set()
    for p in range(2, 2 * k - 1):
        for i in range(2 * k):
            legs = [(i + q) % (2 * k) for q in range(p)]
            S = sum((-1) ** (u + v + 1) * (z[0][u] * z[1][v] - z[0][v] * z[1][u]) ** 2 for u, v in combinations(legs, 2))
            if S % P == 0:
                zero.add(frozenset(legs))
    return d, momentum, zero


DATA = {k: {m: image_data(m) for m in CELLS[k]} for k in range(2, KMAX + 1)}
check("momentum conservation holds on every cell (k <= %d)" % KMAX, all(v[1] for d in DATA.values() for v in d.values()))
check("O_k has dimension 2k-3", all(DATA[k][tuple((i, k + i) for i in range(1, k + 1))][0] == 2 * k - 3 for k in DATA))
check("k = 3: the map is injective on tangent spaces of all cells; O_3 is OG_+(3)", all(v[0] == crossings(m) for m, v in DATA[3].items()))


@lru_cache(None)
def closure(m):
    out = {m}
    for x in boundary(m):
        out |= closure(x)
    return frozenset(out)


def maximal(k, m):
    """Is the image of every cell just above larger?"""
    return all(DATA[k][x][0] > DATA[k][m][0] for x in ABOVE[m])


def facets(k, m):
    """Codimension-one boundaries of the image of a cell: maximal cells whose dimension is
    smaller by one and on which another planar Mandelstam variable vanishes.  Without the last
    condition there are also walls between the images of different cells."""
    return [x for x in closure(m) if DATA[k][x][0] == DATA[k][m][0] - 1 and DATA[k][x][2] > DATA[k][m][2] and maximal(k, x)]


BOUND, FIRST = {}, {}
for k in DATA:
    top = tuple((i, k + i) for i in range(1, k + 1))
    BOUND[k], todo = {top}, [top]
    while todo:
        m = todo.pop()
        new = facets(k, m)
        if m == top:
            FIRST[k] = new
        todo += [x for x in new if x not in BOUND[k]]
        BOUND[k].update(new)
check("facets for k > 2: one for each planar Mandelstam variable with an odd number of particles, k(k-2) in total",
      all(len(FIRST[k]) == k * (k - 2) == len({min(s, frozenset(range(2 * k)) - s, key=sorted) for m in FIRST[k] for s in DATA[k][m][2]})
          and all(len(s) % 2 for m in FIRST[k] for s in DATA[k][m][2]) for k in DATA if k > 2))


# ---------------------------------------------------------------- orthogonal Grassmannian forests
# A tree with 2m legs is dual to a dissection of a 2m-gon into polygons with an even number of
# sides.  A forest is a non-crossing partition of the legs with a tree for every block.
@lru_cache(None)
def even_dissections(n):
    """Sets of diagonals (i,j), 0 <= i < j < n, that cut the n-gon into even polygons."""
    out = []
    diagonals = [(i, j) for i in range(n) for j in range(i + 3, n, 2) if (i, j) != (0, n - 1)]

    def extend(q, chosen):
        out.append(tuple(chosen))
        for r in range(q, len(diagonals)):
            a, b = diagonals[r]
            if not any(a < c < b < d or c < a < d < b for c, d in chosen):
                extend(r + 1, chosen + [diagonals[r]])
    extend(0, [])
    return out


@lru_cache(None)
def noncrossing(points):
    """Non-crossing partitions into blocks of even size."""
    if not points:
        return [()]
    out = []

    def extend(block, gaps, rest):
        if len(block) % 2 == 0:
            for inner in product_of([noncrossing(g) for g in gaps] + [noncrossing(rest)]):
                out.append((block,) + inner)
        for i in range(0, len(rest), 2):
            extend(block + (rest[i],), gaps + [rest[:i]], rest[i + 1:])
    extend((points[0],), [], points[1:])
    return out


def product_of(lists):
    out = [()]
    for part in lists:
        out = [a + b for a in out for b in part]
    return out


def polygons(n, diagonals):
    out = [tuple(range(n))]
    for a, b in diagonals:
        q = next(p for p in out if a in p and b in p)
        out.remove(q)
        i, j = sorted((q.index(a), q.index(b)))
        out += [q[i:j + 1], q[j:] + q[:i + 1]]
    return out


@lru_cache(None)
def tree_data(n, diagonals):
    """Strand permutation (rules of the road) and dimension sum (deg v - 3) of a tree."""
    if n == 2:
        return ((0, 1),), 0
    sides = {}
    for p in polygons(n, diagonals):
        ring = [(p[i], p[(i + 1) % len(p)]) for i in range(len(p))]
        for i, s in enumerate(ring):
            sides[s] = ring[(i + len(ring) // 2) % len(ring)]       # the opposite edge
    pairs = set()
    for i in range(n):
        s = sides[i, (i + 1) % n]
        while (s[0] + 1) % n != s[1]:
            s = sides[s[1], s[0]]
        pairs.add((min(i, s[0]), max(i, s[0])))
    return tuple(sorted(pairs)), sum(len(p) - 3 for p in polygons(n, diagonals))


def forests(k):
    """{strand permutation: (dimension, forest)} for all OG forests, and their number."""
    out, number = {}, 0
    trees = {}
    for part in noncrossing(tuple(range(1, 2 * k + 1))):
        options = []
        for block in part:
            if len(block) not in trees:
                trees[len(block)] = [(d, *tree_data(len(block), d)) for d in even_dissections(len(block))] if len(block) > 2 \
                    else [((), ((0, 1),), 0)]
            options.append([((tuple((block[a], block[b]) for a, b in pairs), dim, (block, d)),) for d, pairs, dim in trees[len(block)]])
        for choice in product_of(options):
            number += 1
            out[normal(p for c in choice for p in c[0])] = (sum(c[1] for c in choice), tuple(c[2] for c in choice))
    return out, number


FOREST = {k: forests(k) for k in range(2, 7)}
check("the forests have different strand permutations (k <= 6)", all(len(f) == n for f, n in FOREST.values()))
check("the boundaries of O_k are exactly the cells of the OG forests, for k = 2, ..., %d" % KMAX,
      all(BOUND[k] == set(FOREST[k][0]) for k in BOUND))
check("their dimensions are the sums of deg(v) - 3 over the vertices", all(DATA[k][m][0] == FOREST[k][0][m][0] for k in BOUND for m in BOUND[k]))
FIG5 = ((1, 6), (2, 9), (3, 10), (4, 7), (5, 8))
check("(1 6)(2 9)(3 10)(4 7)(5 8) is the strand permutation of a forest of type 5",
      FIG5 in FOREST[5][0])
check("example of the appendix: (1 3)(2 7)(4 6)(5 8) has dimension 3, and two of the three cells above it are boundaries, as printed",
      FOREST[4][0][EX][0] == 3 and {m for m in FOREST[4][0] if EX in closure(m) and FOREST[4][0][m][0] == 4}
      == {((1, 3), (2, 6), (4, 7), (5, 8)), ((1, 5), (2, 7), (3, 8), (4, 6))})


def f_vector(dims):
    out = {}
    for d in dims:
        out[d] = out.get(d, 0) + 1
    return tuple(out.get(d, 0) for d in range(max(out), -1, -1))


def orbits(k):
    """Sizes of the orbits of the forests under cyclic relabelling, for every dimension."""
    left, out = set(FOREST[k][0]), {}
    while left:
        m = left.pop()
        orbit, x = {m}, m
        for _ in range(2 * k - 1):
            x = normal([(a % (2 * k) + 1, b % (2 * k) + 1) for a, b in x])
            orbit.add(x)
        left -= orbit
        out.setdefault(FOREST[k][0][m][0], []).append(len(orbit))
    return {d: sorted(v) for d, v in out.items()}


check("the table for O_4: 4+8+2, 8+4+8+8, 4+8+8+8, 4+8+8, 8 and 1 forests of dimension 0, ..., 5",
      orbits(4) == {0: [2, 4, 8], 1: [4, 8, 8, 8], 2: [4, 8, 8, 8], 3: [4, 8, 8], 4: [8], 5: [1]})
ok = True
for k in range(2, KMAX + 1):
    f = FOREST[k][0]
    ok = ok and all(sum((-1) ** f[x][0] for x in closure(m) if x in f) == 1 for m in f)
check("the closure of every boundary has Euler characteristic 1 (k <= %d)" % KMAX, ok)

section("3. Generating functions")
# Series in x are lists of polynomials in q, which are dictionaries {power: coefficient}.
ORDER = 24


def pmul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] = out.get(i + j, 0) + x * y
    return {i: x for i, x in out.items() if x}


def padd(a, b, s=1):
    out = dict(a)
    for i, x in b.items():
        out[i] = out.get(i, 0) + s * x
    return {i: x for i, x in out.items() if x}


def smul(A, B):
    out = [{} for _ in range(ORDER + 1)]
    for i, a in enumerate(A):
        if a:
            for j in range(ORDER + 1 - i):
                if B[j]:
                    out[i + j] = padd(out[i + j], pmul(a, B[j]))
    return out


def compose(coefficients, Z):
    """sum_i coefficients[i] Z^i for a series Z without constant term (Horner)."""
    out = [{} for _ in range(ORDER + 1)]
    for c in reversed(coefficients):
        out = smul(out, Z)
        out[0] = padd(out[0], c)
    return out


TREE = [{} for _ in range(ORDER + 1)]
TREE[2] = {0: 1}
for a in range(1, ORDER // 2):
    TREE[2 * a + 2] = {}
    for l in range(1, a + 1):
        TREE[2 * a + 2] = padd(TREE[2 * a + 2], {2 * a - l: Fr(comb(a, l) * comb(2 * a + l, 2 * a + 1), a)})
W = TREE[1:] + [{}]                                      # G_tree / x: the compositional inverse
F_over_x = [{}] + [{i - 2: 1} if i >= 3 and i % 2 else {} for i in range(1, ORDER + 1)]
line = padd({}, {0: 1})
back = compose([padd(line if i == 1 else {}, F_over_x[i], -1) for i in range(ORDER + 1)], W)
check("the explicit G_tree is x times the inverse of x - F(x,q)/x, F = x^4 q/(1-x^2 q^2) (to order x^%d)" % (ORDER - 1),
      all(back[i] == ({0: 1} if i == 1 else {}) for i in range(ORDER)))
check("its coefficients count the trees by number of legs and dimension (k <= 6)",
      all(TREE[2 * k] == {d: sum(tree_data(2 * k, t)[1] == d for t in even_dissections(2 * k)) for d in
                          {tree_data(2 * k, t)[1] for t in even_dissections(2 * k)}} for k in range(2, 7)))
one_plus = [padd({0: 1} if i == 0 else {}, TREE[i]) for i in range(ORDER + 1)]


def forest_coefficient(n):
    """[x^n] G_forest = [x^n] (1 + G_tree)^(n+1) / (n+1)"""
    power, base, e = [{0: 1}] + [{} for _ in range(ORDER)], one_plus, n + 1
    while e:
        if e & 1:
            power = smul(power, base)
        base, e = smul(base, base) if e > 1 else base, e >> 1
    return {q: Fr(c, n + 1) if isinstance(c, int) else c / (n + 1) for q, c in power[n].items()}


GF = {k: forest_coefficient(2 * k) for k in range(1, ORDER // 2 + 1)}
FV = {k: tuple(int(GF[k].get(d, 0)) for d in range(2 * k - 3, -1, -1)) for k in range(2, ORDER // 2 + 1)}
TABLE = {2: (1, 2), 3: (1, 3, 6, 5), 4: (1, 8, 20, 28, 28, 14), 5: (1, 15, 65, 145, 195, 180, 120, 42),
         6: (1, 24, 168, 562, 1131, 1518, 1430, 990, 495, 132),
         7: (1, 35, 364, 1764, 5019, 9436, 12558, 12285, 9009, 5005, 2002, 429)}
check("G_forest: the printed f-vectors for k = 2, ..., 7", all(FV[k] == v for k, v in TABLE.items()))
check("the forests that were listed one by one give the same f-vectors (k <= 6)",
      all(f_vector(d for d, _ in FOREST[k][0].values()) == TABLE[k] for k in FOREST))
check("the Euler characteristic is 1 for k <= %d" % (ORDER // 2), all(sum(c * (-1) ** d for d, c in GF[k].items()) == 1 for k in GF))
root = lambda x: (1 + 4 * x * x) ** 0.5
ok = True
for x in (0.05, 0.13, 0.2):
    G = sum(float(sum(c * (-1) ** q for q, c in TREE[i].items())) * x ** i for i in range(ORDER + 1))
    y = (root(x) - 1) / (2 * x)
    ok = ok and abs(G - (root(x) - 1) / 2) < 1e-6 and abs(x / (1 + G) - y) < 1e-6 and abs(y / (1 - y * y) - x) < 1e-12
check("q = -1: G_tree = (sqrt(1+4x^2) - 1)/2 and x/(1+G_tree) = (sqrt(1+4x^2) - 1)/(2x), the inverse of x/(1-x^2)", ok)

section("4. Mandelstam variables and the moduli space")


def real_kinematics(m, L):
    C = cell_matrix(m, random_angles(crossings(m)))
    k = len(m)
    Y = [[sum(C[a][i] * L[i][A] for i in range(2 * k)) for A in range(k + 2)] for a in range(k)]
    return {(i, j): det(Y + [L[i], L[j]]) for i, j in combinations(range(2 * k), 2)}


def mandelstam(br, legs):
    return sum((-1) ** (u + v + 1) * br[min(u, v), max(u, v)] ** 2 for u, v in combinations(legs, 2))


even = spaced = True
for k in (2, 3, 4):
    top = tuple((i, k + i) for i in range(1, k + 1))
    for q in range(24):
        L = [[Fr(i) ** e for e in range(k + 2)] for i in range(2 * k)] if q % 2 else moment_curve(k, "Q")
        br = real_kinematics(top, L)
        for p in range(2, 2 * k - 1):
            for i in range(2 * k):
                positive = mandelstam(br, [(i + j) % (2 * k) for j in range(p)]) > 0
                if p % 2 == 0:
                    even = even and positive
                elif q % 2:
                    spaced = spaced and positive
check("planar Mandelstam variables with an even number of particles are positive at random points of O_k (k <= 4)", even)
check("those with an odd number are positive for equally spaced points x_i on the moment curve", spaced)
L = [[Fr(x) ** e for e in range(5)] for x in (0, 2, 6, 7, 8, 11)]
C = [[1, 0, 0, Fr(9, 5), 3, Fr(13, 5)], [0, 1, 0, Fr(-807, 100), Fr(-41, 4), Fr(-156, 25)], [0, 0, 1, Fr(793, 100), Fr(39, 4), Fr(144, 25)]]
Y = [[sum(C[a][i] * L[i][A] for i in range(6)) for A in range(5)] for a in range(3)]
br = {(i, j): det(Y + [L[i], L[j]]) for i, j in combinations(range(6), 2)}
check("for other spacings they can be negative: x = (0,2,6,7,8,11) and a point C of OG_+(3) with S_345 < 0",
      all(sum((-1) ** q * a[q] * b[q] for q in range(6)) == 0 for a in C for b in C)
      and all(det([[r[i] for i in I] for r in C]) > 0 for I in combinations(range(6), 3)) and mandelstam(br, (2, 3, 4)) == -59437014810624)


def veronese(k):
    """The point of OG_+(k) for punctures s_1 < ... < s_2k; also t_i^2."""
    s = sorted(RND.sample(range(1, 60), 2 * k))
    t2 = []
    for i in range(2 * k):
        a = b = Fr(1)
        for j in range(2 * k):
            if j != 2 * k - 1:
                a *= s[-1] - s[j]
            if j != i:
                b *= s[i] - s[j]
        t2.append((-1) ** (i + 1) * a / b)
    return s, t2


ok_o = ok_p = True
for k in (2, 3, 4, 5):
    for _ in range(10):
        s, t2 = veronese(k)
        ok_p = ok_p and min(t2) > 0 and t2[-1] == 1       # then all minors are Vandermonde determinants times t_i > 0
        ok_o = ok_o and all(sum((-1) ** i * t2[i] * Fr(s[i]) ** e for i in range(2 * k)) == 0 for e in range(2 * k - 1))
check("the matrix of the twistor-string map lies in OG_+(k): t_i^2 > 0 and C eta C^T = 0 (k <= 5)", ok_o and ok_p)


def map_rank(k):
    """Rank of the twistor-string map at a random point, with t_i as square roots modulo P."""
    while True:
        s = [RND.randrange(P) for _ in range(2 * k)]
        t = []
        for i in range(2 * k):
            a = (-1) ** (i + 1)
            for j in range(2 * k):
                if j != 2 * k - 1:
                    a = a * (s[-1] - s[j]) % P
                if j != i:
                    a = a * inv(s[i] - s[j]) % P
            r = pow(a, (P + 1) // 4, P)
            t.append(r if r * r % P == a % P else None)
        if None not in t:
            break
    C = [[t[i] * pow(s[i], a, P) % P for i in range(2 * k)] for a in range(k)]
    z = spinors(C, LAMBDA[k], k)
    J = []
    for j in range(2 * k):          # d/ds_j of log t_i = half of the derivative of log t_i^2
        half = inv(2)
        dlog = []
        for i in range(2 * k):
            v = 0
            if j == 2 * k - 1:
                v += sum(inv(s[-1] - s[q]) for q in range(2 * k - 1))
            else:
                v -= inv(s[-1] - s[j])
            v -= sum(inv(s[i] - s[q]) for q in range(2 * k) if q != i) if i == j else -inv(s[i] - s[j])
            dlog.append(v * half % P)
        dC = [[(C[a][i] * dlog[i] + (a * t[i] * pow(s[i], a - 1, P) if i == j and a else 0)) % P for i in range(2 * k)] for a in range(k)]
        J.append([sum(dC[a][i] * z[b][i] for i in range(2 * k)) % P for a in range(k) for b in range(2)])
    return rank(J)


check("the map from the moduli space to O_k is locally one-to-one: rank 2k-3 (k <= %d)" % KMAX,
      all(map_rank(k) == 2 * k - 3 for k in range(2, KMAX + 1)))


def all_dissections(n):
    diagonals = [(i, j) for i in range(n) for j in range(i + 2, n) if (i, j) != (0, n - 1)]
    out = []

    def extend(q, chosen):
        out.append(frozenset(chosen))
        for r in range(q, len(diagonals)):
            if not any(crosses(diagonals[r], d) for d in chosen):
                extend(r + 1, chosen + [diagonals[r]])
    extend(0, [])
    return out


def reduce_diagram(n, diagonals):
    """Remove the edges with an even number of particles on both sides; vertices of degree 2
    become lines.  Returns the strand permutation of the resulting forest."""
    even = {d for d in diagonals if (d[1] - d[0]) % 2 == 0}
    sides = {}
    for p in polygons(n, sorted(diagonals)):
        ring = [(p[i], p[(i + 1) % len(p)]) for i in range(len(p))]
        ring = [s for s in ring if (min(s), max(s)) not in even]
        if len(ring) % 2:
            return None
        for i, s in enumerate(ring):
            sides[s] = ring[(i + len(ring) // 2) % len(ring)]
    pairs = []
    for i in range(n):
        s = sides[i, (i + 1) % n]
        while (s[0] + 1) % n != s[1]:
            s = sides[s[1], s[0]]
        pairs.append((i + 1, s[0] + 1))
    return normal(set(normal(pairs)))


ok_surj = ok_order = True
ASSOC = {}
for k in range(2, KMAX + 1):
    diss = all_dissections(2 * k)
    ASSOC[k] = f_vector(2 * k - 3 - len(d) for d in diss)
    image = {d: reduce_diagram(2 * k, d) for d in diss}
    ok_surj = ok_surj and set(image.values()) == set(FOREST[k][0])
    index = {m: i for i, m in enumerate(FOREST[k][0])}
    below = {m: 1 << i for m, i in index.items()}
    steps = {}
    for d, m in image.items():
        for x in d:
            up = image[d - {x}]
            if up != m:
                steps.setdefault(up, set()).add(m)
    for m in sorted(index, key=lambda m: FOREST[k][0][m][0]):
        for x in steps.get(m, ()):
            ok_order = ok_order and FOREST[k][0][x][0] < FOREST[k][0][m][0]
            below[m] |= below[x]
    for m in index:
        ok_order = ok_order and below[m] == sum(1 << index[x] for x in closure(m) if x in index)
check("the associahedron A_3 has the f-vector (1,9,21,14)", ASSOC[3] == (1, 9, 21, 14))
check("removing the even-particle edges maps the planar trees onto the OG forests (k <= %d)" % KMAX, ok_surj)
check("... and the order of the boundaries of the associahedron becomes the order of the boundaries of O_k", ok_order)
ok = True
for k in range(3, 7):
    for d in combinations(range(2 * k), 2):
        p = d[1] - d[0]
        if 2 <= p <= 2 * k - 2:
            dim = FOREST[k][0][reduce_diagram(2 * k, frozenset([d]))][0]
            ok = ok and dim == (2 * k - 4 if p % 2 else 2 * k - 5 if p in (2, 2 * k - 2) else 2 * k - 6)
check("facets of the associahedron: dimension 2k-4 for odd p, 2k-6 for even p, and 2k-5 for p = 2 and p = 2k-2 (k <= 6)", ok)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
