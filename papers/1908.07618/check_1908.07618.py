#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:1908.07618
T. Lukowski, M. Parisi, M. Spradlin, A. Volovich,
"Cluster Adjacency for m=2 Yangian Invariants"

Run:   python check_1908.07618.py [nmax]
nmax   the largest n for which all cells of G_+(k,n) are studied, 5 to 8 (default 7)

Only the standard library is used (Python 3.8 or newer).  Identities between rational
functions are tested at random points modulo the prime 2^61-1; the counting is exact.
"""
import random
import sys
import time
from collections import Counter
from itertools import combinations, product
from math import comb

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
    if len(sys.argv) == 2 and sys.argv[1] in ("5", "6", "7", "8"):
        return int(sys.argv[1])
    print("usage: python check_1908.07618.py [nmax]   with nmax = 5, 6, 7 or 8")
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


def det(M):
    M, d = [[x % P for x in row] for row in M], 1
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d = d * M[c][c] % P
        inv = pow(M[c][c], -1, P)
        for r in range(c + 1, len(M)):
            q = M[r][c] * inv
            M[r] = [(x - q * y) % P for x, y in zip(M[r], M[c])]
    return d % P


def inverse(M):
    n = len(M)
    A, _ = reduce_rows([row + [int(i == j) for j in range(n)] for i, row in enumerate(M)])
    return [row[n:] for row in A]


def equal_up_to_sign(a, b):
    return (a - b) % P == 0 or (a + b) % P == 0


# ---------------------------------------------------------------- polygons in an n-gon
# A collection is a sorted tuple of polygons, a polygon is a sorted tuple of vertices.

def edges(polygon):
    return [tuple(sorted((polygon[i - 1], polygon[i]))) for i in range(len(polygon))]


def crossing(e, f):
    (a, b), (c, d) = e, f
    return a < c < b < d or c < a < d < b


_dissections = {}


def dissections(poly):
    """All dissections of a polygon by non-crossing diagonals, as lists of polygons."""
    if len(poly) < 3:
        return [[]]
    if poly not in _dissections:
        out = []
        a, b, inner = poly[0], poly[-1], poly[1:-1]
        for r in range(1, len(inner) + 1):           # the piece that contains the edge ab
            for mid in combinations(inner, r):
                piece = (a,) + mid + (b,)
                parts = []
                for x, y in zip(piece, piece[1:]):
                    parts.append(dissections(poly[poly.index(x):poly.index(y) + 1]))
                for choice in product(*parts):
                    out.append([piece] + [q for c in choice for q in c])
        _dissections[poly] = out
    return _dissections[poly]


def colourings(pieces):
    """The two ways to colour the pieces such that neighbours have different colours."""
    colour, todo = {0: 0}, [0]
    while todo:
        i = todo.pop()
        for j in range(len(pieces)):
            if j not in colour and set(edges(pieces[i])) & set(edges(pieces[j])):
                colour[j] = 1 - colour[i]
                todo.append(j)
    for c in (0, 1):
        yield tuple(sorted(q for i, q in enumerate(pieces) if colour[i] == c))


def collections_of(n):
    """All collections of non-intersecting polygons with no common edge."""
    return [c for d in dissections(tuple(range(1, n + 1))) for c in colourings(d)]


def degree(collection):
    return sum(len(q) - 2 for q in collection)


def by_brute_force(n):
    """The same from the definition: polygons that do not cross and share no edge."""
    polys = [q for r in range(3, n + 1) for q in combinations(range(1, n + 1), r)]

    def compatible(p, q):
        return (not set(edges(p)) & set(edges(q)) and len(set(p) & set(q)) < 3
                and not any(crossing(e, f) for e in edges(p) for f in edges(q))
                and disjoint(p, q))

    def disjoint(p, q):       # all vertices of q lie between two neighbours of p
        return any(all(x <= v <= y or (v >= x or v <= y) and x > y for v in q)
                   for x, y in zip(p, p[1:] + p[:1]))
    good = {p: {q for q in polys if p < q and compatible(p, q)} for p in polys}
    out = []

    def grow(c, allowed):
        out.append(c)
        for q in sorted(allowed):
            grow(c + (q,), allowed & good[q])
    grow((), set(polys))
    return out


def triangulations(poly):
    return [d for d in dissections(poly) if all(len(q) == 3 for q in d)]


def cell_minors(triangles, n):
    """Non-vanishing minors of the matrix with one row for each triangle."""
    reach = {frozenset()}
    for t in triangles:
        reach = {s | {x} for s in reach for x in t if x not in s}
    return sum(1 << q for q, J in enumerate(subsets(len(triangles), n)) if frozenset(J) in reach)


def fan(collection):
    return [(q[0], q[i], q[i + 1]) for q in collection for i in range(1, len(q) - 1)]


# ---------------------------------------------------------------- images of cells

ZT = {}


def z_matrix(k, n):
    if (k, n) not in ZT:
        ZT[k, n] = tr(random_matrix(k + 2, n))
    return ZT[k, n]


def image(f):
    """dim_A and the brackets <Y a b> that vanish on the image."""
    n, k, (C, dC) = len(f), helicity(f), point(f)
    Zt = z_matrix(k, n)
    z = mul(Zt, tr(kernel(mul(C, Zt), k + 2)))
    zero = {(a, b) for a, b in combinations(range(1, n + 1), 2)
            if (z[a - 1][0] * z[b - 1][1] - z[a - 1][1] * z[b - 1][0]) % P == 0}
    return (rank([sum(mul(d, z), []) for d in dC]) if dC else 0), zero


# ---------------------------------------------------------------- 1. k = 2

section("1. Four-dimensional cells for k = 2")
NS = range(4, max(6, NMAX) + 1)


def types():
    """Cells of the three types, with the possible coincidences of columns."""
    out = {}
    for n in NS:
        for f in cells(2, n):
            if dim_C(f) == 4:
                out[n, minors_of_cell(f)] = f
    return out


FOUR = types()


def row_type(n, p, q):
    """All cells with p and q non-zero entries in the two rows (cyclically ordered)."""
    found = set()
    for r1 in combinations(range(1, n + 1), p):
        for r2 in combinations(range(1, n + 1), q):
            C = [[RND.randrange(1, P) if c in r else 0 for c in range(1, n + 1)] for r in (r1, r2)]
            mask = sum(1 << i for i, (a, b) in enumerate(subsets(2, n))
                       if (C[0][a - 1] * C[1][b - 1] - C[0][b - 1] * C[1][a - 1]) % P)
            if mask and (n, mask) in FOUR:
                found.add((n, mask))
    return found


TYPE = [set().union(*(row_type(n, p, 6 - p) for n in NS)) for p in (3, 4, 5)]
check("each four-dimensional cell has a matrix with 3+3, 4+2 or 5+1 entries (n <= %d)" % NS[-1],
      TYPE[0] | TYPE[1] | TYPE[2] == set(FOUR))
only = [TYPE[0], TYPE[1] - TYPE[0], TYPE[2] - TYPE[1] - TYPE[0]]
check("their images have dimension 4, 3 and 2",
      [{image(FOUR[c])[0] for c in t} for t in only] == [{4}, {3}, {2}])
check("both diagonals of a quadrilateral give the same cell",
      all(cell_minors([(a, b, c), (a, c, d)], n) == cell_minors([(a, b, d), (b, c, d)], n)
          for n in (4, 5, 6, 7) for a, b, c, d in combinations(range(1, n + 1), 4)))
FIGURE = {((1, 2, 3, 4),): "34675", ((1, 2, 3, 5),): "35647", ((1, 2, 3), (1, 4, 5)): "43657",
          ((1, 2, 3), (3, 4, 5)): "24658", ((1, 2, 4, 5),): "45367",
          ((1, 2, 5), (2, 3, 4)): "35476", ((1, 2, 5), (3, 4, 5)): "25468",
          ((1, 3, 4, 5),): "42568", ((1, 4, 5), (2, 3, 4)): "43576", ((2, 3, 4, 5),): "14578"}
wrong = [(c, "".join(map(str, FOUR.get((5, cell_minors(fan(c), 5)), "none"))), s)
         for c, s in FIGURE.items()
         if FOUR.get((5, cell_minors(fan(c), 5))) != tuple(map(int, s))]
check("the figure for n = 5: ten collections and their permutations"
      + "".join("\n        %s: computed %s, printed %s" % w for w in wrong),
      not wrong and set(FIGURE) == {c for c in collections_of(5) if degree(c) == 2})

# ---------------------------------------------------------------- 2. all k

section("2. Generalised triangles for all k and n <= %d" % NMAX)
ALL = {n: collections_of(n) for n in range(3, 11)}
check("collections of polygons from their definition (n <= 6)",
      all(sorted(by_brute_force(n)) == sorted(ALL[n]) for n in range(3, 7)))
TRI, SUM = {}, Counter()
for n in range(3, NMAX + 1):
    for k in range(1, n - 1):
        for f in cells(k, n):
            if dim_C(f) == 2 * k:
                SUM["cells"] += 1
                if image(f)[0] == 2 * k:
                    TRI[k, n, minors_of_cell(f)] = f
labels = {(degree(c), n, cell_minors(fan(c), n)): c for n in range(3, NMAX + 1)
          for c in ALL[n] if c}
check("the cells with dim_C = dim_A = 2k (%d of %d) are exactly the collections of polygons"
      % (len(TRI), SUM["cells"]),
      set(TRI) == set(labels) and len(labels) == sum(len(ALL[n]) - 1 for n in range(3, NMAX + 1)))
check("the cell does not depend on the triangulation of the polygons (n <= 7)",
      all(len({cell_minors([t for part in c for t in part], n)
               for c in product(*map(triangulations, coll))}) == 1
          for n in range(3, 8) for coll in ALL[n] if coll))


def block_matrix(collection, n):
    """Random matrix of the cell, one block for each polygon."""
    C = []
    for q in collection:
        C += [[RND.randrange(1, P) if c in q else 0 for c in range(1, n + 1)]
              for _ in range(len(q) - 2)]
    return C


def unique_preimage(coll, n):
    """Y determines each block of C: the plane Y meets the span of the vertices of a
    polygon exactly in the image of its block."""
    k = degree(coll)
    Zt, C = z_matrix(k, n), block_matrix(coll, n)
    Y, r = mul(C, Zt), 0
    for q in coll:
        verts = [Zt[v - 1] for v in q]
        common = k + rank(verts) - rank(Y + verts)
        if common != len(q) - 2 or rank(verts) != len(q):
            return False
        r += common
    return r == k


check("Y determines the point of the cell (intersection number 1)",
      all(unique_preimage(c, n) for n in range(3, NMAX + 1) for c in ALL[n] if c))


def facets(k, n, mask, f):
    """Boundaries of the image: subcells with one dimension less."""
    return [image(g)[1] for g, m in SUBCELLS[k, n] if m & mask == m]


SUBCELLS = {}
for n in range(3, 7):
    for k in range(1, n - 1):
        SUBCELLS[k, n] = [(g, minors_of_cell(g)) for g in cells(k, n)
                          if dim_C(g) == 2 * k - 1 and image(g)[0] == 2 * k - 1]
ok, six_four = True, set()
for (k, n, mask), f in TRI.items():
    if n > 6:
        continue
    coll = labels[k, n, mask]
    E = [e for q in coll for e in edges(q)]
    zeros = [z & set(E) for z in facets(k, n, mask, f)]
    ok = ok and sorted(map(sorted, zeros)) == sorted([e] for e in E)
    if k == 2:
        six_four.add((len(coll), len(zeros)))
check("the boundaries of a generalised triangle are <Y a b> = 0 for the edges ab (n <= 6)", ok)
check("for k = 2 there are six boundaries for two triangles and four for a quadrilateral",
      six_four == {(2, 6), (1, 4)})

# ---------------------------------------------------------------- 3. Yangian invariants

section("3. The formula for the invariants")


def bracket(Y, Zt, *idx):
    return det(Y + [Zt[i - 1] for i in idx])


def permutation_sign(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


def numerator(Y, Zt, coll):
    """<Y (a_11...a_1p1) n ... n (a_s1...a_sps)>: the epsilon tensor distributes the k rows
    of Y; each polygon with p vertices gets the brackets without p-2 of the rows."""
    k = len(Y)

    def split(rows, sizes):
        if not sizes:
            yield []
            return
        for part in combinations(rows, sizes[0]):
            for rest in split([r for r in rows if r not in part], sizes[1:]):
                yield [part] + rest
    total = 0
    for parts in split(list(range(k)), [len(q) - 2 for q in coll]):
        term = permutation_sign([r for p in parts for r in p])
        for part, q in zip(parts, coll):
            others = [r for r in range(k) if r not in part]
            term = term * permutation_sign(list(part) + others) * bracket(
                [Y[r] for r in others], Zt, *q) % P
        total += term
    return total % P


def denominator(Y, Zt, coll):
    d = 1
    for q in coll:
        for i in range(len(q)):
            d = d * bracket(Y, Zt, q[i], q[(i + 1) % len(q)]) % P
    return d


def push_forward(coll, n):
    """The canonical form of the cell, written as Omega * prod <Y d^2 Y_alpha>, in the chart
    Y = (y | 1).  Returns Omega and this Y."""
    k, C, tangent, minors = degree(coll), [], [], 1
    for q in coll:
        r = len(q) - 2
        free = [[RND.randrange(1, P) for _ in range(2)] for _ in range(r)]
        B = [[int(i == j) for j in range(r)] + free[i] for i in range(r)]
        for c in range(len(q)):
            minors = minors * det([[row[(c + s) % len(q)] for s in range(r)] for row in B]) % P
        for i in range(r):
            for s in (0, 1):
                tangent.append((len(C) + i, q[r + s]))
        for row in B:
            C.append([row[q.index(c)] if c in q else 0 for c in range(1, n + 1)])
    Zt = z_matrix(k, n)
    Y = mul(C, Zt)
    inv = inverse([row[2:] for row in Y])
    y = mul(inv, [row[:2] for row in Y])
    jac = []
    for i, c in tangent:                       # the derivative of y = B^-1 A
        d = [(Zt[c - 1][a] - sum(Zt[c - 1][2 + b] * y[b][a] for b in range(k))) % P for a in (0, 1)]
        jac.append([inv[r][i] * d[a] % P for r in range(k) for a in (0, 1)])
    Y = [y[i] + [int(i == j) for j in range(k)] for i in range(k)]
    return pow(minors * det(jac), -1, P), Y


def formula_holds(coll, n, power=2):
    omega, Y = push_forward(coll, n)
    Zt = z_matrix(degree(coll), n)
    return equal_up_to_sign(omega * denominator(Y, Zt, coll),
                            pow(numerator(Y, Zt, coll), power, P))


check("k = 1: the invariant <abc>^2 / (<Yab><Ybc><Yca>)",
      all(formula_holds((q,), n) for n in (3, 4, 5, 6) for q in combinations(range(1, n + 1), 3)))


def two_printed_forms(n):
    ok = True
    for coll in ALL[n]:
        if degree(coll) != 2:
            continue
        omega, Y = push_forward(coll, n)
        Zt = z_matrix(2, n)
        if len(coll) == 2:
            t, u = coll
            num = (bracket([Y[0]], Zt, *t) * bracket([Y[1]], Zt, *u)
                   - bracket([Y[1]], Zt, *t) * bracket([Y[0]], Zt, *u))
        else:
            num = bracket([], Zt, *coll[0])
        ok = ok and equal_up_to_sign(omega * denominator(Y, Zt, coll), num * num)
    return ok


check("k = 2: the two printed invariants, for pairs of triangles and quadrilaterals",
      all(two_printed_forms(n) for n in (4, 5, 6)))
check("the general formula, all collections for n <= 6",
      all(formula_holds(c, n) for n in range(3, 7) for c in ALL[n] if c))
more = [(c, n) for n in (7, 8, 9) for c in RND.sample([c for c in ALL[n] if 3 <= degree(c) <= 6], 25)]
check("the general formula, 75 random collections for n = 7, 8, 9 and k = 3,...,6",
      all(formula_holds(c, n) for c, n in more))
triples = [c for c in ALL[7] if len(c) == 3 and degree(c) == 3]
check("the power of the numerator is 2 and not k (tested for three triangles, k = 3)",
      bool(triples) and not any(formula_holds(c, 7, 3) for c in triples))


def merging(n, k):
    """Two polygons with a common edge ab: numerator = <Yab> * numerator of the union."""
    Zt = z_matrix(k, n)
    choice = [c for c in ALL[n] if degree(c) == k and max(map(len, c)) > 3]
    for coll in RND.sample(choice, min(8, len(choice))):
        big = max(coll, key=len)
        rest = [q for q in coll if q != big]
        i, j = 0, RND.randrange(2, len(big) - 1)
        cut = [big[i:j + 1], big[j:] + (big[0],)]
        Y = random_matrix(k, k + 2)
        lhs = numerator(Y, Zt, cut + rest)
        rhs = numerator(Y, Zt, [big] + rest) * bracket(Y, Zt, big[i], big[j])
        if not equal_up_to_sign(lhs, rhs) or lhs == 0:
            return False
    return True


check("polygons with a common edge ab: the factor <Yab>^2 cancels and the polygons merge",
      all(merging(n, k) for n, k in ((5, 2), (6, 3), (7, 3), (7, 4), (8, 5))))

# ---------------------------------------------------------------- 4. cluster adjacency

section("4. Cluster adjacency")


def projection(k, n):
    """For Y = (0 | 1) the bracket <Y a b> is <a b>, up to a common sign."""
    Zt = z_matrix(k, n)
    Y = [[0, 0] + [int(i == j) for j in range(k)] for i in range(k)]
    signs = set()
    for a, b in combinations(range(1, n + 1), 2):
        two = Zt[a - 1][0] * Zt[b - 1][1] - Zt[a - 1][1] * Zt[b - 1][0]
        signs.add(bracket(Y, Zt, a, b) * pow(two, -1, P) % P)
    return len(signs) == 1 and signs <= {1, P - 1}


check("<Y a b> becomes <a b> for the fixed Y", all(projection(k, k + 3) for k in range(1, 6)))
CLUSTERS = {n: [frozenset(e for t in d for e in edges(t))
                for d in triangulations(tuple(range(1, n + 1)))] for n in range(3, 11)}
check("Gr(2,n) has C(2n-4,n-2)/(n-1) clusters with 2n-3 coordinates each (n <= 10)",
      all(len(set(c)) == comb(2 * n - 4, n - 2) // (n - 1) and {len(x) for x in c} == {2 * n - 3}
          for n, c in CLUSTERS.items()))
check("the poles of each invariant are together in a cluster (n <= 8)",
      all(any(E <= c for c in CLUSTERS[n]) for n in range(3, 9)
          for E in {frozenset(e for q in coll for e in edges(q)) for coll in ALL[n]}))

# ---------------------------------------------------------------- 5. counting

section("5. The number of invariants")
TABLE = """1 1 1 1 1 1 1 1
1 4 10 20 35 56 84 120
0 1 10 48 161 434 1008 2100
0 0 1 20 161 824 3186 10152
0 0 0 1 35 434 3186 16840
0 0 0 0 1 56 1008 10152
0 0 0 0 0 1 84 2100
0 0 0 0 0 0 1 120
0 0 0 0 0 0 0 1"""
TABLE = [list(map(int, r.split())) for r in TABLE.splitlines()]
COUNT = {n: Counter(map(degree, ALL[n])) for n in ALL}
check("the table for n < 11",
      all(TABLE[k][n - 3] == COUNT[n][k] for k in range(9) for n in range(3, 11)))
check("the totals 2, 6, 22, 90, 394, 1806, 8558, 41586",
      [len(ALL[n]) for n in range(3, 11)] == [2, 6, 22, 90, 394, 1806, 8558, 41586])
check("the direct count of cells gives the same numbers (n <= %d)" % NMAX,
      all(Counter(n for _, n, _ in TRI)[n] + 1 == len(ALL[n]) for n in range(3, NMAX + 1)))


def inverse_series(order):
    """Coefficients of the inverse of x(1-pq x^2)/((1+px)(1+qx)), polynomials in p and q,
    by iteration of x = y (1+px)(1+qx) + pq x^3."""
    def times(a, b):
        out = [Counter() for _ in range(order + 1)]
        for i, u in enumerate(a):
            for j, v in enumerate(b[:order + 1 - i]):
                for (r, s), c in u.items():
                    for (t, w), d in v.items():
                        out[i + j][r + t, s + w] += c * d
        return out

    def monomial(power, r, s, c=1):
        out = [Counter() for _ in range(order + 1)]
        out[power][r, s] = c
        return out

    def plus(*terms):
        out = [Counter() for _ in range(order + 1)]
        for t in terms:
            for i, u in enumerate(t):
                out[i].update(u)
        return out
    x = monomial(1, 0, 0)
    for _ in range(order):
        x2 = times(x, x)
        factor = plus(monomial(0, 0, 0), times(monomial(0, 1, 0), x), times(monomial(0, 0, 1), x),
                      times(monomial(0, 1, 1), x2))
        x = plus(times(monomial(1, 0, 0), factor), times(monomial(0, 1, 1), times(x2, x)))
    return x


series = inverse_series(9)
check("the inverse series of x(1-pqx^2)/((1+px)(1+qx)) generates the columns",
      all({q: c for q, c in series[n - 1].items() if c}
          == {(k, n - 2 - k): COUNT[n][k] for k in range(n - 1)} for n in range(3, 11)))


def large_schroeder(m):
    s = [1, 2]
    for i in range(2, m + 1):
        s.append(((6 * i - 3) * s[i - 1] - (i - 2) * s[i - 2]) // (i + 1))
    return s


check("the totals are the large Schroeder numbers",
      large_schroeder(8)[1:] == [len(ALL[n]) for n in range(3, 11)])

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
