#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2002.07146
T. Lukowski, R. Moerman, "Boundaries of the Amplituhedron with amplituhedronBoundaries"

Run:   python check_2002.07146.py [nmax]
nmax   the largest n for the comparison of the momentum amplituhedron (m=2) with the
       hypersimplex, 5, 6 or 7 (default 6)

This is an independent implementation.  It does not use the Mathematica package of the
paper or the "positroids" package.  Only the standard library is needed (Python 3.8 or
newer).  Dimensions of images are ranks of Jacobians at random points modulo a prime.
"""
import random
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations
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
        return 6
    if len(sys.argv) == 2 and sys.argv[1] in ("5", "6", "7"):
        return int(sys.argv[1])
    print("usage: python check_2002.07146.py [nmax]   with nmax = 5, 6 or 7")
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


def permutation(C):
    """The decorated permutation of a matrix."""
    n, cols, out = len(C[0]), tr(C), []
    for a in range(n):
        span, b = [], a
        while rank(span + [cols[a]]) > rank(span):
            b += 1
            span.append(cols[b % n])
        out.append(b + 1)
    return tuple(out)


def top_cell(n, k):
    return tuple(range(k + 1, k + n + 1))


def read(s):
    """The digits 1,...,9,A,B,C stand for 1,...,12."""
    return tuple(int(x, 16) for x in s)


# ---------------------------------------------------------------- dimensions of images

DATA = {}


def data(a, b, name):
    if (a, b, name) not in DATA:
        DATA[a, b, name] = random_matrix(a, b)
    return DATA[a, b, name]


def amp_image(f, m):
    """dim_A and the projected columns z_i (m-dimensional), so that <Y i j ...> = det(z_i z_j ...)."""
    n, k, (C, dC) = len(f), helicity(f), point(f)
    Zt = tr(data(k + m, n, "Z"))
    z = mul(Zt, tr(kernel(mul(C, Zt), k + m)))
    return (rank([sum(mul(d, z), []) for d in dC]) if dC else 0), z


def mom_image(f, m):
    """dim_M from the definition: Yt = C.Lt^T and Y = Cperp.L^T, where Lperp and Lt are the
    given data.  Returns the dimension, lambda and lambda-tilde."""
    n, k, h, (C, dC) = len(f), helicity(f), m // 2, point(f)
    Ltt = tr(data(k + h, n, "Lt"))
    Lt = tr(kernel(data(k - h, n, "Lperp"), n) if k > h
            else [[int(i == j) for j in range(n)] for i in range(n)])
    Cp = kernel(C, n)
    lt = mul(Ltt, tr(kernel(mul(C, Ltt), k + h)))
    lam = mul(Lt, tr(kernel(mul(Cp, Lt), n - k + h)))
    if not dC:
        return 0, lam, lt
    # dCperp.C^T = -Cperp.dC^T is solved with a right inverse R of C, C.R = 1
    red, piv = reduce_rows([row + [int(i == j) for j in range(k)] for i, row in enumerate(C)])
    Rt = [[0] * n for _ in range(k)]
    for row, p in zip(red, piv):
        for i in range(k):
            Rt[i][p] = row[n + i]
    tangent = []
    for d in dC:
        dCp = [[-x % P for x in r] for r in mul(mul(Cp, tr(d)), Rt)]
        tangent.append(sum(mul(d, lt), []) + sum(mul(dCp, lam), []))
    return rank(tangent), lam, lt


def hyp_dimension(mask, k, n):
    """Dimension of the convex hull of the points e_I: n minus the number of components."""
    B = [J for q, J in enumerate(subsets(k, n)) if mask >> q & 1]
    diff = [[int(x in J) - int(x in B[0]) for x in range(1, n + 1)] for J in B[1:]]
    return rank(diff) if diff else 0


# ---------------------------------------------------------------- stratifications

class Cells:
    """All cells of G_+(k,n) with their minors."""
    known = {}

    def __new__(cls, k, n):
        if (k, n) not in cls.known:
            self = super().__new__(cls)
            self.k, self.n, self.list = k, n, cells(k, n)
            self.minors = {f: minors_of_cell(f) for f in self.list}
            cls.known[k, n] = self
        return cls.known[k, n]

    def inside(self, f, g):
        return self.minors[f] & self.minors[g] == self.minors[f]


def faces_in_dimension(c, dim, d):
    """Cells with no inverse boundary of the same dimension (ampFaceQ)."""
    keep = []
    for f in sorted((f for f in c.list if dim[f] == d), key=lambda f: -dim_C(f)):
        if not any(c.inside(f, g) for g in keep):
            keep.append(f)
    return keep


def stratification(c, dim, is_facet):
    """The recursive procedure of Section 2: {dimension: cells}."""
    top = max(dim.values())
    out = {top: [top_cell(c.n, c.k)]}
    for d in range(top - 1, -1, -1):
        keep = faces_in_dimension(c, dim, d)
        if d == top - 1:
            out[d] = [f for f in keep if is_facet(f)]
        else:
            out[d] = [f for f in keep if sum(c.inside(f, g) for g in out[d + 1]) >= 2]
    return out


def f_vector(strat):
    return [len(strat[d]) for d in sorted(strat, reverse=True)]


def bracket2(z, i, j):
    return (z[i][0] * z[j][1] - z[i][1] * z[j][0]) % P


def amp_stratification(k, n, m):
    c, dim, facets = Cells(k, n), {}, set()
    for f in c.list:
        dim[f], z = amp_image(f, m)
        if dim[f] == m * k - 1 and vanishing_amp(z, m):
            facets.add(f)
    return dim, stratification(c, dim, facets.__contains__)


def vanishing_amp(z, m):
    """The brackets of Section 2 that vanish: <Yi>, <Y i i+1> or <Y i i+1 j j+1>."""
    n = len(z)
    if m == 1:
        return [i + 1 for i in range(n) if z[i][0] == 0]
    if m == 2:
        return [i + 1 for i in range(n) if bracket2(z, i, (i + 1) % n) == 0]
    return [(i + 1, j + 1) for i in range(n) for j in range(i + 2, n) if (j + 1) % n != i
            and det([z[x % n] for x in (i, i + 1, j, j + 1)]) == 0]


# ---------------------------------------------------------------- 1. positive Grassmannian

section("1. Positive Grassmannian")
check("topCell[4,2] = {3,4,5,6}", top_cell(4, 2) == (3, 4, 5, 6))
PRINTED = [read(s) for s in "234 135 243 324 126 153 423".split()]
check("posStratification[topCell[3,1]]: the seven cells, with dimensions 2, 1, 1, 1, 0, 0, 0",
      set(PRINTED) == set(cells(1, 3)) and [dim_C(f) for f in PRINTED] == [2, 1, 1, 1, 0, 0, 0])


def covers(c, items, dim, f):
    return {g for g in items if dim[g] == dim[f] - 1 and c.inside(g, f)}


def boundary(f):
    """posBoundary: transpositions of two images that lower the dimension by one."""
    n, out = len(f), set()
    for a in range(1, n + 1):
        for b in range(a + 1, a + n):
            fb = f[(b - 1) % n] + n * ((b - 1) // n)
            g = list(f)
            g[a - 1], g[(b - 1) % n] = fb, f[a - 1] - n * ((b - 1) // n)
            if all(i + 1 <= x <= i + 1 + n for i, x in enumerate(g)) and f[a - 1] < fb:
                if dim_C(g) == dim_C(f) - 1:
                    out.add(tuple(g))
    return out


ok = True
for k, n in ((1, 3), (2, 4), (2, 5), (3, 5), (3, 6)):
    c = Cells(k, n)
    dim = {f: dim_C(f) for f in c.list}
    ok = ok and all(boundary(f) == covers(c, c.list, dim, f) for f in c.list)
check("posBoundary: transpositions give the cells of one dimension less in the closure", ok)
c = Cells(1, 3)
check("posInterval[{2,3,4},{1,2,6}] has the four printed cells",
      {f for f in c.list if c.inside(read("126"), f) and c.inside(f, read("234"))}
      == {read(s) for s in "126 135 234 324".split()})
LINKS = {0: {1, 2, 3}, 1: {4, 5}, 2: {5, 6}, 3: {4, 6}, 4: set(), 5: set(), 6: set()}
check("posPoset[topCell[3,1]]: the printed graph",
      all({PRINTED.index(g) for g in boundary(PRINTED[i])} == LINKS[i] for i in range(7)))


def le_matrix(rows, n):
    """Matrix of the cell of a Le-diagram, from the paths in its network.  rows: strings
    of '+' and '0' from left to right."""
    k = len(rows)
    pivots, step = [], n - k             # the border from the upper right to the lower left
    label = 0
    for r in rows:
        while step > len(r):
            step, label = step - 1, label + 1
        label += 1
        pivots.append(label)
    columns = [j for j in range(n, 0, -1) if j not in pivots]       # from left to right
    C = [[int(j == p) for j in range(1, n + 1)] for p in pivots]
    total = {}

    def onward(r, c):
        """Sum over the paths from the vertex (r,c): {column: weight}."""
        if (r, c) not in total:
            out = Counter()
            down = next((q for q in range(r + 1, k) if c < len(rows[q]) and rows[q][c] == "+"), None)
            for t, w in ({c: 1} if down is None else onward(down, c)).items():
                out[t] += w
            for t, w in along(r, c - 1).items():
                out[t] += w
            total[r, c] = out
        return total[r, c]

    def along(r, c):
        while c >= 0 and rows[r][c] != "+":
            c -= 1
        if c < 0:
            return {}
        weight = RND.randrange(1, P)
        return {t: w * weight % P for t, w in onward(r, c).items()}
    for r in range(k):
        for c, w in along(r, len(rows[r]) - 1).items():
            j = columns[c]
            sign = (-1) ** sum(pivots[r] < p < j for p in pivots)
            C[r][j - 1] = sign * w % P
    return C


def le_diagrams(k, n):
    """All diagrams in a k x (n-k) box: no 0 has a + above it and a + to its left."""
    out = []

    def build(rows, width):
        if len(rows) == k:
            out.append(tuple(rows))
            return
        for w in range(width + 1):
            for bits in range(1 << w):
                r = "".join("+" if bits >> i & 1 else "0" for i in range(w))
                if all(x == "+" or "+" not in r[:i] or all(q[i] == "0" for q in rows)
                       for i, x in enumerate(r)):
                    build(rows + [r], w)
    build([], n - k)
    return out


ok = True
for k, n in ((1, 3), (1, 5), (2, 4), (2, 5), (3, 5), (2, 6)):
    perms = {permutation(le_matrix(d, n)): d for d in le_diagrams(k, n)}
    ok = ok and len(le_diagrams(k, n)) == len(cells(k, n)) and set(perms) == set(cells(k, n))
    ok = ok and all(dim_C(f) == sum(r.count("+") for r in d) for f, d in perms.items())
check("Le-diagrams and decorated permutations are in bijection; dim_C = number of +", ok)
check("posPermToLeDiagram: the seven printed diagrams for topCell[3,1]",
      [permutation(le_matrix((d,), 3)) for d in ("++", "+", "0+", "+0", "", "0", "00")] == PRINTED)

# ---------------------------------------------------------------- 2. amplituhedron

section("2. Amplituhedron")
check("ampDimension[2][topCell[4,1]] = 2", amp_image(top_cell(4, 1), 2)[0] == 2)
check("for n = k+m the image is the positive Grassmannian: dim_A = dim_C for all cells",
      all(amp_image(f, m)[0] == dim_C(f)
          for k, m in ((1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (1, 4), (2, 4))
          for f in cells(k, k + m)))


def amp_facets(k, n, m):
    """The conditions of the facets, one for each facet."""
    c, dim, zero = Cells(k, n), {}, {}
    for f in c.list:
        dim[f], z = amp_image(f, m)
        if dim[f] == k * m - 1:
            zero[f] = vanishing_amp(z, m)
    found = [zero[f] for f in faces_in_dimension(c, dim, k * m - 1) if zero[f]]
    return sorted(z[0] for z in found) if all(len(z) == 1 for z in found) else None


def pairs(n):
    return [(i, j) for i in range(1, n + 1) for j in range(i + 2, n + 1) if (i, j) != (1, n)]


check("m = 1: codimension-one images on <Y i> = 0 for i = 1,...,n",
      all(amp_facets(k, n, 1) == list(range(1, n + 1)) for k, n in ((2, 4), (2, 5), (3, 5), (3, 4))))


def signs_on_segment(n):
    """k = m = 1: the image is a segment; the signs of <Y i> at random points."""
    Z = [[1] * n, sorted(RND.sample(range(1, 1000), n))]
    signs = [set() for _ in range(n)]
    for _ in range(200):
        c = [RND.randint(1, 9) << RND.randint(0, 40) for _ in range(n)]
        Y = [sum(x * y for x, y in zip(c, row)) for row in Z]
        for i in range(n):
            signs[i].add(Y[0] * Z[1][i] - Y[1] * Z[0][i] > 0)
    return [len(x) for x in signs]


check("m = 1 and k = 1: the image is a segment and only <Y 1> = 0 and <Y n> = 0 bound it",
      all(signs_on_segment(n) == [1] + [2] * (n - 2) + [1] for n in (3, 4, 5, 6)))
check("m = 2: facets <Y i i+1> = 0 for i = 1,...,n",
      all(amp_facets(k, n, 2) == list(range(1, n + 1))
          for k, n in ((1, 4), (1, 5), (2, 4), (2, 5), (3, 5), (2, 6), (3, 6))))
check("m = 4: facets <Y i i+1 j j+1> = 0 for all non-adjacent pairs when n > k+4",
      all(amp_facets(k, n, 4) == pairs(n) for k, n in ((1, 6), (1, 7), (2, 7))))
check("m = 4 and n = k+4: only the pairs whose complement is consecutive (6 of 9 for k = 2)",
      amp_facets(1, 5, 4) == pairs(5)
      and amp_facets(2, 6, 4) == [(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)])


def cyclic_polytope(n, m):
    """Faces of the cyclic polytope (m even) from Gale's evenness condition."""
    facets = [S for S in combinations(range(1, n + 1), m)
              if all(sum(i < s < j for s in S) % 2 == 0
                     for i, j in combinations([x for x in range(1, n + 1) if x not in S], 2))]
    return {T for S in facets for r in range(1, m + 1) for T in combinations(S, r)}


ok = True
for n, m in ((4, 2), (5, 2), (6, 2), (6, 4), (7, 4)):
    c = Cells(1, n)
    dim, strat = amp_stratification(1, n, m)
    own = {tuple(j for q, (j,) in enumerate(subsets(1, n)) if c.minors[f] >> q & 1)
           for d in strat if d < m for f in strat[d]}
    ok = ok and own == cyclic_polytope(n, m)
check("k = 1: the stratification is the face lattice of the cyclic polytope (m = 2 and 4)", ok)


def generalized_triangles(m, n, k):
    return [f for f in cells(k, n) if dim_C(f) == m * k and amp_image(f, m)[0] == m * k]


check("ampGeneralizedTriangles for m = 2: 4; 10, 10; 20, 48, 20 (n = 4, 5, 6)",
      [[len(generalized_triangles(2, n, k)) for k in range(1, n - 2)] for n in (4, 5, 6)]
      == [[4], [10, 10], [20, 48, 20]])
check("ampGeneralizedTriangles for m = 4, k = 1: C(n,5) simplices",
      all(len(generalized_triangles(4, n, 1)) == comb(n, 5) for n in (5, 6, 7)))

# ---------------------------------------------------------------- 3. the example

section("3. The example n = 6, k = 2, m = 2")
AMP62 = Cells(2, 6)
DIM62, ST62 = amp_stratification(2, 6, 2)
FV = f_vector(ST62)
check("numbers of boundaries of dimension 4, 3, 2, 1, 0: 1, 6, 21, 30, 15", FV == [1, 6, 21, 30, 15])
vector = [1] + FV[::-1]
check("f-vector {1,15,30,21,6,1} and Euler characteristic 0 with the empty face",
      vector == [1, 15, 30, 21, 6, 1] and sum((-1) ** (i + 1) * x for i, x in enumerate(vector)) == 0)
# The table of the paper: label and permutation.  "12+34": two lines; "34.1": line and point.
TABLE = """
PP 345678
P.12 374568 P.23 348567 P.34 245967 P.45 2356A7 P.56 23467B P.61 634578
P..6 23457C P..5 2346B7 P..4 235A67 P..3 249567 P..2 384567 P..1 734568
45+56 1236AB 34+56 12496B 34+45 1259A6 23+56 13846B 23+45 1385A6 23+34 148956
12+56 27346B 12+45 2735A6 12+34 274956 12+23 378456 56+61 62347B 45+61 6235A7
34+61 624957 23+61 638457 12+61 673458
45.6 1235AC 46.5 1236BA 56.4 123A6B 34.6 12495C 34.5 1249B6 35.4 125A96
56.3 12946B 45.3 1295A6 23.6 13845C 23.5 1384B6 23.4 138A56 24.3 149856
56.2 18346B 45.2 1835A6 34.2 184956 12.6 27345C 12.5 2734B6 12.4 273A56
12.3 279456 13.2 387456 51.6 52347C 61.5 6234B7 61.4 623A57 61.3 629457
61.2 683457 56.1 72346B 45.1 7235A6 34.1 724956 23.1 738456 62.1 763458
..56 1234BC ..46 123A5C ..45 123AB6 ..36 12945C ..35 1294B6 ..34 129A56
..26 18345C ..25 1834B6 ..24 183A56 ..23 189456 ..16 72345C ..15 7234B6
..14 723A56 ..13 729456 ..12 783456
""".split()


def rows_of_label(s):
    if s == "PP":
        return [range(1, 7)] * 2
    if s.startswith("P.."):
        return [range(1, 7), [int(s[3])]]
    if s.startswith("P."):
        return [range(1, 7), [int(s[2]), int(s[3])]]
    if s.startswith(".."):
        return [[int(s[2])], [int(s[3])]]
    if "+" in s:
        return [[int(x) for x in t] for t in s.split("+")]
    return [[int(s[0]), int(s[1])], [int(s[3])]]


entries = [(s, read(p)) for s, p in zip(TABLE[::2], TABLE[1::2])]
check("the table: 73 permutations, the same as from the recursive procedure",
      len({p for _, p in entries}) == 73
      and {p for _, p in entries} == {f for d in ST62 for f in ST62[d]})
check("the table: each graphical label belongs to its permutation",
      all(permutation([[RND.randrange(1, P) if c in r else 0 for c in range(1, 7)]
                       for r in rows_of_label(s)]) == p for s, p in entries))
LE62 = """++++/++++ 345678 000+/++++ 374568 ++++/000+ 348567 ++++/00+ 245967 ++++/0+ 2356A7
++++/+ 23467B +000/++++ 634578 ++++/ 23457C ++++/0 2346B7 ++++/00 235A67 ++++/000 249567
++++/0000 384567 0000/++++ 734568 +/+ 1236AB 0+/+ 12496B 0+/0+ 1259A6 00+/+ 13846B
00+/0+ 1385A6 00+/00+ 148956 000+/+ 27346B 000+/0+ 2735A6 000+/00+ 274956 000+/000+ 378456
+000/+ 62347B +000/0+ 6235A7 +000/00+ 624957 +000/000+ 638457 +000/+000 673458""".split()
check("the 28 printed Le-diagrams of dimension 4, 3 and 2",
      len(LE62) == 56 and all(permutation(le_matrix(tuple(d.split("/")), 6)) == read(p)
                              for d, p in zip(LE62[::2], LE62[1::2])))
types = {d: Counter(dim_C(f) for f in ST62[d]) for d in ST62}
check("dimensions of the preimages: 5 for facets, 4 (six) or 2 (fifteen) for ridges, 1 for edges",
      types[3] == {5: 6} and types[2] == {4: 6, 2: 15} and types[1] == {1: 30} and types[0] == {0: 15})


def below(f, d):
    return [g for g in ST62[d] if AMP62.inside(g, f)]


check("each facet has 9 vertices, 14 edges and 7 faces",
      all([len(below(f, d)) for d in (0, 1, 2)] == [9, 14, 7] for f in ST62[3]))
check("the 7 faces are 2 triangles, 3 quadrilaterals and 2 pentagons",
      all(sorted(len(below(g, 0)) for g in below(f, 2)) == [3, 3, 4, 4, 4, 5, 5] for f in ST62[3]))
side = {f: vanishing_amp(amp_image(f, 2)[1], 2)[0] for f in ST62[3]}
check("facets <Y i i+1> = 0, <Y i+1 i+2> = 0 share two ridges, all other pairs one",
      all(len(set(below(f, 2)) & set(below(g, 2))) == (2 if (side[f] - side[g]) % 6 in (1, 5) else 1)
          for f, g in combinations(ST62[3], 2)))

# ---------------------------------------------------------------- 4. momentum amplituhedron

section("4. Momentum amplituhedron")
check("dimension (m/2)(n-m/2) and (Yperp L).(Ytperp Lt) = 0 for m = 2 and 4",
      all(d == m // 2 * (n - m // 2) and not any(map(any, mul(tr(lam), lt)))
          for n in range(4, 8) for m in (2, 4) for k in range(m // 2, n - m // 2 + 1)
          for d, lam, lt in [mom_image(top_cell(n, k), m)]))


def mom_facets(k, n):
    """Facets for m = 4 as sets of vanishing brackets: a = <Y i i+1>, s = [Yt i i+1],
    S = Mandelstam (named by the part that does not contain n)."""
    c, dim, zero = Cells(k, n), {}, {}
    for f in c.list:
        dim[f] = -1
        if dim_C(f) >= 2 * n - 5:
            dim[f], lam, lt = mom_image(f, 4)
            z = {("a", i + 1) for i in range(n) if bracket2(lam, i, (i + 1) % n) == 0}
            z |= {("s", i + 1) for i in range(n) if bracket2(lt, i, (i + 1) % n) == 0}
            for i, j in combinations(range(n), 2):
                part = range(i, j)
                if 3 <= j - i <= n - 3 and sum(bracket2(lam, x, y) * bracket2(lt, x, y)
                                               for x, y in combinations(part, 2)) % P == 0:
                    z.add(("S", tuple(x + 1 for x in part)))
            zero[f] = z
    return sorted(map(sorted, (zero[f] for f in faces_in_dimension(c, dim, 2 * n - 5) if zero[f])))


def expected(n, k):
    out = []
    if k < n - 2:
        out += [[("a", i)] for i in range(1, n + 1)]
    if k > 2:
        out += [[("s", i)] for i in range(1, n + 1)]
    if 2 < k < n - 2:
        out += [[("S", tuple(range(i, j)))] for i, j in combinations(range(1, n + 1), 2)
                if 3 <= j - i <= n - 3]
    return sorted(out)


check("m = 4: facets <Y i i+1> = 0, [Yt i i+1] = 0, S = 0 (6, 15, 6 for n = 6; 21 for n = 7, k = 3)",
      all(mom_facets(k, n) == expected(n, k) for k, n in ((2, 5), (3, 5), (2, 6), (3, 6), (4, 6), (3, 7)))
      and [len(expected(6, k)) for k in (2, 3, 4)] == [6, 15, 6] and len(expected(7, 3)) == 21)


def compare(k, n):
    """Momentum amplituhedron for m = 2 and hypersimplex."""
    c, dm, dh, fm, fh = Cells(k, n), {}, {}, {}, {}
    S = subsets(k, n)
    for f in c.list:
        dm[f], lam, lt = mom_image(f, 2)
        dh[f] = hyp_dimension(c.minors[f], k, n)
        B = [J for q, J in enumerate(S) if c.minors[f] >> q & 1]
        fm[f] = ([i + 1 for i in range(n) if lam[i][0] == 0], [i + 1 for i in range(n) if lt[i][0] == 0])
        fh[f] = ([i for i in range(1, n + 1) if all(i not in J for J in B)],
                 [i for i in range(1, n + 1) if all(i in J for J in B)])
    sm = stratification(c, dm, lambda f: any(fm[f]))
    sh = stratification(c, dh, lambda f: any(fh[f]))
    return c, dm, dh, fm, fh, sm, sh


COMP = {(k, n): compare(k, n) for n in range(3, NMAX + 1) for k in range(1, n)}
check("m = 2 and the hypersimplex: the same dimension for each cell (n <= %d)" % NMAX,
      all(x[1] == x[2] for x in COMP.values()))
check("m = 2 and the hypersimplex: identical boundary stratifications (n <= %d)" % NMAX,
      all(all(set(x[5][d]) == set(x[6][d]) for d in x[5]) and set(x[5]) == set(x[6]) for x in COMP.values()))
check("facets for m = 2: <Y i> = 0 is x_i = 0 and [Yt i] = 0 is x_i = 1",
      all(x[3][f] == x[4][f] for x in COMP.values() for f in x[5][max(x[5]) - 1]))
MOM51 = """++++ 23456 +++ 13457 0+++ 23465 +0++ 23546 ++0+ 24356 +++0 32456
++ 12458 0++ 13475 +0+ 13547 ++0 14357 00++ 23645 0+0+ 24365 +00+ 25346 0++0 32465 +0+0 32546 ++00 42356
+ 12359 0+ 12485 +0 12548 00+ 13745 0+0 14375 +00 15347 000+ 26345 00+0 32645 0+00 42365 +000 52346
_ 1234A 0 12395 00 12845 000 17345 0000 62345""".split()
table51 = {read(p): d.strip("_") for d, p in zip(MOM51[::2], MOM51[1::2])}
strat51 = COMP[1, 5][5]
check("the table for n = 5, k = 1: 1, 5, 10, 10, 5 cells with their permutations and Le-diagrams",
      f_vector(strat51) == [1, 5, 10, 10, 5] and set(table51) == {f for d in strat51 for f in strat51[d]}
      and all(permutation(le_matrix((d,), 5)) == f for f, d in table51.items()))
c, st = COMP[2, 4][0], COMP[2, 4][5]
check("n = 4, k = 2: an octahedron with 6 vertices, 12 edges and 8 triangles",
      f_vector(st) == [1, 8, 12, 6]
      and all(sum(c.inside(v, f) for v in st[0]) == 3 for f in st[2])
      and all(sum(c.inside(e, f) for f in st[2]) == 2 for e in st[1]))

# ---------------------------------------------------------------- 5. hypersimplex

section("5. Hypersimplex")
check("hypBasis[topCell[4,2]] and hypBases[3,1]",
      Cells(2, 4).minors[top_cell(4, 2)] == 63
      and [[j for q, (j,) in enumerate(subsets(1, 3)) if Cells(1, 3).minors[f] >> q & 1] for f in PRINTED]
      == [[1, 2, 3], [2, 3], [1, 2], [1, 3], [3], [2], [1]])


def moment_map_rank(f):
    """Rank of the Jacobian of mu(C) = sum p_I e_I / sum p_I."""
    n, k, (C, dC) = len(f), helicity(f), point(f)
    S = subsets(k, n)

    def minor(M, J):
        return det([[r[j - 1] for j in J] for r in M])
    p = [minor(C, J) for J in S]
    s = sum(p) % P
    x = [sum(q for q, J in zip(p, S) if i in J) % P for i in range(1, n + 1)]
    rows = []
    for d in dC:
        dp = [sum(minor(C[:r] + [d[r]] + C[r + 1:], J) for r in range(k)) % P for J in S]
        ds = sum(dp) % P
        dx = [sum(q for q, J in zip(dp, S) if i in J) % P for i in range(1, n + 1)]
        rows.append([(s * a - ds * b) % P for a, b in zip(dx, x)])
    return rank(rows) if rows else 0


check("the image of a cell under the moment map has the dimension of the convex hull (n <= 5)",
      all(moment_map_rank(f) == x[2][f] for (k, n), x in COMP.items() if n <= 5 for f in x[0].list))
check("Delta_{k,n} has dimension n-1 and 2n facets for 2 <= k <= n-2 (n facets for k = 1, n-1)",
      all(max(x[6]) == n - 1 and len(x[6][n - 2]) == (2 * n if 2 <= k <= n - 2 else n)
          for (k, n), x in COMP.items() if n > 3))


def polytope_faces(k, n):
    """Faces of the hypersimplex: some x_i are fixed to 0 and some to 1."""
    out = set()
    S = subsets(k, n)
    for zeros in range(1 << n):
        for ones in range(1 << n):
            if zeros & ones:
                continue
            mask = 0
            for q, J in enumerate(S):
                b = sum(1 << j - 1 for j in J)
                if not b & zeros and not ones & ~b:
                    mask |= 1 << q
            if mask:
                out.add(mask)
    return out


check("the stratification consists of all faces of the polytope (n <= %d)" % min(NMAX, 6),
      all({x[0].minors[f] for d in x[6] for f in x[6][d]} == polytope_faces(k, n)
          for (k, n), x in COMP.items() if n <= 6))


def facet_as_hypersimplex(k, n, i, value):
    """The subsets I on the facet x_i = value, after removing i and relabelling."""
    out = {tuple(j - (j > i) for j in J if j != i) for J in subsets(k, n) if (i in J) == bool(value)}
    return next(q for q in range(n) if out == set(subsets(q, n - 1)))


check("the facet x_i = 0 is Delta_{k,n-1} and x_i = 1 is Delta_{k-1,n-1}",
      all(facet_as_hypersimplex(k, n, i, 0) == k and facet_as_hypersimplex(k, n, i, 1) == k - 1
          for n in range(4, 8) for k in range(2, n - 1) for i in range(1, n + 1)))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
