#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:1908.00386
T. Lukowski, "On the Boundaries of the m=2 Amplituhedron"

Run:   python check_1908.00386.py [nmax]
nmax   the largest n for which all cells of G_+(k,n) are studied, 5, 6 or 7 (default 7)

Only the standard library is used (Python 3.8 or newer).  The dimensions of the
images are ranks of Jacobians at random points, computed modulo a large prime.
Everything else is exact.
"""
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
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
        return 7
    if len(sys.argv) == 2 and sys.argv[1] in ("5", "6", "7"):
        return int(sys.argv[1])
    print("usage: python check_1908.00386.py [nmax]   with nmax = 5, 6 or 7")
    sys.exit(2)


NMAX = argument()
CASES = [(k, n) for n in range(3, NMAX + 1) for k in range(1, n - 1)]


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


# ---------------------------------------------------------------- graphical labels
# A label is (t, lines, points): t solid n-gons, lines (i, i+), points j.

def labels(k, n):
    """All labels of the paper, eq. (general_label)."""
    out = []
    for p in range(k + 1):
        for J in combinations(range(1, n + 1), p):
            rest = [x for x in range(1, n + 1) if x not in J]
            following = {x: rest[(i + 1) % len(rest)] for i, x in enumerate(rest)}
            for l in range(k - p + 1):
                for I in combinations(rest, l):
                    out.append((k - p - l, tuple((i, following[i]) for i in I), J))
    return out


def label_dim_A(b):
    return 2 * b[0] + len(b[1])


def label_minors(b, n):
    """Non-vanishing minors of the matrix with t generic rows, one row with two non-zero
    entries for each line and one row with a single entry for each point."""
    t, lines, points = b
    free = [frozenset(range(1, n + 1))] * t
    reach = {frozenset(points)}
    for line in lines:
        reach = {s | {x} for s in reach for x in line if x not in s}
    for row in free:
        reach = {s | {x} for s in reach for x in row if x not in s}
    k = t + len(lines) + len(points)
    return sum(1 << q for q, J in enumerate(subsets(k, n)) if frozenset(J) in reach)


def permutation(C):
    """The decorated permutation of a matrix (the function matToPerm)."""
    n, cols, out = len(C[0]), tr(C), []
    for a in range(n):
        span, b = [], a
        while rank(span + [cols[a]]) > rank(span):
            b += 1
            span.append(cols[b % n])
        out.append(b + 1)
    return tuple(out)


def label_matrix(b, n):
    rows = [[RND.randrange(1, P) for _ in range(n)] for _ in range(b[0])]
    rows += [[RND.randrange(1, P) if c in line else 0 for c in range(1, n + 1)] for line in b[1]]
    return rows + [[int(c == j) for c in range(1, n + 1)] for j in b[2]]


# ---------------------------------------------------------------- the amplituhedron

class Amplituhedron:
    """All cells of G_+(k,n), their images, and the recursive search for boundaries."""

    def __init__(self, k, n):
        self.k, self.n = k, n
        self.Zt = tr(random_matrix(k + 2, n))
        self.cells = cells(k, n)
        self.minors = {f: minors_of_cell(f) for f in self.cells}
        self.dimA, self.vanishing = {}, {}
        for f in self.cells:
            self.dimA[f], self.vanishing[f] = self.image(f)
        self.boundaries, self.spurious = self.search()

    def image(self, f):
        C, dC = point(f)
        Y = mul(C, self.Zt)
        z = mul(self.Zt, tr(kernel(Y, self.k + 2)))       # the projection through Y
        dim = rank([sum(mul(d, z), []) for d in dC]) if dC else 0
        zero = [i + 1 for i in range(self.n)              # <Y i i+1> = 0
                if (z[i][0] * z[(i + 1) % self.n][1] - z[i][1] * z[(i + 1) % self.n][0]) % P == 0]
        return dim, zero

    def inside(self, f, g):
        return self.minors[f] & self.minors[g] == self.minors[f]

    def search(self):
        """The recursive procedure of the paper."""
        by_dim = defaultdict(list)
        for f in self.cells:
            by_dim[self.dimA[f]].append(f)
        top = 2 * self.k
        found, spurious = {top: [max(self.cells, key=dim_C)]}, {}
        for d in range(top - 1, -1, -1):
            keep = []            # cells with no inverse boundary of the same dim_A
            for f in sorted(by_dim[d], key=lambda f: -dim_C(f)):
                if not any(self.inside(f, g) for g in keep):
                    keep.append(f)
            if d == top - 1:     # known: <Y i i+1> = 0
                found[d] = [f for f in keep if self.vanishing[f]]
                spurious[d] = []
            else:
                count = {f: sum(self.inside(f, g) for g in found[d + 1]) for f in keep}
                found[d] = [f for f in keep if count[f] >= 2]
                spurious[d] = [count[f] for f in keep if count[f] < 2]
        return found, spurious


# ---------------------------------------------------------------- 1. cells and images

section("1. Positroid cells and their images")
some = [(1, 4), (2, 4), (2, 5), (3, 5), (3, 6)][:5 if NMAX > 5 else 4]
ok = True
for k, n in some:
    for f in cells(k, n):
        C, dC = point(f)
        mask = sum(1 << q for q, J in enumerate(subsets(k, n))
                   if rank([[r[j - 1] for j in J] for r in C]) == k)
        ok = ok and mask == minors_of_cell(f) and len(dC) == dim_C(f) and permutation(C) == f
check("the matrix of each cell has the right permutation, minors and dimension", ok)

AMP = {c: Amplituhedron(*c) for c in CASES}
check("top cell of G_+(1,n): dim_C = n-1 and dim_A = 2",
      all(max(map(dim_C, a.cells)) == a.n - 1 and max(a.dimA.values()) == 2
          for (k, n), a in AMP.items() if k == 1))
check("dim_C >= dim_A for all cells; the maximal dim_A is 2k",
      all(dim_C(f) >= a.dimA[f] for a in AMP.values() for f in a.cells)
      and all(max(a.dimA.values()) == 2 * a.k for a in AMP.values()))


def has_simplicial_part(a):
    good = defaultdict(list)
    for f in a.cells:
        if dim_C(f) == a.dimA[f]:
            good[a.dimA[f]].append(f)
    return all(any(a.inside(g, f) for g in good[a.dimA[f]])
               for f in a.cells if dim_C(f) > a.dimA[f])


check("a cell with dim_C > dim_A has boundary cells with the same dim_A = dim_C",
      all(has_simplicial_part(a) for (k, n), a in AMP.items() if n <= 6))


def exact_positivity(k, n):
    Z = [[F(i ** a) for i in range(1, n + 1)] for a in range(k + 2)]
    f = tuple(range(k + 1, k + n + 1))
    C, _ = point(f, [F(RND.randint(1, 50), RND.randint(1, 50)) for _ in range(k * (n - k))])
    Y = [[sum(c * z for c, z in zip(r, row)) for row in Z] for r in C]
    for i in range(n):
        j = (i + 1) % n
        sign = (-1) ** (k + 1) if j == 0 else 1
        if sign * det(Y + [[r[i] for r in Z], [r[j] for r in Z]]) <= 0:
            return False
    return True


def det(M):
    M, d = [r[:] for r in M], 1
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            q = M[r][c] / M[c][c]
            M[r] = [x - q * y for x, y in zip(M[r], M[c])]
    return d


check("<Y i i+1> > 0 inside the amplituhedron, <Y n 1> with the sign (-1)^(k+1)",
      all(exact_positivity(k, n) for k, n in CASES for _ in range(5)))

# ---------------------------------------------------------------- 2. classification

section("2. Classification of the boundaries (all k and n <= %d)" % NMAX)
check("there are n boundaries of codimension one, one for each <Y i i+1> = 0",
      all(sorted(a.vanishing[f] for f in a.boundaries[2 * a.k - 1])
          == [[i] for i in range(1, a.n + 1)] for (k, n), a in AMP.items()))


def label_table(k, n):
    return {label_minors(b, n): b for b in labels(k, n)}


LAB = {c: label_table(*c) for c in CASES}
check("different labels describe different cells",
      all(len(LAB[k, n]) == len(labels(k, n)) for k, n in CASES))
check("the recursive procedure finds exactly the boundaries given by the labels",
      all({a.minors[f] for d in a.boundaries for f in a.boundaries[d]} == set(LAB[c])
          for c, a in AMP.items()))
check("dim_A = 2t + l for a label with t polygons and l lines",
      all(label_dim_A(LAB[c][a.minors[f]]) == d
          for c, a in AMP.items() for d in a.boundaries for f in a.boundaries[d]))
check("dim_C = (n-k) t + l",
      all(dim_C(f) == (a.n - a.k) * LAB[c][a.minors[f]][0] + len(LAB[c][a.minors[f]][1])
          for c, a in AMP.items() for d in a.boundaries for f in a.boundaries[d]))
check("the matrix built from a label gives the permutation of the cell",
      all(permutation(label_matrix(LAB[c][a.minors[f]], a.n)) == f
          for c, a in AMP.items() for d in a.boundaries for f in a.boundaries[d]))
number = Counter(c for a in AMP.values() for s in a.spurious.values() for c in s)
check("a removed spurious cell is in at most one boundary of dimension d+1 (one: %d, none: %d)"
      % (number[1], number[0]), set(number) <= {0, 1} and number[1] > 0)

# the figure with all boundaries of A_{5,2}, row by row
FIGURE = """
..12 67345  ..13 62845  ..14 62395  ..15 6234A  ..23 17845
..24 17395  ..25 1734A  ..34 12895  ..35 1284A  ..45 1239A
23.1 63745  34.1 62485  45.1 62359  25.1 65347  13.2 37645
34.2 17485  45.2 17359  51.2 57346  12.3 26845  24.3 14875
45.3 12859  51.3 52846  12.4 26395  23.4 13795  35.4 12598
51.4 52396  12.5 2634A  23.5 1374A  34.5 1248A  41.5 4236A
P..1 63457  P..2 37456  P..3 24856  P..4 23596  P..5 2346A
12+23 36745 12+34 26485 12+45 26359 12+51 56347 23+34 14785
23+45 13759 23+51 53746 34+45 12589 34+51 52486 45+51 52369
P.12 36457  P.23 34756  P.34 24586  P.45 23569  P.51 53467
PP 34567
""".split()


def read_label(s):
    if s == "PP":
        return 2, (), ()
    if s.startswith("P.."):
        return 1, (), (int(s[3]),)
    if s.startswith("P."):
        return 1, ((int(s[2]), int(s[3])),), ()
    if s.startswith(".."):
        return 0, (), (int(s[2]), int(s[3]))
    if "+" in s:
        return 0, tuple((int(x[0]), int(x[1])) for x in s.split("+")), ()
    return 0, ((int(s[0]), int(s[1])),), (int(s[3]),)


figure = {}
for name, perm in zip(FIGURE[::2], FIGURE[1::2]):
    t, lines, points = read_label(name)
    figure[t, frozenset(map(frozenset, lines)), points] = tuple(int(x, 16) for x in perm)
own = {(b[0], frozenset(map(frozenset, b[1])), b[2]): permutation(label_matrix(b, 5))
       for b in labels(2, 5)}
check("the figure for A_{5,2}: all 51 labels and permutations", len(figure) == 51 and figure == own)

# ---------------------------------------------------------------- 3. poset

section("3. The poset of boundaries")


def poset(k, n):
    """For each boundary the bit mask of the boundaries in its closure."""
    items = sorted(((label_dim_A(b), label_minors(b, n)) for b in labels(k, n)))
    masks = [m for _, m in items]
    down = [sum(1 << i for i in range(j + 1) if masks[i] & masks[j] == masks[i])
            for j in range(len(items))]
    even = sum(1 << i for i, (d, _) in enumerate(items) if d % 2 == 0)
    return [d for d, _ in items], down, even


def popcount(x):
    return bin(x).count("1")


def is_eulerian(k, n):
    """Each closed interval has as many elements of odd as of even rank."""
    dims, down, even = poset(k, n)
    N = len(dims)
    up = [0] * N
    for j in range(N):
        d = down[j]
        while d:
            low = d & -d
            up[low.bit_length() - 1] |= 1 << j
            d ^= low
    for j in range(N):
        for i in range(j):
            if down[j] >> i & 1:
                s = down[j] & up[i]
                if 2 * popcount(s & even) != popcount(s):
                    return False
    return True


small = [(k, n) for k, n in CASES if n <= 6] + [(2, 7), (2, 8), (3, 7)]
check("all intervals have as many boundaries of odd as of even dimension (Eulerian)",
      all(is_eulerian(k, n) for k, n in small))
ok = True
for k, n in small:
    dims, down, even = poset(k, n)
    ok = ok and all(2 * popcount(d & even) - popcount(d) == 1 for d in down)
check("each boundary has itself the Euler characteristic 1", ok)
ok = True
for k, n in small:
    dims, down, even = poset(k, n)
    for j, d in enumerate(dims):
        below = [i for i in range(j) if down[j] >> i & 1]
        covers = [i for i in below if not any(i != h and down[h] >> i & 1 for h in below)]
        ok = ok and all(dims[i] == d - 1 for i in covers)
check("the poset is graded by dim_A", ok)

# ---------------------------------------------------------------- 4. counting

section("4. Counting and the generating function")


def type_count(k, n):
    return Counter((b[0], len(b[1]), len(b[2])) for b in labels(k, n))


def table1(n):
    return {(1, 0, 0): 1, (0, 1, 0): n, (0, 0, 1): n}, [n - 1, 1, 0]


def table2(n):
    return ({(2, 0, 0): 1, (1, 1, 0): n, (1, 0, 1): n, (0, 2, 0): comb(n, 2),
             (0, 1, 1): n * (n - 1), (0, 0, 2): comb(n, 2)},
            [2 * n - 4, n - 1, n - 2, 2, 1, 0])


def table3(n):
    return ({(3, 0, 0): 1, (2, 1, 0): n, (2, 0, 1): n, (1, 2, 0): comb(n, 2),
             (1, 1, 1): n * (n - 1), (0, 3, 0): comb(n, 3), (1, 0, 2): comb(n, 2),
             (0, 2, 1): n * comb(n - 1, 2), (0, 1, 2): comb(n, 2) * (n - 2),
             (0, 0, 3): comb(n, 3)},
            [3 * n - 9, 2 * n - 5, 2 * n - 6, n - 1, n - 2, 3, n - 3, 2, 1, 0])


for k, table in ((1, table1), (2, table2), (3, table3)):
    ok = True
    for n in range(k + 2, 11):
        count, dims = table(n)
        ok = ok and count == type_count(k, n)
        ok = ok and dims == [(n - k) * t + l for t, l, p in count]
        ok = ok and sum((-1) ** l * c for (t, l, p), c in count.items()) == 1
    check("table for k = %d: numbers of boundaries, dim_C, and chi = 1 (n <= 10)" % k, ok)


def generating(k, n):
    """Coefficients of x^a y^b from the labels."""
    out = Counter()
    for (t, l, p), c in type_count(k, n).items():
        codim = 2 * k - 2 * t - l
        out[codim, t] += (-1) ** codim * c
    return {q: c for q, c in out.items() if c}


def closed_form(k, n):
    out = Counter()
    for i in range(k + 1):
        for j in range(i + 1):
            out[i + j, k - i] += (-1) ** (i + j) * comb(n, i) * comb(i, j)
    return {q: c for q, c in out.items() if c}


pairs = [(k, n) for n in range(3, 11) for k in range(1, n - 1)]
check("F_{n,k}(x,y) = sum_i (-1)^i C(n,i) y^(k-i) x^i (1-x)^i for n <= 10, all k",
      all(generating(k, n) == closed_form(k, n) for k, n in pairs))
check("chi_{n,k} = F_{n,k}(1,1) = 1",
      all(sum(generating(k, n).values()) == 1 for k, n in pairs))

# ---------------------------------------------------------------- 5. boundary operator

section("5. The boundary operator")
# A product of labels is a monomial y^t e_I x_J: y stands for P_top, the odd symbols e_i for
# the unit lines P_{i,i+1}, and x_j for the points.  By the relation of the paper the line
# P_{i,i+} next to removed points is the sum of the unit lines from i to i+.


def boundary(v, n):
    """del_A on a combination {(t, lines, points): coefficient}."""
    out = Counter()
    for (t, I, J), c in v.items():
        if t:
            for i in range(1, n + 1):
                if i not in I:
                    q = sum(x < i for x in I)
                    out[t - 1, tuple(sorted(I + (i,))), J] += (-1) ** q * t * c
        for q, i in enumerate(I):
            rest = I[:q] + I[q + 1:]
            out[t, rest, tuple(sorted(J + (i,)))] += (-1) ** q * c
            out[t, rest, tuple(sorted(J + (i % n + 1,)))] -= (-1) ** q * c
    return {b: c for b, c in out.items() if c}


def normal_form(b, n):
    """A label as a combination of monomials."""
    t, lines, J = b
    v = {(): 1}
    for i, j in lines:
        arc, x = [i], i % n + 1
        while x != j:
            arc.append(x)
            x = x % n + 1
        w = Counter()
        for I, c in v.items():
            for e in arc:
                w[tuple(sorted(I + (e,)))] += c * (-1) ** sum(x > e for x in I)
        v = w
    return {(t, I, J): c for I, c in v.items() if c}


def random_monomial(n):
    return (RND.randint(0, 3), tuple(sorted(RND.sample(range(1, n + 1), RND.randint(0, 3)))),
            tuple(sorted(RND.choice(range(1, n + 1)) for _ in range(RND.randint(0, 2)))))


def square_is_zero(n):
    v = {random_monomial(n): 1}
    return not boundary(boundary(v, n), n)


check("del_A del_A = 0, also on P_top P_top and P_top P_{i,i+1}",
      all(square_is_zero(n) for n in range(3, 10) for _ in range(30))
      and all(not boundary(boundary({b: 1}, n), n) for n in range(3, 10)
              for b in [(2, (), ())] + [(1, (i,), ()) for i in range(1, n + 1)]))


def one_arc_relation(n):
    """P_{i,j} P_j + P_{j,l} P_j = P_{i,l} P_j for neighbours i, j, l."""
    for j in range(1, n + 1):
        i, l = (j - 2) % n + 1, j % n + 1
        left = Counter({(0, (i,), (j,)): 1})
        left.update({(0, (j,), (j,)): 1})
        if dict(left) != normal_form((0, ((i, l),), (j,)), n):
            return False
    return True


check("the relation that gives the non-generic lines P_{i-1,i+1} P_i",
      all(one_arc_relation(n) for n in range(3, 10)))


def incidence(k, n):
    """del_A of each label as a combination of labels, or None if this is not possible.
    A label with t polygons is divided by t!, as for products of identical factors."""
    L = labels(k, n)
    lead = {}
    for b in L:
        for q in normal_form(b, n):
            lead.setdefault(q, []).append(b)
    out = {}
    for b in L:
        rest = Counter(boundary(normal_form(b, n), n))
        res = {}
        while rest:
            q = next(iter(rest))
            if q not in lead or len(lead[q]) != 1:
                return None
            g = lead[q][0]
            if g in res:
                return None
            nf = normal_form(g, n)
            c = F(rest[q], nf[q])
            for x, y in nf.items():
                rest[x] -= c * y
                if not rest[x]:
                    del rest[x]
            res[g] = c / (b[0] if g[0] < b[0] else 1)
        out[b] = res
    return out


INC = {c: incidence(*c) for c in small}
check("del_A of a boundary is a combination of labels with coefficients +1 and -1",
      all(I is not None and all(c in (1, -1) for r in I.values() for c in r.values())
          for I in INC.values()))
ok = True
for k, n in small:
    m = {b: label_minors(b, n) for b in labels(k, n)}
    for b in m:
        covers = {g for g in m if label_dim_A(g) == label_dim_A(b) - 1 and m[g] & m[b] == m[g]}
        ok = ok and INC[k, n] is not None and set(INC[k, n][b]) == covers
check("these labels are exactly the boundaries of dimension d-1 in the poset", ok)
ok = True
for k, n in small:
    if INC[k, n] is None:
        ok = False
        continue
    reach = {b for b in INC[k, n] if b[0] == k}
    todo = list(reach)
    while todo:
        for g in INC[k, n][todo.pop()]:
            if g not in reach:
                reach.add(g)
                todo.append(g)
    ok = ok and len(reach) == len(INC[k, n])
check("starting from the top cell, del_A generates all boundaries", ok)


def betti(k, n):
    by = defaultdict(list)
    for b in labels(k, n):
        by[label_dim_A(b)].append(b)
    rk = {0: 0, 2 * k + 1: 0}
    for d in range(1, 2 * k + 1):
        pos = {b: i for i, b in enumerate(by[d - 1])}
        M = []
        for b in by[d]:
            row = [0] * len(pos)
            for g, c in INC[k, n][b].items():
                row[pos[g]] = int(c)
            M.append(row)
        rk[d] = rank(M)
    return [len(by[d]) - rk[d] - rk[d + 1] for d in range(2 * k + 1)]


check("the homology of del_A is that of a ball: Betti numbers 1, 0, 0, ... (extra check)",
      all(INC[k, n] is not None and betti(k, n) == [1] + [0] * (2 * k)
          for k, n in small if n <= 6))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
