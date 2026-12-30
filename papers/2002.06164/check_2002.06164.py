#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2002.06164
T. Lukowski, M. Parisi, L. K. Williams, "The positive tropical Grassmannian, the hypersimplex,
and the m=2 amplituhedron"

Run:   python check_2002.06164.py [n]
n      7 (default): all tables up to n = 7;  8 or 9: also the entries of the last table for this n

Only the standard library is needed (Python 3.8 or newer).  Dissections of the hypersimplex are
exact covers by unit simplices; ranks are computed modulo the prime 2^61-1.
"""
import random
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations, permutations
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
    if len(sys.argv) == 2 and sys.argv[1] in ("7", "8", "9"):
        return int(sys.argv[1])
    print("usage: python check_2002.06164.py [n]   with n = 7, 8 or 9")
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


# ---------------------------------------------------------------- decorated permutations

def perm(values, loops=()):
    """A printed permutation as bounded affine permutation; underlined fixed points are loops."""
    n = len(values)
    return tuple(v if v > a or (v == a and a in loops) else v + n for a, v in enumerate(values, 1))


def loopless(f):
    return all(f[a - 1] > a for a in range(1, len(f) + 1))


def coloopless(f):
    return all(f[a - 1] < a + len(f) for a in range(1, len(f) + 1))


def hat(f, half=1):
    """T-duality: hat f(i) = f(i - m/2)."""
    n = len(f)
    return tuple(f[(i - half) % n] + n * ((i - half) // n) for i in range(n))


def check_hat(f, half=1):
    n = len(f)
    return tuple(f[(i + half) % n] + n * ((i + half) // n) for i in range(n))


def inverse(f):
    n, g = len(f), {}
    for a, b in enumerate(f, 1):
        g[(b - 1) % n + 1] = a + n - n * ((b - 1) // n)
    return tuple(g[a] for a in range(1, n + 1))


def rotate(f, t):
    """sigma^t: i -> f(i+t) - t."""
    n = len(f)
    return tuple(f[(i + t) % n] + n * ((i + t) // n) - t for i in range(n))


_bases = {}


def bases(f):
    if f not in _bases:
        _bases[f] = minors_of_cell(f)
    return _bases[f]


def components(f):
    """Connected components of the positroid, from its bases."""
    n, k = len(f), helicity(f)
    sets = {frozenset(I) for q, I in enumerate(subsets(k, n)) if bases(f) >> q & 1}
    root = list(range(n + 1))

    def find(i):
        while root[i] != i:
            i = root[i]
        return i
    for B in sets:
        for i in B:
            for j in range(1, n + 1):
                if j not in B and find(i) != find(j) and (B - {i}) | {j} in sets:
                    root[find(i)] = find(j)
    return len({find(i) for i in range(1, n + 1)})


def stabilized_interval_free(f):
    n = len(f)
    return not any(sorted((f[(a + i) % n] - 1) % n for i in range(l)) == sorted((a + i) % n for i in range(l))
                   for l in range(1, n) for a in range(n))


# ---------------------------------------------------------------- the hypersimplex as a union of unit simplices

class Hypersimplex:
    """Delta_{K,n} is cut by the hyperplanes x_i+...+x_j = integer into simplices of equal volume.
    They correspond to the cyclic orders of the fractional parts of y_i = x_1+...+x_i.  Positroid
    polytopes are unions of these simplices, stored as bit masks."""

    def __init__(self, K, n):
        self.K, self.n = K, n
        self.index = {frozenset(I): q for q, I in enumerate(subsets(K, n))}
        self.orders = []
        for w in permutations(range(1, n)):
            pos = [0] * n
            for p, i in enumerate(w, 1):
                pos[i] = p
            if sum(pos[i] < pos[i - 1] for i in range(n)) == K:
                self.orders.append(tuple(pos))
        self.number = {pos: q for q, pos in enumerate(self.orders)}
        self.vertices = []                     # vertices of every simplex, as a mask of K-subsets
        for pos in self.orders:
            mask = 0
            for t in range(n):
                y = [int(p >= t) for p in pos]
                x = [int(pos[i] < pos[i - 1]) + y[i] - y[i - 1] for i in range(n)]
                mask |= 1 << self.index[frozenset(i if i else n for i in range(n) if x[i])]
            self.vertices.append(mask)
        self.by_vertices = {m: q for q, m in enumerate(self.vertices)}
        self.full = (1 << len(self.orders)) - 1
        # walls: exchange the elements at two neighbouring positions
        self.walls, self.around, number = [], [[] for _ in self.orders], {}
        for q, pos in enumerate(self.orders):
            at = sorted(range(n), key=lambda i: pos[i])
            for p in range(n):
                a, b = at[p], at[(p + 1) % n]
                if (a - b) % n in (1, n - 1):
                    continue                   # x_i = 0 or 1: the boundary of the hypersimplex
                new = list(pos)
                new[a], new[b] = pos[b], pos[a]
                new = tuple((x - new[0]) % n for x in new)
                r = self.number[new]
                key = (min(q, r), max(q, r), min(a, b), max(a, b))
                if key not in number:
                    number[key] = len(self.walls)
                    lo, hi = sorted((a, b))
                    total = sum((pos[i] - pos[i - 1]) % n for i in range(lo + 1, hi + 1))
                    self.walls.append((lo, hi, round(total / n)))
                self.around[q].append((number[key], r, total_side(pos, a, b, n)))
        self.cache = {}

    def polytope(self, f):
        """The simplices all of whose vertices are bases."""
        if f not in self.cache:
            B = bases(f)
            self.cache[f] = sum(1 << q for q, v in enumerate(self.vertices) if v & B == v)
        return self.cache[f]

    def facets(self, mask):
        """Interior facets: {(hyperplane, side): mask of walls}."""
        out = defaultdict(int)
        x = mask
        while x:
            q = (x & -x).bit_length() - 1
            x &= x - 1
            for w, r, side in self.around[q]:
                if not mask >> r & 1:
                    out[self.walls[w], side] |= 1 << w
        return dict(out)


def total_side(pos, a, b, n):
    """On which side of the hyperplane y_hi - y_lo = integer lies the simplex?"""
    lo, hi = sorted((a, b))
    total = sum((pos[i] - pos[i - 1]) % n for i in range(lo + 1, hi + 1))
    return 1 if total > n * round(total / n) else -1


def tilings(H, polytopes):
    """All sets of these polytopes with disjoint interiors that cover the hypersimplex."""
    containing = [[(m, name) for name, m in polytopes.items() if m >> q & 1] for q in range(len(H.orders))]
    out = []

    def extend(covered, chosen):
        if covered == H.full:
            out.append(tuple(chosen))
            return
        q = (~covered & covered + 1).bit_length() - 1
        for m, name in containing[q]:
            if not m & covered:
                extend(covered | m, chosen + [name])
    extend(0, [])
    return out


def good_dissections(H, polytopes, count=False):
    """Dissections in which polytopes that share a wall share a full facet.  Every open facet is
    completed by one of the polytopes with the same facet on the other side."""
    facets = {name: H.facets(m) for name, m in polytopes.items()}
    behind = defaultdict(list)
    for name, F in facets.items():
        for (h, side), w in F.items():
            behind[w, side].append(name)
    out, total = [], 0

    def extend(covered, chosen, open_, walls):
        nonlocal total
        if not open_:
            total += 1
            if not count:
                out.append(tuple(chosen))
            return
        w, side = next(iter(open_.items()))
        for name in behind[w, side]:
            m = polytopes[name]
            if m & covered:
                continue
            new, now = dict(open_), walls
            for (h, s), v in facets[name].items():
                if v in new and new[v] == s:
                    del new[v]
                    now &= ~v
                elif v & now:
                    break
                else:
                    new[v] = -s
                    now |= v
            else:
                extend(covered | m, chosen + [name], new, now)
    for name, m in polytopes.items():
        if m & 1:
            F = facets[name]
            walls = 0
            for v in F.values():
                walls |= v
            extend(m, [name], {v: -s for (h, s), v in F.items()}, walls)
    return total if count else out


section("1. Positroid polytopes")
CELLS = {(k, n): cells(k, n) for n in range(3, 8) for k in range(1, n)}


def is_matroid(sets):
    return all(any((A - {a}) | {b} in sets for b in B - A) for A in sets for B in sets for a in A - B)


def bad_square(sets, k, n):
    """Is there a face with the vertices Sab, Sad, Sbc, Scd, a<b<c<d ?"""
    for q in combinations(range(1, n + 1), 4):
        a, b, c, d = q
        for S in combinations([x for x in range(1, n + 1) if x not in q], k - 2):
            found = {p for p in combinations(q, 2) if frozenset(S + p) in sets}
            if found >= {(a, b), (a, d), (b, c), (c, d)} and len(found) < 6:      # a diagonal is missing
                return True
    return False


def is_positroid(mask, k, n, table={}):
    if (k, n) not in table:
        table[k, n] = {bases(f) for f in CELLS[k, n]}
    return mask in table[k, n]


def mask_of(sets, k, n):
    return sum(1 << q for q, I in enumerate(subsets(k, n)) if frozenset(I) in sets)


ok, number = True, 0
for k, n in ((2, 4), (2, 5)):
    every = [frozenset(I) for I in subsets(k, n)]
    for m in range(1, 1 << len(every)):
        M = {I for q, I in enumerate(every) if m >> q & 1}
        if is_matroid(M):
            number += 1
            ok = ok and is_positroid(m, k, n) != bad_square(M, k, n)
some = Counter()
for _ in range(1500):                          # matroids of random matrices with many vanishing minors
    C = [[RND.choice((0, 0, 1, 1, 2, -1)) for _ in range(6)] for _ in range(3)]
    if rank(C) == 3:
        M = {frozenset(I) for I in subsets(3, 6) if det([[r[i - 1] for i in I] for r in C])}
        good = is_positroid(mask_of(M, 3, 6), 3, 6)
        some[good] += 1
        ok = ok and good != bad_square(M, 3, 6)
check("a matroid is a positroid if and only if its polytope has no square face Sab, Sad, Sbc, Scd: all %d matroids"
      " on (2,4), (2,5), and samples on (3,6)" % number, ok and min(some.values()) > 100)


def face_is_positroid(f):
    """All faces x_i+...+x_j = r_ij of the polytope are positroid polytopes of cells in the closure."""
    k, n = helicity(f), len(f)
    names = [set(I) for I in subsets(k, n)]
    for i in range(n):
        for l in range(1, n):
            part = {(i + s) % n + 1 for s in range(l)}
            r = max(len(part & I) for q, I in enumerate(names) if bases(f) >> q & 1)
            face = sum(1 << q for q, I in enumerate(names) if bases(f) >> q & 1 and len(part & I) == r)
            if not is_positroid(face, k, n):
                return False
    return True


SMALL = [f for (k, n), c in CELLS.items() if n <= 6 for f in c]
check("the faces x_i + ... + x_j = r_ij of positroid polytopes are positroid polytopes (n <= 6)",
      all(map(face_is_positroid, SMALL)))
COMP = {f: components(f) for f in SMALL}


def polytope_dimension(f):
    k, n = helicity(f), len(f)
    return rank([[int(i in I) for i in range(1, n + 1)] for q, I in enumerate(subsets(k, n)) if bases(f) >> q & 1]) - 1


check("dim Gamma = n - c for c connected components, and dim S >= n - c (n <= 6)",
      all(polytope_dimension(f) == len(f) - c <= dim_C(f) for f, c in COMP.items()))
check("a positroid is connected if and only if its permutation is stabilized-interval-free (n <= 6)",
      all((c == 1) == stabilized_interval_free(f) for f, c in COMP.items()))


def moment_rank(f):
    """Rank of the algebraic moment map on the cell."""
    k, n = helicity(f), len(f)
    C, dC = point(f)
    names = subsets(k, n)
    minor = lambda M, I: [[r[i - 1] for i in I] for r in M]
    p = [det(minor(C, I)) for I in names]
    rows = []
    for d in dC:
        dp = [sum(det([minor(d, I)[r] if r == s else minor(C, I)[r] for r in range(k)]) for s in range(k)) for I in names]
        x, dx, N, dN = [0] * n, [0] * n, sum(p), sum(dp)
        for I, a, b in zip(names, p, dp):
            for i in I:
                x[i - 1] += a
                dx[i - 1] += b
        rows.append([(u * N - v * dN) % P for u, v in zip(dx, x)])
    return rank(rows) if rows else 0


check("the moment map has rank n - c on every cell; it can be injective only if dim S = n - c (n <= 5)",
      all(moment_rank(f) == len(f) - c for f, c in COMP.items() if len(f) <= 5))

section("2. T-duality")
ok = True
for (k, n), c in CELLS.items():
    if (k + 1, n) in CELLS:
        up, down = [f for f in CELLS[k + 1, n] if loopless(f)], {f for f in c if coloopless(f)}
        ok = ok and {hat(f) for f in up} == down and len(up) == len(down)
        ok = ok and all(dim_C(hat(f)) - 2 * k == dim_C(f) - (n - 1) and check_hat(hat(f)) == f for f in up)
check("a bijection of loopless cells of Gr_{k+1,n} and coloopless cells of Gr_{k,n}, with "
      "dim - 2k = dim - (n-1) (n <= 7)", ok)
ok = True
for half in (2, 3):
    for (k, n), c in CELLS.items():
        if k > half:
            low = [f for f in c if all(f[a] >= a + 1 + half for a in range(n))]
            image_ = [hat(f, half) for f in low]
            ok = ok and all(helicity(g) == k - half and all(g[a] <= a + 1 + n - half for a in range(n)) and
                            dim_C(g) - 2 * half * (k - half) == dim_C(f) - half * (n - half) for f, g in zip(low, image_))
check("general m: dim - mk = dim - m/2 (n-m/2) for m = 4 and 6 (n <= 7)", ok)


def Q_matrix(lam):
    """The matrix Q for a generic m/2-plane."""
    h, n = len(lam), len(lam[0])
    Q = [[0] * n for _ in range(n)]
    for b in range(n):
        columns = [(b - h + i) % n for i in range(h + 1)]
        for i in range(h + 1):
            rest = [columns[j] for j in range(h + 1) if j != i]
            Q[columns[i]][b] = (Q[columns[i]][b] + (-1) ** i * det([[r[c] for c in rest] for r in lam])) % P
    return Q


ok = True
for half, top in ((1, 6), (2, 6)):
    for (k, n), c in CELLS.items():
        if half < k and n <= top:
            for f in c:
                if all(f[a] >= a + 1 + half for a in range(n)):
                    C, _ = point(f)
                    lam = mul(random_matrix(half, k), C)
                    Q = Q_matrix(lam)
                    image_ = mul(C, Q)
                    basis_ = [r for r in reduce_rows(image_)[0] if any(r)]
                    ok = ok and not any(map(any, mul(lam, Q))) and rank(Q) == n - half
                    ok = ok and len(basis_) == k - half and permutation(basis_) == hat(f, half)
check("lambda Q = 0, rank Q = n - m/2, and C -> C Q maps S_pi to the cell of pi-hat (m = 2 and 4, all cells, n <= 6)", ok)
ok = True
for n in range(4, 8):
    for k in range(1, n - 1):
        C = random_matrix(k + 1, n)
        lam = C[0]
        D = mul(C, Q_matrix([lam]))[1:]
        for a in range(1, n - k + 1):          # columns a-1,...,a+k-1, counted from 0
            product = 1
            for j in range(a, a + k - 1):
                product = product * lam[j] % P
            left = det([r[a:a + k] for r in D])
            ok = ok and left == (-1) ** k * product * det([r[a - 1:a + k] for r in C]) % P
check("relation between consecutive minors of C and C Q for m = 2 (n <= 7)", ok)


def ipre(f):
    n = len(f) + 1
    v = [(x - 1) % (n - 1) + 1 for x in f]
    return perm(v[:-1] + [n, v[-1]], [a for a, x in enumerate(f, 1) if x == a])


def iinc(f):
    n = len(f) + 1
    v = [(x - 1) % (n - 1) + 1 for x in f]
    return perm([n if x == n - 1 else x for x in v] + [n - 1], [a for a, x in enumerate(f, 1) if x == a])


def Ipre(f):
    n = len(f) + 1
    v = [(x - 1) % (n - 1) + 1 for x in f]
    return perm(v + [n], [a for a, x in enumerate(f, 1) if x == a] + [n])


def Iinc(f):
    n = len(f) + 1
    v = [(x - 1) % (n - 1) + 1 for x in f]
    h = v.index(n - 1) + 1
    new = {j: v[j - 1] for j in range(1, n)}
    new.update({1: n - 1, h: n, n: v[0]})
    return perm([new[j] for j in range(1, n + 1)], [a for a, x in enumerate(f, 1) if x == a])


def base_sets(f):
    return {frozenset(I) for q, I in enumerate(subsets(helicity(f), len(f))) if bases(f) >> q & 1}


ok = True
for (k, m), c in CELLS.items():                # m = n - 1
    if m <= 6:
        n = m + 1
        for f in c:
            if f[-1] != m:                     # no loop at n-1
                B = base_sets(f)
                ok = ok and base_sets(ipre(f)) == B | {(I - {m}) | {n} for I in B if m in I}
            if f[-1] != 2 * m:                 # no coloop at n-1
                B = base_sets(f)
                ok = ok and base_sets(iinc(f)) == {I | {n} for I in B} | {I | {m} for I in B if m not in I}
check("i_pre and i_inc on permutations agree with the bases in the proof of the recursion (n <= 7)", ok)
ok = True
for (k, m), c in CELLS.items():
    if m <= 6:
        for f in c:
            if loopless(f) and f[-1] != 2 * m:
                ok = ok and hat(ipre(f)) == Ipre(hat(f)) and hat(iinc(f)) == Iinc(hat(f))
check("T-duality intertwines them with I_pre and I_inc for the amplituhedron (n <= 7)", ok)
check("examples: (4,1,2,3) and (2,4,1,3), (3,1,4,2) give the printed cells for Delta_{3,5}",
      [ipre(perm((4, 1, 2, 3))), iinc(perm((2, 4, 1, 3))), iinc(perm((3, 1, 4, 2)))]
      == [perm((4, 1, 2, 5, 3)), perm((2, 5, 1, 3, 4)), perm((3, 1, 5, 2, 4))])
check("examples: (3,4,1,2) and (3,_2,4,1), (2,3,1,_4) give the printed cells for A_{5,2,2}, the T-duals of the former",
      [Ipre(perm((3, 4, 1, 2))), Iinc(perm((3, 2, 4, 1), [2])), Iinc(perm((2, 3, 1, 4), [4]))]
      == [perm((3, 4, 1, 2, 5), [5]), perm((4, 2, 5, 1, 3), [2]), perm((4, 3, 1, 5, 2))]
      == [hat(perm(p)) for p in ((4, 1, 2, 5, 3), (2, 5, 1, 3, 4), (3, 1, 5, 2, 4))])

section("3. Dualities")


def U_tilde(f):
    """(U pi)(i) = pi^-1(i-1) - 1 modulo n; fixed points are loops."""
    n = len(f)
    where = {(b - 1) % n: a for a, b in enumerate(f, 1)}
    v = [(where[(i - 2) % n] - 2) % n + 1 for i in range(1, n + 1)]
    return perm(v, range(1, n + 1))


def U_galashin_lam(f):
    """(U_{k,n} pi)(i) = pi^-1(i+k) + (n-k-2) modulo n; fixed points are loops."""
    n, k = len(f), helicity(f)
    where = {(b - 1) % n: a for a, b in enumerate(f, 1)}
    v = [(where[(i + k - 1) % n] + n - k - 2 - 1) % n + 1 for i in range(1, n + 1)]
    return perm(v, range(1, n + 1))


ok = True
for (k, n), c in CELLS.items():
    for f in c:
        ok = ok and base_sets(inverse(f)) == {frozenset(range(1, n + 1)) - I for I in base_sets(f)} if n <= 6 else ok
        if coloopless(f) and loopless(inverse(check_hat(f))) and k + 2 <= n:
            u = hat(inverse(check_hat(f)))
            ok = ok and U_tilde(f) == u and helicity(u) == n - k - 2
check("pi^-1 is the dual positroid (n <= 6), and U pi-hat = hat(pi^-1) is the printed map (n <= 7)", ok)
ok = True
for (k, n), c in CELLS.items():
    for f in c:
        if coloopless(f) and loopless(inverse(check_hat(f))) and k + 2 <= n:
            ok = ok and U_tilde(f) == rotate(U_galashin_lam(f), -(k + 1))
check("it is the parity duality of Galashin and Lam up to a cyclic shift, U = sigma^-(k+1) o U_{k,n} (n <= 7)", ok)
ok = True
for half in (1, 2, 3):
    for (k1, n), c in CELLS.items():
        k = k1 - half
        for f in c if k > 0 else []:
            if all(f[a] >= a + 1 + half for a in range(n)) and all(x >= a + 1 + half for a, x in enumerate(inverse(f))):
                g = hat(f, half)
                u = hat(inverse(f), half)
                where = {b: a for a, b in enumerate(g, 1)}
                full = {b + s * n: a + s * n for b, a in where.items() for s in (-2, -1, 0, 1, 2)}
                gl = tuple(full[i + k] + n - k - 2 * half for i in range(1, n + 1))
                ok = ok and gl == rotate(u, k + half)
check("general m: U_{k,n,m} = sigma^(k+m/2) o U (m = 2, 4, 6, n <= 7)", ok)

section("4. Positroid tiles and non-intersecting triangles")


def polygon_triangulations(corners):
    if len(corners) < 3:
        return [[]]
    a, b = corners[0], corners[-1]
    return [left + [(a, corners[i], b)] + right for i in range(1, len(corners) - 1)
            for left in polygon_triangulations(corners[:i + 1]) for right in polygon_triangulations(corners[i:])]


def triangle_matrix(triangles, n):
    return [[RND.randrange(1, P) if i in t else 0 for i in range(1, n + 1)] for t in triangles]


def trips(triangulation, black, n):
    """Trip permutation of the dual tree: turn at the vertices, to opposite sides for black and white.
    The boundary vertex i is the side (i,i+1) of the polygon."""
    out = []
    sides = lambda t: [(t[0], t[1]), (t[1], t[2]), (t[0], t[2])]
    owner = defaultdict(list)
    for t in triangulation:
        for s in sides(t):
            owner[s].append(t)
    side = {i: tuple(sorted((i, i % n + 1))) for i in range(1, n + 1)}
    name = {s: i for i, s in side.items()}
    for i in range(1, n + 1):
        s, t = side[i], owner[side[i]][0]
        while True:
            s = sides(t)[(sides(t).index(s) + (2 if t in black else 1)) % 3]
            if len(owner[s]) == 1:
                break
            t = next(u for u in owner[s] if u != t)
        out.append(name[s])
    return tuple(out)


TILE_LABEL = {}                                # tile of the hypersimplex -> triangles


def tiles_of(k, n):
    """{cell of Gr_{k+1,n}: triangles}; also tests the bijection of the paper."""
    found, same = {}, True
    for T in polygon_triangulations(tuple(range(1, n + 1))):
        for black in combinations(T, k):
            f_hat = permutation(triangle_matrix(black, n))
            f = check_hat(f_hat)
            same = same and perm(trips(T, black, n)) == f
            found.setdefault(f, black)
    TILE_LABEL[k, n] = found
    direct = {f for f in CELLS[k + 1, n] if dim_C(f) == n - 1 and loopless(f) and coloopless(f) and stabilized_interval_free(f)}
    return same and set(found) == direct


CASES = [(k, n) for n in range(4, 8) for k in range(1, n - 2)]
check("tiles of the hypersimplex <-> k non-intersecting triangles in an n-gon <-> plabic trees; the matrix with one row "
      "for each triangle is in the T-dual cell (n <= 7)", all([tiles_of(*c) for c in CASES]))
check("example pi = (4,7,1,6,_5,3,2) and its T-dual (7,1,6,5,3,2,4)",
      check_hat(perm((4, 7, 1, 6, 5, 3, 2), [5])) == perm((7, 1, 6, 5, 3, 2, 4)) in TILE_LABEL[3, 7])


def amplituhedron_rank(f):
    """dim Z_pi for m = 2."""
    n, k = len(f), helicity(f)
    C, dC = point(f)
    Z = random_matrix(n, k + 2)
    lt = mul(Z, tr(kernel(mul(C, Z), k + 2)))
    return rank([sum(mul(d, lt), []) for d in dC]) if dC else 0


ok = True
for (k, n) in CASES:
    if n <= 6:
        for f in CELLS[k + 1, n]:
            c = COMP[f]
            if loopless(f) and dim_C(f) == n - c:
                g = hat(f)
                ok = ok and dim_C(g) == 2 * k + 1 - c == amplituhedron_rank(g)
check("loopless cells with dim S = n - c: the T-dual cell and its image under Z have the dimension 2k+1-c (n <= 6)", ok)

section("5. Tilings and dissections of the hypersimplex")
HYPER, CONNECTED, TILES, ALL_TILINGS = {}, {}, {}, {}


def prepare(k, n, everything=True):
    H = HYPER[k, n] = Hypersimplex(k + 1, n)
    source = CELLS[k + 1, n] if (k + 1, n) in CELLS else cells(k + 1, n)
    CONNECTED[k, n] = {f: H.polytope(f) for f in source if loopless(f) and coloopless(f)
                       and (everything or dim_C(f) == n - 1) and stabilized_interval_free(f)}
    TILES[k, n] = {f: m for f, m in CONNECTED[k, n].items() if dim_C(f) == n - 1}


def eulerian(n, k):
    return sum((-1) ** i * comb(n + 1, i) * (k + 1 - i) ** n for i in range(k + 1))


for c in CASES:
    prepare(*c)
    ALL_TILINGS[c] = tilings(HYPER[c], TILES[c])
check("Delta_{k+1,n} consists of A(n-1,k) unit simplices, Eulerian numbers (n <= 7)",
      all(len(HYPER[k, n].orders) == eulerian(n - 1, k) for k, n in CASES))


def halfspaces(H, f):
    """The simplices that satisfy x_i + ... + x_j <= r_ij, tested at interior points."""
    k, n, out = H.K, H.n, 0
    names = [set(I) for q, I in enumerate(subsets(k, n)) if bases(f) >> q & 1]
    limits = [(i, l, max(len({(i + s) % n + 1 for s in range(l)} & I) for I in names)) for i in range(n) for l in range(1, n)]
    for q, pos in enumerate(H.orders):
        x = [(pos[(i + 1) % n] - pos[i]) % n for i in range(n)]
        out |= all(sum(x[(i + s) % n] for s in range(l)) <= n * r for i, l, r in limits) << q
    return out


check("the positroid polytopes are unions of these simplices: vertices and inequalities agree (n <= 6)",
      all(halfspaces(HYPER[c], f) == m for c in CASES if c[1] <= 6 for f, m in CONNECTED[c].items()))
CATALAN = lambda n: comb(2 * n, n) // (n + 1)
check("numbers of tilings: C_{n-2} for k = 1 (n <= 7), 5 for (2,5), 120 for (2,6), 14 for (3,6)",
      all(len(ALL_TILINGS[1, n]) == CATALAN(n - 2) for n in range(4, 8)) and
      [len(ALL_TILINGS[c]) for c in ((2, 5), (2, 6), (3, 6))] == [5, 120, 14])
check("number of tilings for (2,7) and (3,7): %d and %d (the table has 3073)" % (len(ALL_TILINGS[2, 7]), len(ALL_TILINGS[3, 7])),
      len(ALL_TILINGS[2, 7]) == len(ALL_TILINGS[3, 7]) == 13153)
TILING_SETS = {c: {frozenset(t) for t in ts} for c, ts in ALL_TILINGS.items()}


def recursion(k, n):
    """i_pre and i_inc of all pairs of tilings are tilings."""
    first = ALL_TILINGS[k, n - 1] if (k, n - 1) in ALL_TILINGS else [(perm((n - 1,) + tuple(range(1, n - 1))),)]
    second = ALL_TILINGS[k - 1, n - 1] if k > 1 else [(perm(tuple(range(2, n)) + (1,)),)]
    return {frozenset([ipre(f) for f in a] + [iinc(f) for f in b]) for a in first for b in second}


BCFW = {(k, n): recursion(k, n) for k, n in CASES if n >= 5}
check("the BCFW recursion gives tilings of Delta_{k+1,n} (n <= 7), for all pairs of tilings of the two parts",
      all(s <= TILING_SETS[c] for c, s in BCFW.items()))


def two_split(c, t):
    """Is the tiling cut by x_i + x_{i+1} = 1 for some i?"""
    H, n = HYPER[c], c[1]
    for i in range(n):
        low = sum(1 << q for q, pos in enumerate(H.orders) if (pos[(i + 2) % n] - pos[i]) % n + 0 ==
                  sum((pos[(i + s + 1) % n] - pos[(i + s) % n]) % n for s in (0, 1)))
        if all(TILES[c][f] & low in (0, TILES[c][f]) for f in t):
            return True
    return False


SPLIT = {c: sum(two_split(c, t) for t in ALL_TILINGS[c]) for c in CASES if c[1] <= 6}
check("every tiling for n = 5 comes from the recursion; for Delta_{3,6} some do not (%d of 120 have no 2-split)"
      % (120 - SPLIT[2, 6]), all(SPLIT[c] == len(ALL_TILINGS[c]) for c in SPLIT if c[1] == 5) and SPLIT[2, 6] < 120)
check("Grassmannian duality and cyclic shifts map tilings to tilings (n <= 6, and pi^-1 for n = 7)",
      all({frozenset(map(inverse, t)) for t in s} == TILING_SETS[n - k - 2, n] for (k, n), s in TILING_SETS.items())
      and all({frozenset(rotate(f, 1) for f in t) for t in s} == s for (k, n), s in TILING_SETS.items() if n <= 6))
GOOD = {c: good_dissections(HYPER[c], CONNECTED[c]) for c in CASES}
GOOD_TILINGS = {c: [d for d in GOOD[c] if all(f in TILES[c] for f in d)] for c in CASES}
check("numbers of good tilings: C_{n-2} for k = 1, 5 for (2,5), 48 for (2,6), 14 for (3,6), 693 for (2,7) and (3,7)",
      all(len(GOOD_TILINGS[1, n]) == CATALAN(n - 2) for n in range(4, 8)) and
      [len(GOOD_TILINGS[c]) for c in ((2, 5), (2, 6), (3, 6), (2, 7), (3, 7))] == [5, 48, 14, 693, 693])
check("good tilings are tilings (n <= 7)", all({frozenset(d) for d in GOOD_TILINGS[c]} <= TILING_SETS[c] for c in CASES))


def coloured_trees(k, n):
    return {frozenset(check_hat(permutation(triangle_matrix(b, n))) for b in combinations(T, k))
            for T in polygon_triangulations(tuple(range(1, n + 1)))}


check("the C_{n-2} trees with k black vertices in all possible ways give C_{n-2} different good tilings (n <= 7)",
      all(len(s) == CATALAN(n - 2) and s <= {frozenset(d) for d in GOOD_TILINGS[k, n]}
          for k, n in CASES for s in [coloured_trees(k, n)]))

section("6. Positive tropical Grassmannian")


def three_term(vector, K, n, positive=True):
    """The (positive) tropical three-term Plucker relations for {subset: value}."""
    for q in combinations(range(1, n + 1), 4):
        a, b, c, d = q
        for S in combinations([x for x in range(1, n + 1) if x not in q], K - 2):
            v = lambda x, y: vector[frozenset(S + (x, y))]
            cross, ab, ad = v(a, c) + v(b, d), v(a, b) + v(c, d), v(a, d) + v(b, c)
            low = min(ab, ad)
            if cross != low and (positive or not ab == ad <= cross):
                return False
    return True


class Regular:
    """Heights on the vertices of Delta_{K,n} and the subdivisions that they induce."""

    def __init__(self, case):
        self.case, (k, n) = case, case
        self.H, self.K, self.n = HYPER[case], k + 1, n
        self.names = subsets(k + 1, n)
        self.incidence = [[int(i in I) for i in range(1, n + 1)] for I in self.names]
        self.frames, self.rows = {}, {}

    def frame(self, q):
        """e_I in terms of the vertices of simplex q (integers, since the simplices are unimodular)."""
        if q not in self.frames:
            at = [i for i in range(len(self.names)) if self.H.vertices[q] >> i & 1]
            red, _ = reduce_rows([list(col) for col in zip(*([self.incidence[i] for i in at] + self.incidence))])
            table = [[red[r][len(at) + j] for r in range(len(at))] for j in range(len(self.names))]
            self.frames[q] = at, [[(i, x if x < P // 2 else x - P) for i, x in zip(at, row) if x] for row in table]
        return self.frames[q]

    def excess(self, q, P_):
        """P minus the affine function that agrees with P on the vertices of simplex q."""
        _, table = self.frame(q)
        return [x - sum(c * P_[i] for i, c in row) for x, row in zip(P_, table)]

    def conditions(self, f):
        """Linear conditions on P for being affine on the polytope of f."""
        if f not in self.rows:
            q = (CONNECTED[self.case][f] & -CONNECTED[self.case][f]).bit_length() - 1
            _, table = self.frame(q)
            rows = []
            for j in range(len(self.names)):
                if bases(f) >> j & 1:
                    row = [0] * len(self.names)
                    row[j] += 1
                    for i, c in table[j]:
                        row[i] -= c
                    if any(row):
                        rows.append(row)
            self.rows[f] = rows
        return self.rows[f]

    def space(self, dissection):
        """Basis of the heights that are affine on all pieces."""
        return kernel(sum((self.conditions(f) for f in dissection), []) or [[0] * len(self.names)], len(self.names))

    def ray(self, dissection):
        """For a coarsest subdivision: the height, zero on the first piece, positive integers elsewhere."""
        f = dissection[0]
        q = (CONNECTED[self.case][f] & -CONNECTED[self.case][f]).bit_length() - 1
        for w in self.space(dissection):
            w = self.excess(q, w)
            values = [x % P for x in w if x % P]
            if values:
                c = pow(values[0], -1, P)
                for m in range(1, 7):
                    v = [x * c * m % P for x in w]
                    v = [x if x < P // 2 else x - P for x in v]
                    if max(map(abs, v)) < 100:
                        return v if min(v) >= 0 else [-x for x in v]
        return None

    def induces(self, P_, dissection):
        """Is the regular subdivision of P this dissection?"""
        for f in dissection:
            m = CONNECTED[self.case][f]
            e = self.excess((m & -m).bit_length() - 1, P_)
            if any((x == 0) != bool(bases(f) >> j & 1) or x < 0 for j, x in enumerate(e)):
                return False
        return True

    def positroidal(self, P_):
        """Is every piece of the subdivision D_P a positroid polytope?  Such pieces are unions of the
        simplices, so that every simplex must lie in a piece."""
        for q in range(len(self.H.orders)):
            e = self.excess(q, P_)
            if min(e) < 0 or not is_positroid(sum(1 << j for j, x in enumerate(e) if x == 0), self.K, self.n):
                return False
        return True


def orbits(case):
    """Representatives of the good dissections under rotations and the reflection of the n-gon, with their orbits."""
    k, n = case
    G = {frozenset(d) for d in GOOD[case]}

    def reflect(f):                            # i -> n+1-i reverses the order: the reversed positroid
        table = {i: n + 1 - i for i in range(1, n + 1)}
        g = {}
        for a, b in enumerate(inverse(f), 1):
            g[table[a]] = (table[(b - 1) % n + 1])
        return perm([g[i] for i in range(1, n + 1)])
    out, closed = [], True
    memo = {}
    for f in CONNECTED[case]:
        memo[f] = [rotate(f, t) for t in range(n)] + [rotate(reflect(f), t) for t in range(n)]
    while G:
        d = next(iter(G))
        orbit = {frozenset(memo[f][s] for f in d) for s in range(2 * n)}
        closed = closed and orbit <= G
        G -= orbit
        out.append((sorted(d), orbit))
    return out, closed


REG, RAYS, FVECTOR = {}, {}, {}
MAIN = [(1, 5), (2, 5), (1, 6), (2, 6), (3, 6), (2, 7)]
all_regular = all_tropical = symmetric = True
for case in MAIN:
    k, n = case
    R = REG[case] = Regular(case)
    reps, closed = orbits(case)
    symmetric = symmetric and closed
    dims = Counter()
    graded = []
    for d, orbit in reps:
        dimension = len(R.space(d)) - n
        dims[dimension] += len(orbit)
        graded.append((d, orbit, dimension))
    FVECTOR[case] = tuple(dims[i] for i in range(max(dims), -1, -1))
    coarse = [sorted(c) for d, orbit, dimension in graded if dimension == 1 for c in orbit]
    RAYS[case] = [(d, R.ray(d)) for d in coarse]
    for d, _, _ in graded:
        # the sum of the rays of all coarsest subdivisions that are refined by d
        total = [0] * len(R.names)
        for c, ray in RAYS[case]:
            if all(any(CONNECTED[case][f] & ~CONNECTED[case][g] == 0 for g in c) for f in d):
                total = [x + y for x, y in zip(total, ray)]
        all_regular = all_regular and R.induces(total, d)
        all_tropical = all_tropical and three_term({frozenset(I): x for I, x in zip(R.names, total)}, k + 1, n)
check("the set of good dissections is invariant under rotations and reflections (n <= 7)", symmetric)
check("every good dissection for n <= 7 (k = 2: %d for n = 6 and %d for n = 7) is regular, by an explicit height function"
      % (len(GOOD[2, 6]), len(GOOD[2, 7])), all_regular)
check("these heights are positive tropical Plucker vectors", all_tropical)
check("f-vector of Trop+ Gr_{3,6} = good dissections of A_{6,2,2}: " + str(FVECTOR[2, 6]), FVECTOR[2, 6] == (48, 98, 66, 16, 1))
check("f-vector of Trop+ Gr_{3,7} = good dissections of A_{7,2,2}: " + str(FVECTOR[2, 7]),
      FVECTOR[2, 7] == (693, 2163, 2583, 1463, 392, 42, 1))
check("k = 1: f-vectors of the associahedra (n = 5, 6)", FVECTOR[1, 5] == (5, 5, 1) and FVECTOR[1, 6] == (14, 21, 9, 1))
PRINTED = {(3, 6): (48, 98, 66, 16, 1), (3, 7): (693, 2163, 2583, 1463, 392, 42, 1),
           (3, 8): (13612, 57768, 100852, 93104, 48544, 14088, 2072, 120, 1),
           (4, 8): (90608, 444930, 922314, 1047200, 706042, 285948, 66740, 7984, 360, 1)}
check("the four printed f-vectors have (k-1)(n-k-1)+1 entries and the Euler characteristic 1",
      all(len(v) == (k - 1) * (n - k - 1) + 1 and sum((-1) ** i * x for i, x in enumerate(v[::-1])) == (-1) ** (len(v) - 1)
          for (k, n), v in PRINTED.items()))


def equivalence(case, number):
    """P is a positive tropical Plucker vector <=> all pieces of D_P are positroid polytopes."""
    R, (k, n), seen = REG[case], case, Counter()
    for step in range(number):
        kind = step % 4
        if kind == 0:                          # arbitrary small heights
            v = [RND.randint(0, 1) for _ in R.names]
        else:                                  # sums of rays, in general not from one cone
            v = [0] * len(R.names)
            for _, ray in RND.sample(RAYS[case], kind):
                c = RND.randint(1, 3)
                v = [x + c * y for x, y in zip(v, ray)]
        if step % 8 >= 6:                      # permuted labels: tropical, but not positive in general
            s = list(range(1, n + 1))
            RND.shuffle(s)
            old = {frozenset(I): x for I, x in zip(R.names, v)}
            v = [old[frozenset(s[i - 1] for i in I)] for I in R.names]
        slope = [RND.randint(-5, 5) for _ in range(n)]            # adding a linear function changes nothing
        v = [x + sum(slope[i - 1] for i in I) for x, I in zip(v, R.names)]
        vector = {frozenset(I): x for I, x in zip(R.names, v)}
        a, b = three_term(vector, k + 1, n), R.positroidal(v)
        if a != b:
            return None
        seen[a, three_term(vector, k + 1, n, False)] += 1
    return seen


SEEN = {c: equivalence(c, m) for c, m in (((1, 5), 300), ((2, 5), 300), ((2, 6), 300))}
check("P is a positive tropical Plucker vector if and only if all pieces of D_P are positroid polytopes (900 height functions)",
      all(s and s[True, True] > 20 and s[False, False] > 20 and s[False, True] > 5 for s in SEEN.values()))

section("7. Tilings and dissections of the amplituhedron")


def integer_determinant(M):
    """Bareiss elimination with integers."""
    M, sign, last = [list(r) for r in M], 1, 1
    n = len(M)
    for c in range(n - 1):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p], sign = M[p], M[c], -sign
        for i in range(c + 1, n):
            for j in range(c + 1, n):
                M[i][j] = (M[i][j] * M[c][c] - M[i][c] * M[c][j]) // last
        last = M[c][c]
    return sign * M[-1][-1]


def positive_matrix(n, k):
    """An n x (k+2) matrix with positive maximal minors: a Vandermonde matrix with random nodes."""
    return [[x ** j for j in range(k + 2)] for x in sorted(RND.sample(range(-60, 60), n))]


def positive_point(f):
    """A point of the cell with integer entries."""
    scale = RND.choice((3, 10, 100, 1000))
    return point(f, [RND.randint(1, scale) * RND.choice((1, 1, scale)) for _ in range(dim_C(f))])[0]


def twistor_brackets(C, Z):
    """<Y i j> for Y = C.Z, i < j."""
    n, k = len(Z), len(C)
    Y = [[sum(r[a] * Z[a][b] for a in range(n)) for b in range(k + 2)] for r in C]
    return {(i, j): integer_determinant(Y + [Z[i - 1], Z[j - 1]]) for i, j in combinations(range(1, n + 1), 2)}


def chamber(b, k, n):
    """The unit simplex of the hypersimplex with the vertices I_a = {a} + positions of the sign flips of
    <Y a a+1>, <Y a a+2>, ..., as a mask of subsets.  Only signs of Y are used."""
    index, mask = {I: q for q, I in enumerate(subsets(k + 1, n))}, 0
    for a in range(1, n + 1):
        sequence = [b[a, j] for j in range(a + 1, n + 1)] + [(-1) ** (k + 1) * -b[j, a] for j in range(1, a)]
        I = {a}
        for s in range(n - 2):
            if (sequence[s] > 0) != (sequence[s + 1] > 0):
                I.add((a + s) % n + 1)
        if len(I) != k + 1:
            return None
        mask |= 1 << index[tuple(sorted(I))]
    return mask


def preimage(triangles, b, n):
    """The only possible preimage of Y in a tile: the row of a triangle (p,q,r) has the entries
    <Y q r>, -<Y p r>, <Y p q>, because z_p<Yqr> - z_q<Ypr> + z_r<Ypq> lies in Y."""
    C = []
    for p, q, r in triangles:
        row = [0] * n
        row[p - 1], row[q - 1], row[r - 1] = b[q, r], -b[p, r], b[p, q]
        C.append(row)
    return C


def pluckers(C):
    return [integer_determinant([[r[i - 1] for i in I] for r in C]) for I in subsets(len(C), len(C[0]))]


def proportional(x, y):
    i = next((i for i, v in enumerate(x) if v), None)
    return i is not None and y[i] != 0 and all(a * y[i] == b * x[i] for a, b in zip(x, y))


SAMPLES = {}


def sample(case, per_tile, complete):
    """Points in the images of all tiles: (tile, C, brackets, simplex), each with another Z.  For
    'complete' points are added until all unit simplices have been reached."""
    (k, n), H = case, HYPER[case]
    out, missing = [], set(range(len(H.orders)))

    def add(f):
        while True:
            C = positive_point(hat(f))
            b = twistor_brackets(C, positive_matrix(n, k))
            if all(b.values()):
                break
        q = H.by_vertices.get(chamber(b, k, n))
        out.append((f, C, b, q))
        missing.discard(q)
    for f in TILES[case]:
        for _ in range(per_tile):
            add(f)
    steps = 0
    while complete and missing and steps < 20000:
        steps += 1
        q = min(missing)
        length, before = len(out), len(missing)
        add(RND.choice([f for f, m in TILES[case].items() if m >> q & 1]))
        if len(missing) == before:
            del out[length:]                   # keep the list short
    SAMPLES[case] = out


for c in CASES:
    sample(c, 4 if c[1] <= 6 else 2, c[1] <= 6)
check("sign flips: every sampled Y in the amplituhedron belongs to one unit simplex of the hypersimplex (n <= 7, %d points)"
      % sum(map(len, SAMPLES.values())), all(q is not None for s in SAMPLES.values() for _, _, _, q in s))
check("the points of the T-dual tile Z_pi-hat are in the simplices of the tile Gamma_pi (n <= 7)",
      all(TILES[c][f] >> q & 1 for c, s in SAMPLES.items() for f, _, _, q in s))
ok = True
for c, s in SAMPLES.items():
    for f, C, b, _ in s:
        ok = ok and proportional(pluckers(C), pluckers(preimage(TILE_LABEL[c][f], b, c[1])))
check("Z is injective on the tiles: C is recovered from Y (all tiles with n <= 7)", ok)


def is_inside(f, triangles, b, n):
    p = pluckers(preimage(triangles, b, n))
    return (min(p) >= 0 or max(p) <= 0) and sum(1 << q for q, x in enumerate(p) if x) == bases(hat(f))


ok, hit = True, {}
for c, s in SAMPLES.items():
    if c[1] <= 6:
        hit[c] = set()
        for _, _, b, q in s:
            hit[c].add(q)
            ok = ok and all(is_inside(f, t, b, c[1]) == bool(TILES[c][f] >> q & 1) for f, t in TILE_LABEL[c].items())
check("Y is in the tile Z_pi-hat if and only if its simplex is in Gamma_pi (all tiles with n <= 6)", ok)
check("the points reach all simplices of the hypersimplex (n <= 6)", all(len(hit[c]) == len(HYPER[c].orders) for c in hit))
ok = True
for c, s in SAMPLES.items():
    if c[1] <= 6:
        for t in ALL_TILINGS[c]:
            ok = ok and all(sum(TILES[c][f] >> q & 1 for f in t) == 1 for q in hit[c])
check("so the T-duals of all tilings cover every one of these points exactly once, and no other sets of tiles do so (n <= 6)", ok)

section("8. The example A_{6,2,2}")
PI = {1: perm((1, 2, 5, 6, 3, 4), [1, 2]), 2: perm((1, 3, 6, 5, 2, 4), [1]), 3: perm((1, 4, 6, 2, 5, 3), [1, 5]),
      4: perm((2, 6, 3, 5, 1, 4), [3]), 5: perm((2, 6, 4, 1, 5, 3), [5]), 6: perm((3, 6, 1, 4, 5, 2), [4, 5]),
      7: perm((1, 4, 6, 5, 2, 3), [1]), 8: perm((2, 6, 4, 5, 1, 3))}
check("pi(6) and pi(7) are cells of Gr_{2,6} only if the fixed points 4 in pi(6) and 1 in pi(7) are loops as well",
      all(helicity(f) == 2 and coloopless(f) for f in PI.values())
      and helicity(perm((3, 6, 1, 4, 5, 2), [5])) == 3 == helicity(perm((1, 4, 6, 5, 2, 3))))
G = {i: check_hat(f) for i, f in PI.items()}
H = HYPER[2, 6]
M = {i: H.polytope(f) for i, f in G.items()}
C1, C2 = (1, 2, 3, 4, 5, 6), (1, 7, 8, 6)
GOOD_SETS = {frozenset(d) for d in GOOD[2, 6]}
check("C_1 is a tiling, C_2 is a good dissection", frozenset(G[i] for i in C1) in TILING_SETS[2, 6]
      and frozenset(G[i] for i in C2) in GOOD_SETS)
check("Z_2 u Z_3 = Z_7 and Z_4 u Z_5 = Z_8", M[2] | M[3] == M[7] and M[4] | M[5] == M[8] and M[2] & M[3] == 0 == M[4] & M[5])


def in_closure(f, g):
    return bases(f) & bases(g) == bases(f)


FACETS = {(1, 7): perm((1, 2, 6, 5, 3, 4), [1, 2]), (7, 8): perm((1, 6, 4, 5, 2, 3), [1]), (8, 6): perm((2, 6, 1, 4, 5, 3), [4, 5])}
ok = True
for (i, j), f in FACETS.items():
    ok = ok and amplituhedron_rank(f) == 3 and in_closure(f, PI[i]) and in_closure(f, PI[j])
    ok = ok and bases(check_hat(f)) == bases(G[i]) & bases(G[j])
walls = {i: sum(H.facets(M[i]).values()) for i in M}
check("the three printed intersections are common facets of dimension 3, and no other pairs in C_2 share a facet",
      ok and all((walls[i] & walls[j] != 0) == ((i, j) in FACETS or (j, i) in FACETS) for i, j in combinations(C2, 2)))
wall78 = walls[7] & walls[8]
halves = {i: walls[i] & wall78 for i in (2, 3, 4, 5)}
pieces = [f for f in CELLS[2, 6] if in_closure(f, FACETS[7, 8]) and amplituhedron_rank(f) == 3]
touching = {i: {f for f in pieces if in_closure(f, PI[i])} for i in (2, 3, 4, 5)}
check("the printed C_1 divides the common facet of Z_7 and Z_8 twice in the same way (Z_2 | Z_4 and Z_3 | Z_5), so it is good",
      halves[2] == halves[4] != halves[3] == halves[5] and halves[2] | halves[3] == wall78
      and touching[2] == touching[4] != touching[3] == touching[5] and frozenset(G[i] for i in C1) in GOOD_SETS)
other = [check_hat(perm((2, 6, 4, 5, 3, 1))), check_hat(perm((2, 6, 5, 4, 1, 3), [4]))]
new = [H.polytope(f) for f in other]
bad = frozenset([G[1], G[2], G[3], G[6]] + other)
check("with (2,6,4,5,3,1) and (2,6,5,_4,1,3), the other division of Z_8, it is the bad tiling that the text describes",
      new[0] | new[1] == M[8] and new[0] & new[1] == 0 and bad in TILING_SETS[2, 6] and bad not in GOOD_SETS
      and not {sum(H.facets(m).values()) & wall78 for m in new} & {halves[2], halves[3]})
check("facets shared by two pieces of a good dissection are loopless cells, so that T-duality applies to them (n <= 6)",
      all(is_positroid(bases(f) & bases(g), k + 1, n) and all(any(i in I for q, I in enumerate(subsets(k + 1, n))
          if (bases(f) & bases(g)) >> q & 1) for i in range(1, n + 1))
          for k, n in CASES if n <= 6 for W in [{f: sum(HYPER[k, n].facets(m).values()) for f, m in CONNECTED[k, n].items()}]
          for d in GOOD[k, n] for f, g in combinations(d, 2) if W[f] & W[g]))

section("9. Momentum amplituhedron for general m")


def momentum_rank(f, half):
    """Dimension of the image of C -> (C Lt, Cperp L), and momentum conservation."""
    n, k = len(f), helicity(f)
    C, dC = point(f)
    Lt, L = random_matrix(n, k + half), random_matrix(n, n - k + half)
    Cp = kernel(C, n)
    lt = mul(Lt, tr(kernel(mul(C, Lt), k + half)))
    lam = mul(L, tr(kernel(mul(Cp, L), n - k + half)))
    red, piv = reduce_rows([row + [int(i == j) for j in range(k)] for i, row in enumerate(C)])
    Rt = [[0] * n for _ in range(k)]           # dCperp.C^T = -Cperp.dC^T
    for row, p in zip(red, piv):
        for i in range(k):
            Rt[i][p] = row[n + i]
    tangent = []
    for d in dC:
        dCp = [[-x % P for x in r] for r in mul(mul(Cp, tr(d)), Rt)]
        tangent.append(sum(mul(d, lt), []) + sum(mul(dCp, lam), []))
    return rank(tangent), not any(map(any, mul(tr(lam), lt)))


ok = True
for half in (1, 2, 3):
    for n in range(2 * half + 1, 8):
        for k1 in range(half, n - half + 1):   # k' = k + m/2
            d, conserved = momentum_rank(top_cell(n, k1), half)
            ok = ok and d == half * (n - half) and conserved
check("momentum conservation, and dimension m/2 (n-m/2) for m = 2, 4, 6 (n <= 7)", ok)
ok = True
for k, n in ((2, 5), (3, 6), (2, 6), (3, 7)):
    V = random_matrix(k, n)
    W = kernel(V, n)
    ratio = set()
    for J in combinations(range(n), n - k):
        rest = [i for i in range(n) if i not in J]
        sign = (-1) ** sum(a > b for a in J for b in rest)
        ratio.add(det([[r[i] for i in J] for r in W]) * pow(sign * det([[r[i] for i in rest] for r in V]), -1, P) % P)
    ok = ok and len(ratio) == 1
check("Plucker coordinates of the orthogonal complement", ok)

section("10. Table of tilings for n = 8 and 9" if NMAX > 7 else "10. Table of tilings")
check("arithmetic: good tilings = regular + non-regular in all rows of the table",
      346710 + 96 == 346806 and 90608 + 888 == 91496 and 30659424 + 2523339 == 33182763)


def count_tilings(k, n):
    """The number of all tilings, by counting partial covers in a fixed order of the simplices."""
    H = HYPER[k, n]
    order = [0]
    seen = {0}
    for q in order:
        for _, r, _ in H.around[q]:
            if r not in seen:
                seen.add(r)
                order.append(r)
    place = {q: i for i, q in enumerate(order)}
    moved = []
    for m in TILES[k, n].values():
        out = 0
        while m:
            q = m & -m
            m ^= q
            out |= 1 << place[q.bit_length() - 1]
        moved.append(out)
    N = len(order)
    first, partial, total = [[m for m in moved if m >> q & 1] for q in range(N)], defaultdict(Counter), 0
    partial[0][0] = 1
    for q in range(N):
        for covered, c in partial.pop(q, {}).items():
            for m in first[q]:
                if not m & covered:
                    new = covered | m
                    if new == H.full:
                        total += c
                    else:
                        partial[(~new & new + 1).bit_length() - 1][new] += c
    return total


check("second method for the numbers of all tilings with n <= 7",
      all(count_tilings(*c) == len(ALL_TILINGS[c]) for c in CASES))
if NMAX == 8:
    prepare(2, 8)
    check("(2,8): 6443460 tilings", count_tilings(2, 8) == 6443460)
    check("(2,8): 13612 good tilings", good_dissections(HYPER[2, 8], TILES[2, 8], True) == 13612)
    check("(2,8): 330161 good dissections, the sum of the printed f-vector of Trop+ Gr_{3,8}",
          good_dissections(HYPER[2, 8], CONNECTED[2, 8], True) == 330161 == sum(PRINTED[3, 8]))
    prepare(3, 8, False)
    check("(3,8): 91496 good tilings", good_dissections(HYPER[3, 8], TILES[3, 8], True) == 91496)
if NMAX == 9:
    prepare(2, 9, False)
    check("(2,9): 346806 good tilings", good_dissections(HYPER[2, 9], TILES[2, 9], True) == 346806)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
