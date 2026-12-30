#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2103.13908
D. Damgaard, L. Ferro, T. Lukowski, R. Moerman, "Kleiss-Kuijf Relations from Momentum
Amplituhedron Geometry"

Run:   python check_2103.13908.py [nmax]
nmax   the largest n for the boundary matrices, 5, 6 or 7 (default 6)

Only the standard library is needed (Python 3.8 or newer).  Ranks and kernels are
computed modulo the prime 2^61-1, everything else with exact integers or fractions.
"""
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations, permutations
from math import comb, factorial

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
    print("usage: python check_2103.13908.py [nmax]   with nmax = 5, 6 or 7")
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


def orderings(n):
    """O_n: orderings with 1 in the first place."""
    return [(1,) + p for p in permutations(range(2, n + 1))]


def canonical(p):
    i = p.index(1)
    return p[i:] + p[:i]


def shuffles(a, b):
    if not a or not b:
        return [a + b]
    return [a[:1] + w for w in shuffles(a[1:], b)] + [b[:1] + w for w in shuffles(a, b[1:])]


def kk_relations(n):
    """All relations A(1,alpha,n,beta) = (-1)^|beta| sum A(1, alpha shuffle beta^T, n), as
    {ordering: coefficient}."""
    out = []
    for size in range(1, n - 1):
        for beta in permutations(range(2, n), size):
            for alpha in permutations([x for x in range(2, n) if x not in beta]):
                r = Counter({(1,) + alpha + (n,) + beta: 1})
                for w in shuffles(alpha, beta[::-1]):
                    r[(1,) + w + (n,)] -= (-1) ** size
                out.append(r)
    return out


def is_zero(relation, value):
    return sum(c * value[p] for p, c in relation.items()) % P == 0


def rows_of(relations, orders):
    index = {p: i for i, p in enumerate(orders)}
    out = []
    for r in relations:
        row = [0] * len(orders)
        for p, c in r.items():
            row[index[p]] = c
        out.append(row)
    return out


section("1. Colour-ordered amplitudes")
KK = {n: kk_relations(n) for n in range(4, 8)}
check("rank of the KK relations: (n-1)! - (n-2)!, so that (n-2)! amplitudes are independent (n = 4, 5, 6)",
      all(rank(rows_of(KK[n], orderings(n))) == factorial(n - 1) - factorial(n - 2) for n in (4, 5, 6)))


def decoupling(n):
    """U(1) decoupling and reflection identities follow from the KK relations."""
    orders = orderings(n)
    base = rows_of(KK[n], orders)
    extra = [Counter(canonical(tuple(range(2, 2 + q)) + (1,) + tuple(range(2 + q, n + 1))) for q in range(n - 1))]
    extra += [Counter({p: 1, canonical(p[::-1]): -(-1) ** n}) for p in orders if p[1] < p[-1]]
    return rank(base) == rank(base + rows_of(extra, orders))


check("U(1) decoupling and reflection are special cases (n = 4, 5, 6)", all(map(decoupling, (4, 5, 6))))


def parke_taylor(z, p):
    out = 1
    for i, a in enumerate(p):
        b = p[(i + 1) % len(p)]
        out = out * (z[a - 1][0] * z[b - 1][1] - z[a - 1][1] * z[b - 1][0]) % P
    return pow(out, -1, P)


ok = True
for n in range(4, 8):
    z = random_matrix(n, 2)
    A = {p: parke_taylor(z, p) for p in orderings(n)}
    ok = ok and all(is_zero(r, A) for r in KK[n])
check("the MHV factors 1/(<12><23>...<n1>) satisfy all KK relations (n = 4,...,7)", ok)


def gluon_colour(n):
    """The two colour decompositions agree: tr with structure constants of gl(3) at random points."""
    T = [random_matrix(3, 3) for _ in range(n)]
    z = random_matrix(n, 2)

    def trace(M):
        return sum(M[i][i] for i in range(3)) % P

    def commutator(a, b):
        return [[(x - y) % P for x, y in zip(r, s)] for r, s in zip(mul(a, b), mul(b, a))]
    left = 0
    for p in orderings(n):
        M = T[0]
        for i in p[1:]:
            M = mul(M, T[i - 1])
        left += trace(M) * parke_taylor(z, p)
    right = 0
    for w in permutations(range(2, n)):
        M = T[0]
        for i in w:
            M = commutator(M, T[i - 1])
        right += trace(mul(M, T[n - 1])) * parke_taylor(z, (1,) + w + (n,))
    return (left - right) % P == 0


check("trace decomposition over (n-1)! = commutator (f^abc) decomposition over (n-2)! orderings (n = 4, 5, 6)",
      all(map(gluon_colour, (4, 5, 6))))

section("2. Oriented sums in the plane")
# A form is a list of (sign, f, g) standing for sign dlog f ^ dlog g, where (a,b,c) is a x + b y + c.
X_, Y_, L_ = (1, 0, 0), (0, 1, 0), (-1, -1, 1)          # x, y and 1-x-y


def region(vertices):
    """Canonical form of a region with counter-clockwise orientation.  A vertex is given by the
    two boundary lines (f, g) and the signs of f and g inside the region."""
    out = []
    for f, g, sf, sg in vertices:
        out.append((1 if sf * sg * (f[0] * g[1] - f[1] * g[0]) > 0 else -1, f, g))
    return out


def minus(form):
    return [(-s, f, g) for s, f, g in form]


def value(form, x, y):
    at = lambda f: f[0] * x + f[1] * y + f[2]
    return sum(s * (f[0] * g[1] - f[1] * g[0]) / (at(f) * at(g)) for s, f, g in form)


def equal(a, b):
    return all(value(a, x, y) == value(b, x, y) for x, y in POINTS)


def residue(form, first, second):
    """Take the residue at first = 0 and then at second = 0."""
    return sum(s * ((f, g) == (first, second)) - s * ((g, f) == (first, second)) for s, f, g in form)


POINTS = [(Fr(RND.randint(1, 99), 7), Fr(RND.randint(1, 99), 11)) for _ in range(5)]
X = {1: region([(X_, Y_, 1, 1), (Y_, L_, 1, 1), (L_, X_, 1, 1)]), 2: region([(X_, L_, 1, -1), (Y_, L_, 1, -1)]),
     5: region([(X_, Y_, -1, -1)]), 8: region([(X_, Y_, 1, 1)]), 9: region([(X_, Y_, -1, 1)])}
check("X1+ (+) X2+ = X8+ with the form dlog x ^ dlog y",
      equal(X[1] + X[2], X[8]) and equal(X[8], [(1, X_, Y_)]))
check("residues of X1+ and X5- at the origin: -1, 1 (first y = 0) and 1, -1 (first x = 0)",
      [residue(f, *o) for o in ((Y_, X_), (X_, Y_)) for f in (X[1], minus(X[5]))] == [-1, 1, 1, -1])
sum15 = X[1] + minus(X[5])
check("X1+ (+) X5-: no vertex at the origin, residues +-1 at (1,0) and (0,1); the form is minus the printed one",
      residue(sum15, X_, Y_) == 0 and {abs(residue(sum15, L_, X_)), abs(residue(sum15, L_, Y_))} == {1}
      and equal(sum15, [(-1, X_, L_), (-1, L_, Y_)]))
check("X1+ (+) X8- = X2 with clockwise orientation, X2- (printed: X2+)", equal(X[1] + minus(X[8]), minus(X[2])))
check("X1+ (+) X5+ has the residue 2 at the origin, so it is not a positive geometry",
      residue(X[1] + X[5], X_, Y_) == 2)
check("no vertices: the forms of X8+ (+) X5- and of X8+ (+) X9+ vanish",
      equal(X[8] + minus(X[5]), []) and equal(X[8] + X[9], [])
      and [residue(X[i], Y_, X_) for i in (8, 9)] == [-1, 1])

section("3. MHV amplitudes: positive sectors")


def lambda_matrix(n, alpha):
    """The printed matrix; alpha[1],...,alpha[2n-4]."""
    even = lambda m: sum(alpha[2 * i] for i in range(1, m + 1))
    top, bottom = [1, even(n - 2)], [0, 1]
    for j in range(3, n):
        odd = alpha[2 * (n - j + 1) - 1]
        top.append(even(n - j) * odd)
        bottom.append(odd)
    return [top + [0], bottom + [alpha[1]]]


def brackets(n, alpha):
    M = lambda_matrix(n, alpha)
    return {(i, j): M[0][i - 1] * M[1][j - 1] - M[0][j - 1] * M[1][i - 1] for i, j in combinations(range(1, n + 1), 2)}


ok = True
for n in range(4, 9):
    al = [0] + [Fr(RND.randint(1, 30), RND.randint(1, 9)) * RND.choice((1, -1)) for _ in range(2 * n - 4)]
    m = brackets(n, al)
    odd = {j: al[2 * (n - j + 1) - 1] if j < n else al[1] for j in range(3, n + 1)}
    odd[2] = 1
    ok = ok and all(m[1, j] == odd[j] for j in odd)
    ok = ok and all(m[i, j] == odd[i] * odd[j] * sum(al[2 * l] for l in range(n - j + 1, n - i + 1))
                    for i, j in combinations(range(2, n + 1), 2))
check("<1j> is an odd alpha; <ij> = 0 is the hyperplane alpha_{2(n-j+1)} + ... + alpha_{2(n-i)} = 0 (n = 4,...,8)", ok)


def hyperplanes(n):
    """{(i,j): normal vector in the space of (alpha_2, alpha_4, ..., alpha_{2n-4})}."""
    return {(i, j): tuple(int(n - j + 1 <= l <= n - i) for l in range(1, n - 1)) for i, j in combinations(range(2, n + 1), 2)}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def rational_kernel(rows, n):
    """The vector orthogonal to all rows if it is unique, else None.  Entries are small integers."""
    w = kernel([list(r) for r in rows], n)
    if len(w) != 1:
        return None
    return tuple(x if x < P // 2 else x - P for x in w[0])


class Fan:
    """The positive sectors: rays, the rays of each sector and the ray forms."""

    def __init__(self, n):
        self.n, self.h = n, hyperplanes(n)
        self.rays = set()
        for rows in combinations(self.h.values(), n - 3):
            r = rational_kernel(rows, n - 2)
            if r is not None:
                self.rays |= {r, tuple(-x for x in r)}
        self.rays = sorted(self.rays)
        value = {r: {q: dot(v, r) for q, v in self.h.items()} for r in self.rays}
        self.off = {q: {r for r in self.rays if value[r][q]} for q in self.h}
        self.cone, self.form, self.facets = {}, {}, {}
        for s in orderings(n):
            pairs = [(a, b) for a, b in combinations(s[1:], 2)]
            cone = [r for r in self.rays if all((value[r][a, b] if a < b else -value[r][b, a]) >= 0 for a, b in pairs)]
            self.cone[s] = cone
            d = integer_det(cone) if len(cone) == n - 2 else 0
            self.form[s] = (1 if d > 0 else -1, tuple(cone)) if d else None
            self.facets[s] = [q for q in self.h if sum(r in self.off[q] for r in cone) == 1]

    def boundary(self, q, form):
        """The operator d_h on a ray form (sign, rays)."""
        if form is None:
            return None
        away = [i for i, r in enumerate(form[1]) if r in self.off[q]]
        if len(away) != 1:
            return None
        i = away[0]
        return form[0] * (-1) ** i, form[1][:i] + form[1][i + 1:]

    def entry(self, planes, form):
        """d_{h_1} d_{h_2} ... : the last operator acts first."""
        for q in reversed(planes):
            form = self.boundary(q, form)
        return form[0] if form else 0

    def matrix(self):
        orders, rows = orderings(self.n), set()
        for planes in combinations(self.h, self.n - 2):
            row = [self.entry(planes, self.form[s]) for s in orders]
            if any(row):
                rows.add(tuple(row) if next(x for x in row if x) > 0 else tuple(-x for x in row))
        return sorted(rows)


def integer_det(M):
    d = det([list(r) for r in M])
    return d if d < P // 2 else d - P


FANS = {n: Fan(n) for n in range(4, NMAX + 1)}
UPTO = "n = 4,...,%d" % NMAX
check("C(n-1,2) hyperplanes and 2^(n-1)-2 rays, in opposite pairs (%s): %s rays" %
      (UPTO, ", ".join(str(len(FANS[n].rays)) for n in FANS)),
      all(len(f.h) == comb(n - 1, 2) and len(f.rays) == 2 ** (n - 1) - 2 for n, f in FANS.items()))


def sectors_found(n):
    """Signs of <ij> at random points with positive odd alphas."""
    found = set()
    for _ in range(80 * factorial(n - 1)):
        t = [0] + [RND.randint(-10 ** 6, 10 ** 6) for _ in range(n - 2)]
        al = [0] * (2 * n - 3)
        for l in range(1, n - 1):
            al[2 * l], al[2 * l - 1] = t[l] - t[l - 1], RND.randint(1, 9)
        found.add(tuple(m > 0 for m in brackets(n, al).values()))
    pairs = list(combinations(range(1, n + 1), 2))
    return found == {tuple(s.index(a) < s.index(b) for a, b in pairs) for s in orderings(n)}


check("random points: the sign patterns of <ij> that occur are the (n-1)! orderings, one region each (n = 4, 5, 6)",
      all(map(sectors_found, (4, 5, 6))))
check("every sector is a simplicial cone with n-2 rays and n-2 facets (%s)" % UPTO,
      all(f.form[s] and len(f.facets[s]) == n - 2 for n, f in FANS.items() for s in f.cone))


def permutohedron(f):
    """Rays <-> facets (proper subsets S), sectors <-> vertices: the incidences are those of
    chains of subsets, and two sectors share n-3 rays if they differ by a neighbouring swap."""
    subset = {}
    for r in f.rays:                      # the elements j with the larger value of t_j
        t = {j: dot([int(l <= f.n - j) for l in range(1, f.n - 1)], r) for j in range(2, f.n + 1)}
        if len(set(t.values())) != 2:
            return False
        subset[r] = frozenset(j for j in t if t[j] == max(t.values()))
    if len(set(subset.values())) != len(f.rays):
        return False
    return all({subset[r] for r in c} == {frozenset(s[1:i]) for i in range(2, f.n)} for s, c in f.cone.items())


check("the fan is dual to the permutohedron of order n-1 (%s)" % UPTO, all(map(permutohedron, FANS.values())))


def cone_form(f, s, point):
    """Canonical function: form / (d alpha_2 ^ d alpha_4 ^ ...), the same orientation for all sectors."""
    normals = [f.h[q] for q in f.facets[s]]
    out = Fr(abs(integer_det(normals)))
    for v, q in zip(normals, f.facets[s]):
        i = 1 if s.index(q[0]) < s.index(q[1]) else -1
        out /= i * dot(v, point)
    return out


FORMS = {}
for n, f in FANS.items():
    x = [Fr(RND.randint(1, 500), 7) for _ in range(n - 2)]
    FORMS[n] = {s: cone_form(f, s, x) for s in f.cone}
check("the canonical forms of the sectors satisfy all KK relations (%s)" % UPTO,
      all(sum(c * FORMS[n][s] for s, c in r.items()) == 0 for n in FORMS for r in KK[n]))

ORDERS4 = [(1, 2, 3, 4), (1, 2, 4, 3), (1, 3, 2, 4), (1, 3, 4, 2), (1, 4, 2, 3), (1, 4, 3, 2)]
signs = {(2, 3): "++--+-", (2, 4): "+++---", (3, 4): "+-++--"}
check("n = 4: the printed tables of signs of <23>, <24>, <34>",
      all(((s.index(i) < s.index(j)) == (c == "+")) for (i, j), row in signs.items() for s, c in zip(ORDERS4, row)))
# From the figure of the n = 4 sectors on, the paper has alpha_2 and alpha_4 exchanged in comparison with
# the parametrization and the tables of signs.  Here the printed names stand for the exchanged variables:
A2, A4, A24 = (0, 1), (1, 0), (1, 1)
PRINTED_FORMS = {s: f for f, group in (((A4, A2), ((1, 2, 3, 4), (1, 4, 3, 2))), ((A2, A24), ((1, 3, 2, 4), (1, 4, 2, 3))),
                                       ((A24, A4), ((1, 2, 4, 3), (1, 3, 4, 2)))) for s in group}
x = (Fr(3, 7), Fr(5, 11))
check("n = 4: the sectors in the figure agree with the table of signs only if alpha_2 and alpha_4 are exchanged",
      all({v for v in (A2, A4, A24) if v in PRINTED_FORMS[s]} == {FANS[4].h[q] for q in FANS[4].facets[s]} for s in ORDERS4)
      and FANS[4].h[2, 3] == (0, 1) and set(FANS[4].facets[1, 3, 2, 4]) == {(2, 3), (2, 4)})
check("n = 4: the printed forms of the sectors, with this exchange",
      all(cone_form(FANS[4], s, x) == Fr(f[0] * g[1] - f[1] * g[0]) / (dot(f, x) * dot(g, x))
          for s, (f, g) in PRINTED_FORMS.items()))


def relation(text):
    """'+12345-13245' as {ordering: coefficient}."""
    out = Counter()
    for t in text.replace("-", " -").replace("+", " +").split():
        out[canonical(tuple(int(c) for c in t[1:]))] += 1 if t[0] == "+" else -1
    return out


def implied(relations, n):
    """Are these relations in the span of the KK relations?"""
    base = rows_of(KK[n], orderings(n))
    return rank(base) == rank(base + rows_of(relations, orderings(n)))


FOUR = [relation(t) for t in ("+1432-1234", "+1423-1324", "+1243-1342", "+1342+1324+1234", "+1243+1234+1324")]
FIVE = [relation(t) for t in ("+15432+12345", "+12543-12345-13245-13425", "+13452+13425+13245+12345")]
check("the printed KK relations for n = 4 and n = 5 follow from the general formula", implied(FOUR, 4) and implied(FIVE, 5))

section("4. Ray-based boundary matrix")
ORD = {n: orderings(n) for n in FANS}
f = FANS[4]
RAY = {1: (0, 1), 2: (1, 0), 3: (1, -1), 4: (0, -1), 5: (-1, 0), 6: (-1, 1)}      # alpha_2, alpha_4 exchanged


def ray_form(sign, *names):
    return sign, tuple(RAY[i] for i in names)


OMEGA4 = {(1, 2, 3, 4): (1, 2), (1, 3, 2, 4): (2, 3), (1, 3, 4, 2): (3, 4), (1, 4, 3, 2): (4, 5), (1, 4, 2, 3): (5, 6),
          (1, 2, 4, 3): (6, 1)}


def same_form(a, b):
    """Equality of ray two-forms, with rays up to normalisation."""
    direction = lambda r: tuple((x > 0) - (x < 0) for x in r)
    p, q = [direction(r) for r in a[1]], [direction(r) for r in b[1]]
    return (p == q and a[0] == b[0]) or (p == q[::-1] and a[0] == -b[0])


check("n = 4: the printed ray forms omega(c[sigma]), up to the orientation of the exchanged plane",
      all(same_form(f.form[s], ray_form(-1, *r)) for s, r in OMEGA4.items()))
H4 = [(3, 4), (2, 4), (2, 3)]             # printed as alpha_4, alpha_2+alpha_4, alpha_2
got = [[-f.entry(planes, f.form[s]) for s in ORDERS4] for planes in combinations(H4, 2)]
check("n = 4: the printed boundary matrix M_4", [f.h[q] for q in H4] == [A4, A24, A2] and
      got == [[0, -1, 1, -1, 1, 0], [1, 0, -1, 0, -1, 1], [1, 0, -1, 0, -1, 1]])
basis = [relation(t) for t in ("-1234+1432", "-1324+1423", "+1234+1324+1342", "+1234+1243+1324")]
check("n = 4: the printed basis of the kernel", rank(rows_of(basis, ORDERS4)) == 4 and rank(got) == 2
      and all(sum(a * r[s] for a, s in zip(row, ORDERS4)) == 0 for row in got for r in basis))


def nilpotent(f):
    """d_h d_h = 0 on all ray forms obtained from the sectors."""
    level = {v for v in f.form.values()}
    while level:
        new = set()
        for w in level:
            for q in f.h:
                b = f.boundary(q, w)
                if b and f.boundary(q, b):
                    return False
                if b and b[1]:
                    new.add(b)
        level = new
    return True


check("d_h d_h = 0 (n = 4, 5)", all(nilpotent(FANS[n]) for n in (4, 5)))
ok, sizes = True, []
for n, f in FANS.items():
    M = f.matrix()
    sizes.append(factorial(n - 1) - rank(M))
    test = []                                 # random combinations of all KK relations
    for _ in range(3):
        v = Counter()
        for r in KK[n]:
            x = RND.randrange(P)
            for s, c in r.items():
                v[s] += c * x
        test.append([v[s] % P for s in ORD[n]])
    ok = ok and sizes[-1] == factorial(n - 1) - factorial(n - 2) and not any(any(r) for r in mul(M, tr(test)))
    if n <= 6:
        ok = ok and rank(rows_of(KK[n], ORD[n])) == sizes[-1] and not any(
            any(r) for r in mul(M, tr(rows_of(KK[n], ORD[n]))))
check("the kernel of M_n is the space of all KK relations (%s): dimensions %s" % (UPTO, ", ".join(map(str, sizes))), ok)

section("5. Poset-based algorithm for the sectors with n = 4")
# {ordering: [(ray, label of the first edge, labels of the second edge, sign of the second edge)]}, from the
# figure; the first edges have the sign +.
POSET4 = {}
for s, plus, other in (((1, 3, 4, 2), 4, 3), ((1, 3, 2, 4), 3, 2), ((1, 2, 3, 4), 2, 1), ((1, 4, 3, 2), 4, 5), ((1, 4, 2, 3), 5, 6),
                       ((1, 2, 4, 3), 6, 1)):
    out = []
    for i, last in ((plus, 1), (other, -1)):
        zero = [l for l in (A2, A4, A24) if dot(l, RAY[i]) == 0]
        out.append((i, zero[0], {A2, A4, A24} - set(zero), last))
    POSET4[s] = out
check("each edge label alpha_2, alpha_4, alpha_2+alpha_4 occurs on 12 edges",
      all(sum((l == first) + (l in rest) for p in POSET4.values() for _, first, rest, _ in p) == 12 for l in (A2, A4, A24)))


def path_entry(s, l1, l2):
    return sum(sign for _, first, rest, sign in POSET4[s] if first == l1 and l2 in rest)


check("(d_a2 + d_a4 + d_(a2+a4))^2 = 0, d_a4 d_a2 c[1234] = v and d_a2 d_a4 c[1234] = -v",
      all(sum(path_entry(s, a, b) for a in (A2, A4, A24) for b in (A2, A4, A24)) == 0 for s in ORDERS4)
      and (path_entry((1, 2, 3, 4), A2, A4), path_entry((1, 2, 3, 4), A4, A2)) == (1, -1))
LABELS = [(A4, A2), (A2, A4), (A24, A2)]
MGAMMA = [[path_entry(s, *l) for s in ORDERS4] for l in LABELS]
check("the printed matrix for the minimal collection of path labels; (alpha_4, alpha_2) labels 4 paths",
      MGAMMA == [[-1, -1, 0, 1, 0, 1], [1, 0, -1, 0, 1, -1], [0, 1, 1, -1, -1, 0]] and sum(map(abs, MGAMMA[0])) == 4)
NULL4 = [relation(t) for t in ("+1234+1432", "+1324+1423", "+1234+1324+1342", "-1234+1243-1324")]
check("the printed null vectors", rank(rows_of(NULL4, ORDERS4)) == 4 and rank(MGAMMA) == 2 and
      all(sum(a * r[s] for a, s in zip(row, ORDERS4)) == 0 for row in MGAMMA for r in NULL4))


def weight(s):
    """res_l Omega = w d_l c for the first label that occurs for this ordering."""
    out = set()
    for l in LABELS:
        d, (f, g) = path_entry(s, *l), PRINTED_FORMS[s]
        if d:
            # residue at l[0] = 0, then at l[1] = 0 (the other factor is proportional to l[1] there)
            out.add((1 if l[0] == f else -1 if l[0] == g else 0) * d)
    return out


W4 = {(1, 2, 3, 4): -1, (1, 4, 3, 2): 1, (1, 2, 4, 3): 1, (1, 3, 4, 2): -1, (1, 3, 2, 4): -1, (1, 4, 2, 3): 1}
check("the printed weights w[sigma], the same for every path label", all(weight(s) == {w} for s, w in W4.items()))
check("null vectors with weights = the printed relations between the forms",
      [Counter({s: c * W4[s] for s, c in r.items()}) for r in NULL4]
      == [basis[0], basis[1], Counter({s: -c for s, c in basis[2].items()}), basis[3]])

section("6. All helicities: posets of boundaries of the momentum amplituhedron")
DATA = {}


def data(a, b, name):
    if (a, b, name) not in DATA:
        DATA[a, b, name] = random_matrix(a, b)
    return DATA[a, b, name]


def image(f):
    """dim_M from the definition, Yt = C.Lt^T and Y = Cperp.L^T, together with the
    spinors lambda = Yperp.L and lambda-tilde = Ytperp.Lt, for which <Y i j> and [Yt i j]
    are the 2x2 minors."""
    n, k, (C, dC) = len(f), helicity(f), point(f)
    Ltt = tr(data(k + 2, n, "Lt"))
    Lt = tr(kernel(data(k - 2, n, "Lperp"), n) if k > 2 else [[int(i == j) for j in range(n)] for i in range(n)])
    Cp = kernel(C, n)
    lt = mul(Ltt, tr(kernel(mul(C, Ltt), k + 2)))
    lam = mul(Lt, tr(kernel(mul(Cp, Lt), n - k + 2)))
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


def bracket(z, i, j):
    return (z[i][0] * z[j][1] - z[i][1] * z[j][0]) % P


MINORS, DIM = {}, {}


def inside(f, g):
    return MINORS[f] & MINORS[g] == MINORS[f]


def stratification(n, k):
    """{dimension: boundaries}, by the recursive procedure of arXiv:2003.13704."""
    by_dim, facet = defaultdict(list), set()
    for f in cells(k, n):
        MINORS[f] = minors_of_cell(f)
        DIM[f], lam, lt = image(f)
        by_dim[DIM[f]].append(f)
        if DIM[f] == 2 * n - 5 and any(not bracket(z, i, (i + 1) % n) for z in (lam, lt) for i in range(n)):
            facet.add(f)
        if DIM[f] == 2 * n - 5 and any(not sum(bracket(lam, x, y) * bracket(lt, x, y) for x, y in combinations(range(i, j), 2)) % P
                                       for i, j in combinations(range(n), 2) if 3 <= j - i <= n - 3):
            facet.add(f)
    out = {2 * n - 4: [top_cell(n, k)]}
    for d in range(2 * n - 5, -1, -1):
        keep = []
        for f in sorted(by_dim[d], key=lambda f: -dim_C(f)):
            if not any(inside(f, g) for g in keep):
                keep.append(f)
        out[d] = [f for f in keep if (f in facet if d == 2 * n - 5 else sum(inside(f, g) for g in out[d + 1]) >= 2)]
    return out


def order_ideal(n, k):
    """Boundaries of M_{n,k} with their vanishing sets Z, and the covering relations."""
    strata = stratification(n, k)
    dim = {f: d for d in strata for f in strata[d]}
    Z = {}
    for f in dim:
        _, lam, lt = image(f)
        zero = set()
        for i, j in combinations(range(n), 2):
            zero |= {("<>", 1 << i | 1 << j)} if not bracket(lam, i, j) else set()
            zero |= {("[]", 1 << i | 1 << j)} if not bracket(lt, i, j) else set()
        for size in range(3, n - 1):
            for A in combinations(range(n), size):
                name = sum(1 << i for i in A)
                if size <= n - 3 and not sum(bracket(lam, i, j) * bracket(lt, i, j) for i, j in combinations(A, 2)) % P:
                    zero.add(("s", min(name, (1 << n) - 1 - name)))
                if not any(sum(lam[i][a] * lt[i][b] for i in A) % P for a in (0, 1) for b in (0, 1)):
                    zero.add(("p", name))
        Z[f] = frozenset(zero)
    below = {f: [g for g in strata.get(dim[f] - 1, []) if inside(g, f)] for f in dim}
    return strata, dim, Z, below


def signs_mod_2(equations, number):
    """Solve a system over the field with two elements; an equation is (bit mask, right side)."""
    rows = {}
    for mask, b in equations:
        while mask:
            top = mask.bit_length() - 1
            if top not in rows:
                rows[top] = (mask, b)
                break
            mask, b = mask ^ rows[top][0], b ^ rows[top][1]
        else:
            if b:
                return None
    x = [0] * number
    for top in sorted(rows):
        mask, b = rows[top]
        x[top] = b ^ (bin(sum(x[i] << i for i in range(top)) & mask).count("1") & 1)
    return x


DRAWN, CANCEL = Counter(), Counter()


class Interval:
    """[v_J, M_{n,k}] with edge labels and a diamond-compatible choice of signs."""

    def __init__(self, order, J):
        strata, dim, Z, below = order
        n = len(strata[max(strata)][0])
        self.v = tuple(a + n if a in J else a for a in range(1, n + 1))
        self.top = strata[max(strata)][0]
        self.nodes = [f for f in dim if inside(self.v, f)]
        members = set(self.nodes)
        self.dim, self.down = dim, {f: [g for g in below[f] if g in members] for f in self.nodes}
        edges = {(f, g): i for i, (f, g) in enumerate((f, g) for f in self.nodes for g in self.down[f])}
        self.label = {(f, g): Z[g] - Z[f] for f, g in edges}
        self.diamonds, eq = True, []
        for f in self.nodes:
            through = defaultdict(list)
            for g in self.down[f]:
                for h in self.down[g]:
                    through[h].append(1 << edges[f, g] | 1 << edges[g, h])
            for h, two in through.items():
                self.diamonds = self.diamonds and len(two) == 2
                eq.append((sum(two), 1))
        x = signs_mod_2(eq, len(edges))
        self.solvable = x is not None
        self.sign = {e: (-1) ** x[i] for e, i in edges.items()} if x else {}
        self.up = defaultdict(list)
        for f, g in edges:
            self.up[g].append(f)
        self.lines = [f for f in self.nodes if dim[f] == 1]

    def random_label(self, line):
        """A complete path through a one-dimensional boundary, with one label chosen on each edge."""
        path = [self.v, line]
        while path[-1] != self.top:
            path.append(RND.choice(self.up[path[-1]]))
        path.reverse()
        return [RND.choice(sorted(self.label[e])) for e in zip(path, path[1:])]

    def derivative(self, labels):
        """d_l M: the coefficient of the vertex."""
        level = {self.top: 1}
        for l in labels:
            new = defaultdict(int)
            for f, c in level.items():
                for g in self.down[f]:
                    if l in self.label[f, g]:
                        new[g] += c * self.sign[f, g]
            level = {g: c for g, c in new.items() if c}
            if not level:
                return 0
        return level.get(self.v, 0)


def positions(mask, s):
    """Rename the elements of a subset: position i <-> particle s(i)."""
    return sum(1 << s[i] - 1 for i in range(len(s)) if mask >> i & 1)


def poset_relations(n, k, I):
    """Boundary matrix around the vertex v_I for a random minimal collection of path labels."""
    order = ORDER[n, k]
    full = (1 << n) - 1
    intervals, orders = {}, orderings(n)
    inverse = {s: tuple(s.index(j) + 1 for j in range(1, n + 1)) for s in orders}
    which = {}
    for s in orders:
        J = tuple(sorted(inverse[s][i - 1] for i in I))
        if J not in intervals:
            intervals[J] = Interval(order, J)
        which[s] = intervals[J]

    def rename(label, s):
        kind, mask = label
        mask = positions(mask, s)
        return kind, min(mask, full - mask) if kind == "s" else mask
    rows = set()
    for s in orders:
        for line in which[s].lines:
            while True:                        # labels for which the paths of s itself cancel say nothing
                own = which[s].random_label(line)
                DRAWN[n, k] += 1
                if which[s].derivative(own):
                    break
                CANCEL[n, k] += 1
            labels = [rename(l, s) for l in own]
            row = tuple(which[t].derivative([rename(l, inverse[t]) for l in labels]) for t in orders)
            rows.add(row if next(c for c in row if c) > 0 else tuple(-c for c in row))
    fine = all(i.diamonds and i.solvable for i in intervals.values())
    return sorted(rows), fine, intervals


def weights(rows, n):
    """Signs w[sigma] for which w times the KK relations is in the kernel (a linear system for w)."""
    orders = orderings(n)
    N = len(orders)
    K = reduce_rows(rows_of(KK[n], orders))[0]
    K = [r for r in K if any(r)]
    eq = []
    for _ in range(N + 40):                    # random combinations of all (row, relation) equations
        total = [0] * N
        a, b = random_matrix(1, len(rows))[0], random_matrix(4, len(K))
        for i in range(4):
            u = [sum(x * r[q] for x, r in zip(a[i::4], rows[i::4])) for q in range(N)]
            v = [sum(x * r[q] for x, r in zip(b[i], K)) for q in range(N)]
            total = [(t + x * y) % P for t, x, y in zip(total, u, v)]
        eq.append(total)
    # combinations of rank four are not enough to prove the equations; they are checked below
    w = kernel(eq, N)
    if len(w) != 1:
        return None
    c = pow(w[0][0], -1, P)
    w = [x * c % P for x in w[0]]
    if any(x not in (1, P - 1) for x in w):
        return None
    w = [1 if x == 1 else -1 for x in w]
    scaled = [[x * y % P for x, y in zip(w, r)] for r in K]
    return w if not any(any(r) for r in mul(rows, tr(scaled))) else None


ORDER = {(n, k): order_ideal(n, k) for n in range(4, min(NMAX, 6) + 1) for k in range(2, n - 1)}
check("the vertices are the C(n,k) vertices of the non-negative Grassmannian (n <= %d)" % min(NMAX, 6),
      all(len(o[0][0]) == comb(n, k) and all(set(f[i] - i for i in range(n)) == {1, n + 1} for f in o[0][0])
          for (n, k), o in ORDER.items()))
if (6, 3) in ORDER:
    def only_momenta(n, k):
        """Number of steps on which a sum of momenta is the only new quantity that vanishes."""
        _, _, Z, below = ORDER[n, k]
        return sum(all(q == "p" for q, _ in Z[g] - Z[f]) for f in below for g in below[f])
    check("steps for which only a sum of momenta gives a label: they occur for n = 6, k = 3 and in no other case with n <= 6",
          all((only_momenta(*c) > 0) == (c == (6, 3)) for c in ORDER))
for (n, k) in ORDER:
    vertices = [tuple(range(1, k + 1))] + ([(1, 3), (2, 4)] if n == 4 else [(1, 3)] if (n, k) == (5, 2) else [])
    for I in vertices:
        rows, fine, intervals = poset_relations(n, k, I)
        dimension = factorial(n - 1) - rank(rows)
        w = weights(rows, n)
        check("M_{%d,%d} around v_%s: diamonds and signs; %d path labels, kernel of dimension %d = all KK relations"
              % (n, k, "".join(map(str, I)), len(rows), dimension),
              fine and dimension == factorial(n - 1) - factorial(n - 2) and w is not None)
        if (n, k, I) == (4, 2, (1, 2)):
            SMALL = intervals

FIG = {  # Hasse diagrams of the appendix: source -> [(target, labels, sign)]
    (1, 2, 3, 4): "T a 14 + T b 34 + T c 23 + a 1 13,34 + a 2 24,34 + a 3 23 + b 1 13,14 - b 2 14,24 - b 4 13,23 + b 5 23,24 + "
                  "c 3 14 - c 4 13,34 - c 5 24,34 - 1 A 24 + 1 B 23 + 2 A 13 - 2 C 23 + 3 B 13,34 - 3 C 24,34 - 4 B 14 + 4 D 24 + "
                  "5 C 14 + 5 D 13 - A v 23 + B v 24 - C v 13 + D v 14 +",
    (1, 3, 2, 4): "T a 13 + T b 14 + T c 24 + T d 23 + a 1 14,34 + a 2 24 + a 4 23,34 + b 1 13,34 - b 3 24,34 + b 5 23 + "
                  "c 2 13 - c 3 14,34 - c 6 23,34 + d 4 13,34 - d 5 14 - d 6 24,34 - 1 A 24 + 1 B 23 + 2 A 14,34 - 2 C 23,34 + "
                  "3 A 13 + 3 D 23 + 4 B 14 - 4 C 24 - 5 B 13,34 + 5 D 24,34 - 6 C 13 + 6 D 14 + A v 23 + B v 24 - C v 14 + D v 13 -"}


def appendix(s):
    words = FIG[s].split()
    edges = [(words[i], words[i + 1], frozenset(words[i + 2].split(",")), words[i + 3] == "+") for i in range(0, len(words), 4)]
    out = defaultdict(list)
    for a, b, l, e in edges:
        out[a].append((b, l, e))

    def paths(node):
        if node not in out:
            return [()]
        return [(l,) + rest for b, l, _ in out[node] for rest in paths(b)]
    for a in out:                             # diamonds
        two = defaultdict(list)
        for b, _, e in out[a]:
            for c, _, g in out.get(b, []):
                two[c].append(e == g)
        if any(sorted(t) != [False, True] for t in two.values()):
            return False
    J = tuple(sorted(s.index(i) + 1 for i in (1, 2)))
    it = SMALL[J]

    def computed(f):
        if f == it.v:
            return [()]
        out = []
        for g in it.down[f]:
            l = frozenset("".join(str(i + 1) for i in range(4) if positions(m, s) >> i & 1) for q, m in it.label[f, g] if q == "<>")
            out += [(l,) + rest for rest in computed(g)]
        return out
    return Counter(paths("T")) == Counter(computed(it.top))


check("appendix: the Hasse diagrams of [v_12, M_{4,2}] for (1234) and (1324), their labels and their signs",
      all(appendix(s) for s in FIG))

section("7. Bi-adjoint scalar: positive regions and double-partial amplitudes")


def diagonals(n):
    return [(i, j) for i, j in combinations(range(1, n + 1), 2) if 2 <= j - i <= n - 2]


def crossing(a, b):
    return a[0] < b[0] < a[1] < b[1] or b[0] < a[0] < b[1] < a[1]


def triangulations(n):
    out = []

    def extend(chosen, rest):
        if len(chosen) == n - 3:
            out.append(frozenset(chosen))
            return
        for i, d in enumerate(rest):
            extend(chosen + [d], [e for e in rest[i + 1:] if not crossing(d, e)])
    extend([], diagonals(n))
    return out


def chord(block, n):
    """The diagonal (i, i+r+1) that cuts off a block of consecutive labels i,...,i+r."""
    i = next(x for x in block if (x - 2) % n + 1 not in block)
    j = (i + len(block) - 1) % n + 1
    return tuple(sorted((i, j)))


def partial_triangulation(beta):
    """D(beta) by removing polygons, or None if the positive region is empty."""
    n = len(beta)
    outer = [frozenset([i]) for i in range(1, n + 1)]         # external points in cyclic order
    loop = [frozenset([i]) for i in beta]
    D = set()
    while True:
        m = len(outer)
        place = {b: i for i, b in enumerate(outer)}
        seq = [place[b] for b in loop]
        steps = [(seq[(i + 1) % m] - seq[i]) % m for i in range(m)]
        if all(s == 1 for s in steps) or all(s == m - 1 for s in steps):
            return D
        found = None
        for start in range(m):
            for e in (1, m - 1):
                if steps[start] == e and steps[start - 1] != e:
                    r = 1
                    while steps[(start + r) % m] == e:
                        r += 1
                    # labels a = seq[start], ..., b = seq[start+r]; the chords to the neighbours x, y must cross
                    a, b = seq[start], seq[(start + r) % m]
                    x, y = seq[start - 1], seq[(start + r + 1) % m]
                    if x != y and crossing(tuple(sorted((a, x))), tuple(sorted((b, y)))) or x == y:
                        found = found or (start, r)
        if found is None:
            return None
        start, r = found
        run = [loop[(start + i) % m] for i in range(r + 1)]
        block = frozenset().union(*run)
        D.add(chord(block, n))
        outer = [block if b == run[0] else b for b in outer if b == run[0] or b not in run]
        loop = [block if b == run[0] else b for b in loop if b == run[0] or b not in run]


def region_of(beta):
    D = partial_triangulation(beta)
    return None if D is None else frozenset(d for d in diagonals(len(beta)) if not any(crossing(d, e) for e in D))


def planar(d, beta):
    """Are the labels on one side of the diagonal consecutive in beta?"""
    n, side = len(beta), set(range(d[0], d[1]))
    return sum((beta[i] in side) != (beta[i - 1] in side) for i in range(n)) == 2


def flips(t, beta):
    """The number of cubic vertices of a tree whose orientation is reversed by beta, modulo 2."""
    n = len(beta)
    side = lambda i, j: tuple(sorted((i, j))) in t or (j - i) % n in (1, n - 1)
    total = 0
    for i, j, k in combinations(range(1, n + 1), 3):
        if side(i, j) and side(j, k) and side(k, i):
            a, b, c = i, j, k                            # particles i,...,j-1 | j,...,k-1 | k,...,i-1
            p = [beta.index(x) for x in (a, b, c)]
            total += not (p[0] < p[1] < p[2] or p[1] < p[2] < p[0] or p[2] < p[0] < p[1])
    return total % 2


TRI = {n: triangulations(n) for n in range(4, 8)}
check("C_{n-2} triangulations (n = 4,...,7)", [len(TRI[n]) for n in TRI] == [comb(2 * n - 4, n - 2) // (n - 1) for n in TRI])
REGION = {n: {b: region_of(b) for b in orderings(n)} for n in range(4, 8)}
COMMON = {n: {b: [t for t in TRI[n] if all(planar(d, b) for d in t)] for b in REGION[n]} for n in TRI}
check("the region is empty when no cubic tree is planar for both orderings, and otherwise the triangulations "
      "made of its diagonals are these trees (n = 4,...,7)",
      all((r is None and not COMMON[n][b]) or (r is not None and [t for t in TRI[n] if t <= r] == COMMON[n][b])
          for n in TRI for b, r in REGION[n].items()))
check("Delta_n(beta) is the same for the reversed ordering (n <= 7)",
      all(r == REGION[n][canonical(b[::-1])] for n in TRI for b, r in REGION[n].items()))
example = (1, 5, 4, 7, 6, 3, 2)
check("example beta = (1547632): diagonals (1,4), (1,6), (4,6) and the five printed inequalities",
      partial_triangulation(example) == {(1, 4), (1, 6), (4, 6)} and
      REGION[7][example] == {(1, 3), (1, 4), (1, 6), (2, 4), (4, 6)})
number = {n: sum(r is not None for r in REGION[n].values()) for n in TRI}
number[8] = sum(partial_triangulation(b) is not None for b in orderings(8))
schroeder = {n: sum(comb(n - 2 + i, 2 * i) * comb(2 * i, i) // (i + 1) for i in range(n - 1)) for n in number}
check("numbers of non-empty regions 6, 22, 90, 394, 1806 (n = 4,...,8): large Schroeder numbers",
      list(number.values()) == [6, 22, 90, 394, 1806] and number == schroeder)
FIG5 = {"12345": "13 14 24 25 35", "12543": "13 14 35", "14532": "13 14 24", "15423": "14 24 25", "14325": "24 25 35",
        "15342": "13 25 35", "13542": "13 14", "14352": "13 35", "13254": "14 24", "15324": "24 25", "15243": "25 35"}
as_order = lambda t: tuple(int(c) for c in t)
check("n = 4: the printed regions; n = 5: the 11 regions of the figure, and (13524), (14253) are empty",
      [REGION[4][as_order(t)] for t in ("1234", "1243", "1423")] == [{(1, 3), (2, 4)}, {(1, 3)}, {(2, 4)}] and
      all(REGION[5][as_order(t)] == {as_order(d) for d in r.split()} for t, r in FIG5.items())
      and [b for b, r in REGION[5].items() if r is None] == [(1, 3, 5, 2, 4), (1, 4, 2, 5, 3)])
FLIP = {n: {b: {flips(t, b) for t in COMMON[n][b]} for b in REGION[n]} for n in TRI}
check("all common trees have the same number of reversed vertices modulo 2, which gives n_flip (n <= 7)",
      all(len(x) <= 1 for n in FLIP for x in FLIP[n].values()))
SIGN = {n: {b: (-1) ** min(x) if x else 0 for b, x in FLIP[n].items()} for n in FLIP}


def amplitudes(n, X):
    out = {}
    for b, trees in COMMON[n].items():
        total = 0
        for t in trees:
            q = 1
            for d in t:
                q = q * X[d] % P
            total += pow(q, -1, P)
        out[b] = (-1) ** (n - 3) * SIGN[n][b] * total % P
    return out


ok = True
for n in TRI:
    m = amplitudes(n, {d: RND.randrange(1, P) for d in diagonals(n)})
    ok = ok and all(is_zero(r, m) for r in KK[n])
check("the double-partial amplitudes m_n(beta) satisfy all KK relations (n = 4,...,7)", ok)

section("8. Kinematic associahedron")


def planar_variables(n, c):
    """X_{i,j} on H_n as (constant, coefficients of X_{1,3},...,X_{1,n-1}), from the c_{i,j}."""
    zero = (Fr(0), (0,) * (n - 3))
    X = {(1, j): (Fr(0), tuple(int(j == q) for q in range(3, n))) for j in range(3, n)}
    get = lambda i, j: X.get((i, j), zero)
    # X_{i+1,j+1} = c_{i,j} - X_{i,j} + X_{i,j+1} + X_{i+1,j}
    for i in range(1, n - 2):
        for j in range(i + 2, n):
            a, b, d = get(i, j), get(i, j + 1) if (i, j + 1) != (1, n) else zero, get(i + 1, j)
            X[i + 1, j + 1] = (c[i, j] - a[0] + b[0] + d[0], tuple(-x + y + z for x, y, z in zip(a[1], b[1], d[1])))
    return X


def solve(rows, rhs):
    n = len(rows)
    M = [[Fr(x) for x in r] + [Fr(b)] for r, b in zip(rows, rhs)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[c])]
    return tuple(row[-1] for row in M)


CONST = {n: {(i, j): Fr(RND.randint(100, 999)) for i in range(1, n) for j in range(i + 2, n)} for n in range(4, 8)}
HN = {n: planar_variables(n, CONST[n]) for n in CONST}
at = lambda form, x: form[0] + dot(form[1], x)


def vertices(n, region):
    """Vertices of the polyhedron {X_d >= 0 for d in region} in H_n: {point: diagonals}."""
    out = {}
    for ds in combinations(sorted(region), n - 3):
        x = solve([HN[n][d][1] for d in ds], [-HN[n][d][0] for d in ds])
        if x is not None and all(at(HN[n][d], x) >= 0 for d in region):
            out[x] = frozenset(d for d in region if at(HN[n][d], x) == 0)
    return out


ok = True
for n in (4, 5, 6):
    full = vertices(n, REGION[n][tuple(range(1, n + 1))])
    ok = ok and set(full.values()) == set(TRI[n]) and len(full) == len(TRI[n])
    for b, r in REGION[n].items():
        if r is not None and b[1] < b[-1]:
            v = vertices(n, r)
            ok = ok and set(v.values()) == set(COMMON[n][b]) and set(v) <= set(full)
check("the vertices of A_n(beta) are the vertices of A_n for the common trees, each on n-3 facets (n = 4, 5, 6)", ok)
c13, c14, c24 = (CONST[5][q] for q in ((1, 3), (1, 4), (2, 4)))
check("n = 5: the printed vertices and hyperplanes",
      set(vertices(5, diagonals(5))) == {(0, 0), (c13, 0), (c13 + c14, c14), (c13 + c14, c14 + c24), (0, c14 + c24)}
      and (HN[5][2, 5], HN[5][3, 5], HN[5][2, 4]) == ((c13 + c14, (-1, 0)), (c14 + c24, (0, -1)), (c13, (-1, 1))))
check("n = 4: X_{2,4} = c_13 - X_{1,3}", HN[4][2, 4] == (CONST[4][1, 3], (-1,)))


def orientation(n, t):
    """sign(g) and the factor of the pull-back: dX_{d1}^...^dX_{d(n-3)} = J dX_{1,3}^...^dX_{1,n-1}."""
    return integer_det([HN[n][d][1] for d in sorted(t)])


def projective(n):
    """sign(g) = J gives a projective form: neighbouring trees differ by one diagonal, and there
    the coefficients of the two dlogs cancel under X -> Lambda X."""
    for t in TRI[n]:
        J = orientation(n, t)
        if abs(J) != 1:
            return False
        for d in t:
            u = next(u for u in TRI[n] if u != t and t - {d} <= u)
            e = next(iter(u - t))
            # replace dlog X_d by dlog X_e in the ordered product: the sign must be opposite
            a, b = sorted(t), sorted(u)
            position = (-1) ** (a.index(d) + b.index(e))
            if J * position != -orientation(n, u):
                return False
    return True


check("pull-back to H_n: all cubic trees of the projective form contribute with the same sign (n = 4,...,7)",
      all(map(projective, TRI)))


def common_kernel(n):
    """One row for every vertex v: all cones at v have the same n-3 rays, and enter with (-1)^n_flip."""
    orders = [b for b in REGION[n] if REGION[n][b] is not None]
    rows = [[SIGN[n][b] if t in COMMON[n][b] else 0 for b in orders] for t in TRI[n]]
    return orders, rows


dims = {}
ok = True
for n in TRI:
    orders, rows = common_kernel(n)
    dims[n] = len(orders) - rank(rows)
    ok = ok and dims[n] == number[n] - len(TRI[n])
check("p_n - C_{n-2} independent relations (n = 4,...,7): %s" % ", ".join(map(str, dims.values())), ok)


def from_kk(n):
    """KK relations together with m(beta) = 0 for the empty regions: rank restricted to the others."""
    orders = orderings(n)
    empty = [Counter({b: 1}) for b in orders if REGION[n][b] is None]
    return rank(rows_of(KK[n] + empty, orders)) - len(empty)


got = {n: from_kk(n) for n in (4, 5, 6)}
check("they all follow from the KK relations and m(beta) = 0 for the empty regions (n = 4, 5, 6)",
      all(got[n] == dims[n] for n in got))


def ray_matrix(n, orders):
    """Boundary matrices around all vertices, built from the ray forms as in Section 4 of this tool."""
    out = []
    for t in TRI[n]:
        planes = sorted(t)
        normals = [HN[n][d][1] for d in planes]
        rays = [tuple(solve(normals, [int(i == j) for i in range(n - 3)])) for j in range(n - 3)]
        s = 1 if integer_det([[int(x) for x in r] for r in rays]) > 0 else -1
        row = []
        for b in orders:
            if t not in COMMON[n][b]:
                row.append(0)
                continue
            form = (SIGN[n][b] * s, tuple(range(n - 3)))
            for d in planes:                         # exactly one ray is not in the plane X_d = 0
                i = [q for q, r in enumerate(form[1]) if dot(HN[n][d][1], rays[r])]
                form = (form[0] * (-1) ** i[0], form[1][:i[0]] + form[1][i[0] + 1:]) if len(i) == 1 else (0, ())
            row.append(form[0])
        out.append(row)
    return out


three = [as_order(t) for t in ("1234", "1243", "1423")]
check("n = 4: the printed matrices (1,-1,0), (-1,0,1) with the common kernel (1,1,1)",
      sorted(ray_matrix(4, three)) == [[-1, 0, 1], [1, -1, 0]] and kernel(ray_matrix(4, three), 3) == [[1, 1, 1]])
ELEVEN = [as_order(t) for t in "12345 12354 12435 14235 12453 13245 13425 13452 14325 14352 13254".split()]
SIX = [relation(t) for t in ("+12345+12354+12435+14235", "+12345+12435+12453+13245", "+12345+13245+13425+13452",
                             "+13425+14235+14325", "+12435-13425+14352", "+13245+13254-14235")]
M5 = ray_matrix(5, ELEVEN)
in_kernel = rows_of(SIX, ELEVEN)
check("n = 5: kernel of dimension 6 for 11 orderings, spanned by the six printed relations; with reflections 6+11 = 17",
      len({REGION[5][b] for b in ELEVEN}) == 11 and len(kernel(M5, 11)) == 6 and rank(in_kernel) == 6
      and not any(any(r) for r in mul(M5, tr(in_kernel))) and dims[5] == 17)


def oriented_sum(n, terms, x):
    """Sum of (-1)^n_flip over the regions that contain a point of H_n."""
    return sum(c * SIGN[n][b] * all(at(HN[n][d], x) > 0 for d in REGION[n][b]) for b, c in terms.items())


samples = [(RND.randint(-4000, 4000) + Fr(1, 3),) for _ in range(300)]
check("n = 4: the oriented sum of the three associahedra is the whole line",
      len({oriented_sum(4, relation("+1234+1243+1423"), x) for x in samples}) == 1 and
      {oriented_sum(4, relation("+1234"), x) for x in samples} == {0, 1})
samples = [(RND.randint(-4000, 4000) + Fr(1, 3), RND.randint(-4000, 4000) + Fr(1, 7)) for _ in range(600)]
half = {(at(HN[5][2, 5], x) > 0, oriented_sum(5, SIX[3], x)) for x in samples}
check("n = 5: the oriented sum for the fourth relation is the half-plane X_{2,5} >= 0, which has no vertices",
      half in ({(True, 1), (False, 0)}, {(True, -1), (False, 0)}))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
