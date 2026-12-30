# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2512.14859
"Cosmology meets cluster algebra"
by M. Capuano, L. Ferro, T. Lukowski and A. Palazio.

Run:   python check_2512.14859.py        (path graphs with up to 5 vertices)
       python check_2512.14859.py 3      (up to 3; 3, 4 and 5 are possible)

Needs Python 3.8 or newer and nothing else.  Symbols, letters and rational functions are treated
exactly; the integrals and polylogarithms of sections 5 and 6 are computed numerically.
"""
import math
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, permutations, product

T0 = time.time()
if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] not in ("3", "4", "5")):
    print("usage: python check_2512.14859.py [n]   with n = 3, 4 or 5")
    sys.exit(2)
NMAX = int(sys.argv[1]) if len(sys.argv) == 2 else 5
RND = random.Random(2512)
PRIME = 2 ** 61 - 1
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def check(text, ok):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print("  %s  %s" % ("PASS" if ok else "FAIL", text), flush=True)


# ---------------------------------------------------------------- graphs, tubes and regions
class Graph:
    """Vertices 0..n-1; edges may be multiple or self-loops.  A linear function of the X_v and Y_e is
    a tuple of coefficients, first those of the X_v, then those of the Y_e.  A tube is a bit mask of
    vertices; E is the tuple of the edges that are not cut."""

    def __init__(self, name, n, edges):
        self.name, self.n, self.edges = name, n, edges
        self.dim = n + len(edges)
        self.full = tuple(range(len(edges)))

    def tubes(self, E):
        out = []
        for m in range(1, 1 << self.n):
            c = m & -m
            while True:
                d = c
                for e in E:
                    a, b = self.edges[e]
                    if m >> a & 1 and m >> b & 1 and (c >> a & 1 or c >> b & 1):
                        d |= 1 << a | 1 << b
                if d == c:
                    break
                c = d
            if c == m:
                out.append(m)
        return out

    def compatible(self, E, S, T):
        if S & T:
            return S != T and S & T in (S, T)
        return not any((S >> a & 1 and T >> b & 1) or (S >> b & 1 and T >> a & 1) for a, b in (self.edges[e] for e in E))

    def maximal(self, E):
        """All maximal u-tubings of the graph with the edges E."""
        out = []

        def extend(chosen, rest):
            if len(chosen) == self.n:
                out.append(chosen)
            for i, T in enumerate(rest):
                extend(chosen + (T,), [S for S in rest[i + 1:] if self.compatible(E, T, S)])

        extend((), self.tubes(E))
        return out

    def regions(self, E):
        """The region variables of all u-tubings of the graph with edges E, not only the maximal ones."""
        tubings = {c for tau in self.maximal(E) for k in range(1, self.n + 1) for c in combinations(tau, k)}
        return {self.region(E, tau, T) for tau in tubings for T in tau}

    def H(self, E, T):
        v = [T >> a & 1 for a in range(self.n)] + [0] * len(self.edges)
        for e, (a, b) in enumerate(self.edges):
            if not (e in E and T >> a & 1 and T >> b & 1):
                v[self.n + e] = (T >> a & 1) + (T >> b & 1)
        return tuple(v)

    def children(self, tau, T):
        inner = [S for S in tau if S != T and S & T == S]
        return [S for S in inner if not any(S != U and S & U == S for U in inner)]

    def region(self, E, tau, T):
        out = self.H(E, T)
        for S in self.children(tau, T):
            out = tuple(a - b for a, b in zip(out, self.H(E, S)))
        return out

    def cuts(self):
        """(sign, remaining edges) for all sets of cut edges."""
        for r in range(len(self.edges) + 1):
            for cut in combinations(self.full, r):
                yield (-1) ** r, tuple(e for e in self.full if e not in cut)


def path(n):
    return Graph("P%d" % n, n, tuple((i, i + 1) for i in range(n - 1)))


def value(form, x):
    return sum(a * b for a, b in zip(form, x))


def add(*terms):
    """Linear combination of symbols (dictionaries word -> coefficient)."""
    out = defaultdict(int)
    for c, S in terms:
        for w, a in S.items():
            out[w] += c * a
    return {w: a for w, a in out.items() if a}


def recursion(G, E):
    """Symbols of the integrals F_tau from the differential equations, for the graph with edges E."""

    @lru_cache(None)
    def F(tau):
        if not tau:
            return {(): 1}
        out = defaultdict(int)
        for T in tau:
            R = G.region(E, tau, T)
            for S in [T] + G.children(tau, T):
                gen = 1 if S == T else -1
                for w, c in F(tuple(U for U in tau if U != S)).items():
                    out[w + (R,)] += gen * c
        return {w: c for w, c in out.items() if c}

    return F


def symbol(G):
    """Symbol of psi_G^dS from the recursion, with the signs of the paper."""
    terms = []
    for sign, E in G.cuts():
        F = recursion(G, E)
        terms += [(sign, F(tau)) for tau in G.maximal(E)]
    return add(*terms)


def flat(G, x):
    """psi_G^flat as the sum over cuts and tubings."""
    total = Fr(0)
    for sign, E in G.cuts():
        for tau in G.maximal(E):
            total += sign / Fr(math.prod(value(G.H(E, T), x) for T in tau))
    return total


def flat_from_times(G, x):
    """The same function from the time integrals: int prod dt_v exp(X_v t_v) over t_v < 0 with
    exp(-Y|t-t'|) - exp(Y(t+t')) for each edge, as a sum over the orders of the times."""
    total = Fr(0)
    for sign, E in G.cuts():
        for order in permutations(range(G.n)):
            pos = {v: i for i, v in enumerate(order)}
            a = list(x[:G.n])
            for e, (u, v) in enumerate(G.edges):
                Y = x[G.n + e]
                if e not in E:
                    a[u] += Y
                    a[v] += Y
                elif u != v:
                    first, last = (u, v) if pos[u] < pos[v] else (v, u)
                    a[first] += Y
                    a[last] -= Y
            s, p = Fr(0), Fr(1)
            for v in order:
                s += a[v]
                p /= s
            total += sign * p
    return total


def residues(G, x, v):
    """Residues of psi_G^flat in x_v, for each linear function H_T that vanishes at the pole."""
    out = defaultdict(Fr)
    for sign, E in G.cuts():
        for tau in G.maximal(E):
            forms = [G.H(E, T) for T in tau]
            for h in forms:
                if h[v]:
                    y = list(x)
                    y[v] -= value(h, x)
                    out[h] += sign / Fr(math.prod(value(k, y) for k in forms if k != h))
    return {h: r for h, r in out.items() if r}


def derivative(S, vs, x):
    """d/dX_v1 d/dX_v2 ... of a function with symbol S, for different vertices, as a combination of
    functions with shorter symbols whose coefficients are evaluated at the point x."""

    def blocks(vs):
        """Each derivative acts on a coefficient d log that is already there or on the next letter."""
        out = [[]]
        for v in vs:
            out = [p[:i] + [p[i] + (v,)] + p[i + 1:] for p in out for i in range(len(p))] + [p + [(v,)] for p in out]
        return out

    out = defaultdict(Fr)
    for p in blocks(vs):
        for w, c in S.items():
            if len(p) <= len(w):
                t = Fr(c)
                for A, form in zip(p, reversed(w)):
                    t *= Fr((-1) ** (len(A) - 1) * math.factorial(len(A) - 1) * math.prod(form[v] for v in A)) / value(form, x) ** len(A)
                    if not t:
                        break
                out[w[:len(w) - len(p)]] += t
    return {w: c for w, c in out.items() if c}


def integrable(S, vectors):
    """d log a ^ d log b = 0 for each pair of neighbouring entries, modulo a prime; vectors(letter) is the
    gradient of the letter divided by its value."""
    wedges = {}
    n = len(next(iter(S)))
    ok = True
    for i in range(n - 1):
        groups = defaultdict(list)
        for w, c in S.items():
            groups[w[:i] + w[i + 2:]].append((c, w[i], w[i + 1]))
        for terms in groups.values():
            total = None
            for c, a, b in terms:
                if (a, b) not in wedges:
                    u, v = vectors(a), vectors(b)
                    wedges[a, b] = [(u[j] * v[k] - u[k] * v[j]) % PRIME for j, k in combinations(range(len(u)), 2)]
                w = wedges[a, b]
                total = [c * p for p in w] if total is None else [q + c * p for q, p in zip(total, w)]
            ok = ok and not any(q % PRIME for q in total)
    return ok


def point(dim):
    return [Fr(RND.randint(20, 400), RND.randint(1, 9)) for _ in range(dim)]


section("1. Wavefunction coefficients and the differential equations")
P = {n: path(n) for n in range(1, NMAX + 1)}
OTHER = [Graph("star with 3 legs", 4, ((0, 1), (0, 2), (0, 3))), Graph("bubble", 2, ((0, 1), (0, 1))),
         Graph("sunrise", 2, ((0, 1),) * 3), Graph("tadpole", 1, ((0, 0),)), Graph("triangle", 3, ((0, 1), (1, 2), (0, 2))),
         Graph("bubble with a leg", 3, ((0, 1), (0, 1), (1, 2)))]
ALL = list(P.values()) + OTHER
NAMES = ", ".join(G.name for G in ALL)
print("  graphs: " + NAMES)
SYMBOL = {G.name: symbol(G) for G in ALL}
x = point(3)
check("P2: psi^flat = 2Y/((X_1+X_2)(X_1+Y)(X_2+Y))",
      flat(P[2], x) == 2 * x[2] / ((x[0] + x[1]) * (x[0] + x[2]) * (x[1] + x[2])))
check("the sum over cut edges and maximal u-tubings equals the time integrals for psi^flat, all graphs",
      all(flat(G, x) == flat_from_times(G, x) for G in ALL for x in [point(G.dim)]))
SMALL = [G for G in ALL if G.n < 5]
ok = True
for G in SMALL:
    x = point(G.dim)
    D = derivative(SYMBOL[G.name], range(G.n), x)
    ok = ok and set(D) == {()} and D[()] == flat(G, x)
check("from the printed equations, d/dX_1 ... d/dX_n psi^dS = psi^flat, without logarithms (up to 4 vertices).\n"
      "        The integral requires (-1)^n psi^flat: the equation for d_kin F_tau lacks an overall minus sign, which matters for odd n", ok)
ok = True
for G in SMALL:
    x = point(G.dim)
    for v in range(G.n):
        D = derivative(SYMBOL[G.name], [u for u in range(G.n) if u != v], x)
        ok = ok and {w[0]: c for w, c in D.items() if w} == residues(G, x, v) and () not in D
check("the derivatives with respect to all X except one are the logarithms of the one-dimensional integrals", ok)
ok = True
for G in ALL:
    if G.n > 1:
        x = [RND.randrange(PRIME) for _ in range(G.dim)]
        ok = ok and integrable(SYMBOL[G.name], lambda a: [c * pow(value(a, x), -1, PRIME) % PRIME for c in a])
check("the symbols are integrable, in the X and the Y", ok)
F = recursion(P[2], (0,))
R, L1, L2, M1, M2 = (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 0, -1), (0, 1, -1)
check("P2: the printed symbol of F_{1,12}", F((1, 3)) == {(R, L1): 1, (R, M2): -1, (L1, M2): 1})
ok = True
for G in ALL:
    ok = ok and {a for w in SYMBOL[G.name] for a in w} <= set().union(*[G.regions(E) for _, E in G.cuts()])
check("every letter is a region variable of the graph (with cut or uncut edges)", ok)

section("2. The alphabet of path graphs")


# Points on a line: 0, 1 and the simplicial coordinates y_j^+-; a letter is a pair of points (a, b), the
# difference of their positions.
def X_form(n, i, k, s, t):
    """X_{i,i+k}^{s t} with i = 1..n; s, t = 0 if the edge does not exist."""
    v = [1 if i - 1 <= a <= i + k - 1 else 0 for a in range(n)] + [0] * (n - 1)
    if s:
        v[n + i - 2] = s
    if t:
        v[n + i + k - 1] = t
    return tuple(v)


def letters(n):
    """Region variable -> pair of points, X_{i,i+k}^{s t} = X_{1,n} (y_{i+k}^t - y_{i-1}^{-s})."""
    out = {}
    for i in range(1, n + 1):
        for k in range(n - i + 1):
            for s in ((1, -1) if i > 1 else (0,)):
                for t in ((1, -1) if i + k < n else (0,)):
                    a = (i - 1, -s) if s else 0
                    b = (i + k, t) if t else 1
                    out[X_form(n, i, k, s, t)] = (a, b)
    return out


def order(a):
    return (0, 0) if a == 0 else (0, 1) if a == 1 else a


def pair(a, b):
    return (a, b) if order(a) < order(b) else (b, a)


def reduced(n, S):
    """Symbol in the rescaled letters: X = X_{1,n} times a pair of points.  Returns the part without
    X_{1,n} and the part with it."""
    names = letters(n)
    out = defaultdict(int)
    for w, c in S.items():
        options = [("root",) if names[a] == (0, 1) else ("root", pair(*names[a])) for a in w]
        for u in product(*options):
            out[u] += c
    good = {w: c for w, c in out.items() if c and "root" not in w}
    return good, {w: c for w, c in out.items() if c and "root" in w}


def rank(rows):
    rows = [list(map(Fr, r)) for r in rows]
    r = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


ok_map = ok_all = ok_root = ok_rank = ok_plane = True
RED = {}
for n in range(2, NMAX + 1):
    names = letters(n)
    x = point(2 * n - 1)
    root = value(X_form(n, 1, n - 1, 0, 0), x)
    pos = {0: Fr(0), 1: Fr(1)}
    pos.update({(j, s): value(X_form(n, 1, j - 1, 0, s), x) / root for j in range(1, n) for s in (1, -1)})
    ok_map = ok_map and all(value(f, x) / root == pos[b] - pos[a] for f, (a, b) in names.items())
    used = {a for w in SYMBOL["P%d" % n] for a in w}
    ok_all = ok_all and used == set(names)
    RED[n], rest = reduced(n, SYMBOL["P%d" % n])
    ok_root = ok_root and not rest
    ok_rank = ok_rank and rank(list(names)) == 2 * n - 1
    planes = {pair(a, b) for a, b in combinations(pos, 2)} - {(0, 1)}
    missing = planes - {pair(*p) for p in names.values()}
    ok_plane = ok_plane and missing == {pair((j, 1), (j, -1)) for j in range(1, n)}
SIZES = "n = 2 to %d" % NMAX
check("the letters in the symbol are exactly the variables X_{i,i+k}^{+-+-}, %s" % SIZES, ok_all)
check("they are y_j, 1 - y_j and differences of the y_j^+- times X_{1,n}", ok_map)
check("only ratios appear: X_{1,n} drops out of the symbol", ok_root)
check("2n-1 of the region variables are linearly independent", ok_rank)
check("of the hyperplanes z_i = 0, z_i = 1, z_i = z_j of M_{0,2n+1} only the n-1 planes y_i^+ = y_i^- are missing", ok_plane)


REG = {n: P[n].regions(P[n].full) for n in (2, 3)}
check("P2: 3 tubes and 5 regions; P3: 6 tubes", [len(P[n].tubes(P[n].full)) for n in (2, 3)] == [3, 6] and len(REG[2]) == 5)
check("P3: the 13 region variables in the symbol, and one more, X_1+X_3-Y_12-Y_23 from the tubing {2, 123}, which cancels",
      len(letters(3)) == 13 and REG[3] - set(letters(3)) == {(1, 0, 1, -1, -1)} and len(REG[3]) == 14)
p, m = (1, 1), (1, -1)
N2 = letters(2)
check("P2: the letters X_11^+, X_22^+, X_11^-, X_22^- are y^+, 1-y^-, y^-, 1-y^+",
      [N2[f] for f in (L1, L2, M1, M2)] == [(0, p), (m, 1), (0, m), (p, 1)])
p2, m2 = (2, 1), (2, -1)
N3 = letters(3)
row = [(1, 0, 0, 1), (1, 0, 0, -1), (1, 1, 0, 1), (1, 1, 0, -1), (2, 1, -1, 0), (2, 1, 1, 0), (3, 0, -1, 0), (3, 0, 1, 0),
       (2, 0, -1, 1), (2, 0, 1, 1), (2, 0, -1, -1), (2, 0, 1, -1)]
check("P3: the printed list of 12 letters, and X_22^{++} = X_12^+ + X_23^+ - X_13",
      [N3[X_form(3, *a)] for a in row] == [(0, p), (0, m), (0, p2), (0, m2), (p, 1), (m, 1), (p2, 1), (m2, 1), (p, p2), (m, p2),
                                          (p, m2), (m, m2)] and
      X_form(3, 2, 0, 1, 1) == tuple(a + b - c for a, b, c in zip(X_form(3, 1, 1, 0, 1), X_form(3, 2, 1, 1, 0), X_form(3, 1, 2, 0, 0))))
y, z, u, v = (0, p), (0, m), (1, p), (1, m)
check("P2: the printed symbol of psi^dS", RED[2] == {(y, u): 1, (v, z): 1, (y, v): -1, (v, y): -1})
check("P3: the symbol has 72 words", len(RED[3]) == 72)
print("        numbers of words: " + ", ".join("%d for P%d" % (len(RED[n]), n) for n in RED))

section("3. Cluster algebras A_n and cross-ratios")


def triangulations(v):
    """Triangulations of a polygon as sets of diagonals and edges."""
    if len(v) == 2:
        return [frozenset([v])]
    return [a | b | {(v[0], v[-1])} for q in range(1, len(v) - 1) for a in triangulations(v[:q + 1]) for b in triangulations(v[q:])]


def quad(T, d):
    """The corners of the quadrilateral around the diagonal d, in cyclic order, starting with an end of d."""
    a, b = d
    N = max(max(e) for e in T)
    has = lambda i, j: (min(i, j), max(i, j)) in T
    j = [c for c in range(a + 1, b) if has(a, c) and has(c, b)]
    l = [c for c in list(range(1, a)) + list(range(b + 1, N + 1)) if has(a, c) and has(c, b)]
    return a, j[0], b, l[0]


def ratio(z, i, j, k, l):
    return (z[i] - z[j]) * (z[k] - z[l]) / ((z[i] - z[l]) * (z[j] - z[k]))


ok_inv = ok_mut = ok_num = ok_seed = ok_span = True
for n in range(1, 6):
    N = n + 3
    z = dict(enumerate(sorted(RND.sample(range(1, 4000), N)), 1))
    z = {i: Fr(a) for i, a in z.items()}
    values = set()
    for T in triangulations(tuple(range(1, N + 1))):
        inner = [d for d in T if d[1] - d[0] not in (1, N - 1)]
        X = {d: ratio(z, *quad(T, d)) for d in inner}
        values |= set(X.values())
        for d in inner:
            a, j, b, l = quad(T, d)
            new = (min(j, l), max(j, l))
            T2 = (T - {d}) | {new}
            ok_inv = ok_inv and ratio(z, *quad(T2, new)) == 1 / X[d]
            sides = [(min(e), max(e)) for e in ((a, j), (j, b), (b, l), (l, a))]
            for e in inner:
                if e != d:
                    s = sides.index(e) if e in sides else None
                    want_ = X[e] if s is None else X[e] * (1 + X[d]) if s % 2 == 0 else X[e] / (1 + 1 / X[d])
                    got = ratio(z, *quad(T2, e))
                    ok_mut = ok_mut and got == want_
    ok_num = ok_num and len(values) == 2 * math.comb(N, 4)
    # the points from the coordinates of the seed (13), (14), ..., (1 N-1)
    w = {1: Fr(-3), 2: Fr(1), 3: Fr(2)}
    for k in range(3, N):
        X = ratio(z, 1, k - 1, k, k + 1)
        c = X * (w[k - 1] - w[k]) / (w[1] - w[k - 1])
        w[k + 1] = (w[k] - c * w[1]) / (1 - c)
    ok_seed = ok_seed and all(ratio(w, *q) == ratio(z, *q) for q in combinations(range(1, N + 1), 4))
    index = {e: i for i, e in enumerate(combinations(range(1, N + 1), 2))}
    rows = []
    for i, j, k, l in combinations(range(1, N + 1), 4):
        r = [0] * len(index)
        for e, s in (((i, j), 1), ((k, l), 1), ((i, l), -1), ((j, k), -1)):
            r[index[e]] += s
        rows.append(r)
    ok_span = ok_span and rank(rows) == (n * (n + 3) // 2 if n > 1 else 1)
check("A_1 to A_5: a flip turns the cross-ratio of the diagonal into its inverse", ok_inv)
check("the cross-ratios of the other diagonals change as X-coordinates, X -> X(1+Z) or X/(1+1/Z)", ok_mut)
check("there are 2 C(n+3,4) different X-coordinates", ok_num)
check("all cross-ratios follow from those of the seed (13), (14), ..., (1,n+2)", ok_seed)
check("the X-coordinates generate as many independent letters as there are hyperplanes, n(n+3)/2, for n > 1", ok_span)

section("4. Symbols of Goncharov polylogarithms and the function basis")


def G_symbol(args, z):
    """The printed recursion; entries that are zero (a_i = a_i+-1) are left out."""
    if not args:
        return {(): 1}
    a = (z,) + tuple(args) + (0,)
    terms = []
    for i in range(1, len(args) + 1):
        rest = G_symbol(args[:i - 1] + args[i:], z)
        for other, sign in ((a[i - 1], 1), (a[i + 1], -1)):
            if other != a[i]:
                last = pair(a[i], other)
                terms.append((sign, {w + (last,): c for w, c in rest.items()} if last != (0, 1) else {}))
    return add(*terms)


def shuffle(a, b):
    if not a or not b:
        return [a + b]
    return [(a[0],) + w for w in shuffle(a[1:], b)] + [(b[0],) + w for w in shuffle(a, b[1:])]


def times(S, T):
    out = defaultdict(int)
    for a, c in S.items():
        for b, d in T.items():
            for w in shuffle(a, b):
                out[w] += c * d
    return {w: c for w, c in out.items() if c}


def gauss(N):
    """Nodes and weights of the Gauss-Legendre rule on (0, 1)."""
    out = []
    for i in range(N):
        t = math.cos(math.pi * (i + 0.75) / (N + 0.5))
        for _ in range(60):
            p0, p1 = 1.0, t
            for k in range(2, N + 1):
                p0, p1 = p1, ((2 * k - 1) * t * p1 - (k - 1) * p0) / k
            d = N * (t * p1 - p0) / (t * t - 1)
            step = p1 / d
            t -= step
            if abs(step) < 1e-15:
                break
        out.append(((1 + t) / 2, 1 / ((1 - t * t) * d * d)))
    return out


RULE = gauss(24)


def G_num(args, z):
    """Goncharov polylogarithm with letters outside [0, z], by nested integration."""
    if not args:
        return 1.0
    if len(args) == 1:
        return math.log(1 - z / args[0])
    return sum(w * z / (z * t - args[0]) * G_num(args[1:], z * t) for t, w in RULE)


ok = True
for args, z in (((2.3, -1.7), 0.9), ((-1.1, 3.1), 0.8), ((2.2, -1.4, 3.3), 0.9), ((-2.1, 1.9, -1.2), 0.7)):
    a = (z,) + args + (0.0,)
    want_ = [0.0] * len(a)
    for i in range(1, len(a) - 1):
        g = G_num(args[:i - 1] + args[i:], z)
        for o, s in ((i - 1, 1), (i + 1, -1)):
            want_[i] += s * g / (a[i] - a[o])
            want_[o] -= s * g / (a[i] - a[o])
    h = 1e-3
    for i in range(len(a) - 1):
        f = lambda e: (lambda b: G_num(b[1:-1], b[0]))(a[:i] + (a[i] + e,) + a[i + 1:])
        num = (8 * (f(h) - f(-h)) - f(2 * h) + f(-2 * h)) / (12 * h)
        ok = ok and abs(num - want_[i]) < 1e-9
check("the printed recursion for the symbol agrees with numerical derivatives of G, weights 2 and 3", ok)
check("G(0,...,0;z) = log^k(z)/k! and G(1,...,1;z) = log^k(1-z)/k! at the level of the symbol",
      all(G_symbol((0,) * k, p) == {((0, p),) * k: 1} and G_symbol((1,) * k, p) == {((1, p),) * k: 1} for k in (1, 2, 3)))
SET3 = [0, 1, p, m, p2]
ok = True
for z_, S in ((m2, SET3), (p2, SET3[:4])):
    for a, b, c in [tuple(RND.choice(S) for _ in range(3)) for _ in range(25)]:
        ok = ok and times(G_symbol((a,), z_), G_symbol((b, c), z_)) == add(*[(1, G_symbol(w, z_)) for w in shuffle((a,), (b, c))])
check("shuffle relations: S(G G) is the sum over shuffles", ok)


def lyndon(alphabet, k):
    """Duval's algorithm for the Lyndon words of length k."""
    n, w, out = len(alphabet), [-1], []
    while w:
        w[-1] += 1
        if len(w) == k:
            out.append(tuple(alphabet[i] for i in w))
        w = [w[i % len(w)] for i in range(k)]
        while w and w[-1] == n - 1:
            w.pop()
    return out


rot = lambda w: [w[i:] + w[:i] for i in range(1, len(w))]
check("Duval's algorithm gives the words that are smaller than all their rotations, up to length 4 on 5 letters",
      all(lyndon(range(q), k) == [w for w in product(range(q), repeat=k) if all(w < r for r in rot(w))]
          for q in range(1, 6) for k in range(1, 5)))


def generators(coordinates, k):
    """The functions G(Lyndon word of length k on 0, 1 and the previous coordinates; coordinate)."""
    return [(w, c) for i, c in enumerate(coordinates) for w in lyndon([0, 1] + coordinates[:i], k)]


W2 = {k: generators([p, m], k) for k in (1, 2)}
check("P2: the 5 functions of weight 1 and the 4 of weight 2",
      W2[1] == [((0,), p), ((1,), p), ((0,), m), ((1,), m), ((p,), m)] and
      W2[2] == [((0, 1), p), ((0, 1), m), ((0, p), m), ((1, p), m)])
check("P2: 25 functions of weight 0, 1 and 2", 1 + 5 + 4 + math.comb(5 + 1, 2) == 25 and (len(W2[1]), len(W2[2])) == (5, 4))
W3 = {k: generators([p, m, p2, m2], k) for k in (1, 2, 3)}
n1, n2, n3 = (len(W3[k]) for k in (1, 2, 3))
check("P3: 910 functions of weight 3, 70 of them pure and 840 products", (n3, n1 * n2 + math.comb(n1 + 2, 3)) == (70, 840))


def basis(W, weight):
    """Symbols of all products of generators of the given weight."""
    S = {g: G_symbol(*g) for k in W for g in W[k]}
    flat_ = [(k, g) for k in W for g in W[k]]
    out = []

    def go(start, left, sym):
        if not left:
            out.append(sym)
        for i in range(start, len(flat_)):
            k, g = flat_[i]
            if k <= left:
                go(i, left - k, times(sym, S[g]))

    go(0, weight, {(): 1})
    return out


def sparse_rank(vectors, prime=2 ** 31 - 1):
    pivots, number = {}, {}
    for S in vectors:
        S = {number.setdefault(w, len(number)): c % prime for w, c in S.items()}
        while S:
            w = min(S)
            if w not in pivots:
                inv = pow(S[w], -1, prime)
                pivots[w] = {a: c * inv % prime for a, c in S.items()}
                break
            f = S[w]
            for a, c in pivots[w].items():
                t = (S.get(a, 0) - f * c) % prime
                if t:
                    S[a] = t
                else:
                    S.pop(a, None)
    return len(pivots)


check("the symbols of the 19 functions of weight 2 for P2 are linearly independent", sparse_rank(basis(W2, 2)) == 19)
B3 = basis(W3, 3)
check("the symbols of the 910 functions of weight 3 for P3 are linearly independent", len(B3) == 910 and sparse_rank(B3) == 910)

section("5. The function for P2")


def combine(terms):
    """Symbol of a sum of products of G; terms: (coefficient, [(arguments, z), ...])."""
    out = []
    for c, factors in terms:
        S = {(): 1}
        for f in factors:
            S = times(S, G_symbol(*f))
        out.append((c, S))
    return add(*out)


EXP2 = [(-1, [((0, 1), p)]), (1, [((0, 1), m)]), (1, [((1,), p), ((0,), p)]), (-1, [((1,), m), ((0,), p)])]
check("the printed combination of G functions has the symbol of psi^dS", combine(EXP2) == RED[2])


def Li2(x):
    if x > 0.5:
        return math.pi ** 2 / 6 - (math.log(x) * math.log(1 - x) if x < 1 else 0) - Li2(1 - x)
    if x < -0.5:
        return -Li2(x / (x - 1)) - math.log(1 - x) ** 2 / 2
    return sum(x ** k / k ** 2 for k in range(1, 60))


def integral_P2(X1, X2, Y):
    """The double integral of psi^flat; the integral over x_2 is elementary."""
    total, h = 0.0, 1 / 32
    for i in range(-160, 161):
        t = i * h
        x = math.exp(math.pi / 2 * math.sinh(t))
        a, b = x + X1 + X2, X2 + Y
        c = x + X1 - Y
        inner = math.log1p(c / b) / c if abs(c / b) > 1e-9 else 1 / b
        total += h * math.pi / 2 * math.cosh(t) * x * 2 * Y / (x + X1 + Y) * inner
    return total


ok1 = ok2 = True
for _ in range(25):
    X1, X2 = RND.uniform(0.2, 3), RND.uniform(0.2, 3)
    Y = RND.uniform(0.05, 0.95) * min(X1, X2)
    a, b = (X1 + Y) / (X1 + X2), (X1 - Y) / (X1 + X2)
    I = integral_P2(X1, X2, Y)
    f = -Li2(b) - Li2(1 - a) - math.log(1 - b) * math.log(a) + math.pi ** 2 / 6
    g = Li2(a) - Li2(b) + math.log(1 - a) * math.log(a) - math.log(1 - b) * math.log(a)
    ok1, ok2 = ok1 and abs(I - f) < 1e-9, ok2 and abs(I - g) < 1e-9
check("the function -Li2(y^-) - Li2(1-y^+) - Li1(y^-) Li1(1-y^+) + pi^2/6 is the double integral (25 points, 9 digits)", ok1)
check("so is the second printed expression", ok2)

section("6. The function for P3")
PRINTED = """-G(0,1,a;d)+G(0,1,a;c)+G(0,1,b;d)-G(0,1,b;c)
-G(0,a,1;d)+G(0,a,1;c)+G(0,b,1;d)-G(0,b,1;c)
+G(1;d)G(0,1;a)-G(1;c)G(0,1;a)-G(a;d)G(0,1;a)+G(a;c)G(0,1;a)
+G(a;d)G(0,1;d)-G(b;d)G(0,1;d)-G(1;d)G(0,1;b)+G(1;c)G(0,1;b)
+G(b;d)G(0,1;b)-G(b;c)G(0,1;b)-G(a;c)G(0,1;c)+G(b;c)G(0,1;c)
+G(1;d)G(0,a;c)-G(1;c)G(0,a;c)-G(1;d)G(0,b;c)+G(1;c)G(0,b;c)
+G(0;b)G(1,a;d)-G(0;b)G(1,a;c)-G(0;b)G(1,b;d)+G(0;b)G(1,b;c)
+G(0;b)G(1;a)G(1;c)-G(0;b)G(1;b)G(1;c)+G(0;b)G(1;a)G(a;d)
-G(0;b)G(1;d)G(a;d)-G(0;b)G(1;a)G(a;c)+G(0;b)G(1;d)G(a;c)
-G(0;c)G(1;d)G(a;c)+G(0;c)G(1;c)G(a;c)+G(0;b)G(1;d)G(b;d)
-G(0;b)G(1;b)G(b;d)-G(0;b)G(1;d)G(b;c)+G(0;c)G(1;d)G(b;c)
+G(0;b)G(1;b)G(b;c)-G(0;c)G(1;c)G(b;c)+G(0;a)G(0;b)G(1;d)
+G(0;b)G(1;d)G(1;b)-G(0;b)G(1;a)G(1;d)-G(0;a)G(0;b)G(1;c)
-hG(0;a)G(0;a)G(1;d)-hG(0;b)G(0;b)G(1;d)
+hG(0;a)G(0;a)G(1;c)+hG(0;b)G(0;b)G(1;c)"""
# a = y_1^-, b = y_1^+, c = y_2^+, d = y_2^-, h = 1/2


def parse(text):
    names = {"0": 0, "1": 1, "a": m, "b": p, "c": p2, "d": m2}
    out = []
    for term in text.replace("\n", "").replace("-", " -").replace("+", " +").split():
        c = Fr(1 if term[0] == "+" else -1, 2 if term[1] == "h" else 1)
        factors = []
        for f in term[1:].lstrip("h").strip("G()").split(")G("):
            args, z_ = f.split(";")
            factors.append((tuple(names[a] for a in args.split(",")), names[z_]))
        out.append((c, factors))
    return out


TERMS = parse(PRINTED)
S3 = combine(TERMS)
check("the printed sum of %d products of G functions has the symbol that follows from the printed equations" % len(TERMS),
      S3 == RED[3])
x = point(5)
D = derivative(SYMBOL["P3"], range(3), x)
check("its third derivative d/dX_1 d/dX_2 d/dX_3 is +psi^flat > 0, while the integral over x_v > 0 gives -psi^flat:\n"
      "        the printed function is minus the wavefunction coefficient", D == {(): flat(P[3], x)} and D[()] > 0)
check("each of the printed terms is needed: none has a vanishing symbol",
      all(combine([TERMS[i]]) for i in range(len(TERMS))))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
