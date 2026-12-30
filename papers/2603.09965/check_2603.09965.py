# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2603.09965
"Generalised cluster adjacency for cosmology"
by M. Capuano, L. Ferro, T. Lukowski, A. Palazio and Y.-Q. Zhang.

Run:   python check_2603.09965.py        (trees with up to 5 vertices)
       python check_2603.09965.py 3      (up to 3; 3, 4 and 5 are possible)

Needs Python 3.8 or newer and nothing else.  Symbols are treated exactly.  Large systems of linear
equations are solved modulo the prime 2^31 - 1.
"""
import math
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product

T0 = time.time()
if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] not in ("3", "4", "5")):
    print("usage: python check_2603.09965.py [n]   with n = 3, 4 or 5")
    sys.exit(2)
NMAX = int(sys.argv[1]) if len(sys.argv) == 2 else 5
RND = random.Random(2603)
PRIME = 2 ** 31 - 1
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def check(text, ok):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print("  %s  %s" % ("PASS" if ok else "FAIL", text), flush=True)


# ---------------------------------------------------------------- graphs and their symbols
class Graph:
    """Vertices 0..n-1; edges may be multiple or self-loops.  A linear function of the X_v and Y_e is
    a tuple of coefficients, first those of the X_v, then those of the Y_e.  A tube is a bit mask of
    vertices; E is a tuple of edges that are not cut."""

    def __init__(self, name, n, edges):
        self.name, self.n, self.edges = name, n, edges
        self.size = n + len(edges)
        self.full = tuple(range(len(edges)))
        self.root = (1 << self.size) - 1

    def tubes(self, E):
        return connected(self.n, [self.edges[e] for e in E])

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

    # the extended graph: vertices 0..n-1 as before, and n+e in the middle of the edge e
    def extended_tubes(self):
        links = [(a, self.n + e) for e, ab in enumerate(self.edges) for a in ab]
        return connected(self.size, links)

    def form(self, T):
        """H~ of a set of vertices of the extended graph: X + sum of Y for a vertex of G, -2Y for a cross."""
        v = [T >> a & 1 for a in range(self.n)]
        return tuple(v + [(T >> a & 1) + (T >> b & 1) - 2 * (T >> (self.n + e) & 1) for e, (a, b) in enumerate(self.edges)])

    def letters(self):
        """The alphabet: all tubes of the extended graph except the single crosses."""
        return [T for T in self.extended_tubes() if T not in [1 << self.n + e for e in self.full]]

    def tilde(self, T):
        """The tube of the extended graph that corresponds to a tube T of G."""
        return T + sum(1 << self.n + e for e, (a, b) in enumerate(self.edges) if T >> a & 1 and T >> b & 1)


def connected(n, links):
    out = []
    for m in range(1, 1 << n):
        c = m & -m
        while True:
            d = c
            for a, b in links:
                if m >> a & 1 and m >> b & 1 and (c >> a & 1 or c >> b & 1):
                    d |= 1 << a | 1 << b
            if d == c:
                break
            c = d
        if c == m:
            out.append(m)
    return out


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


def equations(G, E, tau):
    """Right-hand side of the differential equation for F_tau: (coefficient, letter, tau')."""
    for T in tau:
        R = G.region(E, tau, T)
        for S in [T] + G.children(tau, T):
            yield (1 if S == T else -1), R, tuple(U for U in tau if U != S)


def recursion(G, E):
    @lru_cache(None)
    def F(tau):
        if not tau:
            return {(): 1}
        out = defaultdict(int)
        for c, R, rest in equations(G, E, tau):
            for w, a in F(rest).items():
                out[w + (R,)] += c * a
        return {w: c for w, c in out.items() if c}

    return F


@lru_cache(None)
def symbol(G):
    """Symbol of psi_G from the differential equations; the letters are linear functions."""
    terms = []
    for sign, E in G.cuts():
        F = recursion(G, E)
        terms += [(sign, F(tau)) for tau in G.maximal(E)]
    return add(*terms)


@lru_cache(None)
def tube_symbol(G):
    """The same with the letters written as tubes of the extended graph; None if a letter is not a tube."""
    tubes = defaultdict(list)
    for T in G.extended_tubes():
        tubes[G.form(T)].append(T)
    if any(len(t) > 1 for t in tubes.values()) or any(a not in tubes for w in symbol(G) for a in w):
        return None
    return {tuple(tubes[a][0] for a in w): c for w, c in symbol(G).items()}


def flat(G, x):
    """psi_G^flat as the sum over cuts and tubings."""
    total = Fr(0)
    for sign, E in G.cuts():
        for tau in G.maximal(E):
            total += sign / Fr(math.prod(value(G.H(E, T), x) for T in tau))
    return total


def derivative(S, vs, x):
    """d/dX_v1 d/dX_v2 ... of a function with symbol S, for different vertices, as a combination of
    functions with shorter symbols whose coefficients are evaluated at the point x."""

    def blocks(vs):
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


def shuffle(S, T):
    @lru_cache(None)
    def words(u, v):
        if not u or not v:
            return (u + v,)
        return tuple((u[0],) + w for w in words(u[1:], v)) + tuple((v[0],) + w for w in words(u, v[1:]))

    out = defaultdict(int)
    for u, a in S.items():
        for v, b in T.items():
            for w in words(u, v):
                out[w] += a * b
    return dict(out)


def point(dim):
    return [Fr(RND.randint(20, 400), RND.randint(1, 9)) for _ in range(dim)]


def compatible(S, T):
    """Compatibility on the extended graph: nested or disjoint."""
    return S & T in (0, S, T)


def ordered(word):
    """The ordered single cluster condition for one word: distinct, compatible, larger tubes first."""
    return all(S != T and compatible(S, T) and S & T != S for i, S in enumerate(word) for T in word[i + 1:])


TREES = [path(n) for n in range(2, NMAX + 1)]
if NMAX >= 4:
    TREES.append(Graph("S4", 4, ((0, 1), (0, 2), (0, 3))))
if NMAX >= 5:
    TREES += [Graph("S5", 5, ((0, 1), (0, 2), (0, 3), (0, 4))), Graph("fork", 5, ((0, 1), (1, 2), (2, 3), (2, 4)))]
LOOPS = [Graph("tadpole", 1, ((0, 0),)), Graph("bubble", 2, ((0, 1), (0, 1))), Graph("sunrise", 2, ((0, 1),) * 3),
         Graph("triangle", 3, ((0, 1), (1, 2), (0, 2))), Graph("bubble with a leg", 3, ((0, 1), (0, 1), (1, 2)))]
BY = {G.name: G for G in TREES + LOOPS}
P1, P2, P3 = path(1), BY["P2"], BY["P3"]
names = ", ".join(G.name for G in TREES)

section("1. Differential equations and symbols")
print("  trees: %s" % names)
print("  graphs with loops: " + ", ".join(G.name for G in LOOPS))
L1, L2, M1, M2, R12, YY = (1, 0, 1), (0, 1, 1), (1, 0, -1), (0, 1, -1), (1, 1, 0), (0, 0, -2)
uncut, cut = (0,), ()
printed = {(uncut, (1, 3)): {(M2, (1,)): 1, (L1, (3,)): 1, (M2, (3,)): -1},
           (uncut, (2, 3)): {(M1, (2,)): 1, (L2, (3,)): 1, (M1, (3,)): -1},
           (cut, (1, 2)): {(L2, (1,)): 1, (L1, (2,)): 1},
           (uncut, (1,)): {(L1, ()): 1}, (uncut, (2,)): {(L2, ()): 1}, (uncut, (3,)): {(R12, ()): 1}}
check("P2: the printed 7x7 matrix of the differential equations",
      all({(R, rest): c for c, R, rest in equations(P2, E, tau)} == row for (E, tau), row in printed.items()))
ok = True
for G in TREES + LOOPS:
    if G.n < 5:
        for _, E in G.cuts():
            F = recursion(G, E)
            for tau in G.maximal(E):
                for k in range(G.n + 1):
                    ok = ok and all(len(w) == k for t in combinations(tau, k) for w in F(t))
check("the symbol of F_tau has length |tau|, all tubings of all graphs with up to 4 vertices", ok)
ok = True
for G in [P1] + TREES + LOOPS:
    if G.n < 5:
        x = point(G.size)
        ok = ok and derivative(symbol(G), range(G.n), x) == {(): flat(G, x)}
check("from the printed equations, d/dX_1 ... d/dX_n psi = psi^flat (up to 4 vertices).  The integral requires\n"
      "        (-1)^n psi^flat: as in arXiv:2512.14859, the equations lack an overall minus sign, which matters for odd n", ok)
check("P2: the printed symbol", symbol(P2) == {(L1, M2): 1, (L1, L2): -1, (R12, M2): -1, (R12, L2): 1,
                                              (L2, M1): 1, (L2, L1): -1, (R12, M1): -1, (R12, L1): 1})

section("2. Letters as tubes of the extended graph")
check("P2: the six tubes and their functions",
      {T: P2.form(T) for T in P2.extended_tubes()} == {1: L1, 4: YY, 2: L2, 5: M1, 6: M2, 7: R12})
ok = all(G.form(G.root) == (1,) * G.n + (0,) * len(G.edges) for G in TREES + LOOPS)
check("the root is the total energy", ok)
ok = all(G.form(G.tilde(T)) == G.H(G.full, T) and G.tilde(T) in G.extended_tubes() for G in TREES + LOOPS for T in G.tubes(G.full))
check("every tube of G has a tube of the extended graph with the same function", ok)
check("all letters of all symbols are tubes of the extended graph, and different tubes give different letters",
      all(tube_symbol(G) is not None for G in TREES + LOOPS))
check("the letters are all these tubes except the -2Y, which never appear, for the trees",
      all({a for w in tube_symbol(G) for a in w} == set(G.letters()) for G in TREES))
check("the same for the graphs with loops",
      all({a for w in tube_symbol(G) for a in w} == set(G.letters()) for G in LOOPS))
print("        letters: " + ", ".join("%s %d" % (G.name, len(G.letters())) for G in TREES + LOOPS))
print("        words:   " + ", ".join("%s %d" % (G.name, len(symbol(G))) for G in TREES + LOOPS))
bad = [(S, T) for S, T in combinations(P2.extended_tubes(), 2) if not compatible(S, T)]
check("P2: the only pair of incompatible tubes is X_1-Y, X_2-Y", bad == [(5, 6)])
check("main result: the letters of each word are compatible tubes, for the trees",
      all(compatible(S, T) for G in TREES for w in tube_symbol(G) for S, T in combinations(w, 2)))
check("the same for the graphs with loops",
      all(compatible(S, T) for G in LOOPS for w in tube_symbol(G) for S, T in combinations(w, 2)))
if "S4" in BY:
    check("S4: 33 letters, 36 tubes of the extended graph", (len(BY["S4"].letters()), len(BY["S4"].extended_tubes())) == (33, 36))

section("3. Path graphs and the cluster algebra A_{2n-3}")


def position(n, T):
    """The interval [i, j] of the extended path graph, with the vertices counted from 1 along the line."""
    where = [2 * a + 1 for a in range(n)] + [2 * e + 2 for e in range(n - 1)]
    p = sorted(where[a] for a in range(2 * n - 1) if T >> a & 1)
    return p[0], p[-1]


def crossing(d, e):
    (a, b), (c, f) = sorted((d, e))
    return a < c < b < f


def H(G, T, x):
    return value(G.form(T), x) if T else 0


N = 7
ok_map = ok_cross = ok_exchange = ok_count = ok_gr = True
for n in range(2, N + 1):
    G = path(n)
    x = point(2 * n - 1)
    tubes = G.extended_tubes()
    chord = {T: (position(n, T)[0], position(n, T)[1] + 1) for T in tubes}
    ok_map = ok_map and sorted(chord.values()) == list(combinations(range(1, 2 * n + 1), 2))
    ok_cross = ok_cross and all(compatible(S, T) != crossing(chord[S], chord[T]) for S, T in combinations(tubes, 2))
    ok_exchange = ok_exchange and all(
        H(G, S, x) * H(G, T, x) == H(G, S | T, x) * H(G, S & T, x) + H(G, S & ~T, x) * H(G, T & ~S, x)
        for S, T in combinations(tubes, 2) if not compatible(S, T))
    edges = [T for T, (a, b) in chord.items() if b - a in (1, 2 * n - 1)]
    ok_count = ok_count and len(tubes) == n * (2 * n - 1) and len(tubes) - len(edges) == n * (2 * n - 3)
    ok_count = ok_count and set(edges) == {1 << a for a in range(2 * n - 1)} | {G.root}
    z = [0]
    for i in range(1, n):
        s = sum(x[:i])
        z += [s + x[n + i - 1], s - x[n + i - 1]]
    z.append(sum(x[:n]))
    ok_gr = ok_gr and all(H(G, T, x) == z[b - 1] - z[a - 1] for T, (a, b) in chord.items())
SIZE = "n = 2 to %d" % N
check("tubes [i,j] of the extended graph are the edges and chords d_{i,j+1} of the 2n-gon, %s" % SIZE, ok_map)
check("compatible tubes are the chords that do not cross", ok_cross)
x = point(3)
a, b, c, d, e, f = [value(v, x) for v in (M1, M2, L1, L2, YY, R12)]
check("P2: the exchange relation of A_1", a * b == c * d + e * f)
check("the exchange relation H_1 H_2 = H_{1u2} H_{1n2} + H_{1-2} H_{2-1} for all incompatible pairs", ok_exchange)
check("n(2n-1) tubes; the single vertices and the root are the 2n frozen variables; n(2n-3) mutable ones", ok_count)
check("the minors of the printed 2 x 2n matrix are the letters", ok_gr)

section("4. Discontinuities and the ordered single cluster condition")


def disc(S, form):
    """Keep the words that start with the letter, and drop it."""
    return {w[1:]: c for w, c in S.items() if w[0] == form}


def part(G, vertices, edges, shift):
    """Symbol of the connected subgraph with these vertices and edges, as linear functions on G, with
    X_v -> X_v + shift[v], where shift[v] is a dictionary edge -> coefficient."""
    v_new = {v: i for i, v in enumerate(vertices)}
    K = Graph("part", len(vertices), tuple((v_new[a], v_new[b]) for a, b in (G.edges[e] for e in edges)))

    def translate(form):
        out = [0] * G.size
        for v, i in v_new.items():
            out[v] = form[i]
            for e, s in shift[v].items():
                out[G.n + e] += form[i] * s
        for j, e in enumerate(edges):
            out[G.n + e] += form[K.n + j]
        return tuple(out)

    return {tuple(map(translate, w)): c for w, c in symbol(K).items()}


def disc_formula(G, T, E):
    """Right-hand side of the formula for the connected subgraph with vertices T and edges E."""
    inside = [v for v in range(G.n) if T >> v & 1]
    cut_edges = [e for e in G.full if e not in E and any(T >> v & 1 for v in G.edges[e])]
    shift = {v: {} for v in inside}
    for e in cut_edges:
        for v in G.edges[e]:
            if v in shift:
                shift[v][e] = shift[v].get(e, 0) + 1
    S = part(G, inside, E, shift)
    sign = (-1) ** sum(all(T >> v & 1 for v in G.edges[e]) for e in cut_edges)      # only for loops
    out = {w: sign * c for w, c in disc(S, G.H(E, T)).items()}
    rest = sum(1 << v for v in range(G.n)) & ~T
    while rest:
        links = [ab for ab in G.edges if rest >> ab[0] & 1 and rest >> ab[1] & 1]
        C = max((m for m in connected(G.n, links) if m & rest == m and m & (rest & -rest)), key=lambda m: bin(m).count("1"))
        rest &= ~C
        outside = [v for v in range(G.n) if C >> v & 1]
        own = [e for e in G.full if all(C >> v & 1 for v in G.edges[e])]
        ends = [(e, v) for e in cut_edges for v in G.edges[e] if C >> v & 1]
        total = []
        for sigma in product((1, -1), repeat=len(ends)):
            shift = {v: {e: s for (e, u), s in zip(ends, sigma) if u == v} for v in outside}
            total.append(((-1) ** sigma.count(1), part(G, outside, own, shift)))
        out = shuffle(out, add(*total))
    return {w: c for w, c in out.items() if c}


SMALL = [G for G in TREES if G.n < 5]
check("the first entries are the functions H_T of the tubes of G, for the trees",
      all({w[0] for w in symbol(G)} == {G.H(G.full, T) for T in G.tubes(G.full)} for G in TREES))
check("the formula for the discontinuity in H_T, for all tubes of the trees with up to 4 vertices",
      all(disc(symbol(G), G.H(G.full, T)) == disc_formula(G, T, tuple(e for e in G.full if all(T >> v & 1 for v in G.edges[e])))
          for G in SMALL for T in G.tubes(G.full)))
ok = True
for G in LOOPS:
    channels = {}
    for r in range(len(G.edges) + 1):
        for E in combinations(G.full, r):
            for T in G.tubes(E):
                if all(T >> v & 1 for e in E for v in G.edges[e]):
                    channels.setdefault(G.H(E, T), []).append((T, E))
    ok = ok and all(len(c) == 1 for c in channels.values()) and {w[0] for w in symbol(G)} == set(channels)
    ok = ok and all(disc(symbol(G), h) == disc_formula(G, *c[0]) for h, c in channels.items())
check("the same with loops, if T runs over all connected subgraphs, also those that are not induced by vertices, with a sign\n"
      "        for each cut edge that has both ends in T", ok)


def leaf_disc(G, leaf, S_small):
    """Right-hand side of the leaf formula.  S_small gives the symbol of the graph without the leaf."""
    e = next(i for i, ab in enumerate(G.edges) if leaf in ab)
    centre = sum(G.edges[e]) - leaf
    keep = [v for v in range(G.n) if v != leaf]
    edges = [i for i in G.full if i != e]
    new = {v: i for i, v in enumerate(keep)}
    K = Graph("small", G.n - 1, tuple((new[a], new[b]) for a, b in (G.edges[i] for i in edges)))
    S = S_small(K)

    def translate(form, s):
        out = [0] * G.size
        for v, i in new.items():
            out[v] = form[i]
        for j, i in enumerate(edges):
            out[G.n + i] = form[K.n + j]
        out[G.n + e] = s * form[new[centre]]
        return tuple(out)

    return add(*[(-s, {tuple(translate(a, s) for a in w): c for w, c in S.items()}) for s in (1, -1)])


def leaves(G):
    return [v for v in range(G.n) if sum(v in ab for ab in G.edges) == 1]


def leaf_form(G, leaf):
    return G.H(G.full, 1 << leaf)


check("the formula for the discontinuity in X_n + Y at every leaf of the trees",
      all(disc(symbol(G), leaf_form(G, v)) == leaf_disc(G, v, symbol) for G in TREES for v in leaves(G)))
check("ordered single cluster condition: a smaller tube never stands before a larger one, for the trees",
      all(ordered(w) for G in TREES for w in tube_symbol(G)))
check("the same for the graphs with loops", all(ordered(w) for G in LOOPS for w in tube_symbol(G)))


def single(G, T):
    return bin(T & ((1 << G.n) - 1)).count("1") == 1


check("the last entries are the tubes with a single vertex of G, and all of them appear",
      all({w[-1] for w in tube_symbol(G)} == {T for T in G.letters() if single(G, T)} for G in TREES))

section("5. Relations between the two-forms d log a ^ d log b")


def reduce_rows(rows):
    """Gaussian elimination of sparse rows {column: value} modulo PRIME.  The pivot of a row is its
    largest column; the result is {pivot: rest of the row}."""
    pivots = {}
    for row in sorted(rows, key=len):
        row = dict(row)
        while True:
            hit = [c for c in row if c in pivots]
            if not hit:
                break
            for c in hit:
                f = row.pop(c, 0)
                if f:
                    for k, v in pivots[c].items():
                        t = (row.get(k, 0) - f * v) % PRIME
                        if t:
                            row[k] = t
                        else:
                            row.pop(k, None)
        if row:
            c = max(row)
            inv = pow(row.pop(c), PRIME - 2, PRIME)
            pivots[c] = {k: v * inv % PRIME for k, v in row.items()}
    return pivots


def express(pivots, size):
    """Each column in terms of the columns that are not pivots."""
    out = []
    for c in range(size):
        r = {c: 1}
        if c in pivots:
            r = {}
            for k, v in pivots[c].items():
                for a, b in out[k].items():
                    t = (r.get(a, 0) - v * b) % PRIME
                    if t:
                        r[a] = t
                    else:
                        r.pop(a, None)
        out.append(r)
    return out


def nullspace(rows, size):
    basis = defaultdict(dict)
    for c, r in enumerate(express(reduce_rows(rows), size)):
        for k, v in r.items():
            basis[k][c] = v
    return list(basis.values())


class Forms:
    """The two-forms d log a ^ d log b modulo the relations from pairs of disjoint tubes."""

    def __init__(self, G):
        self.A = sorted(G.letters())
        self.number = {T: i for i, T in enumerate(self.A)}
        self.pairs = list(combinations(range(len(self.A)), 2))
        self.index = {p: i for i, p in enumerate(self.pairs)}
        self.relations = []
        for S, T in combinations(self.A, 2):
            if S & T == 0 and S | T in self.number:
                i, j, k = (self.number[U] for U in (S, T, S | T))
                row = {}
                for c, a, b in ((1, i, k), (-1, j, k), (-1, i, j)):
                    row[self.index[min(a, b), max(a, b)]] = (c if a < b else -c) % PRIME
                self.relations.append(row)
        pivots = reduce_rows(self.relations)
        self.rank = len(pivots)
        self.table = express(pivots, len(self.pairs))

    def wedge(self, a, b):
        if a == b:
            return {}
        r = self.table[self.index[min(a, b), max(a, b)]]
        return r if a < b else {k: PRIME - v for k, v in r.items()}


def dense_rank(rows, target=None):
    """Rank modulo PRIME; stops as soon as the target is reached."""
    pivots = []
    for row in rows:
        row = list(row)
        for c, top in pivots:
            f = row[c]
            if f:
                row = [(u - f * v) % PRIME for u, v in zip(row, top)]
        c = next((i for i, v in enumerate(row) if v), None)
        if c is not None:
            inv = pow(row[c], PRIME - 2, PRIME)
            pivots.append((c, [v * inv % PRIME for v in row]))
            if len(pivots) == target:
                break
    return len(pivots)


BOOT = [G for G in TREES if G.n < 5]
FORMS = {G.name: Forms(G) for G in BOOT}
ok_rel = ok_all = True
for G in BOOT:
    W = FORMS[G.name]
    rows = []
    for _ in range(2 * (len(W.pairs) - W.rank) // G.size + 3):
        x = [RND.randrange(1, PRIME) for _ in range(G.size)]
        g = []
        for T in W.A:
            h = G.form(T)
            inv = pow(value(h, x) % PRIME, PRIME - 2, PRIME)
            g.append([c * inv % PRIME for c in h])
        rows += [[(g[a][i] * g[b][j] - g[a][j] * g[b][i]) % PRIME for a, b in W.pairs] for i, j in combinations(range(G.size), 2)]
    ok_rel = ok_rel and all(sum(v * row[k] for k, v in r.items()) % PRIME == 0 for r in W.relations for row in rows)
    RND.shuffle(rows)
    ok_all = ok_all and dense_rank(rows, len(W.pairs) - W.rank) == len(W.pairs) - W.rank
GRAPHS = ", ".join(G.name for G in BOOT)
check("the printed relation for all pairs of disjoint tubes whose union is a tube, %s" % GRAPHS, ok_rel)
check("there are no other relations", ok_all)
print("        letters, pairs, relations: " + ", ".join("%s %d, %d, %d" % (
    G.name, len(FORMS[G.name].A), len(FORMS[G.name].pairs), FORMS[G.name].rank) for G in BOOT))

section("6. The bootstrap")


def integrable_dimension(G, scale_invariant=True):
    """Number of integrable symbols of length n with the right first entries.  The symbols of length k are
    combinations of S (x) a, with S in a basis for length k-1; only the last two entries give conditions.
    With scale_invariant the letters are ratios a/(total energy)."""
    W = FORMS[G.name]
    root = W.number[G.root]
    B = [i for i in range(len(W.A)) if i != root or not scale_invariant]
    wedge = {}
    for i, a in enumerate(B):
        for j, b in enumerate(B):
            r = dict(W.wedge(a, b))
            if scale_invariant:
                for g in (W.wedge(a, root), W.wedge(root, b)):
                    for k, v in g.items():
                        t = (r.get(k, 0) - v) % PRIME
                        if t:
                            r[k] = t
                        else:
                            r.pop(k, None)
            wedge[i, j] = r
    first = {G.tilde(T) for T in G.tubes(G.full)}
    basis = [{(0, i): 1} for i, a in enumerate(B) if W.A[a] in first]
    for k in range(2, G.n + 1):
        rows = defaultdict(dict)
        for i, S in enumerate(basis):
            for (j, b), c in S.items():
                for a in range(len(B)):
                    for q, v in wedge[b, a].items():
                        row, col = rows[j, q], i * len(B) + a
                        t = (row.get(col, 0) + c * v) % PRIME
                        if t:
                            row[col] = t
                        else:
                            row.pop(col, None)
        rows = [r for r in rows.values() if r]
        size = len(basis) * len(B)
        if k == G.n:
            return size - len(reduce_rows(rows))
        basis = [{divmod(c, len(B)): v for c, v in s.items()} for s in nullspace(rows, size)]


def cluster_space(G, allowed):
    """Integrable, scale invariant symbols with the right first entries, all of whose words are allowed.
    Each beginning of an allowed word must be allowed as well."""
    W = FORMS[G.name]
    size = len(W.A)
    first = [W.number[G.tilde(T)] for T in G.tubes(G.full)]
    basis = [{(first[0],): 1, (a,): PRIME - 1} for a in first[1:]]
    for k in range(2, G.n + 1):
        rows = defaultdict(dict)

        def put(key, col, v):
            row = rows[key]
            t = (row.get(col, 0) + v) % PRIME
            if t:
                row[col] = t
            else:
                row.pop(col, None)

        for i, S in enumerate(basis):
            for w, c in S.items():
                for a in range(size):
                    col = i * size + a
                    put(("scale", w), col, c)
                    if not allowed(tuple(W.A[b] for b in w) + (W.A[a],)):
                        put(("word", w, a), col, c)
                    for q, v in W.wedge(w[-1], a).items():
                        put(("wedge", w[:-1], q), col, c * v)
        new = []
        for s in nullspace([r for r in rows.values() if r], len(basis) * size):
            out = defaultdict(int)
            for col, v in s.items():
                i, a = divmod(col, size)
                for w, c in basis[i].items():
                    out[w + (a,)] = (out[w + (a,)] + c * v) % PRIME
            new.append({w: c for w, c in out.items() if c})
        basis = new
    return [{tuple(W.A[a] for a in w): c for w, c in S.items()} for S in basis]


def small(c):
    """The integer or fraction with small numerator and denominator that is equal to c modulo PRIME."""
    for q in range(1, 100):
        t = c * q % PRIME
        if min(t, PRIME - t) < 100:
            return Fr(t if t < 100 else t - PRIME, q)
    return None


def fix(space, target, first):
    """Combinations of the symbols in the space whose words starting with the letter are the target.
    Returns (number of free parameters, solution)."""
    size = len(space)
    words = {w for S in space for w in S if w[0] == first} | {(first,) + w for w in target}
    rows = []
    for w in words:
        row = {i + 1: S[w] for i, S in enumerate(space) if w in S}
        if target.get(w[1:]):
            row[0] = -target[w[1:]] % PRIME
        if row:
            rows.append(row)
    pivots = reduce_rows(rows)
    if 0 in pivots:
        return None, None
    value_of = [r.get(0, 0) for r in express(pivots, size + 1)]
    out = defaultdict(int)
    for i, S in enumerate(space):
        for w, c in S.items():
            out[w] = (out[w] + value_of[i + 1] * c) % PRIME
    return size - len(pivots), {w: small(c) for w, c in out.items() if c}


table = {"P2": (5, 1), "P3": (98, 3), "P4": (2536, 8), "S4": (3522, 7)}
dims = {G.name: integrable_dimension(G) for G in BOOT}
for G in BOOT:
    check("%s: %d integrable symbols with the right first entries" % (G.name, table[G.name][0]), dims[G.name] == table[G.name][0])
check("P2: this number needs symbols that contain only ratios of letters, which the text does not state; otherwise there are 8",
      integrable_dimension(P2, False) == 8)
u, v, p, m, r = 1, 2, 5, 6, 7       # X_1+Y, X_2+Y, X_1-Y, X_2-Y, X_1+X_2 as tubes


def ratio(a, b):
    """a/r (x) b/r"""
    return add((1, {(a, b): 1}), (-1, {(a, r): 1}), (-1, {(r, b): 1}), (1, {(r, r): 1}))


def is_integrable(G, S):
    W = FORMS[G.name]
    n = len(next(iter(S)))
    for i in range(n - 1):
        total = defaultdict(int)
        for w, c in S.items():
            for q, z in W.wedge(W.number[w[i]], W.number[w[i + 1]]).items():
                total[w[:i] + w[i + 2:], q] += c * z
        if any(t % PRIME for t in total.values()):
            return False
    return True


ansatz = [ratio(u, u), add((1, ratio(u, v)), (1, ratio(v, u))), ratio(v, p), ratio(v, v), ratio(u, m)]
order = sorted({w for S in ansatz for w in S})
check("P2: the printed terms with c_1, ..., c_5 are integrable and independent",
      all(is_integrable(P2, S) for S in ansatz) and dense_rank([[S.get(w, 0) % PRIME for w in order] for S in ansatz]) == 5)
SPACE = {G.name: cluster_space(G, ordered) for G in BOOT}
for G in BOOT:
    check("%s: with the ordered single cluster condition the number is %d" % (G.name, table[G.name][1]), len(SPACE[G.name]) == table[G.name][1])
S = add((-1, ratio(u, m)), (1, ratio(u, v)), (-1, ratio(v, p)), (1, ratio(v, u)))
one = SPACE["P2"][0]
check("P2: the printed combination with one coefficient c_2",
      set(one) == set(S) and len({one[w] * pow(S[w] % PRIME, PRIME - 2, PRIME) % PRIME for w in S}) == 1)


def repeated(word):
    return all(compatible(A, B) and (A == B or A & B != A) for i, A in enumerate(word) for B in word[i + 1:])


loose = [len(cluster_space(G, repeated)) for G in (P2, P3)]
check("P2, P3: these numbers need words without repeated letters, which the text does not state; with repeated letters\n"
      "        they are %d and %d" % tuple(loose), loose == [3, 22])
FOUND = {}


def bootstrapped(K):
    """The symbol found by the bootstrap for a graph isomorphic to P1, P2 or P3, with the vertices of K."""
    if K.n == 1:
        return {((1,),): 1}
    degree = [sum(v in ab for ab in K.edges) for v in range(K.n)]
    v = degree.index(1)
    line = [v]
    while len(line) < K.n:
        line.append(next(sum(ab) - line[-1] for ab in K.edges if line[-1] in ab and sum(ab) - line[-1] not in line))
    where = {(min(a, b), max(a, b)): e for e, (a, b) in enumerate(K.edges)}
    out = {}
    for w, c in FOUND["P%d" % K.n].items():
        new = []
        for T in w:
            h = path(K.n).form(T)
            g = [0] * K.size
            for i, u in enumerate(line):
                g[u] = h[i]
            for i in range(K.n - 1):
                g[K.n + where[min(line[i:i + 2]), max(line[i:i + 2])]] = h[K.n + i]
            new.append(tuple(g))
        out[tuple(new)] = int(c)
    return out


ok_unique = ok_same = ok_every = True
for G in BOOT:
    to_tube = {G.form(T): T for T in G.letters()}
    results = []
    for leaf in leaves(G):
        target = {tuple(to_tube[a] for a in w): c for w, c in leaf_disc(G, leaf, bootstrapped).items()}
        free, found = fix(SPACE[G.name], target, to_tube[leaf_form(G, leaf)])
        ok_unique = ok_unique and free == 0
        results.append(found)
    ok_every = ok_every and all(x == results[0] for x in results)
    ok_same = ok_same and results[0] == tube_symbol(G)
    FOUND[G.name] = results[0]
check("the discontinuity at one leaf fixes all coefficients, starting from S(psi_P1) = X_1", ok_unique)
check("the discontinuities at the other leaves give the same symbol", ok_every)
check("the result is the symbol from the differential equations: %s" % GRAPHS, ok_same)
free, found = fix(SPACE["P2"], {(p,): 1, (u,): -1}, v)
check("P2: c_2 = -1", free == 0 and found == {w: -c for w, c in S.items()})
check("the last entries of the symbols allowed by the cluster condition have a single vertex of G, although this is not imposed",
      all(single(G, w[-1]) for G in BOOT for S in SPACE[G.name] for w in S))
check("all coefficients of the symbols are 1 or -1", all(set(tube_symbol(G).values()) == {1, -1} for G in TREES))
if NMAX >= 4:
    cutdown = [100 * (1 - Fr(len(SPACE[g]), dims[g])) for g in ("P4", "S4")]
    check("the cluster condition removes 99.7% to 99.8% of the symbols of P4 and S4", [round(float(t), 1) for t in cutdown] == [99.7, 99.8])

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
