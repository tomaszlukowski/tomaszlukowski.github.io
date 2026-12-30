# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2612.23147
"Laurent Phenomenon Algebras for Cosmology"
by M. Capuano, L. Ferro, T. Lukowski, A. Palazio and Y.-Q. Zhang.

Run:   python check_2612.23147.py        (all connected graphs with up to 5 vertices)
       python check_2612.23147.py 4      (up to 4; 3, 4 and 5 are possible)

Needs Python 3.8 or newer and nothing else.  Relations between polynomials are checked at random
points modulo the prime 2^61 - 1; Laurent expansions are computed exactly.
"""
import math
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, permutations, product

T0 = time.time()
if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] not in ("3", "4", "5")):
    print("usage: python check_2612.23147.py [N]   with N = 3, 4 or 5")
    sys.exit(2)
NMAX = int(sys.argv[1]) if len(sys.argv) == 2 else 5
RND = random.Random(2612)
PRIME = 2 ** 61 - 1
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def check(text, ok):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print("  %s  %s" % ("PASS" if ok else "FAIL", text), flush=True)


# ------------------------------------------------- graphs; sets of vertices are bit masks
def bits(S):
    return [v for v in range(S.bit_length()) if S >> v & 1]


class Simple:
    """A graph without loops and multiple edges on the vertices 0, ..., n-1."""

    def __init__(self, n, edges):
        self.n, self.edges = n, sorted(tuple(sorted(e)) for e in edges)
        self.near = [0] * n
        for a, b in self.edges:
            self.near[a] |= 1 << b
            self.near[b] |= 1 << a
        self.root = (1 << n) - 1

    @lru_cache(None)
    def component(self, S, v):
        """Vertices of S that are connected to v inside S."""
        c, new = 0, 1 << v
        while new:
            c |= new
            step = 0
            for a in bits(new):
                step |= self.near[a]
            new = step & S & ~c
        return c

    @lru_cache(None)
    def components(self, S):
        out = []
        while S:
            out.append(self.component(S, bits(S)[0]))
            S &= ~out[-1]
        return tuple(out)

    def tubes(self):
        return [S for S in range(1, self.root + 1) if len(self.components(S)) == 1]

    def compatible(self, S, T):
        """u-tubes: nested, or disjoint and not adjacent."""
        return S & T in (S, T) if S & T else len(self.components(S | T)) == 2

    @lru_cache(None)
    def tubings(self, S, allowed=-1):
        """All maximal u-tubings of the connected set S, as tuples of (tube, its vertex phi(tube)).  Only the
        vertices of `allowed` are used for tubes with more than one vertex."""
        out = []
        for v in bits(S):
            if S != 1 << v and not allowed >> v & 1:
                continue
            for parts in product(*[self.tubings(C, allowed) for C in self.components(S & ~(1 << v))]):
                out.append(((S, v),) + sum(parts, ()))
        return tuple(out)

    @lru_cache(None)
    def paths(self, i, j, inside):
        """Simple paths from i to j with all internal vertices in `inside`, as the sets of internal vertices."""
        out = []

        def walk(v, used):
            if self.near[v] >> j & 1:
                out.append(used)
            for w in bits(self.near[v] & inside & ~used & ~(1 << i) & ~(1 << j)):
                walk(w, used | 1 << w)

        walk(i, 0)
        return tuple(out)

    @lru_cache(None)
    def cycles(self, v, S):
        """The cycles through v inside S with their number of orientations: {vertices: number}."""
        out = Counter({1 << v | 1 << w: 1 for w in bits(self.near[v] & S)})

        def walk(u, used, length):
            for w in bits(self.near[u] & S):
                if w == v and length > 2:
                    out[used] += 1
                elif not used >> w & 1:
                    walk(w, used | 1 << w, length + 1)

        walk(v, 1 << v, 1)
        return dict(out)

    def edges_in(self, S):
        return [e for e in self.edges if S >> e[0] & 1 and S >> e[1] & 1]

    def loops(self, S):
        """Number of independent cycles of the induced subgraph."""
        return len(self.edges_in(S)) - len(bits(S)) + len(self.components(S))


def mutation(g, tubing, T):
    """The other tube T' = (U minus i) + j of the mutation at T, with i, j and U."""
    vertex = dict(tubing)
    i = vertex[T]
    U = min((S for S in vertex if S != T and S & T == T), key=lambda S: len(bits(S)))
    j = vertex[U]
    return g.component(U & ~(1 << i), j), i, j, U


def minors(g, diagonal):
    """The function S -> det of the principal submatrix of diag(...) - adjacency matrix, modulo the prime."""

    @lru_cache(None)
    def det(S):
        rows = [[diagonal[a] % PRIME if a == b else -(g.near[a] >> b & 1) % PRIME for b in bits(S)] for a in bits(S)]
        out = 1
        while rows:
            k = next((k for k, row in enumerate(rows) if row[0]), None)
            if k is None:
                return 0
            top = rows.pop(k)
            out = out * top[0] * (-1) ** k % PRIME
            inv = pow(top[0], -1, PRIME)
            rows = [[(x - row[0] * inv * y) % PRIME for x, y in zip(row[1:], top[1:])] for row in rows]
        return out

    return det


def exchange(g, O, T, T2, i, j):
    """Both sides of the exchange relation, and the squared factor of the remainder."""
    common = T & T2
    path_sum = sum(O(common & ~p) for p in g.paths(i, j, common))
    first = sum(O(T & ~p & ~(1 << i)) for p in g.paths(i, j, common)) * sum(O(T2 & ~p & ~(1 << j)) for p in g.paths(i, j, common))
    rest = O(T & ~T2 & ~(1 << i)) * O(T2 & ~T & ~(1 << j))
    return O(T) * O(T2) % PRIME, (O(T | T2) * O(common) + rest * path_sum ** 2) % PRIME, (O(T | T2) * O(common) + first) % PRIME


def random_point(n):
    return [RND.randrange(1, PRIME) for _ in range(n)]


def all_graphs(n):
    """Connected graphs with n vertices, one of each isomorphism class."""
    pairs, seen, out = list(combinations(range(n), 2)), set(), []
    maps = [[pairs.index(tuple(sorted((p[a], p[b])))) for a, b in pairs] for p in permutations(range(n))]
    for m in range(1 << len(pairs)):
        if m in seen:
            continue
        chosen = bits(m)
        seen |= {sum(1 << q[e] for e in chosen) for q in maps}
        g = Simple(n, [pairs[e] for e in chosen])
        if len(g.components(g.root)) == 1:
            out.append(g)
    return out


def chain(n):
    return Simple(n, [(a, a + 1) for a in range(n - 1)])


def ring(n):
    return Simple(n, [(a, (a + 1) % n) for a in range(n)])


def mask(text):
    """'346' -> the set of the vertices 3, 4 and 6, counted from 1."""
    return sum(1 << int(c) - 1 for c in text)


# ------------------------------------------------- physical graphs and symbols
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


def value(form, x):
    return sum(a * b for a, b in zip(form, x))


def add(*terms):
    """Linear combination of symbols (dictionaries word -> coefficient)."""
    out = defaultdict(int)
    for c, S in terms:
        for w, a in S.items():
            out[w] += c * a
    return {w: a for w, a in out.items() if a}


def tubing_symbol(G):
    """The words of the symbol of the wavefunction coefficient, from the differential equations."""
    out = defaultdict(int)
    for sign, E in G.cuts():

        @lru_cache(None)
        def F(tau):
            if not tau:
                return {(): 1}
            words = defaultdict(int)
            for T in tau:
                R = G.region(E, tau, T)
                for S in [T] + G.children(tau, T):
                    for u, a in F(tuple(U for U in tau if U != S)).items():
                        words[u + (R,)] += a if S == T else -a
            return {u: c for u, c in words.items() if c}

        for tau in G.maximal(E):
            for u, c in F(tau).items():
                out[u] += sign * c
    return {u: c for u, c in out.items() if c}


class Extended:
    """The extended graph of a physical graph (sites 0..n-1, then the crosses) and its double extension, in
    which the vertices b_e come last."""

    def __init__(self, G):
        self.G, self.old = G, G.size
        self.links = [(a, G.n + e) for e, ab in enumerate(G.edges) for a in ab]
        self.hat = Simple(self.old + len(self.links), [(v, self.old + k) for k, uv in enumerate(self.links) for v in uv])
        self.XY = (1 << self.old) - 1

    def btubes(self):
        """b-tubes as (vertices, edges), both as bit masks: the singlets and all connected sets of edges."""
        out = [(1 << v, 0) for v in range(self.old)]
        for E in range(1, 1 << len(self.links)):
            c, parts = 0, bits(E)
            grown = True
            c = self.links[parts[0]][0]
            c = 1 << c
            while grown:
                grown = False
                for k in parts:
                    m = 1 << self.links[k][0] | 1 << self.links[k][1]
                    if c & m and c | m != c:
                        c, grown = c | m, True
            if all(c >> self.links[k][0] & 1 and c >> self.links[k][1] & 1 for k in parts):
                out.append((c, E))
        return out

    def lift(self, tube):
        return tube[0] | tube[1] << self.old


def bcompatible(S, T):
    if not S[0] & T[0]:
        return True
    return (S[0] & T[0], S[1] & T[1]) in (S, T)


def maximal_cliques(items, good):
    """All maximal sets of pairwise compatible items (Bron-Kerbosch with pivots)."""
    near = [sum(1 << b for b, t in enumerate(items) if a != b and good(s, t)) for a, s in enumerate(items)]
    out = []

    def run(chosen, P, X):
        if not P and not X:
            out.append(frozenset(items[a] for a in chosen))
            return
        pivot = max(bits(P | X), key=lambda u: bin(P & near[u]).count("1"))
        for v in bits(P & ~near[pivot]):
            run(chosen + [v], P & near[v], X & near[v])
            P &= ~(1 << v)
            X |= 1 << v

    run([], (1 << len(items)) - 1, 0)
    return out


def physical(name, n, *edges):
    return Graph(name, n, tuple(edges))


TREES = [physical("P2", 2, (0, 1)), physical("P3", 3, (0, 1), (1, 2)), physical("P4", 4, (0, 1), (1, 2), (2, 3)),
         physical("S4", 4, (0, 1), (0, 2), (0, 3))]
LOOPS = [physical("bubble", 2, (0, 1), (0, 1)), physical("sunrise", 2, (0, 1), (0, 1), (0, 1)),
         physical("triangle", 3, (0, 1), (1, 2), (0, 2)), physical("bubble with a leg", 3, (0, 1), (0, 1), (1, 2))]
EXT = {G.name: Extended(G) for G in TREES + LOOPS}
P2, BUBBLE = TREES[0], LOOPS[0]

section("1. Tubes and letters")
g = chain(5)
tau = [mask(t) for t in ("1", "3", "5", "123", "12345")]
check("the bijection between the tubes of the example on the 5-site chain and the vertices",
      {t: v + 1 for t, v in next(dict(x) for x in g.tubings(g.root) if set(dict(x)) == set(tau)).items()} ==
      dict(zip(tau, (1, 3, 5, 2, 4))))
b = EXT["bubble"].btubes()
induced = {S for S in Simple(4, EXT["bubble"].links).tubes()}
span = [t for t in b if t[0] == 15 and t[1] != 15]
check("the extended bubble has 17 b-tubes, 13 of them induced and 4 spanning paths, which are pairwise incompatible",
      len(b) == 17 and len(induced) == 13 and len(span) == 4 and not any(bcompatible(s, t) for s, t in combinations(span, 2)))
form = lambda *sites: BUBBLE.form(sum(1 << {1: 0, 2: 2, 3: 1, 4: 3}[v] for v in sites))         # vertices 1, 3 = X; 2, 4 = Y
table = {(1,): (1, 0, 1, 1), (2,): (0, 0, -2, 0), (3,): (0, 1, 1, 1), (4,): (0, 0, 0, -2), (1, 2): (1, 0, -1, 1), (2, 3): (0, 1, -1, 1),
         (3, 4): (0, 1, 1, -1), (4, 1): (1, 0, 1, -1), (1, 2, 3): (1, 1, 0, 2), (2, 3, 4): (0, 1, -1, -1), (3, 4, 1): (1, 1, 2, 0),
         (4, 1, 2): (1, 0, -1, -1), (1, 2, 3, 4): (1, 1, 0, 0)}
check("the 13 printed letters of the bubble", all(form(*k) == v for k, v in table.items()))
check("the alphabet of the two-site chain", {P2.form(T) for T in P2.extended_tubes()} == {
    (1, 0, 1), (0, 0, -2), (0, 1, 1), (1, 0, -1), (0, 1, -1), (1, 1, 0)})
ok = True
for n in range(2, 6):
    G = physical("", n, *[(a, a + 1) for a in range(n - 1)])
    X = [tuple(int(a == b) for b in range(2 * n - 1)) for a in range(n)]
    Y = [(0,) * (2 * n - 1)] + [tuple(int(n + a == b) for b in range(2 * n - 1)) for a in range(n - 1)] + [(0,) * (2 * n - 1)]
    forms = {tuple(sum(c) + s * y1 + t * y2 for c, y1, y2 in zip(zip(*X[i:j + 1]), Y[i], Y[j + 1]))
             for i in range(n) for j in range(i, n) for s in (1, -1) for t in (1, -1)}
    ok = ok and {G.form(T) for T in G.extended_tubes()} == forms | {tuple(-2 * c for c in y) for y in Y[1:-1]}
check("the letters of the chains are X_{i,i+k}^{++}, X^{+-}, X^{-+}, X^{--} and -2Y, 2 to 5 sites", ok)
ok = True
for name in EXT:
    H = random_point(EXT[name].old)
    h = lambda S: sum(H[v] for v in bits(S))
    tubes = EXT[name].G.extended_tubes()
    ok = ok and all((h(S) * h(T) - h(S | T) * h(S & T) - h(S & ~T) * h(T & ~S)) % PRIME == 0 for S, T in combinations(tubes, 2))
check("H_T H_T' = H_{T u T'} H_{T n T'} + H_{T - T'} H_{T' - T} for all pairs of tubes of eight graphs", ok)
ok, counts = True, {}
for name, x in EXT.items():
    letters = {}
    for T in x.G.extended_tubes():
        letters.setdefault(x.G.form(T), T)
    ok_word = True
    symbol = tubing_symbol(x.G)
    for u in symbol:
        sets = sorted({letters[a] for a in u}, key=lambda S: len(bits(S)))
        chosen, tubes = [], []
        for S in sets:                                     # nested spanning trees, starting from the small tubes
            inside = [k for k, (v, w) in enumerate(x.links) if S >> v & 1 and S >> w & 1]
            smaller = [t[1] for t in tubes if t[0] & S == t[0]]
            inside.sort(key=lambda k: -sum(E >> k & 1 for E in smaller))
            part, E = {v: v for v in bits(S)}, 0
            for k in inside:
                v, w = x.links[k]
                while part[v] != v:
                    v = part[v]
                while part[w] != w:
                    w = part[w]
                if v != w:
                    part[v] = w
                    E |= 1 << k
            tubes.append((S, E))
        ok_word = ok_word and all(bcompatible(s, t) for s, t in combinations(tubes, 2)) and all(x.hat.loops(x.lift(t)) == 0 for t in tubes)
    counts[name] = len(symbol)
    ok = ok and ok_word
check("total compatibility: for each word of the symbol there are compatible b-tubes without cycles that give its letters", ok)
print("        words: " + ", ".join("%s %d" % c for c in counts.items()))

section("2. Frozen graph LP algebras")
GRAPHS = [g for n in range(1, NMAX + 1) for g in all_graphs(n)]
SIZES = "%d graphs with up to %d vertices" % (len(GRAPHS), NMAX)
ok = ok_other = ok_clique = ok_tree = ok_original = True
relations = 0
for g in GRAPHS:
    O = minors(g, random_point(g.n))
    tubings, tubes = g.tubings(g.root), g.tubes()
    sets = {frozenset(dict(t)) for t in tubings}
    ok_clique = ok_clique and sets == set(maximal_cliques(tubes, g.compatible)) and len(sets) == len(tubings)
    for t in tubings:
        cluster = set(dict(t))
        for T, i in t:
            if T == g.root:
                continue
            T2, i, j, U = mutation(g, t, T)
            others = [S for S in tubes if S not in cluster and all(g.compatible(S, R) for R in cluster - {T})]
            ok_other = ok_other and others == [T2] and U == T | T2
            ok_other = ok_other and dict(next(x for x in tubings if set(dict(x)) == cluster - {T} | {T2}))[T2] == j if g.n < 5 else ok_other
            left, right, first = exchange(g, O, T, T2, i, j)
            ok = ok and left == right == first
            R = U & ~(1 << i) & ~(1 << j)
            P = sum(O(R & ~p) for p in g.paths(i, j, R))
            below = O((R | 1 << i) & ~T) * O((R | 1 << j) & ~T2)
            ok_original = ok_original and (left * below - O(U) * O(R) - P * P) % PRIME == 0
            if g.loops(g.root) == 0:
                p, = g.paths(i, j, T & T2)
                tree = O(T | T2) * O(T & T2) + O(T & ~p & ~(1 << i)) * O(T2 & ~p & ~(1 << j))
                ok_tree = ok_tree and (left - tree) % PRIME == 0
            relations += 1
check("the clusters are the maximal u-tubings, all with one tube for each vertex, %s" % SIZES, ok_clique)
check("each tube except the root can be exchanged with exactly one other tube, T' = (U - i) + j", ok_other)
check("the exchange relation, in both printed forms, for all %d mutations" % relations, ok)
check("the original form of the exchange relation, divided by the two disconnected parts", ok_original)
check("the form for trees with the single path between i and j", ok_tree)
ok = True
for n in range(1, 8):
    ok = ok and len(chain(n).tubings(2 ** n - 1)) == math.comb(2 * n, n) // (n + 1)
    ok = ok and (n < 3 or len(ring(n).tubings(2 ** n - 1)) == math.comb(2 * n - 2, n - 1))
check("numbers of clusters: Catalan numbers for chains, binom(2N-2, N-1) for polygons, N up to 7", ok)
DS = Simple(6, [(0, 1), (1, 2), (2, 3), (1, 4), (2, 5)])
o = random_point(6)
O = minors(DS, o)
O_ = lambda text: O(mask(text))
start = next(t for t in DS.tubings(DS.root) if set(dict(t)) == {mask(s) for s in ("1", "3", "5", "36", "346", "123456")})
check("double star: O_346 is exchanged with O_12356, i = 4, j = 2, and the printed relation",
      mutation(DS, start, mask("346"))[:3] == (mask("12356"), 3, 1) and
      (O_("12356") * O_("346") - O(DS.root) * O_("36") - o[0] * o[4] * o[5] ** 2) % PRIME == 0)
check("double star: O_6 = (1 + O_36)/O_3, and the relation in terms of the cluster", (o[5] * o[2] - 1 - O_("36")) % PRIME == 0 and
      (O_("12356") * O_("346") * o[2] ** 2 - o[2] ** 2 * O(DS.root) * O_("36") - o[0] * o[4] * (1 + O_("36")) ** 2) % PRIME == 0)
O = minors(chain(3), o)
check("P_3: O_12 O_23 = O_123 O_2 + 1, five clusters", (O(3) * O(6) - O(7) * O(2) - 1) % PRIME == 0 and len(chain(3).tubings(7)) == 5)
O = minors(ring(3), o)
check("C_3: O_1 O_2 = O_12 + 1 and O_12 O_23 = O_123 O_2 + (O_2 + 1)^2, six clusters", (O(1) * O(2) - O(3) - 1) % PRIME == 0 and
      (O(3) * O(6) - O(7) * O(2) - (O(2) + 1) ** 2) % PRIME == 0 and len(ring(3).tubings(7)) == 6)


# Laurent polynomials: {exponents: coefficient}
def add(P, Q, c=1):
    out = defaultdict(int, P)
    for e, a in Q.items():
        out[e] += c * a
    return {e: a for e, a in out.items() if a}


def times(P, Q):
    out = defaultdict(int)
    for e, a in P.items():
        for f, b_ in Q.items():
            out[tuple(x + y for x, y in zip(e, f))] += a * b_
    return {e: a for e, a in out.items() if a}


def expansions(g, tubing):
    """All O_S as Laurent polynomials in the variables of a cluster."""
    order = sorted((T for T, _ in tubing), key=lambda T: len(bits(T)))
    unit = lambda k, power=1: {tuple(power if a == k else 0 for a in range(g.n)): 1}
    single, vertex, one = {}, dict(tubing), {(0,) * g.n: 1}

    def det(S, first=None, memo=None):
        """Principal minor from the expansion in cycles through one vertex; O_first is set to zero."""
        memo = {} if memo is None else memo
        if not S:
            return one
        if S not in memo:
            v = first if first is not None else bits(S)[0]
            out = {} if first is not None else times(single[v], det(S & ~(1 << v), None, memo))
            for C, number in g.cycles(v, S).items():
                out = add(out, det(S & ~C, None, memo), -number)
            if first is not None:
                return out
            memo[S] = out
        return memo[S]

    for T in order:                                        # O_T = O_v (product of the maximal tubes in T) + rest
        v = vertex[T]
        out = add(unit(order.index(T)), det(T, v), -1)
        for C in g.components(T & ~(1 << v)):
            out = times(out, unit(order.index(C), -1))
        single[v] = out
    memo = {}
    return {S: det(S, None, memo) for S in g.tubes()}


ok = ok_check = True
number = 0
for g in [DS] + GRAPHS:
    for t in g.tubings(g.root):
        point_ = random_point(g.n)
        O = minors(g, point_)
        all_ = expansions(g, t)
        order = sorted((T for T, _ in t), key=lambda T: len(bits(T)))
        ok = ok and all(a > 0 for P in all_.values() for a in P.values())
        S = RND.choice(list(all_))
        ok_check = ok_check and sum(a * math.prod(pow(O(T), e, PRIME) for T, e in zip(order, es)) for es, a in all_[S].items()) % PRIME == O(S)
        number += len(all_)
check("Laurent phenomenon with positive coefficients: double star and all graphs with up to %d vertices" % NMAX, ok and ok_check)
print("        clusters of the double star: %d; Laurent polynomials computed: %d" % (len(DS.tubings(DS.root)), number))
A, Z = [Fr(RND.randint(2, 99)) for _ in range(6)], [Fr(RND.randint(2, 99)) for _ in range(6)]
single = [(A[v] + sum(Z[w] for w in bits(DS.near[v]))) / Z[v] for v in range(6)]


def exact(g, d, S):
    """Principal minor for rational numbers, from the expansion in cycles."""
    if not S:
        return Fr(1)
    v = bits(S)[0]
    return d[v] * exact(g, d, S & ~(1 << v)) - sum(k * exact(g, d, S & ~C) for C, k in g.cycles(v, S).items())


A1, A2, A3, A4, A5, A6 = A
Z1, Z2, Z3, Z4, Z5, Z6 = Z
O2 = single[1]
seed = [O2 * A1 + A2 + Z3 + Z5, A2 + Z1 + Z3 + Z5, O2 * (A3 + Z4 + Z6) + A2 + Z1 + Z5, A4 + Z3, O2 * A5 + A2 + Z1 + Z3, A6 + Z3]
new = [p / z for p, z in zip(seed, [Z1, O2, Z3, Z4, Z5, Z6])]
check("the printed seed after the mutation of Z_2: its mutations give O_12, Z_2, O_23, O_4, O_25 and O_6",
      new == [exact(DS, single, mask("12")), Z2, exact(DS, single, mask("23")), single[3], exact(DS, single, mask("25")), single[5]])


def substituted(F, k):
    """The rule for the new polynomials: Z_2 -> F_2(Z_k -> 0)/O_2 in a linear polynomial F, times O_2."""
    return O2 * F((A2 + Z1 + Z3 + Z5 - Z[k]) / O2)


check("the printed polynomials follow from the mutation rule", seed[0] == substituted(lambda z: A1 + z, 0) and
      seed[2] == substituted(lambda z: A3 + z + Z4 + Z6, 2) and seed[4] == substituted(lambda z: A5 + z, 4))

section("3. The double extension")
ok = ok_lift = ok_cliques = ok_line = ok_dim = True
info = []
FACE = {}
for name, x in EXT.items():
    G, hat = x.G, x.hat
    n, L = G.n, len(G.edges) - G.n + 1
    ok_dim = ok_dim and hat.n == 4 * n + 3 * L - 3 and len(x.links) - 1 == 2 * n + 2 * L - 3
    face = hat.tubings(hat.root, ~x.XY)
    FACE[name] = face
    clusters = {frozenset(dict(t)) for t in face}
    singles = {1 << v for v in range(x.old)}
    ok = ok and all(singles <= c and len(c) == hat.n for c in clusters)
    tubes = x.btubes()
    lifts = {x.lift(t): t for t in tubes}
    ok_lift = ok_lift and all(len(hat.components(T)) == 1 for T in lifts) and all(
        hat.compatible(x.lift(s), x.lift(t)) == bcompatible(s, t) for s, t in combinations(tubes, 2))
    if hat.n <= 13:
        ok_lift = ok_lift and set(lifts) == {T for T in hat.tubes() if all(hat.compatible(T, v) for v in singles)}
    if len(tubes) < 120:
        found = {frozenset(x.lift(t) for t in c) for c in maximal_cliques(tubes, bcompatible)}
        ok_cliques = ok_cliques and found == clusters
    line = Simple(len(x.links), [(a, b_) for a, b_ in combinations(range(len(x.links)), 2) if set(x.links[a]) & set(x.links[b_])])
    ok_line = ok_line and {T for T in line.tubes()} == {E for _, E in tubes if E} and len(line.tubings(line.root)) == len(clusters)
    ok_line = ok_line and {frozenset(dict(t)) for t in line.tubings(line.root)} == {frozenset(T >> x.old for T in c if T >> x.old) for c in clusters}
    info.append("%s: %d in dimension %d" % (name, len(clusters), len(x.links) - 1))
check("the double extension has 4n+3L-3 vertices, the face has dimension 2n+2L-3", ok_dim)
check("the lifts of the b-tubes are the u-tubes compatible with all XY singlets, and compatibility is the same", ok_lift)
check("the maximal b-tubings are the maximal u-tubings that contain all XY singlets", ok and ok_cliques)
check("the same sets are the maximal u-tubings of the line graph of the extended graph", ok_line)
print("        maximal tubings: " + "; ".join(info))
check("chains: Catalan numbers, polygons: binom(4n-2, 2n-1)", [len(FACE[k]) for k in ("P2", "P3", "P4", "bubble", "triangle")] ==
      [2, 14, 132, 20, 252])
g = EXT["S4"].hat
check("four-site star: 13 vertices, face of dimension 5 in dimension 12, eight frozen and five mutable variables", g.n == 13 and
      {len(t) for t in FACE["S4"]} == {13} and EXT["S4"].old == 7)

section("4. The kinematic map")
ok = ok_eps = True
KIN = {}
for name, x in EXT.items():
    hat, H = x.hat, random_point(x.old)
    KIN[name] = H
    Phi = minors(hat, H + [0] * len(x.links))
    for S in hat.tubes():
        V, aux = S & x.XY, bits(S & ~x.XY)
        k = len(bits(V))
        r = sum(1 for v in aux if hat.near[v] & ~S)
        if not V or r >= 2 or hat.loops(S):
            expected = 0
        elif r == 1:
            expected = (-1) ** k
        else:
            expected = (-1) ** (k - 1) * sum(H[v] for v in bits(V))
        ok = ok and Phi(S) == expected % PRIME
    if hat.n <= 9:
        dets = [minors(hat, H + [e] * len(x.links)) for e in range(len(x.links) + 1)]
        for S in hat.tubes():
            f = len(bits(S & ~x.XY))
            top = sum((-1) ** (f - e) * math.comb(f, e) * dets[e](S) for e in range(f + 1))          # f! times the coefficient of eps^f
            ok_eps = ok_eps and (top - math.factorial(f) * math.prod(H[v] for v in bits(S & x.XY))) % PRIME == 0 and top % PRIME
check("det Y_S = (-1)^{k-1} H, (-1)^k or 0 for all u-tubes S of the eight double extensions", ok)
check("with eps for the auxiliary vertices the coefficient of the highest power of eps is the product of the H_w", ok_eps)


def matrix(name, H, order):
    hat = EXT[name].hat
    d = H + [0] * (hat.n - len(H))
    return [[d[a] if a == b_ else -(hat.near[a] >> b_ & 1) for b_ in order] for a in order]


H1, H2, H3, H4 = random_point(4)
aux = {frozenset(uv): 3 + k for k, uv in enumerate(EXT["P2"].links)}                   # sites 0, 1 and cross 2 are the vertices 1, 3, 2
order = [0, 2, 1, aux[frozenset((0, 2))], aux[frozenset((1, 2))]]
check("the printed 5 x 5 matrix of the two-site chain", matrix("P2", [H1, H3, H2], order) == [
    [H1, 0, 0, -1, 0], [0, H2, 0, -1, -1], [0, 0, H3, 0, -1], [-1, -1, 0, 0, 0], [0, -1, -1, 0, 0]])
w = random_point(1)[0]
d = minors(EXT["P2"].hat, [H1, H3, H2, w, w])
check("its minor for {1, b_12, 2} is H_1 O_b H_2 - (H_1 + H_2)", (d(0b01101) - H1 * w * H2 + H1 + H2) % PRIME == 0)
links = {frozenset(uv): 4 + k for k, uv in enumerate(EXT["bubble"].links)}             # the vertices 1, 2, 3, 4 are 0, 2, 1, 3
place = [0, 2, 1, 3]
order = place + [links[frozenset((place[a], place[(a + 1) % 4]))] for a in range(4)]
M8 = matrix("bubble", [H1, H3, H2, H4], order)
check("the printed 8 x 8 matrix of the bubble and its null vector", M8 == [
    [H1, 0, 0, 0, -1, 0, 0, -1], [0, H2, 0, 0, -1, -1, 0, 0], [0, 0, H3, 0, 0, -1, -1, 0], [0, 0, 0, H4, 0, 0, -1, -1],
    [-1, -1, 0, 0, 0, 0, 0, 0], [0, -1, -1, 0, 0, 0, 0, 0], [0, 0, -1, -1, 0, 0, 0, 0], [-1, 0, 0, -1, 0, 0, 0, 0]] and
    all(sum(a * b_ for a, b_ in zip(row, (0, 0, 0, 0, 1, -1, 1, -1))) == 0 for row in M8))
hat = EXT["bubble"].hat
d = minors(hat, [H1, H3, H2, H4] + [0] * 4)
check("the root of the bubble is mapped to 0 and its four spanning paths to -(X_1 + X_2)", d(hat.root) == 0 and
      all(d(hat.root & ~(1 << b_)) == -(H1 + H2 + H3 + H4) % PRIME for b_ in range(4, 8)))

section("5. Exchange relations of the letters")
kinds, ok, ok_quadratic, ok_linear, ok_zero, ok_chain = {}, True, True, True, True, True
for name, x in EXT.items():
    hat, H = x.hat, KIN[name]
    Phi = minors(hat, H + [0] * len(x.links))
    h = lambda S: sum(H[v] for v in bits(S & x.XY))
    count = Counter()
    done = set()
    for t in FACE[name]:
        for T, i in t:
            if T == hat.root or T & ~x.XY == 0:
                continue
            T2, i, j, U = mutation(hat, t, T)
            if (T, T2, i, j) in done:
                continue
            done.add((T, T2, i, j))
            left, right, first = exchange(hat, Phi, T, T2, i, j)
            ok = ok and left == right == first
            paths = hat.paths(i, j, T & T2)
            loops = hat.loops(U)
            if loops == 0:
                count["quadratic"] += 1
                p, = paths
                J = Phi(T & T2 & ~p)
                ok_quadratic = ok_quadratic and J * J % PRIME == 1 and (h(T) * h(T2) - h(U) * h(T & T2) - h(T & ~T2) * h(T2 & ~T)) % PRIME == 0
                ok_quadratic = ok_quadratic and Phi(T) in (h(T) % PRIME, -h(T) % PRIME) and Phi(T2) in (h(T2) % PRIME, -h(T2) % PRIME)
                if name[0] == "P":
                    ok_chain = ok_chain and T & T2 == p
                continue
            around = hat.component(U & ~(1 << i), j) == U & ~(1 << i) and hat.component(U & ~(1 << j), i) == U & ~(1 << j)
            if loops == 1 and around:
                count["square of a sum"] += 1
                parts = [Phi(T & ~p & ~(1 << i)) for p in paths]
                total = h(U) % PRIME
                ok_linear = ok_linear and len(paths) == 2 and Phi(U) == 0 and Phi(T) == Phi(T2) and Phi(T) in (total, -total % PRIME) and \
                    sum(parts) % PRIME in (total, -total % PRIME) and all(parts)
            else:
                count["0 = 0"] += 1
                ok_zero = ok_zero and left == 0 and Phi(U) == 0 and sum(Phi(T & T2 & ~p) for p in paths) * Phi(T & ~T2 & ~(1 << i)) * Phi(
                    T2 & ~T & ~(1 << j)) % PRIME == 0
    kinds[name] = count
check("the letters satisfy the exchange relations for all mutations inside the face", ok)
check("acyclic union: the squared factor is 1, and the relation is the quadratic identity of the letters", ok_quadratic)
check("for chains the intersection is the path, so the factor is absent", ok_chain)
check("one cycle that contains i and j: the square of H_{T u T'} = H_S + H_{S'}", ok_linear)
check("all other unions with cycles: 0 = 0", ok_zero)
print("        " + "; ".join("%s: %s" % (k, ", ".join("%d %s" % (c, t) for t, c in v.items())) for k, v in kinds.items()))
x = EXT["S4"]                                              # site 1 = 0; vertices 5, 6, 7 = crosses 4, 5, 6
hat, H = x.hat, KIN["S4"]
Phi = minors(hat, H + [0] * len(x.links))
beta = {uv: x.old + k for k, uv in enumerate(x.links)}
at = lambda *vs: sum(1 << {1: 0, 2: 1, 3: 2, 4: 3, 5: 4, 6: 5, 7: 6}[v] for v in vs) | sum(1 << beta[0, v - 1] for v in vs if v > 4 and 1 in vs)
F = lambda *vs: x.G.form(at(*vs) & x.XY)
check("star, class (a): the letters of {1,5}, {1,6}, {1}, {1,5,6}, {5}, {6}", [F(1, 5), F(1, 6), F(1), F(1, 5, 6), F(5), F(6)] == [
    (1, 0, 0, 0, -1, 1, 1), (1, 0, 0, 0, 1, -1, 1), (1, 0, 0, 0, 1, 1, 1), (1, 0, 0, 0, -1, -1, 1), (0, 0, 0, 0, -2, 0, 0), (0, 0, 0, 0, 0, -2, 0)])
check("star, class (b): the letters of {1,5,7}, {1,6,7}, {1,7}, {1,5,6,7}", [F(1, 5, 7), F(1, 6, 7), F(1, 7), F(1, 5, 6, 7)] == [
    (1, 0, 0, 0, -1, 1, -1), (1, 0, 0, 0, 1, -1, -1), (1, 0, 0, 0, 1, 1, -1), (1, 0, 0, 0, -1, -1, -1)])
T, T2 = at(1, 5, 7), at(1, 6, 7)
i, j = beta[0, 4], beta[0, 5]
J = T & T2 & ~1
O = minors(hat, random_point(hat.n))
check("star, class (b): the common part is {7, b_17} with image -1, and the printed relation holds", J == 1 << 6 | 1 << beta[0, 6] and
      Phi(J) == PRIME - 1 and hat.paths(i, j, T & T2) == (1,) and
      (O(T) * O(T2) - O(at(1, 7)) * O(at(1, 5, 6, 7)) - O(at(5)) * O(at(6)) * O(J) ** 2) % PRIME == 0)
hat = EXT["bubble"].hat
O = minors(hat, random_point(8))
v1, v2, v3, v4, b12, b23, b34, b41 = [1 << a for a in order]
check("bubble, class (a) and class (b): the printed relations before the kinematic map",
      (O(v1 | b12 | v2) * O(v2 | b23 | v3) - O(v1 | b12 | v2 | b23 | v3) * O(v2) - O(v1) * O(v3)) % PRIME == 0 and
      (O(hat.root & ~b41) * O(hat.root & ~b12) - O(hat.root) * O(hat.root & ~b41 & ~b12)
       - (O(v1) + O(v2 | b23 | v3 | b34 | v4)) ** 2) % PRIME == 0)

section("6. Polygons and cluster algebras of type B")
ok = ok_flip = ok_map = True
for m in range(3, 7):
    z = random_point(m)
    D = lambda a, b_: (z[b_] - z[a]) % PRIME
    B = lambda a, b_: (1 - z[b_] + z[a]) % PRIME
    zero = lambda v: v % PRIME == 0
    for a, b_, c, e in combinations(range(m), 4):
        ok = ok and zero(D(a, c) * D(b_, e) - D(a, b_) * D(c, e) - D(a, e) * D(b_, c)) and zero(
            B(a, c) * D(b_, e) - B(a, b_) * D(c, e) - B(a, e) * D(b_, c)) and zero(B(a, c) * B(b_, e) - D(a, b_) * D(c, e) - B(a, e) * B(b_, c))
    for a, b_, c in combinations(range(m), 3):
        ok = ok and zero(D(a, c) * B(a, b_) - D(a, b_) * B(a, c) - D(b_, c)) and zero(B(a, b_) * B(b_, c) - D(a, b_) * D(b_, c) - B(a, c))
    ok = ok and all(zero(1 - D(a, b_) - B(a, b_)) for a, b_ in combinations(range(m), 2))
check("the six exchange relations of type B hold for Delta_ab = z_b - z_a, Delta_{a bar b} = 1 - Delta_ab and Delta_{a bar a} = 1", ok)


def crosses(h, p, r):
    """Whether two chords of the polygon with 2h vertices, or their images under the rotation by half a turn, cross."""
    turn = lambda c: tuple(sorted((v + h) % (2 * h) for v in c))
    return any(a < c < b_ < d_ or c < a < d_ < b_ for a, b_ in {p, turn(p)} for c, d_ in {r, turn(r)})


for n in (1, 2, 3):
    G = physical("", n, *[(a, (a + 1) % n) for a in range(n)])
    N = 2 * n
    rim = Simple(2 * N, [(a, (a + 1) % (2 * N)) for a in range(2 * N)])      # 2a = vertex a+1 of the extended graph, 2a+1 = b_{a+1,a+2}
    XY = sum(1 << 2 * a for a in range(N))
    chord = {}
    for a in range(N):
        for length in range(1, N + 1):                   # the interval [a, a+length-1] is the chord (a, a+length)
            S = sum(1 << (2 * a + s) % (2 * N) for s in range(2 * length - 1))
            chord[S] = min(tuple(sorted((a + k, (a + length + k) % (2 * N)))) for k in (0, N))
    ok_map = ok_map and len(set(chord.values())) == N * N == len(chord)
    face = rim.tubings(rim.root, ~XY)
    clusters = {frozenset(chord[T] for T in dict(t) if T != rim.root) for t in face}
    good = lambda p, r: not crosses(N, p, r)
    ok_map = ok_map and clusters == set(maximal_cliques(sorted(set(chord.values())), good)) and len(clusters) == math.comb(2 * N - 2, N - 1)
    for t in face:
        for T, i in t:
            if T == rim.root or T in [1 << 2 * a for a in range(N)]:
                continue
            T2, i, j, U = mutation(rim, t, T)
            main = [abs(chord[S][0] - chord[S][1]) == N for S in (T, T2)]
            ok_flip = ok_flip and main == ([True, True] if U == rim.root and rim.loops(U) else [False, False])
check("polygons with n = 1, 2, 3: the 4n^2 tubes are the chords of the 4n-gon, and the clusters are its symmetric triangulations", ok_map)
check("two diameters are exchanged exactly if the union contains the cycle", ok_flip)
ok = True
for n in (2, 3, 4):
    G = physical("", n, *[(a, (a + 1) % n) for a in range(n)])
    circle = [v for a in range(n) for v in (a, n + a)]                       # the extended graph in cyclic order
    tubes = set(G.extended_tubes())
    x = random_point(2 * n)
    total = sum(x[:n])

    def Delta_X(a, b_):
        """The letter of the cyclic interval [a, b-1]; a and b run from 1 to 2n."""
        S = sum(1 << circle[(a - 1 + k) % (2 * n)] for k in range((b_ - a) % (2 * n)))
        return value(G.form(S), x) if S in tubes else None

    for a, b_ in combinations(range(1, 2 * n + 1), 2):
        u, w_ = Delta_X(a, b_), Delta_X(b_, a)
        ok = ok and u is not None and w_ is not None and u + w_ == total
        for c in range(b_ + 1, 2 * n + 1):                                       # the last mixed relation, times X^2
            ok = ok and (Delta_X(b_, a) * Delta_X(c, b_) - u * Delta_X(b_, c) - total * Delta_X(c, a)) % PRIME == 0
check("the letters of the polygons as Delta_ab: intervals [a, b-1] and [b, a-1] of the extended graph, n = 2, 3, 4", ok)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
