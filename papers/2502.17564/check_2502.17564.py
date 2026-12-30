#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2502.17564
R. Glew, T. Lukowski, "Amplitubes: Graph Cosmohedra"

Run:   python check_2502.17564.py [n]
n   largest number of vertices of the graphs: 3, 4 or 5 (default 4)

Only the standard library is needed (Python 3.8 or newer).  All arithmetic is exact (integers and
fractions).  The polytopes are built from their inequalities with random values of the
parameters c_t and p_I, so the statements about embeddings are verified for those values.
Sets of vertices are stored as bit masks: vertex v is the bit 1 << v.
"""
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product

T0 = time.time()
passed = failed = 0
RND = random.Random(2502)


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
        return 4
    if len(sys.argv) == 2 and sys.argv[1] in ("3", "4", "5"):
        return int(sys.argv[1])
    print("usage: python check_2502.17564.py [n]   with n = 3, 4 or 5")
    sys.exit(2)


NMAX = argument()


# ---------------------------------------------------------------- graphs
# A graph is (V, E): V a bit mask, E a frozenset of two-element masks.
def graph(n, edges):
    return ((1 << n) - 1, frozenset((1 << a) | (1 << b) for a, b in edges))


def path(n):
    return graph(n, [(i, i + 1) for i in range(n - 1)])


def cycle(n):
    return graph(n, [(i, (i + 1) % n) for i in range(n)])


def star(n):
    return graph(n, [(0, i) for i in range(1, n)])


def complete(n):
    return graph(n, combinations(range(n), 2))


def empty(n):
    return graph(n, [])


def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]


def size(m):
    return bin(m).count("1")


def subsets(m):
    """Non-empty subsets of the mask m."""
    s = m
    while s:
        yield s
        s = (s - 1) & m


def connected(G, s):
    if not s:
        return False
    seen = s & -s
    while True:
        new = seen
        for e in G[1]:
            if e & s == e and e & seen:
                new |= e
        if new == seen:
            return seen == s
        seen = new


def all_graphs(n):
    """One graph from each isomorphism class with n vertices."""
    pairs, seen, out = list(combinations(range(n), 2)), set(), []
    for k in range(len(pairs) + 1):
        for E in combinations(pairs, k):
            if E in seen:
                continue
            for p in permutations(range(n)):
                seen.add(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)))
            out.append(graph(n, E))
    return out


def induced(G, s):
    return (s, frozenset(e for e in G[1] if e & s == e))


def reconnected(G, t):
    """Reconnected complement of the tube t."""
    V = G[0] & ~t
    E = set()
    for a, b in combinations(bits(V), 2):
        ab = (1 << a) | (1 << b)
        if ab in G[1] or connected(G, ab | t):
            E.add(ab)
    return (V, frozenset(E))


# ---------------------------------------------------------------- tubes and tubings
@lru_cache(None)
def tubes(G):
    return tuple(sorted(s for s in subsets(G[0]) if s != G[0] and connected(G, s)))


def compatible(G, a, b):
    if a & b:
        return a & b in (a, b)
    return not (a | b == G[0] or connected(G, a | b))


@lru_cache(None)
def tubings(G):
    """All tubings, the empty one included."""
    T, out = tubes(G), []

    def grow(start, tau, union):
        out.append(frozenset(tau))
        for i in range(start, len(T)):
            u = union | T[i]
            if u != G[0] and all(compatible(G, T[i], s) for s in tau):
                grow(i + 1, tau + [T[i]], u)

    grow(0, [], 0)
    return tuple(out)


@lru_cache(None)
def maximal_tubings(G):
    S = tubings(G)
    top = size(G[0]) - 1
    return tuple(t for t in S if len(t) == top)


def f_associahedron(G):
    """Numbers of faces of codimension 0, 1, 2, ..."""
    c = Counter(len(t) for t in tubings(G))
    return tuple(c[k] for k in range(size(G[0])))


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(out)


def tidy(poly):
    """Sum of products of variables: drop zero coefficients."""
    return {k: v for k, v in poly.items() if v}


def multiply(a, b):
    out = Counter()
    for k, v in a.items():
        for m, w in b.items():
            out[tuple(sorted(k + m))] += v * w
    return tidy(out)


def amplitube(G):
    """{sorted tuple of tubes: coefficient}, each tuple standing for the product of 1/X_t."""
    return dict(Counter(tuple(sorted(t)) for t in maximal_tubings(G)))


# ---------------------------------------------------------------- regions
# A region is (parent, frozenset of children).
def covered(r):
    m = r[0]
    for c in r[1]:
        m &= ~c
    return m


def regions_of(G, tau):
    """R(tau): each tube, and the root, with its children."""
    out = []
    for t in list(tau) + [G[0]]:
        inside = [s for s in tau if s != t and s & t == s]
        kids = frozenset(s for s in inside if not any(s != u and s & u == s for u in inside))
        out.append((t, kids))
    return frozenset(out)


@lru_cache(None)
def regions(G):
    return frozenset(r for tau in tubings(G) for r in regions_of(G, tau))


@lru_cache(None)
def region_graph(G, r):
    """The graph G^(r) of a region."""
    H = induced(G, r[0])
    for c in sorted(r[1]):
        H = reconnected(H, c)
    return H


def lift(G, r, s):
    """The tube of G that belongs to the tube s of G^(r)."""
    out = s
    for c in r[1]:
        if connected(G, c | s) or any(connected(G, c | (1 << v)) for v in bits(s)):
            out |= c
    return out


@lru_cache(None)
def splits(G, r):
    """All ways to divide r into two or more regions, as sets of regions."""
    out = []
    H = region_graph(G, r)
    for tau in tubings(H):
        if tau:
            parts = []
            for t, kids in regions_of(H, tau):
                T = r[0] if t == H[0] else lift(G, r, t)
                K = [lift(G, r, k) for k in kids]
                K += [c for c in r[1] if c & T == c and not any(c & k == c for k in K)]
                parts.append((T, frozenset(K)))
            out.append((tau, frozenset(parts)))
    return tuple(out)


@lru_cache(None)
def refinements(G, r):
    """All regional tubings of the region r (each contains r), with their codimension."""
    out = [(frozenset([r]), 0)]
    for _, parts in splits(G, r):
        for choice in product(*[refinements(G, p) for p in sorted(parts, key=lambda x: (x[0], sorted(x[1])))]):
            out.append((frozenset([r]).union(*[c[0] for c in choice]), 1 + sum(c[1] for c in choice)))
    return tuple(out)


def root(G):
    return (G[0], frozenset())


@lru_cache(None)
def regional_tubings(G):
    return refinements(G, root(G))


@lru_cache(None)
def maximal_regional(G):
    return tuple(r for r, c in regional_tubings(G) if c == size(G[0]) - 1)


def f_cosmohedron(G):
    c = Counter(k for _, k in regional_tubings(G))
    return tuple(c[k] for k in range(size(G[0])))


def spine(G, tau):
    """Spine of a tubing; its vertices are numbered in the order of sorted(tau)."""
    T = sorted(tau)

    def parent(t):
        up = [s for s in T if s != t and s & t == t]
        return min(up, key=size) if up else G[0]

    par = [parent(t) for t in T]
    E = [(i, j) for i, j in combinations(range(len(T)), 2)
         if par[i] == par[j] or par[i] == T[j] or par[j] == T[i]]
    return graph(len(T), E)


def facets_of(G, rho):
    """The tubings tau whose regions all belong to rho."""
    return frozenset(tau for tau in tubings(G) if tau and regions_of(G, tau) <= rho)


# ---------------------------------------------------------------- polytopes
def solve(rows, rhs):
    """Unique solution of a linear system, or None."""
    M = [[Fraction(x) for x in r] + [Fraction(b)] for r, b in zip(rows, rhs)]
    n, rk = len(rows[0]), 0
    for c in range(n):
        p = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if p is None:
            return None
        M[rk], M[p] = M[p], M[rk]
        M[rk] = [x / M[rk][c] for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    if any(r[n] for r in M[rk:]):
        return None
    return tuple(M[i][n] for i in range(n))


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]])
               for j in range(len(M)) if M[0][j])


def rank(rows):
    M, rk = [[Fraction(x) for x in r] for r in rows], 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(rk + 1, len(M)):
            f = M[i][c] / M[rk][c]
            M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


class Embedding:
    """Random parameters for G and the half-spaces.  The coordinates are X_v for all vertices
    but the last one, which is removed with X_V = 0.  A linear function is (coefficients, constant)."""

    def __init__(self, G, delta=1):
        self.G = G
        self.n = size(G[0])
        self.c = {t: RND.randint(10 ** 6, 2 * 10 ** 6) for t in list(tubes(G)) + [G[0]] if size(t) > 1}
        self.p = {I: delta * RND.randint(1, 60) for I in subsets(G[0]) if size(I) > 1}
        self.X = {t: self.linear(t) for t in tubes(G)}

    def total(self, t):
        return sum(c for s, c in self.c.items() if s & t == s)

    def linear(self, t):
        a = [1 if t >> v & 1 else 0 for v in range(self.n)]
        last = a.pop()
        return ([x - last for x in a], last * self.total(self.G[0]) - self.total(t))

    def delta(self, r):
        out = self.G[0] & ~covered(r)
        return sum(p for I, p in self.p.items() if I & out == I)

    def epsilon(self, tau):
        return sum(self.delta(r) for r in regions_of(self.G, tau))

    def Y(self, tau):
        a, b = [0] * (self.n - 1), -self.epsilon(tau)
        for t in tau:
            a = [x + y for x, y in zip(a, self.X[t][0])]
            b += self.X[t][1]
        return (a, b)


def value(f, x):
    return sum(a * b for a, b in zip(f[0], x)) + f[1]


def brute_vertices(H):
    """All vertices of {f >= 0 for f in H.values()} as {point: set of tight inequalities}."""
    keys = list(H)
    d = len(H[keys[0]][0])
    out = {}
    for I in combinations(keys, d):
        rows = [H[k][0] for k in I]
        D = det(rows)
        if D == 0:
            continue
        # Cramer's rule with integers: the point is N / D
        rhs = [-H[k][1] for k in I]
        N = [det([r[:j] + [b] + r[j + 1:] for r, b in zip(rows, rhs)]) for j in range(d)]
        if D < 0:
            D, N = -D, [-x for x in N]
        ok = True
        for a, b in H.values():
            if sum(x * y for x, y in zip(a, N)) + b * D < 0:
                ok = False
                break
        if ok:
            pt = tuple(Fraction(x, D) for x in N)
            if pt not in out:
                out[pt] = frozenset(k for k in keys if value(H[k], pt) == 0)
    return out


def expected_vertices(H, tight):
    """Checks that the given sets of tight inequalities are all the vertices of the polytope:
    each set fixes one point, all other inequalities are strict there, and every edge that
    leaves a point ends at another point of the list."""
    d = len(next(iter(H.values()))[0])
    pts = {}
    for S in tight:
        x = solve([H[k][0] for k in S], [-H[k][1] for k in S])
        if x is None or any(value(f, x) <= 0 for k, f in H.items() if k not in S):
            return False
        pts[S] = x
    if len(set(pts.values())) != len(pts):
        return False
    edges = Counter()
    for S in pts:
        rays = set()
        for I in combinations(sorted(S, key=sorted), d - 1):
            rows = [H[k][0] for k in I]
            u = [(-1) ** j * det([r[:j] + r[j + 1:] for r in rows]) for j in range(d)] if d > 1 else [1]
            if not any(u):
                continue
            signs = [sum(a * b for a, b in zip(H[k][0], u)) for k in S]
            if min(signs) >= 0 or max(signs) <= 0:
                rays.add(frozenset(k for k, s in zip(S, signs) if s == 0))
        if len(rays) < d:
            return False
        for e in rays:
            edges[e] += 1
    return all(m == 2 for m in edges.values())


def face_lattice(tight, H):
    """{set of tight inequalities: codimension} for all proper faces, from the vertices."""
    faces, todo = set(tight), list(tight)
    while todo:
        F = todo.pop()
        for V in tight:
            I = F & V
            if I and I not in faces:
                faces.add(I)
                todo.append(I)
    return {F: rank([H[k][0] for k in F]) for F in faces}


# ================================================================ the checks
NAMED = {2: [("empty graph", empty(2)), ("path", path(2))],
         3: [("empty graph", empty(3)), ("one edge", graph(3, [(0, 1)])), ("path", path(3)),
             ("complete graph", complete(3))],
         4: [("path", path(4)), ("star", star(4)), ("cycle", cycle(4)), ("complete graph", complete(4))]}
TABLE_A = {2: [(2,), (2,)], 3: [(3, 3), (4, 4), (5, 5), (6, 6)],
           4: [(9, 21, 14), (10, 24, 16), (12, 30, 20), (14, 36, 24)]}
TABLE_C = {2: [(2,), (2,)], 3: [(6, 6), (8, 8), (10, 10), (12, 12)],
           4: [(44, 114, 72), (50, 132, 84), (62, 164, 104), (74, 192, 120)]}
SMALL = min(NMAX, 4)
ALL = {n: all_graphs(n) for n in range(1, NMAX + 1)}
COUNT = sum(len(ALL[n]) for n in range(2, NMAX + 1))
HERE = "all %d graphs with 2 to %d vertices" % (COUNT, NMAX)

section("1. Tubes, tubings and graph associahedra")
check("the table of graph associahedra: numbers of faces for all graphs listed",
      all(f_associahedron(G)[1:] == row for n in range(2, SMALL + 1)
          for (_, G), row in zip(NAMED[n], TABLE_A[n])))
check("every maximal tubing has |V| - 1 tubes, %s" % HERE,
      all(all(len(t) == n - 1 or any(t < s for s in tubings(G)) for t in tubings(G))
          for n in range(2, min(NMAX, 4) + 1) for G in ALL[n]) and
      all(maximal_tubings(G) for n in ALL for G in ALL[n]))
check("path, empty and complete graph: Catalan number, n and n! vertices (n = 2 to 6)",
      all(len(maximal_tubings(path(n))) == math.comb(2 * n, n) // (n + 1)
          and len(maximal_tubings(empty(n))) == n for n in range(2, 7)) and
      all(len(maximal_tubings(complete(n))) == math.factorial(n) for n in range(2, 6)))


def facet_factorises(G, t):
    """The tubings that contain t, compared with pairs of tubings of G[t] and G*_t."""
    A, B = induced(G, t), reconnected(G, t)
    found = Counter(len(tau) - 1 for tau in tubings(G) if t in tau)
    want = poly_mul(f_associahedron(A), f_associahedron(B))
    return tuple(found[k] for k in range(len(want))) == want


check("facet of the tube t = A(G[t]) x A(G*_t): numbers of faces, every tube, %s" % HERE,
      all(facet_factorises(G, t) for n in range(2, NMAX + 1) for G in ALL[n] for t in tubes(G)))


def renamed_amplitube(G, t):
    """A(G[t]) A(G*_t), with each tube of G*_t replaced by the tube of G it stands for."""
    r = (G[0], frozenset([t]))
    B = {tuple(sorted(lift(G, r, s) for s in k)): v for k, v in amplitube(reconnected(G, t)).items()}
    return multiply(amplitube(induced(G, t)), B)


def residue(poly, t):
    return {tuple(s for s in k if s != t): v for k, v in poly.items() if t in k}


section("2. Amplitubes")
s1, s2, s3 = 1, 2, 4
check("the amplitubes of P_3 and K_3 are the printed sums of 5 and 6 terms",
      amplitube(path(3)) == {tuple(sorted(k)): 1 for k in
                             [(s1, 3), (s2, 3), (s2, 6), (s3, 6), (s1, s3)]} and
      amplitube(complete(3)) == {tuple(sorted(k)): 1 for k in
                                 [(s1, 3), (s2, 3), (s2, 6), (s3, 6), (s1, 5), (s3, 5)]})


def polygon_amplitude(m):
    """Triangulations of an m-gon as sets of chords (i, j)."""
    @lru_cache(None)
    def tri(i, j):
        if j - i < 2:
            return (frozenset(),)
        out = []
        for k in range(i + 1, j):
            for a in tri(i, k):
                for b in tri(k, j):
                    new = {c for c in ((i, k), (k, j)) if c[1] - c[0] > 1}
                    out.append(a | b | new)
        return tuple(out)
    return tri(1, m)


def interval(t):
    b = bits(t)
    return (b[0] + 1, b[-1] + 1)


def chord(t):
    i, j = interval(t)
    return (i, j + 2)


check("path graph: [i,j] -> (i,j+2) gives the sum over triangulations of the (n+2)-gon (n = 2 to 6)",
      all(sorted(sorted(map(chord, t)) for t in maximal_tubings(path(n)))
          == sorted(sorted(T) for T in polygon_amplitude(n + 2)) for n in range(2, 7)))
check("residue at X_t = 0 is A(G[t]) A(G*_t), as functions, every tube, %s" % HERE,
      all(residue(amplitube(G), t) == renamed_amplitube(G, t)
          for n in range(2, NMAX + 1) for G in ALL[n] for t in tubes(G)))

section("3. The tube embedding")


def X_of_c(G, c):
    return {t: -sum(c[s] for s in tubes(G) if s & t == s) for t in tubes(G)}


def c_from_X(G, X, t):
    """The alternating sum over chains of tubes that start at t."""
    @lru_cache(None)
    def chains(s):
        return -X[s] - sum(chains(u) for u in tubes(G) if u != s and u & s == u)
    return chains(t)


def inversion(G):
    c = {t: RND.randint(-99, 99) for t in tubes(G)}
    X = X_of_c(G, c)
    return all(c_from_X(G, X, t) == c[t] for t in tubes(G))


check("the alternating sum over chains of tubes inverts X_t = - sum of c_t', %s" % HERE,
      all(inversion(G) for n in range(2, NMAX + 1) for G in ALL[n]))


def path_relation(n):
    """c_[i,j] = X_[i+1,j] + X_[i,j-1] - X_[i,j] - X_[i+1,j-1]; an empty tube has X = 0."""
    G = path(n)
    c = {t: RND.randint(1, 99) for t in tubes(G)}
    X = {interval(t): x for t, x in X_of_c(G, c).items()}
    return all(c[t] == X[i + 1, j] + X[i, j - 1] - X[i, j] - X.get((i + 1, j - 1), 0)
               for t in tubes(G) for i, j in [interval(t)] if j > i)


check("path graph: c_[i,j] = X_[i+1,j] + X_[i,j-1] - X_[i,j] - X_[i+1,j-1] (n = 3 to 6)",
      all(path_relation(n) for n in range(3, 7)))


def associahedron_ok(G):
    E = Embedding(G)
    V = brute_vertices(E.X) if E.n <= 4 else None
    want = set(maximal_tubings(G))
    if V is not None:
        return set(V.values()) == want and len(V) == len(want)
    return expected_vertices(E.X, want)


check("the inequalities X_t >= 0 give a polytope whose vertices are the maximal tubings, %s" % HERE,
      all(associahedron_ok(G) for n in range(2, NMAX + 1) for G in ALL[n]))
check("the same with all c_t = 1 (Postnikov)",
      all(set(brute_vertices(E.X).values()) == set(maximal_tubings(E.G)) for n in range(2, SMALL + 1)
          for G in ALL[n] for E in [Embedding(G)]
          if not E.c.update({t: 1 for t in E.c}) and not E.X.update({t: E.linear(t) for t in E.X})))


def simple_form(G):
    """Canonical form of a simple polytope: every vertex contributes with coefficient 1 after the
    measure is removed, and the signs make the form projectively invariant (the terms of the two
    ends of each edge cancel in the contraction)."""
    E = Embedding(G)
    terms, edges = Counter(), Counter()
    for tau in maximal_tubings(G):
        T = sorted(tau)
        D = det([E.X[t][0] for t in T])
        if abs(D) != 1:
            return False
        terms[tuple(T)] += D * D
        for i in range(len(T)):
            edges[tuple(T[:i] + T[i + 1:])] += D * (-1) ** i
    return dict(terms) == amplitube(G) and not any(edges.values())


check("the canonical form is A_G times the measure and is projectively invariant, %s" % HERE,
      all(simple_form(G) for n in range(2, NMAX + 1) for G in ALL[n]))

section("4. Regions and regional tubings")
check("P_3 has 15 regions, 6 of them with the root as parent and at least one child",
      len(regions(path(3))) - 1 == 15
      and sum(r[0] == 7 and bool(r[1]) for r in regions(path(3))) == 6)
check("regions of P_n = sub-polygons of the (n+2)-gon: equal numbers, sizes included (n = 2 to 6)",
      all(Counter(size(covered(r)) + 2 for r in regions(path(n)))
          == Counter({k: math.comb(n + 2, k) for k in range(3, n + 3)}) for n in range(2, 7)))
check("each region of G is a region of a tubing of G^(r) for r = root, and covers its own vertices",
      all(set(p for _, parts in splits(G, root(G)) for p in parts) | {root(G)} == regions(G) and
          all(sum(covered(p) for p in parts) == G[0] for _, parts in splits(G, root(G)))
          for n in range(2, NMAX + 1) for G in ALL[n]))


def by_definition(G, laminar):
    """Regional tubings of a graph with 3 vertices from the definition in the paper, by trying all
    sets of regions.  laminar: two regions are nested or cover disjoint sets of vertices, and the
    tubes of all regions together form a tubing."""
    R = sorted((r for r in regions(G) if r != root(G)), key=lambda r: (r[0], sorted(r[1])))
    sub = {r: frozenset(p for _, parts in splits(G, r) for p in parts) for r in regions(G)}

    def fits(a, b):
        T = [t for t in a[1] | b[1] | {a[0], b[0]} if t != G[0]]
        ok = frozenset(T) in set(tubings(G))
        return ok and (not laminar or a in sub[b] or b in sub[a] or not covered(a) & covered(b))

    def covers(r, S):
        below = [s for s in S if s in sub[r]]
        if not below:
            return True
        reach = {0}
        for s in below:
            reach |= {m | covered(s) for m in reach if not m & covered(s)}
        return covered(r) in reach

    out = []

    def together(S):
        T = frozenset(t for r in S for t in r[1] | {r[0]} if t != G[0])
        return not laminar or T in set(tubings(G))

    def grow(i, S):
        if together(S) and all(covers(r, S) for r in S + [root(G)]):
            out.append(frozenset(S + [root(G)]))
        for j in range(i, len(R)):
            if all(fits(R[j], s) for s in S):
                grow(j + 1, S + [R[j]])

    grow(0, [])
    return out


check("3 vertices: the recursive construction agrees with the definition (regions nested or disjoint)",
      all(sorted(map(sorted, map(lambda S: [(r[0], sorted(r[1])) for r in S], by_definition(G, True))))
          == sorted(map(sorted, map(lambda S: [(r[0], sorted(r[1])) for r in S[0]], regional_tubings(G))))
          for G in ALL[3]))
literal = by_definition(path(3), False)
check("without that condition P_3 would have 5 maximal regional tubings instead of 10",
      sum(not any(a < b for b in literal) for a in literal) == 5 and len(maximal_regional(path(3))) == 10)
check("the table of graph cosmohedra: numbers of faces for all graphs listed",
      all(f_cosmohedron(G)[1:] == row for n in range(2, SMALL + 1)
          for (_, G), row in zip(NAMED[n], TABLE_C[n])))
check("the facets of the cosmohedron are the non-empty tubings, %s" % HERE,
      all({rho for rho, k in regional_tubings(G) if k == 1}
          == {regions_of(G, tau) | {root(G)} for tau in tubings(G) if tau}
          and f_cosmohedron(G)[1] == len(tubings(G)) - 1 for n in range(2, NMAX + 1) for G in ALL[n]))


def cosmo_facet(G, tau):
    """Facet tau = A(spine) x product of the cosmohedra of the regions: numbers of faces."""
    start = regions_of(G, tau) | {root(G)}
    found = Counter(k - 1 for rho, k in regional_tubings(G) if start <= rho)
    want = f_associahedron(spine(G, tau))
    for r in regions_of(G, tau):
        want = poly_mul(want, f_cosmohedron(region_graph(G, r)))
    return tuple(found[k] for k in range(len(want))) == want and sum(found.values()) == sum(want)


FACT = [G for n in range(2, SMALL + 1) for G in ALL[n]] + ([path(5), cycle(5)] if NMAX == 5 else [])
check("each facet = A(spine) x product of cosmohedra of the regions: numbers of faces, %d graphs"
      % len(FACT), all(cosmo_facet(G, tau) for G in FACT for tau in tubings(G) if tau))


def vertices_per_channel(G):
    count = Counter()
    for rho in maximal_regional(G):
        T = frozenset(r[0] for r in rho if size(covered(r)) == 1 and r[0] != G[0])
        count[T] += 1
    return all(count[t] == len(maximal_tubings(spine(G, t))) for t in maximal_tubings(G)) \
        and sum(count.values()) == len(maximal_regional(G))


check("a maximal tubing contributes as many terms as its spine has maximal tubings, %s" % HERE,
      all(vertices_per_channel(G) for n in range(2, NMAX + 1) for G in ALL[n]))


@lru_cache(None)
def orders(k):
    """Bracketings of a product of k factors."""
    return 1 if k == 1 else sum(orders(i) * orders(k - i) for i in range(1, k))


def permutohedron_like(n):
    """The faces of the cosmohedron of the empty graph are the chains of proper subsets."""
    G = empty(n)
    ours = set()
    for rho, _ in regional_tubings(G):
        ours.add(frozenset(sum(tau) for tau in facets_of(G, rho)))
    return ours == set(tubings(complete(n))) and len(regional_tubings(G)) == len(ours)


def permutoassociahedron_like(n):
    """Vertices = bracketings of all orderings of n letters; the facets that contain a vertex are
    the ways to cut the bracketing into two or more blocks."""
    G = complete(n)

    def trees(word):
        if len(word) == 1:
            return [word[0]]
        return [(a, b) for i in range(1, len(word)) for a in trees(word[:i]) for b in trees(word[i:])]

    def letters(t):
        return 1 << t if isinstance(t, int) else letters(t[0]) | letters(t[1])

    def cuts(t):
        out = [(letters(t),)]
        if not isinstance(t, int):
            out += [a + b for a in cuts(t[0]) for b in cuts(t[1])]
        return out

    def ordered(tau):
        chain = [0] + sorted(tau, key=size) + [G[0]]
        return tuple(b & ~a for a, b in zip(chain, chain[1:]))

    want = Counter(frozenset(cuts(t)[1:]) for w in permutations(range(n)) for t in trees(w))
    ours = Counter(frozenset(ordered(tau) for tau in facets_of(G, rho)) for rho in maximal_regional(G))
    return want == ours and len(ours) == math.factorial(n) * orders(n)


check("empty graph: the face lattice is that of the permutohedron (n = 2 to %d)" % NMAX,
      all(permutohedron_like(n) for n in range(2, NMAX + 1)))
check("complete graph: vertices and facets are those of the permutoassociahedron (n = 2 to %d)" % SMALL,
      all(permutoassociahedron_like(n) for n in range(2, SMALL + 1)))


def nested_polyangulations(m):
    """Maximal sets of nested sub-polygons of an m-gon, each as a set of vertex tuples."""
    @lru_cache(None)
    def dolls(P):
        if len(P) == 3:
            return (frozenset([P]),)
        out = []
        for i, j in combinations(range(len(P)), 2):
            if 1 < j - i < len(P) - 1:
                for a in dolls(P[i:j + 1]):
                    for b in dolls(P[:i + 1] + P[j:]):
                        out.append(a | b | {P})
        return tuple(out)
    return dolls(tuple(range(1, m + 1)))


def polygon_of(r, n):
    """The sub-polygon of a region of P_n: its sides are the chords of the parent and children."""
    i, j = interval(r[0])
    pts = set(range(i, j + 3))
    for c in r[1]:
        a, b = chord(c)
        pts -= set(range(a + 1, b))
    return tuple(sorted(pts))


check("path graph: maximal regional tubings = maximal nested polyangulations (n = 2 to %d)" % (NMAX + 1),
      all(Counter(nested_polyangulations(n + 2)) ==
          Counter(frozenset(polygon_of(r, n) for r in rho) for rho in maximal_regional(path(n)))
          for n in range(2, NMAX + 2)))

section("5. Cosmological amplitubes")
r_ = {1: (7, {1}), 2: (7, {2}), 3: (7, {4}), 4: (7, {1, 4}), 5: (7, {3}), 6: (7, {6}), 7: (1, ()), 8: (2, ()),
      9: (4, ()), 10: (3, ()), 11: (6, ()), 12: (3, {1}), 13: (3, {2}), 14: (6, {2}), 15: (6, {4})}
NUMBER = {(p, frozenset(k)): i for i, (p, k) in r_.items()}
PRINTED = [(1, 5, 7, 12), (5, 7, 10, 12), (5, 8, 10, 13), (2, 5, 8, 13), (2, 6, 8, 14), (6, 8, 11, 14),
           (6, 9, 11, 15), (3, 6, 9, 15), (3, 4, 7, 9), (1, 4, 7, 9)]
check("the 10 terms of the cosmological amplitube of P_3, regions numbered as in the figure",
      set(NUMBER) == regions(path(3)) - {root(path(3))} and
      sorted(PRINTED) == sorted(tuple(sorted(NUMBER[r] for r in rho if r != root(path(3))))
                                for rho in maximal_regional(path(3))))
CHANNELS = [((5, 7, 12), (1, 10)), ((5, 8, 13), (10, 2)), ((6, 8, 14), (2, 11)), ((6, 9, 15), (11, 3)),
            ((4, 7, 9), (3, 1))]
check("the same function written as a sum over the 5 channels",
      sorted(tuple(sorted(a + (x,))) for a, b in CHANNELS for x in b) == sorted(PRINTED))

section("6. Embedding of the graph cosmohedra")


def epsilon_conditions(G):
    """eps(tau) + eps(tau') = or < eps(union) + eps(intersection), for all compatible pairs with
    neither contained in the other; the condition for "=" is the one of the paper.
    Returns (all as stated, number of equalities, number of inequalities)."""
    E = Embedding(G)
    S = [t for t in tubings(G)]
    known = set(S)
    eps = {t: E.epsilon(t) for t in S}
    good, equal, strict = True, 0, 0
    for a, b in combinations(S, 2):
        if a <= b or b <= a or a | b not in known:
            continue
        base = regions_of(G, a & b)
        ha, hb = ([r for r in base if any(covered(s) & covered(r) for s in regions_of(G, x) - base)]
                  for x in (a, b))
        diff = eps[a | b] + eps[a & b] - eps[a] - eps[b]
        if len(ha) == 1 and len(hb) == 1 and ha != hb:
            equal += 1
            good &= diff == 0
        else:
            strict += 1
            good &= diff > 0
    return good, equal, strict


res = [epsilon_conditions(G) for n in range(2, SMALL + 1) for G in ALL[n]]
check("epsilon as a sum over regions obeys all %d equalities and %d strict inequalities (up to %d vertices)"
      % (sum(r[1] for r in res), sum(r[2] for r in res), SMALL), all(r[0] for r in res))


def six_vertex_pair():
    """Two tubings of P_6 that refine different regions, one of them two regions at once."""
    G = path(6)
    E = Embedding(G)
    base = frozenset([3, 15])
    a, b = base | {1, 31}, base | {7}
    ok = all(t in set(tubings(G)) for t in (a, b, a | b))
    return ok and E.epsilon(a) + E.epsilon(b) == E.epsilon(a | b) + E.epsilon(a & b)


check("6 vertices: equality also holds when a tubing refines two regions and the other one a third",
      six_vertex_pair())


def small_inequalities():
    """The printed right-hand sides for N_3 and P_3."""
    ok = True
    for G, listed in ((empty(3), [({1}, 0, [6]), ({2}, 0, [5]), ({4}, 0, [3]), ({1, 2}, 0, [3, 5, 6]),
                                  ({1, 4}, 0, [3, 5, 6]), ({2, 4}, 0, [3, 5, 6])]),
                      (path(3), [({1}, 0, [6]), ({2}, 0, [5]), ({4}, 0, [3]), ({3}, 3, [3]), ({6}, 6, [6]),
                                 ({1, 4}, 0, [3, 5, 6]), ({1, 3}, 3, [3, 5, 6]), ({2, 3}, 3, [3, 5, 6]),
                                 ({2, 6}, 6, [3, 5, 6]), ({4, 6}, 6, [3, 5, 6])])):
        E = Embedding(G)
        ok &= {frozenset(t) for t, _, _ in listed} == set(tubings(G)) - {frozenset()}
        for tau, c, ps in listed:
            right = sum(E.total(t) for t in tau) + E.epsilon(tau)
            ok &= right == E.c.get(c, 0) + sum(E.p[I] for I in ps)
    return ok


check("the printed inequalities of the cosmohedra of N_3 and P_3", small_inequalities())


def cosmohedron(G):
    E = Embedding(G)
    return {tau: E.Y(tau) for tau in tubings(G) if tau}


def cosmohedron_ok(G):
    """Vertices and complete face lattice of {Y_tau >= 0}."""
    H = cosmohedron(G)
    want = {facets_of(G, rho) for rho in maximal_regional(G)}
    if size(G[0]) <= 4:
        V = brute_vertices(H)
        if set(V.values()) != want or len(V) != len(maximal_regional(G)):
            return False
    elif len(want) != len(maximal_regional(G)) or not expected_vertices(H, want):
        return False
    if size(G[0]) == 5:
        return True
    lattice = face_lattice(want, H)
    return lattice == {facets_of(G, rho): k for rho, k in regional_tubings(G) if k}


for n in range(2, SMALL + 1):
    check("%d vertices: the polytope {Y >= 0} has the face lattice of the regional tubings, all %d graphs"
          % (n, len(ALL[n])), all(cosmohedron_ok(G) for G in ALL[n]))
if NMAX == 5:
    check("5 vertices: the vertices of {Y >= 0} are the maximal regional tubings, path, star and cycle",
          all(cosmohedron_ok(G) for G in (path(5), star(5), cycle(5))))

section("7. Canonical forms of the graph cosmohedra")


def triangulate(H, S, other):
    """Triples of facets that triangulate the cone at a vertex.  A vertex that is not simple lies in
    the facets of b, c, a = (b and c), d = (b or c).  The paper cuts along b, c; other: along a, d."""
    S = sorted(S, key=lambda t: (len(t), sorted(t)))
    if len(S) == len(H[S[0]][0]):
        return [S]
    a, b, c, d = S
    if a != b & c or d != b | c:
        raise ValueError("unexpected vertex")
    return [[a, d, b], [a, d, c]] if other else [[a, b, c], [d, b, c]]


def substitution(G, tau):
    """1/Y_tau -> sum over the tubes of tau of 1/(R R') for the two regions that share the tube."""
    R = regions_of(G, tau)
    out = Counter()
    for t in tau:
        inner = next(r for r in R if r[0] == t)
        outer = next(r for r in R if t in r[1])
        out[tuple(sorted((inner, outer), key=ORDER))] += 1
    return out


def ORDER(r):
    return (r[0], sorted(r[1]))


def form_gives_amplitube(G, other):
    """(projectively invariant, simple-pole part after the substitution = Psi_G; with the other
    triangulation the terms of the vertices that are not simple are expected twice)."""
    H = cosmohedron(G)
    ridges, total = Counter(), Counter()
    sub = {tau: substitution(G, tau) for tau in H}
    for rho in maximal_regional(G):
        for T in triangulate(H, facets_of(G, rho), other):
            T = sorted(T, key=sorted)
            D = det([H[t][0] for t in T])
            s = (D > 0) - (D < 0)
            for i in range(len(T)):
                ridges[tuple(T[:i] + T[i + 1:])] += s * (-1) ** i
            term = {(): abs(D)}
            for t in T:
                new = Counter()
                for k, v in term.items():
                    for m, w in sub[t].items():
                        if not set(k) & set(m):
                            new[k + m] += v * w
                term = new
            for k, v in term.items():
                total[tuple(sorted(k, key=ORDER))] += v
    want = Counter()
    for rho in maximal_regional(G):
        doubled = other and len(facets_of(G, rho)) != size(G[0]) - 1
        want[tuple(sorted(rho - {root(G)}, key=ORDER))] += 2 if doubled else 1
    return not any(ridges.values()), tidy(total) == want


G4 = [G for n in range(2, SMALL + 1) for G in ALL[n]]
if NMAX > 3:
    P = path(4)
    odd = [facets_of(P, rho) for rho in maximal_regional(P) if len(facets_of(P, rho)) != 3]
    check("the cosmohedron of P_4 has 12 vertices that are not simple; each lies in 4 facets",
          len(odd) == 12 and all(len(S) == 4 for S in odd))
    example = frozenset(map(frozenset, [{3}, {1, 3}, {3, 8}, {1, 3, 8}]))
    HP = cosmohedron(P)
    A, B, C, D = (HP[frozenset(x)] for x in ({3}, {1, 3}, {3, 8}, {1, 3, 8}))
    check("the printed example: the facets {12}, {1,12}, {12,4}, {1,12,4} meet, and Y_A + Y_D = Y_B + Y_C",
          example in odd and [x + y for x, y in zip(A[0], D[0])] == [x + y for x, y in zip(B[0], C[0])]
          and A[1] + D[1] == B[1] + C[1])
first, second = ([form_gives_amplitube(G, o) for G in G4] for o in (False, True))
check("the forms (two triangulations of the non-simple vertices) are projectively invariant, %d graphs"
      % len(G4), all(b[0] for b in first + second))
check("1/Y -> sum of 1/(R R'), simple poles only, gives the cosmological amplitube, %d graphs" % len(G4),
      all(b[1] for b in first))
check("with the other triangulation the same rule counts every vertex that is not simple twice",
      all(b[1] for b in second))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
