#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2505.14609
F. Capuano, L. Ferro, T. Lukowski, A. Palazio, "Canonical Differential Equations for Cosmology
from Positive Geometries"

Run:   python check_2505.14609.py [n]
n   largest number of vertices of the graphs: 2, 3 or 4 (default 4)

Only the standard library is needed (Python 3.8 or newer).  Identities between rational functions
and between differential forms are tested at a random point, modulo the prime 2^61 - 1; a false
identity would pass with a probability of about 10^-16.  A check marked "numerical" compares
integrals in floating-point arithmetic.
"""
import math
import random
import sys
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

T0 = time.time()
passed = failed = 0
RND = random.Random(2505)
P = 2 ** 61 - 1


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
    if len(sys.argv) == 2 and sys.argv[1] in ("2", "3", "4"):
        return int(sys.argv[1])
    print("usage: python check_2505.14609.py [n]   with n = 2, 3 or 4")
    sys.exit(2)


NMAX = argument()


def inv(a):
    return pow(a % P, P - 2, P)


def det(M):
    M, d = [[x % P for x in r] for r in M], 1
    n = len(M)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d = d * M[c][c] % P
        k = inv(M[c][c])
        for r in range(c + 1, n):
            f = M[r][c] * k % P
            if f:
                M[r] = [(x - f * y) % P for x, y in zip(M[r], M[c])]
    return d % P


# ---------------------------------------------------------------- graphs and tubes
class Graph:
    """Vertices 0..n-1; edges are pairs of vertices, repeated edges and loops are allowed.
    A tube is (frozenset of vertices, frozenset of edge numbers).
    Variables: x_v (0..n-1), X_v (n..2n-1), Y_e (2n..2n+m-1)."""

    def __init__(self, name, n, edges):
        self.name, self.n, self.edges, self.m = name, n, edges, len(edges)
        self.N = 2 * n + self.m

    def connected(self, V, E):
        if not V:
            return False
        seen = {min(V)}
        while True:
            new = seen | {w for e in E for w in self.edges[e] if set(self.edges[e]) & seen}
            if new == seen:
                return seen == set(V)
            seen = new

    @lru_cache(None)
    def b_tubes(self):
        out = []
        for k in range(1, self.n + 1):
            for V in combinations(range(self.n), k):
                inside = [e for e, (a, b) in enumerate(self.edges) if a in V and b in V]
                for j in range(len(inside) + 1):
                    for E in combinations(inside, j):
                        if self.connected(V, E):
                            out.append((frozenset(V), frozenset(E)))
        return out

    @lru_cache(None)
    def maximal_b_tubings(self):
        B = self.b_tubes()

        def ok(s, t):
            return (s[0] <= t[0] and s[1] <= t[1]) or (t[0] <= s[0] and t[1] <= s[1]) or not s[0] & t[0]

        nb = [frozenset(j for j in range(len(B)) if j != i and ok(B[i], B[j])) for i in range(len(B))]
        out = []

        def grow(R, C, X):
            if not C and not X:
                out.append(frozenset(B[i] for i in R))
                return
            if not C:
                return
            pivot = max(C | X, key=lambda i: len(nb[i] & C))
            for i in list(C - nb[pivot]):
                grow(R + [i], C & nb[i], X & nb[i])
                C, X = C - {i}, X | {i}

        grow([], frozenset(range(len(B))), frozenset())
        return out

    def H(self, T, shifted=False):
        """Coefficients of H_T; shifted: with X_v replaced by X_v + x_v."""
        f = [0] * self.N
        for v in T[0]:
            f[self.n + v] += 1
            if shifted:
                f[v] += 1
            for e, ends in enumerate(self.edges):
                if e not in T[1]:
                    f[2 * self.n + e] += ends.count(v)
        return f

    def u_tubings(self, T):
        """All u-tubings of the graph T, as sets of tubes; each contains the root T."""
        tubes = []
        for k in range(1, len(T[0])):
            for V in combinations(sorted(T[0]), k):
                E = frozenset(e for e in T[1] if set(self.edges[e]) <= set(V))
                if self.connected(V, E):
                    tubes.append((frozenset(V), E))

        def ok(s, t):
            if s[0] & t[0]:
                return s[0] <= t[0] or t[0] <= s[0]
            both = s[0] | t[0]
            return not self.connected(both, [e for e in T[1] if set(self.edges[e]) <= both])

        out = []

        def grow(i, S):
            out.append(frozenset(S + [T]))
            for j in range(i, len(tubes)):
                if all(ok(tubes[j], s) for s in S):
                    grow(j + 1, S + [tubes[j]])

        grow(0, [])
        return out

    def components(self, cut):
        left, out = set(range(self.n)), []
        E = [e for e in range(self.m) if e not in cut]
        while left:
            seen = {min(left)}
            while True:
                new = seen | {w for e in E for w in self.edges[e] if set(self.edges[e]) & seen}
                if new == seen:
                    break
                seen = new
            out.append((frozenset(seen), frozenset(e for e in E if set(self.edges[e]) <= seen)))
            left -= seen
        return out

    @lru_cache(None)
    def c_tubings(self):
        """List of (cut edges, tubes, roots)."""
        out = []
        for k in range(self.m + 1):
            for cut in combinations(range(self.m), k):
                roots = self.components(cut)
                for choice in product(*[self.u_tubings(T) for T in roots]):
                    out.append((cut, frozenset().union(*choice), frozenset(roots)))
        return out


def smallest(tau, v):
    """The map q_tau."""
    return min((T for T in tau if v in T[0]), key=lambda T: len(T[0]))


def children(tau, T):
    inside = [S for S in tau if S != T and S[0] <= T[0]]
    return [S for S in inside if not any(S != U and S[0] <= U[0] for U in inside)]


def region(G, tau, T):
    """Region variable R_r for the region of tau with parent T (coefficients)."""
    f = G.H(T)
    for S in children(tau, T):
        f = [a - b for a, b in zip(f, G.H(S))]
    return tuple(f)


def removals(tau, v):
    """The set R_{tau,v}: remove children of the smallest tube that contains v, repeatedly."""
    seen, todo = {tau}, [tau]
    while todo:
        t = todo.pop()
        for S in children(t, smallest(t, v)):
            u = t - {S}
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return seen


def partial(tau, v):
    """The set T_{tau,v}: remove any subset of these children, once."""
    kids = children(tau, smallest(tau, v))
    return [tau - set(c) for k in range(len(kids) + 1) for c in combinations(kids, k)]


# ---------------------------------------------------------------- forms at a random point
class Point:
    """A random point and random tangent vectors; D log f on a vector w is f(w) / f(point)."""

    def __init__(self, G, vectors, zero_kin=False):
        self.G = G
        self.p = [RND.randrange(1, P) for _ in range(G.N)]
        self.w = []
        for _ in range(vectors):
            w = [RND.randrange(1, P) for _ in range(G.N)]
            if zero_kin:
                w[G.n:] = [0] * (G.N - G.n)
            self.w.append(w)

    def value(self, f):
        return sum(a * b for a, b in zip(f, self.p)) % P

    def dlog(self, f):
        k = inv(self.value(f))
        return [sum(a * b for a, b in zip(f, w)) * k % P for w in self.w]


def unit(G, i):
    return [int(j == i) for j in range(G.N)]


def mu_tilde(G, tau, pt):
    """The one-forms D log(H_{T_v} / x_v), v = 0..n-1."""
    rows = []
    for v in range(G.n):
        a, b = pt.dlog(G.H(smallest(tau, v), True)), pt.dlog(unit(G, v))
        rows.append([(x - y) % P for x, y in zip(a, b)])
    return rows


def amplitube(G, T, pt, shifted=False):
    out = 0
    for tau in G.u_tubings(T):
        if len(tau) == len(T[0]):
            t = 1
            for S in tau:
                t = t * pt.value(G.H(S, shifted)) % P
            out += inv(t)
    return out % P


def psi_from_b(G, pt):
    total = 0
    for tubing in G.maximal_b_tubings():
        t = 1
        for T in tubing:
            t = t * pt.value(G.H(T)) % P
        total += inv(t)
    for e in range(G.m):
        total = total * 2 * pt.p[2 * G.n + e] % P
    return total % P


def psi_from_amplitubes(G, pt, shifted=False):
    total = 0
    for k in range(G.m + 1):
        for cut in combinations(range(G.m), k):
            t = (-1) ** k
            for T in G.components(cut):
                t = t * amplitube(G, T, pt, shifted) % P
            total += t
    return total % P


# ---------------------------------------------------------------- the differential equations
def equations(G):
    """{tau: {v: [(region variable R, {tau'': coefficient})]}} from the general formula."""
    out = {}
    for _, tau, _ in G.c_tubings():
        rows = {}
        for v in range(G.n):
            rows[v] = [(region(G, t, smallest(t, v)),
                        {u: (-1) ** (len(t) - len(u)) for u in partial(t, v)}) for t in removals(tau, v)]
        out[tau] = rows
    return out


def collected(rows):
    """One row for one v as {tau'': {R: coefficient}} without zeros."""
    out = {}
    for R, terms in rows:
        for u, s in terms.items():
            out.setdefault(u, Counter())[R] += s
    return {u: {R: c for R, c in d.items() if c} for u, d in out.items() if any(d.values())}


def matrix(G, eqs, pt, vec, alpha):
    """The matrix B evaluated on one tangent vector."""
    names = [t[1] for t in G.c_tubings()]
    where = {t: i for i, t in enumerate(names)}
    M = [[0] * len(names) for _ in names]
    cache = {}
    for t in names:
        for v, rows in eqs[t].items():
            for R, terms in rows:
                if R not in cache:
                    cache[R] = pt.dlog(R)[vec]
                for u, s in terms.items():
                    M[where[t]][where[u]] += alpha[v] * s * cache[R]
    return [[x % P for x in r] for r in M]


def mat_mul(A, B):
    n = len(A)
    cols = range(n)
    out = []
    for row in A:
        r = [0] * n
        for k, a in enumerate(row):
            if a:
                for j in cols:
                    if B[k][j]:
                        r[j] += a * B[k][j]
        out.append([x % P for x in r])
    return out


def eigenvector(G, tau, roots, pt, alpha):
    """{tau': coefficient} from the general formula; root tubes do not enter the product."""
    kids = [T for T in tau if T not in roots]
    factor = {}
    for T in kids:
        parent = min((S for S in tau if T[0] < S[0]), key=lambda S: len(S[0]))
        a_in = sum(alpha[v] for v in range(G.n) if smallest(tau, v) == T)
        a_out = sum(alpha[v] for v in range(G.n) if smallest(tau, v) == parent)
        factor[T] = (a_in * pt.value(region(G, tau, parent)) %
                     P * inv(a_out * pt.value(region(G, tau, T))) - 1) % P
    out = {}
    for k in range(len(kids) + 1):
        for keep in combinations(kids, k):
            c = 1
            for T in keep:
                c = c * factor[T] % P
            out[frozenset(keep) | roots] = c
    return out


# ================================================================ graphs
def chain(n):
    return Graph("path %d" % n, n, [(i, i + 1) for i in range(n - 1)])


P2, P3, P4 = chain(2), chain(3), chain(4)
STAR = Graph("star 4", 4, [(0, 1), (0, 2), (0, 3)])
BUBBLE = Graph("two-site loop", 2, [(0, 1), (0, 1)])
GRAPHS = [P2, BUBBLE, Graph("two-site two-loop", 2, [(0, 1)] * 3), Graph("one site with a loop", 1, [(0, 0)]),
          Graph("two sites, tadpole", 2, [(0, 1), (1, 1)])]
if NMAX >= 3:
    GRAPHS += [P3, Graph("triangle", 3, [(0, 1), (1, 2), (0, 2)]),
               Graph("two-site loop with a leg", 3, [(0, 1), (0, 1), (1, 2)])]
if NMAX >= 4:
    GRAPHS += [P4, STAR, Graph("cycle 4", 4, [(0, 1), (1, 2), (2, 3), (0, 3)]),
               Graph("triangle with a leg", 4, [(0, 1), (1, 2), (0, 2), (2, 3)])]
COUNT = "%d graphs" % len(GRAPHS)

section("1. Tubings and the flat-space wavefunction   (%s: %s)" % (COUNT, ", ".join(G.name for G in GRAPHS)))
check("every maximal b-tubing has |V| + |E| tubes",
      all(len(t) == G.n + G.m for G in GRAPHS for t in G.maximal_b_tubings()))
check("every maximal u-tubing and c-tubing has |V| tubes",
      all(len(t) == G.n or any(t < s and r == q for _, s, q in G.c_tubings())
          for G in GRAPHS if G.n < 4 for _, t, r in G.c_tubings()) and
      all(max(len(t) for _, t, _ in G.c_tubings()) == G.n for G in GRAPHS))
pt = Point(P2, 1)
X1, X2, Y12 = pt.p[2:5]
check("path 2: psi = 2 Y / ((X1+X2)(X1+Y)(X2+Y))",
      psi_from_b(P2, pt) == 2 * Y12 * inv((X1 + X2) * (X1 + Y12) * (X2 + Y12)) % P)
check("psi_flat from b-tubings = alternating sum of products of amplitubes, all graphs",
      all(psi_from_b(G, p) == psi_from_amplitubes(G, p) for G in GRAPHS for p in [Point(G, 1)]))


def cosmological_form(G):
    """The canonical form of the cosmological polytope: a term dlog H_1 ^ dlog H_2 ^ ... for each
    maximal b-tubing.  The tubings are the simplices of a triangulation: with the sign of the
    determinant as orientation, a face shared by two simplices cancels.  Every determinant is
    2^|E|, so the form is 2^|E| (sum of 1 / prod H) dX dY = psi dX dY / prod Y_e."""
    tubings = G.maximal_b_tubings()
    order = {T: i for i, T in enumerate(G.b_tubes())}
    faces, shared, dets = Counter(), Counter(), set()
    for t in tubings:
        T = sorted(t, key=order.get)
        D = det([G.H(S)[G.n:] for S in T])
        D = D - P if D > P // 2 else D
        dets.add(abs(D))
        for i in range(len(T)):
            face = tuple(order[S] for S in T[:i] + T[i + 1:])
            faces[face] += (-1) ** i * (1 if D > 0 else -1)
            shared[face] += 1
    return dets == {2 ** G.m} and all(k == 1 or (k == 2 and faces[f] == 0) for f, k in shared.items())


check("cosmological polytope: maximal b-tubings are a triangulation; (prod of Y_e) times the form gives psi",
      all(cosmological_form(G) for G in GRAPHS))


def no_signs(G):
    """omega_G = A_G dX: with the order given by q_tau every term has determinant +1."""
    full = (frozenset(range(G.n)), frozenset(range(G.m)))
    return all(det([[int(v in smallest(t, w)[0]) for v in range(G.n)] for w in range(G.n)]) == 1
               for t in G.u_tubings(full) if len(t) == G.n)


check("omega_G = A_G dX_1...dX_n without extra signs in the order given by q_tau, all graphs",
      all(no_signs(G) for G in GRAPHS))


def decomposition(G):
    """Sum over all c-tubings of (-1)^(|e| + |V| - n_tau) mu~_tau = psi_flat(X + x) dx_1...dx_n."""
    p = Point(G, G.n, zero_kin=True)
    total = sum((-1) ** (len(cut) + G.n - len(tau)) * det(mu_tilde(G, tau, p)) for cut, tau, _ in G.c_tubings())
    return total % P == psi_from_amplitubes(G, p, True) * det([w[:G.n] for w in p.w]) % P


check("the integrand of psi_FRW is the signed sum of mu~ over all c-tubings, all graphs",
      all(decomposition(G) for G in GRAPHS))


def integration_by_parts(n):
    """[D log u ^ D log g_1 ^ ... ^ D log g_n] of degree (n,1) = d_kin log u ^ w + dlog u ^ w~ with
    w~ = sum over i of dlog g_1 ^ ... ^ d_kin log g_i ^ ... ^ dlog g_n (no signs).
    Rows are one-forms, the last column is the kinematic direction."""
    M = [[RND.randrange(P) for _ in range(n + 1)] for _ in range(n + 1)]
    low = [r[:-1] + [0] for r in M]
    kin = [[0] * n + [r[-1]] for r in M]
    first = det([kin[0]] + low[1:])
    second = [det([low[0]] + low[1:i] + [kin[i]] + low[i + 1:]) for i in range(1, n + 1)]
    return det(M) == (first + sum(second)) % P and \
        det(M) != (first + sum((-1) ** (i + 1) * s for i, s in enumerate(second))) % P


check("d_kin of a twisted integral = integral of u (D log u ^ Omega): the (n,1) part, n = 2 to 5",
      all(integration_by_parts(n) for n in range(2, 6)))

section("2. The action of D log u and the differential equations")
EQ = {G.name: equations(G) for G in GRAPHS}


def action(G):
    """D log x_v ^ mu~_tau = sum D log R ^ (sum +- mu~), as (n+1)-forms in all variables."""
    p = Point(G, G.n + 1)
    mu = {t: mu_tilde(G, t, p) for _, t, _ in G.c_tubings()}
    for t in mu:
        for v in range(G.n):
            left = det([p.dlog(unit(G, v))] + mu[t])
            right = 0
            for R, terms in EQ[G.name][t][v]:
                row = p.dlog(R)
                right += sum(s * det([row] + mu[u]) for u, s in terms.items())
            if left != right % P:
                return False
    return True


for G in GRAPHS:
    check("%s, %d functions: D log x_v ^ mu~_tau for every c-tubing and vertex"
          % (G.name, len(G.c_tubings())), action(G))


def all_regions(G):
    return {region(G, t, T) for _, t, _ in G.c_tubings() for T in t}


check("the letters of the equations are the region variables of all c-tubings, all graphs",
      all({R for t in EQ[G.name].values() for rows in t.values() for u in collected(rows).values() for R in u}
          == all_regions(G) for G in GRAPHS))
check("no region variable contains an integration variable",
      all(not any(R[:G.n]) for G in GRAPHS for R in all_regions(G)))


def flat(G):
    """B ^ B = 0 for generic twists (d_kin B = 0 because B is a sum of D log)."""
    p = Point(G, 2)
    a = [RND.randrange(1, P) for _ in range(G.n)]
    M = [matrix(G, EQ[G.name], p, i, a) for i in (0, 1)]
    return mat_mul(M[0], M[1]) == mat_mul(M[1], M[0])


check("the equations are integrable: B ^ B = 0 for generic alpha_v, all graphs", all(flat(G) for G in GRAPHS))

section("3. Eigenvectors and eigenvalues")


def eigensystem(G):
    p = Point(G, 1)
    a = [RND.randrange(1, P) for _ in range(G.n)]
    B = matrix(G, EQ[G.name], p, 0, a)
    names = [t[1] for t in G.c_tubings()]
    where = {t: i for i, t in enumerate(names)}
    for _, tau, roots in G.c_tubings():
        vec = [0] * len(names)
        for u, c in eigenvector(G, tau, roots, p, a).items():
            vec[where[u]] = c
        lam = sum(a[v] * p.dlog(region(G, tau, smallest(tau, v)))[0] for v in range(G.n)) % P
        for j in range(len(names)):
            if (sum(vec[i] * B[i][j] for i in range(len(names)) if vec[i]) - lam * vec[j]) % P:
                return False
        if vec[where[tau]] == 0:
            return False
    return True


check("the conjectured eigenvectors and eigenvalues, every c-tubing, all graphs",
      all(eigensystem(G) for G in GRAPHS))

section("4. The examples of the paper")


def tube(G, vertices, cut=()):
    V = frozenset(int(c) - 1 for c in vertices)
    return (V, frozenset(e for e, ends in enumerate(G.edges) if set(ends) <= V and e not in cut))


def linear(G, **terms):
    """Linear function: X1=1, Y1=-1 (first edge) and so on."""
    f = [0] * G.N
    for k, c in terms.items():
        f[(G.n if k[0] == "X" else 2 * G.n) + int(k[1]) - 1] = c
    return tuple(f)


def tubing(G, *names, cut=()):
    return frozenset(tube(G, n, cut) for n in names)


def row_is(G, tau, v, want):
    return collected(EQ[G.name][tau][v - 1]) == want


a12, a1, a2, cut12 = tubing(P2, "12"), tubing(P2, "1", "12"), tubing(P2, "2", "12"), tubing(P2, "1", "2")
s = linear(P2, X1=1, X2=1)
p1, m1 = linear(P2, X1=1, Y1=1), linear(P2, X1=1, Y1=-1)
p2, m2 = linear(P2, X2=1, Y1=1), linear(P2, X2=1, Y1=-1)
check("path 2: 4 functions and the printed 4 x 4 matrices B^(1) and B^(2)",
      {t[1] for t in P2.c_tubings()} == {a12, a1, a2, cut12} and
      row_is(P2, a12, 1, {a12: {s: 1}}) and row_is(P2, a12, 2, {a12: {s: 1}}) and
      row_is(P2, a1, 1, {a1: {p1: 1}}) and row_is(P2, a1, 2, {a12: {s: 1, m2: -1}, a1: {m2: 1}}) and
      row_is(P2, a2, 1, {a12: {s: 1, m1: -1}, a2: {m1: 1}}) and row_is(P2, a2, 2, {a2: {p2: 1}}) and
      row_is(P2, cut12, 1, {cut12: {p1: 1}}) and row_is(P2, cut12, 2, {cut12: {p2: 1}}))


def anticommute(G):
    """B^(1) ^ B^(2) + B^(2) ^ B^(1) = 0, as two-forms on two vectors."""
    p = Point(G, 2)
    M = {(v, i): matrix(G, EQ[G.name], p, i, [int(w == v) for w in range(G.n)]) for v in (0, 1) for i in (0, 1)}

    def wedge(v, w):
        A, B = mat_mul(M[v, 0], M[w, 1]), mat_mul(M[v, 1], M[w, 0])
        return [[x - y for x, y in zip(r, q)] for r, q in zip(A, B)]

    return all((x + y) % P == 0 for r, q in zip(wedge(0, 1), wedge(1, 0)) for x, y in zip(r, q))


check("path 2: the matrices B^(1) and B^(2) anticommute (as matrices of one-forms)", anticommute(P2))


def vector_is(G, tau, build):
    """Compare the eigenvector of tau with printed coefficients at a random point."""
    p = Point(G, 1)
    a = [RND.randrange(1, P) for _ in range(G.n)]
    roots = next(r for _, t, r in G.c_tubings() if t == tau)
    val = {("X%d" % (i + 1)): p.p[G.n + i] for i in range(G.n)}
    val.update({("Y%d" % (i + 1)): p.p[2 * G.n + i] for i in range(G.m)})
    val.update({("a%d" % (i + 1)): a[i] for i in range(G.n)})
    return eigenvector(G, tau, roots, p, a) == {t: c % P for t, c in build(**val).items()}


check("path 2: the printed eigenvectors",
      vector_is(P2, a1, lambda X1, X2, Y1, a1_=0, **k: {
          a1: k["a1"] * (X2 - Y1) * inv(k["a2"] * (X1 + Y1)) - 1, a12: 1}) and
      vector_is(P2, a2, lambda X1, X2, Y1, **k: {
          a2: k["a2"] * (X1 - Y1) * inv(k["a1"] * (X2 + Y1)) - 1, a12: 1}))


def blocks(G):
    """Sizes of the blocks of the matrix (connected sets of functions)."""
    names = [t[1] for t in G.c_tubings()]
    link = {t: {t} for t in names}
    for t in names:
        for rows in EQ[G.name][t].values():
            for _, terms in rows:
                for u in terms:
                    link[t].add(u)
                    link[u].add(t)
    left, out = set(names), []
    while left:
        seen, todo = set(), [left.pop()]
        while todo:
            t = todo.pop()
            if t not in seen:
                seen.add(t)
                todo += link[t]
        left -= seen
        out.append(len(seen))
    return sorted(out, reverse=True)


if NMAX >= 3:
    check("path 3: 18 functions in blocks of 11, 3, 3 and 1", blocks(P3) == [11, 3, 3, 1])
    PLUS = [(("1", "12", "123"), ()), (("12", "2", "123"), ()), (("123", "2", "23"), ()), (("123", "23", "3"), ()),
            (("1", "123", "3"), ()), (("123",), ()), (("12", "3"), (1,)), (("1", "23"), (0,)),
            (("1", "2", "3"), (0, 1))]
    MINUS = [(("1", "123"), ()), (("2", "123"), ()), (("3", "123"), ()), (("12", "123"), ()), (("23", "123"), ()),
             (("1", "12", "3"), (1,)), (("12", "2", "3"), (1,)), (("1", "2", "23"), (0,)), (("1", "23", "3"), (0,))]
    signs = {t: (-1) ** (len(c) + 3 - len(t)) for c, t, _ in P3.c_tubings()}
    check("path 3: the printed decomposition of the integrand into 18 functions",
          signs == {**{tubing(P3, *n, cut=c): 1 for n, c in PLUS}, **{tubing(P3, *n, cut=c): -1 for n, c in MINUS}})
    t0, t1, t2, t3 = (tubing(P3, *n) for n in (("1", "12", "123"), ("12", "123"), ("1", "123"), ("123",)))
    r1 = linear(P3, X1=1, Y1=1)
    r2, r3 = linear(P3, X2=1, Y1=-1, Y2=1), linear(P3, X3=1, Y2=-1)
    r12, r23, r123 = linear(P3, X1=1, X2=1, Y2=1), linear(P3, X2=1, X3=1, Y1=-1), linear(P3, X1=1, X2=1, X3=1)
    check("path 3: the printed action on the function of {1}, {12}, {123}",
          row_is(P3, t0, 1, {t0: {r1: 1}}) and row_is(P3, t0, 2, {t0: {r2: 1}, t1: {r12: 1, r2: -1}}) and
          row_is(P3, t0, 3, {t0: {r3: 1}, t2: {r23: 1, r3: -1}, t3: {r123: 1, r23: -1}}))

    def printed3(X1, X2, X3, Y1, Y2, a1, a2, a3):
        f = a1 * (X2 - Y1 + Y2) * inv(a2 * (X1 + Y1)) - 1
        g = a2 * (X3 - Y2) * inv(a3 * (X2 - Y1 + Y2)) - 1
        return {t0: f * g, t3: 1, t2: f, t1: g}

    check("path 3: the printed eigenvector (with mu~ on the right-hand side)", vector_is(P3, t0, printed3))
if NMAX >= 4:
    c = (2,)
    q1, q2, q3, q4 = (tubing(STAR, *n, cut=c) for n in (("1", "12", "123", "4"), ("1", "123", "4"),
                                                        ("12", "123", "4"), ("123", "4")))
    e1, e2 = linear(STAR, X1=1, Y1=1, Y2=1, Y3=1), linear(STAR, X2=1, Y1=-1)
    e3, e4 = linear(STAR, X3=1, Y2=-1), linear(STAR, X4=1, Y3=1)
    e12, e23 = linear(STAR, X1=1, X2=1, Y2=1, Y3=1), linear(STAR, X2=1, X3=1, Y1=-1, Y2=-1)
    e123 = linear(STAR, X1=1, X2=1, X3=1, Y3=1)
    check("star: the printed action on the function of tau_1",
          row_is(STAR, q1, 1, {q1: {e1: 1}}) and row_is(STAR, q1, 2, {q1: {e2: 1}, q3: {e12: 1, e2: -1}}) and
          row_is(STAR, q1, 3, {q1: {e3: 1}, q2: {e23: 1, e3: -1}, q4: {e123: 1, e23: -1}}) and
          row_is(STAR, q1, 4, {q1: {e4: 1}}))

    def printed4(X1, X2, X3, X4, Y1, Y2, Y3, a1, a2, a3, a4):
        f = a1 * (X2 - Y1) * inv(a2 * (X1 + Y1 + Y2 + Y3)) - 1
        g = a2 * (X3 - Y2) * inv(a3 * (X2 - Y1)) - 1
        return {q1: f * g, q4: 1, q2: f, q3: g}

    check("star: the printed eigenvector", vector_is(STAR, q1, printed4))
TUBES = {tuple(BUBBLE.H(T)[2:]) for T in BUBBLE.b_tubes()}
check("two-site loop: 5 b-tubes with the printed H_T; 10 functions in blocks of 3, 3, 3 and 1",
      TUBES == {(1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 0, 0), (1, 1, 2, 0), (1, 1, 0, 2)} and
      len(BUBBLE.b_tubes()) == 5 and blocks(BUBBLE) == [3, 3, 3, 1])
c = (0,)
d12, d1, d2 = tubing(BUBBLE, "12", cut=c), tubing(BUBBLE, "1", "12", cut=c), tubing(BUBBLE, "2", "12", cut=c)
g12 = linear(BUBBLE, X1=1, X2=1, Y1=2)
g1, h1 = linear(BUBBLE, X1=1, Y1=1, Y2=1), linear(BUBBLE, X1=1, Y1=1, Y2=-1)
g2, h2 = linear(BUBBLE, X2=1, Y1=1, Y2=1), linear(BUBBLE, X2=1, Y1=1, Y2=-1)
check("two-site loop: the printed 3 x 3 block, its eigenvectors and region variables",
      row_is(BUBBLE, d12, 1, {d12: {g12: 1}}) and row_is(BUBBLE, d1, 1, {d1: {g1: 1}}) and
      row_is(BUBBLE, d2, 1, {d12: {g12: 1, h1: -1}, d2: {h1: 1}}) and
      row_is(BUBBLE, d12, 2, {d12: {g12: 1}}) and row_is(BUBBLE, d1, 2, {d12: {g12: 1, h2: -1}, d1: {h2: 1}}) and
      row_is(BUBBLE, d2, 2, {d2: {g2: 1}}) and
      vector_is(BUBBLE, d1, lambda X1, X2, Y1, Y2, a1, a2: {
          d1: a1 * (X2 + Y1 - Y2) * inv(a2 * (X1 + Y1 + Y2)) - 1, d12: 1}) and
      vector_is(BUBBLE, d2, lambda X1, X2, Y1, Y2, a1, a2: {
          d2: a2 * (X1 + Y1 - Y2) * inv(a1 * (X2 + Y1 + Y2)) - 1, d12: 1}))

section("5. The integrals themselves (numerical)")
STEP = 0.02
NODES = [(math.exp(math.pi * math.sinh(k * STEP)), math.pi * math.cosh(k * STEP) * STEP) for k in range(-260, 261)]


def integral(f):
    """Integral over 0 < x < infinity with the substitution x = exp(pi sinh t)."""
    return math.fsum(f(x) * x * w for x, w in NODES)


def functions(X1, X2, Y, a1, a2):
    """The four functions of path 2.  One integral of each is done with the beta function:
    int x^(a-1) c / (x + c) dx = c^a Gamma(a) Gamma(1 - a)."""
    def beta(a):
        return math.gamma(a) * math.gamma(1 - a)

    def one(a, b, u, c):
        return beta(b) * integral(lambda x: x ** (a - 1) * u / (x + u) * (x + c) ** b)

    S = X1 + X2
    F12 = math.gamma(a1) * math.gamma(a2) * math.gamma(1 - a1 - a2) * S ** (a1 + a2)
    return [F12, one(a1, a2, X1 + Y, S), one(a2, a1, X2 + Y, S), beta(a1) * (X1 + Y) ** a1 * beta(a2) * (X2 + Y) ** a2]


def numerical_equations():
    """Derivatives by central differences against B F, in the directions X1, X2 and Y."""
    a1, a2, q = 0.3, 0.45, [1.3, 0.9, 0.4]
    F = functions(*q, a1, a2)
    X1, X2, Y = q
    h, worst = 1e-3, 0.0
    for i in range(3):
        val = []
        for k in (-2, -1, 1, 2):
            z = list(q)
            z[i] += k * h
            val.append(functions(*z, a1, a2))
        num = [(p - 8 * r + 8 * s_ - t) / (12 * h) for p, r, s_, t in zip(*val)]
        dS, dp1, dm1 = [1, 1, 0][i] / (X1 + X2), [1, 0, 1][i] / (X1 + Y), [1, 0, -1][i] / (X1 - Y)
        dp2, dm2 = [0, 1, 1][i] / (X2 + Y), [0, 1, -1][i] / (X2 - Y)
        want = [(a1 + a2) * dS * F[0],
                a1 * dp1 * F[1] + a2 * (dm2 * F[1] + (dS - dm2) * F[0]),
                a2 * dp2 * F[2] + a1 * (dm1 * F[2] + (dS - dm1) * F[0]),
                (a1 * dp1 + a2 * dp2) * F[3]]
        worst = max([worst] + [abs(x - y) / abs(F[0]) for x, y in zip(num, want)])
    return worst


check("path 2: the four integrals satisfy the equations, relative accuracy 1e-8", numerical_equations() < 1e-8)


def wavefunction():
    """psi_FRW from its definition (x_1 numerically, x_2 in closed form) and from the four functions."""
    a1, a2 = 0.3, 0.45
    X1, X2, Y = 1.3, 0.9, 0.4
    k = -math.pi / math.sin(math.pi * a2)      # int x^a [1/(x+p) - 1/(x+q)] dx = k (p^a - q^a)

    def inner(x):
        p, q = X2 + Y, x + X1 + X2
        return 2 * Y / (x + X1 + Y) * k * (p ** a2 - q ** a2) / (q - p)

    direct = integral(lambda x: x ** a1 * inner(x))
    F = functions(X1, X2, Y, a1, a2)
    return abs(direct - (F[1] + F[2] - F[0] - F[3])) < 1e-9 * abs(direct)


check("path 2: psi_FRW from its definition = F_1 + F_2 - F_12 - F_1|2", wavefunction())

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
