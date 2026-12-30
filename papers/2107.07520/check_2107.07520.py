#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2107.07520
T. Lukowski, J. Stalknecht, "The hypersimplex canonical forms and the momentum
amplituhedron-like logarithmic forms"

Run:   python check_2107.07520.py [n]
n   largest number of points: 5, 6 or 7 (default 7)

Only the standard library is needed (Python 3.8 or newer).  Identities between differential
forms are tested exactly: either in the exterior algebra, or at random points modulo the
prime 2^61-1, where a top form becomes a determinant.

Generalized triangles.  The cells of G_+(k,n) of dimension n-1 with an injective moment map
belong to planar trees.  Such a tree is dual to a dissection of an n-gon whose polygons are
white and black in turn.  Edges carry weights w_e > 0, and p_I(C) is the sum over the sets of
edges that touch every vertex once (perfect matchings) of the product of the weights.
"""
import random
import sys
import time
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, permutations
from math import comb

T0 = time.time()
passed = failed = 0
P = (1 << 61) - 1
RND = random.Random(2107)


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
    print("usage: python check_2107.07520.py [n]   with n = 5, 6 or 7")
    sys.exit(2)


NMAX = argument()


# ---------------------------------------------------------------- linear algebra
def inv(a):
    return pow(a % P, P - 2, P)


def det(M, field=None):
    """Determinant modulo P, or with ordinary numbers for field = Fr or float."""
    M = [[x if field else x % P for x in r] for r in M]
    n, d = len(M), 1
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c])) if field else next((r for r in range(c, n) if M[r][c]), c)
        if not M[p][c]:
            return 0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        top = M[c]
        d = d * top[c] if field else d * top[c] % P
        iv = 1 / top[c] if field else inv(top[c])
        for r in range(c + 1, n):
            f = M[r][c] * iv
            if f:
                row = M[r]
                M[r] = [x - f * y for x, y in zip(row, top)] if field else [(x - f * y) % P for x, y in zip(row, top)]
    return d if field else d % P


def null_vector(M, n):
    """The vector x with M x = 0 modulo P; the kernel must have dimension 1."""
    A, piv = [[x % P for x in r] for r in M], []
    for c in range(n):
        r = len(piv)
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        iv = inv(A[r][c])
        A[r] = [x * iv % P for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % P for x, y in zip(A[i], A[r])]
        piv.append(c)
    if len(piv) != n - 1:
        return None
    free = next(c for c in range(n) if c not in piv)
    x = [0] * n
    x[free] = 1
    for i, c in enumerate(piv):
        x[c] = -A[i][free] % P
    return x


# ---------------------------------------------------------------- exterior algebra
# A form is a dictionary {(g1, g2, ...): coefficient} with increasing generators.  The
# generators are dlog a_i = i and dlog b_i = 100 + i.
def wedge(f, g):
    out = {}
    for u, x in f.items():
        for v, y in g.items():
            if set(u) & set(v):
                continue
            w = u + v
            s = (-1) ** sum(w[i] > w[j] for i in range(len(w)) for j in range(i + 1, len(w)))
            key = tuple(sorted(w))
            out[key] = out.get(key, 0) + s * x * y
    return {k: v for k, v in out.items() if v}


def add(*terms):
    out = {}
    for c, f in terms:
        for k, v in f.items():
            out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}


def dlog(x, y):
    """dlog(x/y); x and y are pairs such as ("a", 3)."""
    code = lambda z: z[1] + (100 if z[0] == "b" else 0)
    return add((1, {(code(x),): 1}), (-1, {(code(y),): 1}))


def product(forms):
    out = {(): 1}
    for f in forms:
        out = wedge(out, f)
    return out


def alpha(i, J):
    return ("b" if i in J else "a", i)


def sigma_J(J, d, ref=1):
    """The simplex form, with alpha_ref in the denominators."""
    return product(dlog(alpha(j, J), alpha(ref, J)) for j in range(1, d + 1) if j != ref)


@lru_cache(None)
def sigma(l, d):
    return add(*[(1, sigma_J(J, d)) for J in combinations(range(1, d + 1), l)])


@lru_cache(None)
def tau(l, d):
    terms = []
    for j in range(1, d + 1):
        rest = [i for i in range(1, d + 1) if i != j]
        for I in combinations(rest, l):
            terms.append(((-1) ** (j + 1), product({(i + (100 if i in I else 0),): 1} for i in rest)))
    return add(*terms)


def exchange(f):
    """a_i <-> b_i"""
    return add(*[(v, product({(g - 100 if g > 100 else g + 100,): 1} for g in k)) for k, v in f.items()])


def residue(f, g):
    """omega = omega' ^ dlog(g) + ...  ->  omega'"""
    out = {}
    for k, v in f.items():
        if g in k:
            i = k.index(g)
            out[k[:i] + k[i + 1:]] = v * (-1) ** (len(k) - 1 - i)
    return out


section("1. The forms sigma and tau")
D = range(2, 7)
check("any alpha_j can be used in the denominators, at the cost of (-1)^(j+1)",
      all(sigma_J(J, d, j) == add(((-1) ** (j + 1), sigma_J(J, d))) for d in range(2, 6) for l in range(d + 1)
          for J in combinations(range(1, d + 1), l) for j in range(1, d + 1)))
check("sigma_l,d from sigma_l,d-1 and sigma_l-1,d-1, for every choice of a_j, b_j (d <= 6)",
      all(sigma(l, d) == add((1, wedge(sigma(l, d - 1), dlog(("a", d), ("a", j)))),
                             (1, wedge(sigma(l - 1, d - 1) if l else {}, dlog(("b", d), ("b", j)))))
          for d in range(3, 7) for l in range(d + 1) for j in range(1, d)))
check("residues of sigma_l,d at a_d = 0 and b_d = 0: sigma_l,d-1 and sigma_l-1,d-1",
      all(residue(sigma(l, d), d) == sigma(l, d - 1) and (l == 0 or residue(sigma(l, d), 100 + d) == sigma(l - 1, d - 1))
          for d in range(3, 7) for l in range(d + 1)))
check("sum_l (-1)^l sigma_l,d = 0", all(add(*[((-1) ** l, sigma(l, d)) for l in range(d + 1)]) == {} for d in D))
check("sum over even l of sigma_l,d = sum over odd l", all(add(*[(1, sigma(l, d)) for l in range(0, d + 1, 2)])
      == add(*[(1, sigma(l, d)) for l in range(1, d + 1, 2)]) for d in D))
check("a_j <-> b_j exchanges sigma_l,d and sigma_d-l,d", all(exchange(sigma(l, d)) == sigma(d - l, d) for d in D for l in range(d + 1)))
check("sigma_l,d = tau_l,d + tau_l-1,d, with tau_-1,d = tau_d,d = 0",
      all(sigma(l, d) == add((1, tau(l, d) if l < d else {}), (1, tau(l - 1, d) if l else {})) for d in D for l in range(d + 1)))
ok = True
for d in range(2, 6):
    for l in range(d + 1):
        for J in combinations(range(1, d + 1), l):
            count = {}
            for key in sigma_J(J, d):
                b = sum(g > 100 for g in key)
                count[b] = count.get(b, 0) + 1
            ok = ok and count == {b: c for b, c in ((l, d - l), (l - 1, l)) if c}
check("sigma_J with |J| = l has d-l terms with l factors dlog b and l terms with l-1 factors dlog b", ok)

section("2. The canonical form of the hypersimplex")


def forms_at(a, da, b, db, m):
    """tau_0, ..., tau_n-1 at a point: the values on the m = n-1 coordinate vectors.
    det [1 | dlog a + s dlog b] is their generating function."""
    n = len(a)
    ia, ib = [inv(x) for x in a], [inv(x) for x in b]
    V = []
    for s in range(n):
        value = det([[1] + [(da[i][j] * ia[i] + s * db[i][j] * ib[i]) % P for j in range(m)] for i in range(n)])
        V.append([pow(s, l, P) for l in range(n)] + [value])
    for c in range(n):
        p = next(r for r in range(c, n) if V[r][c])
        V[c], V[p] = V[p], V[c]
        iv = inv(V[c][c])
        V[c] = [x * iv % P for x in V[c]]
        for r in range(n):
            if r != c and V[r][c]:
                f = V[r][c]
                V[r] = [(x - f * y) % P for x, y in zip(V[r], V[c])]
    return [V[l][n] for l in range(n)]


def hyper_point(k, n):
    """A random point x with x_1 + ... + x_n = k, with the coordinates x_1, ..., x_n-1."""
    x = [RND.randrange(P) for _ in range(n - 1)]
    x.append((k - sum(x)) % P)
    return x, [[int(i == j) for j in range(n - 1)] for i in range(n - 1)] + [[-1] * (n - 1)]


def values(form_list, k, n):
    """Values of exterior-algebra forms with a = x, b = 1-x on the hyperplane sum x = k."""
    x, dx = hyper_point(k, n)
    L = {}
    for i in range(n):
        ia, ib = inv(x[i]), inv(1 - x[i])
        L[i + 1] = [d * ia for d in dx[i]]
        L[101 + i] = [-d * ib for d in dx[i]]
    return [sum(c * det([L[g] for g in key]) for key, c in f.items()) % P for f in form_list]


def omega(k, n):
    """The first formula of the paper, sum_{l<k} (-1)^l sigma_l,n"""
    return add(*[((-1) ** l, sigma(l, n)) for l in range(k)])


CASES = [(k, n) for n in range(3, 7) for k in range(1, n)]
check("sigma_k,n = 0 on x_1 + ... + x_n = k, and no other sigma_l,n vanishes there (n <= 6)",
      all([v == 0 for v in values([sigma(l, n) for l in range(n + 1)], k, n)] == [l == k for l in range(n + 1)] for k, n in CASES))
check("sum_{l<k} (-1)^l sigma_l,n = (-1)^(k-1) tau_k-1,n", all(omega(k, n) == add(((-1) ** (k - 1), tau(k - 1, n))) for k, n in CASES))
ok = True
for k, n in CASES:
    other = add(*[((-1) ** (n - l + 1), sigma(n - l, n)) for l in range(n - k)])
    v = values([omega(k, n), other], k, n)
    ok = ok and v[0] == v[1] != 0
check("second formula: sum_{l<n-k} (-1)^(n-l+1) sigma_n-l,n has the same value", ok)
A, B = (lambda i: ("a", i)), (lambda i: ("b", i))
printed = add((1, product(dlog(A(i), A(1)) for i in (2, 3, 4))),
              *[(-1, product(dlog(B(i) if i == j else A(i), A(1)) for i in (2, 3, 4))) for j in (2, 3, 4)],
              (-1, product(dlog(A(i), B(1)) for i in (2, 3, 4))))
mirror = add((1, product(dlog(B(i), B(1)) for i in (2, 3, 4))),
             *[(-1, product(dlog(A(i) if i == j else B(i), B(1)) for i in (2, 3, 4))) for j in (2, 3, 4)],
             (-1, product(dlog(B(i), A(1)) for i in (2, 3, 4))))
v = values([omega(2, 4), printed, mirror], 2, 4)
check("both expressions for omega_2,4 agree on x_1+x_2+x_3+x_4 = 2, up to the sign -1 (1-x_1 in the 4th term of the second)",
      printed == omega(2, 4) and v[0] == v[1] == -v[2] % P != 0)
v = values([omega(3, 4), sigma(4, 4)], 3, 4)
check("k = 1 and k = n-1: the forms are sigma_0,n and sigma_n,n up to a sign",
      all(omega(1, n) == sigma(0, n) for n in range(3, 7))
      and all(len({x, y, -y % P}) == 2 for n in range(3, 7) for x, y in [values([omega(n - 1, n), sigma(n, n)], n - 1, n)]))
check("residues: x_n = 0 gives omega_k,n-1 and x_n = 1 gives omega_k-1,n-1 (up to a sign)",
      all(residue(omega(k, n), n) == (omega(k, n - 1)) and residue(omega(k, n), 100 + n) == add((-1, omega(k - 1, n - 1) if k > 1 else {}))
          for n in range(4, 7) for k in range(1, n)))
check("x_i <-> 1-x_i exchanges omega_k,n and omega_n-k,n up to a sign",
      all(len({x, y, -y % P}) == 2 for k, n in CASES
          for x, y in [values([exchange(omega(n - k, n)), omega(k, n)], k, n)]))


def random_simplex_point(k, n):
    cut = sorted(Fr(RND.randrange(1, 10 ** 6), 10 ** 6) * k for _ in range(n - 1))
    return [b - a for a, b in zip([0] + cut, cut + [Fr(k)])]


ok = True
seen = set()
for k, n in CASES:
    for _ in range(300):
        x = random_simplex_point(k, n)
        above = sum(y > 1 for y in x)
        seen.add(above)
        ok = ok and int(above == 0) == sum((-1) ** l * comb(above, l) for l in range(k))
check("inclusion-exclusion: every point of Sigma_0 is covered with multiplicity sum_l (-1)^l #{I_l : x in Sigma_I} = 1 inside "
      "the hypersimplex, 0 outside", ok and max(seen) >= 2)

section("3. Push-forward through the moment map")


class Tile:
    """A generalized triangle: a dissection of the n-gon with alternating colours."""

    def __init__(self, n, diagonals, colour):
        polygons = [list(range(n))]
        for a, b in diagonals:
            q = next(p for p in polygons if a in p and b in p)
            polygons.remove(q)
            i, j = sorted((q.index(a), q.index(b)))
            polygons += [q[i:j + 1], q[j:] + q[:i + 1]]
        self.n, self.first = n, [p[0] for p in polygons]
        self.inner = list(diagonals)
        self.edges = list(range(n)) + self.inner        # side i joins the corners i, i+1
        self.at = []                                    # edges at every vertex of the tree
        for p in polygons:
            sides = [(p[i], p[(i + 1) % len(p)]) for i in range(len(p))]
            self.at.append([a if (a + 1) % n == b else (min(a, b), max(a, b)) for a, b in sides])
        self.black = {0: colour}
        while len(self.black) < len(polygons):
            for v in list(self.black):
                for u in range(len(polygons)):
                    if u not in self.black and any(e in self.at[u] for e in self.at[v]):
                        self.black[u] = 1 - self.black[v]
        self.k = sum(len(e) - 1 if self.black[v] else 1 for v, e in enumerate(self.at)) - len(self.inner)
        self.black_side = [next(self.black[v] for v in self.black if i in self.at[v]) for i in range(n)]
        # The probability y_e of every edge in a random matching is linear in x.  It follows
        # from sum y_e = 1 at every vertex.  Stored as [constant, coefficients of x].
        y = {i: [self.black_side[i]] + [(1 - 2 * self.black_side[i]) * (i == j) for j in range(n)] for i in range(n)}
        while len(y) < len(self.edges):
            for es in self.at:
                new = [e for e in es if e not in y]
                if len(new) == 1:
                    y[new[0]] = [int(c == 0) - sum(y[e][c] for e in es if e in y) for c in range(n + 1)]
        self.y = y

    def probabilities(self, x):
        return {e: c[0] + sum(p * q for p, q in zip(c[1:], x)) for e, c in self.y.items()}

    def contains(self, x):
        return all(0 < v < 1 for v in self.probabilities(x).values())

    def matchings(self, without=None):
        """Edge sets that touch every vertex once; the vertex `without` is not touched."""
        out = []

        def extend(v, chosen, excluded):
            if v == len(self.at):
                out.append(chosen)
                return
            es = self.at[v]
            have = [e for e in es if e in chosen]
            if v == without:
                if not have:
                    extend(v + 1, chosen, excluded | set(es))
                return
            if len(have) < 2:
                for e in have or [e for e in es if e not in excluded]:
                    extend(v + 1, chosen | {e}, excluded | (set(es) - {e}))
        extend(0, frozenset(), frozenset())
        return out

    def subset(self, M):
        return tuple(i for i in range(self.n) if (i in M) != bool(self.black_side[i]))

    def matrix(self, w, field=None):
        """C in the cell with edge weights w, from its Pluecker variables; and these."""
        p = {}
        for M in self.matchings():
            v = 1
            for e in M:
                v = v * w[e] if field else v * w[e] % P
            p[self.subset(M)] = v
        I = min(p)
        iv = 1 / p[I] if field else inv(p[I])
        C = []
        for r in range(self.k):
            row = []
            for j in range(self.n):
                J = I[:r] + (j,) + I[r + 1:]
                s = (-1) ** sum(J[a] > J[b] for a in range(self.k) for b in range(a + 1, self.k))
                row.append(s * p.get(tuple(sorted(J)), 0) * iv if len(set(J)) == self.k else int(j == I[r]))
            C.append(row if field else [x % P for x in row])
        return C, p

    def form(self, w, dw, field=None):
        """The canonical form of the cell, dlog of all weights modulo the rescalings at the
        vertices, on the coordinate vectors.  w: weights, dw: their gradients."""
        rows = []
        for e in self.edges:
            iv = 1 / w[e] if field else inv(w[e])
            rows.append([int(e in es) for es in self.at] + [d * iv for d in dw[e]])
        return det(rows, field)

    def same_cell_point(self, w, W, scale=True):
        """Are the weights equal up to rescalings at the vertices (and signs)?"""
        r = {e: W[e] * inv(w[e]) % P for e in self.edges}
        g = {}
        while len(g) < len(self.at):
            for v, es in enumerate(self.at):
                for e in es:
                    u = [u for u in range(len(self.at)) if u != v and e in self.at[u]]
                    if v not in g and (not u or u[0] in g):
                        g[v] = r[e] * (inv(g[u[0]]) if u else 1) % P
        for e in self.edges:
            q = 1
            for v, es in enumerate(self.at):
                if e in es:
                    q = q * g[v] % P
            if q not in (r[e], -r[e] % P):
                return False
        return True


def make_tiles(n):
    diagonals = [(i, j) for i in range(n) for j in range(i + 2, n) if (i, j) != (0, n - 1)]
    out = {k: [] for k in range(1, n)}

    def extend(i, chosen):
        for colour in (0, 1):
            t = Tile(n, chosen, colour)
            out[t.k].append(t)
        for j in range(i, len(diagonals)):
            a, b = diagonals[j]
            if not any(a < c < b < d or c < a < d < b for c, d in chosen):
                extend(j + 1, chosen + [(a, b)])
    extend(0, [])
    return out


def make_alcoves(n):
    """The hypersimplex is cut into unit simplices by all x_i + ... + x_j = integer.
    Returns {order of x_1, x_1+x_2, ... modulo 1: one interior point} for every k."""
    out = {k: {} for k in range(1, n)}
    for p in permutations(range(1, n)):
        z = (0,) + p + (0,)
        x = [(z[i + 1] - z[i]) % n for i in range(n)]
        out[sum(x) // n][p] = [Fr(a, n) for a in x]
    return out


TILES = {n: make_tiles(n) for n in range(3, NMAX + 1)}
ALCOVES = {n: make_alcoves(n) for n in range(3, NMAX + 1)}
MASK = {(k, n): [sum(1 << q for q, x in enumerate(ALCOVES[n][k].values()) if t.contains(x)) for t in TILES[n][k]]
        for n in TILES for k in range(1, n)}


def cell_label(C):
    """The affine permutation: f(i) = first j >= i with c_i in the span of c_i+1, ..., c_j."""
    n, k = len(C[0]), len(C)

    def rank(cols):
        rows, r = [[C[a][c % n] for c in cols] for a in range(k)], 0
        for c in range(len(cols)):
            p = next((i for i in range(r, k) if rows[i][c]), None)
            if p is not None:
                rows[r], rows[p] = rows[p], rows[r]
                iv = inv(rows[r][c])
                for i in range(r + 1, k):
                    f = rows[i][c] * iv % P
                    rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[r])]
                r += 1
        return r
    f = []
    for i in range(n):
        j = i
        while rank(range(i + 1, j + 1)) != rank(range(i, j + 1)):
            j += 1
        f.append(j + 1)
    return tuple(f)


def weights(t):
    return {e: RND.randrange(1, P) for e in t.edges}


LABEL = {}
for t in TILES[4][2]:
    LABEL[cell_label(t.matrix(weights(t))[0])] = t
VERTICES = {(3, 5, 4, 6): {(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)}, (2, 4, 5, 7): {(1, 3), (1, 4), (2, 3), (2, 4), (3, 4)},
            (4, 3, 5, 6): {(1, 2), (1, 3), (1, 4), (2, 4), (3, 4)}, (3, 4, 6, 5): {(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)}}
check("n = 4, k = 2: the four affine permutations and the vertices of their polytopes",
      {f: {tuple(i + 1 for i in I) for I in t.matrix(weights(t))[1]} for f, t in LABEL.items()} == VERTICES)
order24 = list(LABEL)
mask24 = {f: MASK[2, 4][TILES[4][2].index(t)] for f, t in LABEL.items()}
check("they give two triangulations of the octahedron, {3,5,4,6} with {2,4,5,7} and {4,3,5,6} with {3,4,6,5}",
      {frozenset(c) for c in combinations(order24, 2) if mask24[c[0]] | mask24[c[1]] == 15 and not mask24[c[0]] & mask24[c[1]]}
      == {frozenset([(3, 5, 4, 6), (2, 4, 5, 7)]), frozenset([(4, 3, 5, 6), (3, 4, 6, 5)])})


def moment_weights(t, x, dx):
    """The inverse of the moment map: weight y for outer edges and y(1-y) for inner ones."""
    w, dw = {}, {}
    for e, c in t.y.items():
        y = c[0] + sum(p * q for p, q in zip(c[1:], x))
        dy = [sum(c[1 + i] * dx[i][j] for i in range(t.n)) for j in range(t.n - 1)]
        w[e], dw[e] = (y, dy) if isinstance(e, int) else (y * (1 - y), [d * (1 - 2 * y) for d in dy])
    return w, dw


ok = True
for n in range(4, min(NMAX, 6) + 1):
    for k in range(1, n):
        for t in TILES[n][k]:
            w = weights(t)
            p = t.matrix(w)[1]
            total = inv(sum(p.values()))
            x = [sum(v for I, v in p.items() if i in I) * total % P for i in range(n)]
            ok = ok and t.same_cell_point(w, moment_weights(t, x, [[0] * (n - 1)] * n)[0])
check("the moment map is injective on every generalized triangle; its inverse is rational (n <= %d)" % min(NMAX, 6), ok)

SIGN = {}
for k, n in MASK:
    for q, t in enumerate(TILES[n][k]):
        subsets = [t.subset(M) for M in t.matchings()]
        centre = [Fr(sum(i in I for I in subsets), len(subsets)) for i in range(n)]
        dx = [[int(i == j) for j in range(n - 1)] for i in range(n - 1)] + [[-1] * (n - 1)]
        SIGN[k, n, q] = 1 if t.contains(centre) and t.form(*moment_weights(t, centre, dx), field=Fr) > 0 else -1


def tiling_sums(k, n, value):
    """Number of positroid triangulations, and the set of the sums of value[tile] over them.
    A region that is left over has the same sum for all its triangulations, or None is returned."""
    masks = MASK[k, n]
    first = [[] for _ in ALCOVES[n][k]]
    for q, m in enumerate(masks):
        for b in range(len(first)):
            if m >> b & 1:
                first[b].append(q)
    known = {0: (1, 0)}

    def solve(left):
        if left not in known:
            count, total = 0, None
            for q in first[(left & -left).bit_length() - 1]:
                if not masks[q] & ~left:
                    c, s = solve(left & ~masks[q])
                    if c:
                        if s is None or total is not None and (s + value[q]) % P != total:
                            known[left] = (count + c, None)
                            return known[left]
                        count, total = count + c, (s + value[q]) % P
            known[left] = (count, total)
        return known[left]
    return solve((1 << len(first)) - 1)


COUNT, ok = {}, True
for k, n in MASK:
    x, dx = hyper_point(k, n)
    value = [SIGN[k, n, q] * t.form(*moment_weights(t, x, dx)) % P for q, t in enumerate(TILES[n][k])]
    COUNT[k, n], total = tiling_sums(k, n, value)
    target = forms_at(x, dx, [1 - y for y in x], [[-d for d in r] for r in dx], n - 1)[k - 1]
    ok = ok and total in (target, -target % P) and total != 0
check("the push-forwards of ALL positroid triangulations sum to omega_k,n, for all k and n <= %d" % NMAX, ok)
known = {(2, 4): 2, (2, 5): 5, (2, 6): 14, (3, 6): 120, (2, 7): 42, (3, 7): 13153}
check("numbers of these triangulations: " + ", ".join("(%d,%d): %d" % (k, n, c) for (k, n), c in COUNT.items() if 1 < k <= n / 2),
      all(COUNT[k, n] == c == COUNT[n - k, n] for (k, n), c in known.items() if n <= NMAX))

section("4. Momentum amplituhedron-like forms")


def momentum(C, L, Lt):
    """lambda and lambda-tilde of the point C: lambda lies in the row spaces of C and of
    Lambda, and lambda-tilde lies in the row space of Lambda-tilde and is orthogonal to C."""
    k, n = len(C), len(C[0])
    u = null_vector([[C[a][i] for a in range(k)] + [-r[i] for r in L] for i in range(n)], n + 1)
    v = null_vector([[sum(r[i] * C[a][i] for i in range(n)) for r in Lt] for a in range(k)], k + 1)
    return ([sum(u[a] * C[a][i] for a in range(k)) % P for i in range(n)],
            [sum(v[b] * Lt[b][i] for b in range(k + 1)) % P for i in range(n)])


def momentum_weights(t, l, dl, lt, dlt):
    """Weights: lambda_i at white vertices, lambda-tilde_i at black ones, and
    sum lambda_i lambda-tilde_i over one side for the inner edges."""
    m = t.n - 1
    w = {i: lt[i] if t.black_side[i] else l[i] for i in range(t.n)}
    dw = {i: dlt[i] if t.black_side[i] else dl[i] for i in range(t.n)}
    for e in t.inner:
        w[e] = sum(l[i] * lt[i] for i in range(*e)) % P
        dw[e] = [sum(dl[i][j] * lt[i] + l[i] * dlt[i][j] for i in range(*e)) % P for j in range(m)]
    return w, dw


def random_matrix(rows, cols):
    return [[RND.randrange(P) for _ in range(cols)] for _ in range(rows)]


ok = conserved = True
for n in range(4, min(NMAX, 6) + 1):
    for k in range(1, n):
        L, Lt = random_matrix(n - k + 1, n), random_matrix(k + 1, n)
        for t in TILES[n][k]:
            w = weights(t)
            l, lt = momentum(t.matrix(w)[0], L, Lt)
            conserved = conserved and sum(a * b for a, b in zip(l, lt)) % P == 0
            zero = [[0] * (n - 1)] * n
            ok = ok and t.same_cell_point(w, momentum_weights(t, l, zero, lt, zero)[0])
check("momentum conservation: sum_i lambda_i lambda-tilde_i = 0 (n <= %d)" % min(NMAX, 6), conserved)
check("Phi can be inverted on every generalized triangle, for generic Lambda, Lambda-tilde without positivity", ok)


def momentum_point(k, n):
    """A random point (lambda, lambda-tilde) of the (n-1)-dimensional image and gradients."""
    L, Lt, m = random_matrix(n - k + 1, n), random_matrix(k + 1, n), n - 1
    c = [1] + [RND.randrange(P) for _ in range(n - k)]
    d = [1] + [RND.randrange(P) for _ in range(k - 1)]
    l = [sum(x * r[i] for x, r in zip(c, L)) % P for i in range(n)]
    dl = [[L[b][i] for b in range(1, n - k + 1)] + [0] * (k - 1) for i in range(n)]
    q = [sum(x * r[i] for x, r in zip(d, Lt)) % P for i in range(n)]
    dq = [[0] * (n - k) + [Lt[b][i] for b in range(1, k)] for i in range(n)]
    iD = inv(sum(x * y for x, y in zip(l, Lt[k])))          # the last coordinate: sum lambda lambda-tilde = 0
    s = -sum(x * y for x, y in zip(l, q)) * iD % P
    lt = [(q[i] + s * Lt[k][i]) % P for i in range(n)]
    ds = [-sum(dl[i][j] * lt[i] + l[i] * dq[i][j] for i in range(n)) * iD % P for j in range(m)]
    return l, dl, lt, [[(dq[i][j] + ds[j] * Lt[k][i]) % P for j in range(m)] for i in range(n)]


ok_sum = ok_all = True
for k, n in MASK:
    point = momentum_point(k, n)
    value = [SIGN[k, n, q] * t.form(*momentum_weights(t, *point)) % P for q, t in enumerate(TILES[n][k])]
    count, total = tiling_sums(k, n, value)
    tt = forms_at(*point, n - 1)
    target = sum(tt[:k]) % P
    ok_sum = ok_sum and total in (target, -target % P) and total != 0
    ok_all = ok_all and sum(tt) % P == 0
check("the push-forwards of ALL positroid triangulations of the hypersimplex sum to sum_{l<k} tau_l,n, for all k and n <= %d;" % NMAX
      + " their orientations are those of the hypersimplex", ok_sum)
check("momentum conservation makes the sums of sigma_l,n over even l and over odd l vanish", ok_all)


def omega_bar(k, n):
    return add(*[(1, sigma(l, n)) for l in range(1 - k % 2, k, 2)])


check("the sums over even l (k odd) or odd l (k even) of sigma_l,n are equal to sum_{l<k} tau_l,n (n <= 6)",
      all(omega_bar(k, n) == add(*[(1, tau(l, n)) for l in range(k)]) for k, n in CASES))
check("residues of omega-bar_n,k: omega-bar_n-1,k at lambda_n = 0, omega-bar_n-1,k-1 at lambda-tilde_n = 0",
      all(residue(omega_bar(k, n), n) == omega_bar(k, n - 1) and residue(omega_bar(k, n), 100 + n) == (omega_bar(k - 1, n - 1) if k > 1 else {})
          for n in range(4, 7) for k in range(1, n - 1)))
ok = True
for k, n in CASES:
    l, dl, lt, dlt = momentum_point(k, n)
    x = forms_at(l, dl, lt, dlt, n - 1)
    y = forms_at(lt, dlt, l, dl, n - 1)
    ok = ok and (sum(x[:k]) + sum(y[:n - k])) % P == 0 != sum(x[:k]) % P
check("lambda <-> lambda-tilde exchanges omega-bar_n,k and omega-bar_n,n-k up to a sign, using momentum conservation", ok)

section("5. Geometry")


@lru_cache(None)
def signed_minors(L):
    """For every k-subset J and i in J the minor of Lambda on (complement of J, i)."""
    n = len(L[0])
    k = n + 1 - len(L)
    return [(J, [(i, (-1) ** sum(J) * det([[r[j] for j in range(n) if j not in J] + [r[i]] for r in L], float)) for i in J])
            for J in combinations(range(n), k)]


def real_image(C, L, Lt):
    """lambda_i = <Y i>, lambda-tilde_i = [Y i] for a real C.  Here det(C-perp . Lambda, Lambda_i)
    is replaced by the equal sum over the minors of C and of Lambda."""
    k, n = len(C), len(C[0])
    lam = [0.0] * n             # C-perp has the minor (-1)^(sum J) p_J(C) on the complement of J
    for J, terms in signed_minors(tuple(map(tuple, L))):
        p = det([[C[a][j] for j in J] for a in range(k)], float)
        for i, x in terms:
            lam[i] += p * x
    Y = [[sum(C[a][j] * r[j] for j in range(n)) for r in Lt] for a in range(k)]
    return lam, [det(Y + [[r[i] for r in Lt]], float) for i in range(n)]


def real_weights(t):
    return {e: 10 ** RND.uniform(-1, 1) for e in t.edges}


SAMPLES = {f: [t.matrix(real_weights(t), float)[0] for _ in range(300)] for f, t in LABEL.items()}


def signs_of(f, pair, L, Lt):
    """Signs of lambda_i lt_i + lambda_j lt_j on the cell f."""
    out = set()
    for C in SAMPLES[f]:
        l, lt = real_image(C, L, Lt)
        s = sum(l[i - 1] * lt[i - 1] for i in pair)
        if abs(s) > 1e-9 * max(abs(l[i - 1] * lt[i - 1]) for i in pair):
            out.add(s > 0)
    return out


def matrix_with_signs(signs):
    """A random 3 x 4 matrix whose minors <123>, <124>, <134>, <234> have the given signs."""
    while True:
        M = [[RND.uniform(-1, 1) for _ in range(4)] for _ in range(3)]
        values_ = [det([[r[j] for j in J] for r in M], float) for J in combinations(range(4), 3)]
        if all(v * s > 0.01 for v, s in zip(values_, signs)):
            return M


# Lambda positive; Lambda-tilde twisted positive: the minors have alternating signs
ORIGINAL = ((1, 1, 1, 1), (1, -1, 1, -1))
MODIFIED = ((1, 1, -1, 1), (1, 1, 1, -1))       # the example of the paper: (<...>, [...])
P1, P2, P3, P4 = (3, 4, 6, 5), (4, 3, 5, 6), (2, 4, 5, 7), (3, 5, 4, 6)


def separated(pair, f, g, data):
    a, b = signs_of(f, pair, *data), signs_of(g, pair, *data)
    return len(a) == len(b) == 1 and a != b


ok = True
for _ in range(3):
    data = [matrix_with_signs(s) for s in ORIGINAL]
    ok = ok and not separated((2, 3), P1, P2, data) and not separated((1, 2), P3, P4, data)
    data = [matrix_with_signs(s) for s in ORIGINAL[:1] * 2]
    ok = ok and not separated((2, 3), P1, P2, data) and not separated((1, 2), P3, P4, data)
check("n = 4, k = 2: with the original positivity conditions no pair of cells lies on two sides of the common boundary", ok)
ok = True
for _ in range(3):
    data = [matrix_with_signs(s) for s in MODIFIED]
    ok = ok and separated((2, 3), P1, P2, data) and not separated((1, 2), P3, P4, data)
check("with the signs of the example, {3,4,6,5} and {4,3,5,6} lie on two sides of lambda_2 lt_2 + lambda_3 lt_3 = 0, "
      "but the other two cells are not separated", ok)


def proportional(a, b):
    """a = c b with c > 0"""
    i = max(range(len(b)), key=lambda i: abs(b[i]))
    c = a[i] / b[i]
    return c > 0 and all(abs(x - c * y) < 1e-6 * abs(a[i]) for x, y in zip(a, b))


def covers(t, l, lt, data):
    """Is (lambda, lambda-tilde) in the image of the cell?  The inverse of Phi gives the
    weights up to signs and rescalings, so it is enough to test their absolute values."""
    w = {i: abs(lt[i] if t.black_side[i] else l[i]) for i in range(t.n)}
    for e in t.inner:
        w[e] = abs(sum(l[i] * lt[i] for i in range(*e)))
    a, b = real_image(t.matrix(w, float)[0], *data)
    return proportional(a, l) and proportional(b, lt)


def positive_matrix(k, n):
    """A random point of the top cell: rows (x^0, ..., x^(k-1)) on increasing x, columns
    rescaled, and random positive combinations of neighbouring columns."""
    x = sorted(RND.uniform(-1.5, 1.5) for _ in range(n))
    C = [[y ** a for y in x] for a in range(k)]
    for j in RND.sample(range(n - 1), RND.randrange(n)):
        c = 10 ** RND.uniform(-1, 1)
        for row in C:
            row[j] += c * row[j + 1]
    scale = [10 ** RND.uniform(-1.5, 1.5) for _ in range(n)]
    return [[a * b for a, b in zip(row, scale)] for row in C]


def cover_counts(tiles, k, n, data, number):
    out = {}
    for _ in range(number):
        l, lt = real_image(positive_matrix(k, n), *data)
        c = sum(covers(t, l, lt, data) for t in tiles)
        out[c] = out.get(c, 0) + 1
    return out


data, tally = [matrix_with_signs(s) for s in MODIFIED], {}
for _ in range(1500):
    image = real_image(positive_matrix(2, 4), *data)
    key = tuple(sum(covers(LABEL[f], *image, data) for f in pair) for pair in ((P1, P2), (P3, P4)))
    tally[key] = tally.get(key, 0) + 1
check("with these signs no point of the image of G_+(2,4) lies in both of the first two cells, but the other two overlap",
      all(a < 2 for a, b in tally) and any(b == 2 for a, b in tally))
check("the first two cells cover the image except for the points that the other two cover twice (%d of 1500)" % tally.get((0, 2), 0),
      set(tally) == {(1, 1), (0, 2)})

sign = lambda x: (x > 0) - (x < 0)


class Signs:
    """Linear conditions modulo 2 on the signs of the minors.  Bit 0 is the constant."""

    def __init__(self, pivots=()):
        self.pivots = dict(pivots)

    def add(self, v):
        while v > 1:
            h = v.bit_length() - 1
            if h not in self.pivots:
                self.pivots[h] = v
                return True
            v ^= self.pivots[h]
        return v == 0


def neighbours(p, n):
    """Neighbouring unit simplices, with the wall x_i+1 + ... + x_j = integer between them."""
    order = [0] * n
    for i, q in enumerate((0,) + p):
        order[q] = i
    for a in range(n):
        i, j = order[a], order[(a + 1) % n]
        if (i - j) % n not in (1, n - 1):
            o = order[:]
            o[a], o[(a + 1) % n] = j, i
            o = o[o.index(0):] + o[:o.index(0)]
            q = [0] * n
            for place, c in enumerate(o):
                q[c] = place
            yield tuple(q[1:]), (min(i, j), max(i, j))


def sign_conditions(k, n):
    """In the image of a cell the inner weight is  P_e = (positive) * g_v * g_u, where g_v is a
    sum over the matchings without the vertex v.  Its coefficients are minors of Lambda (white
    v) or Lambda-tilde (black v).  P_e has a definite sign if g_v and g_u have.  Returns for
    each tile the conditions, and the sign of every P_e in terms of the signs of minors."""
    names = {}
    bit = lambda kind, I: 1 << names.setdefault((kind, I), len(names) + 1)
    L = [[RND.uniform(-1, 1) for _ in range(n)] for _ in range(n - k + 1)]
    Lt = [[RND.uniform(-1, 1) for _ in range(n)] for _ in range(k + 1)]
    minor = {}
    for I in combinations(range(n), k - 1):
        J = [j for j in range(n) if j not in I]
        minor["w", I] = det([[r[j] for j in J] for r in L], float) * (-1) ** sum(I)
    for I in combinations(range(n), k + 1):
        minor["b", I] = det([[r[j] for j in I] for r in Lt], float)
    out = []
    for t in TILES[n][k]:
        conditions, g_sign, sums = [], [], []
        for v in range(len(t.at)):
            kind = "b" if t.black[v] else "w"
            terms = []
            for M in t.matchings(without=v):
                I = t.subset(M)
                terms.append((M, (kind, I), sum(a < t.first[v] for a in I) % 2))
            sums.append(terms)
            first = bit(*terms[0][1]) ^ terms[0][2]
            conditions += [bit(*key) ^ s ^ first for _, key, s in terms[1:]]
            g_sign.append(first)
        found = []                      # the overall sign of every P_e, from random points
        for _ in range(2):
            w = real_weights(t)
            l, lt = real_image(t.matrix(w, float)[0], L, Lt)
            g = []
            for terms in sums:
                total = 0.0
                for M, key, s in terms:
                    x = (-1) ** s * minor[key]
                    for e in M:
                        x *= w[e]
                    total += x
                g.append(total)
            found.append([sign(sum(l[i] * lt[i] for i in range(*e)))
                          * sign(g[u] * g[v]) for e in t.inner
                          for u, v in [[v for v in range(len(t.at)) if e in t.at[v]]]])
        assert found[0] == found[1]
        inner = {}
        for e, s in zip(t.inner, found[0]):
            u, v = [v for v in range(len(t.at)) if e in t.at[v]]
            inner[e] = g_sign[u] ^ g_sign[v] ^ (s < 0)
        out.append((conditions, inner))
    return out, names


def separable(k, n):
    """Triangulations of the hypersimplex for which signs of the minors exist such that any
    two cells with a common facet lie on two sides of it."""
    alcoves, masks = ALCOVES[n][k], MASK[k, n]
    number = {p: q for q, p in enumerate(alcoves)}
    walls = {}
    for p in alcoves:
        for q, wall in neighbours(p, n):
            walls.setdefault(wall, []).append((number[p], number[q]))
    data, names = sign_conditions(k, n)

    @lru_cache(None)
    def opposite(i, j):
        for e in data[i][1]:
            if e in data[j][1] and any(masks[i] >> x & 1 and masks[j] >> y & 1 for x, y in walls.get(e, ())):
                return data[i][1][e] ^ data[j][1][e] ^ 1
        return None
    good = []

    def extend(left, chosen, conditions):
        if not left:
            good.append((chosen, conditions))
            return
        for i, m in enumerate(masks):
            if m & left & -left and not m & ~left:
                new = Signs(conditions.pivots)
                if all(new.add(v) for v in data[i][0]) and all(
                        new.add(v) for v in (opposite(i, j) for j in chosen) if v is not None):
                    extend(left & ~m, chosen + (i,), new)
    extend((1 << len(alcoves)) - 1, (), Signs())
    return good, names


GOOD = {(k, n): separable(k, n) for k, n in MASK if 1 < k < n - 1}
numbers = {c: len(g[0]) for c, g in GOOD.items()}
both = Signs(GOOD[2, 4][0][0][1].pivots)
check("n = 4: suitable signs of the minors exist for each of the two triangulations, but not for both at once",
      numbers[2, 4] == 2 and not all([both.add(v) for v in GOOD[2, 4][0][1][1].pivots.values()]))
check("k = 2, n > 4: suitable signs exist for exactly n triangulations; the same for k = n-2 (n <= %d)" % NMAX,
      all(numbers[k, n] == n for k, n in numbers if n > 4 and k in (2, n - 2)))
if NMAX > 5:
    check("k = 3, n = 6: suitable signs exist, for %d of the 120 triangulations" % numbers[3, 6], 0 < numbers[3, 6] < 120)
if NMAX > 6:
    check("n = 7 and k = 3, 4: they do not exist for any of the 13153 triangulations", numbers[3, 7] == numbers[4, 7] == 0)
t = LABEL[P1]
sets = [{tuple(i + 1 for i in (I if t.black[v] else [j for j in range(4) if j not in I]))
         for I in (t.subset(M) for M in t.matchings(without=v))} for v in range(2)]
t = LABEL[P2]
sets2 = [{tuple(i + 1 for i in (I if t.black[v] else [j for j in range(4) if j not in I]))
          for I in (t.subset(M) for M in t.matchings(without=v))} for v in range(2)]
printed = [[{(1, 3, 4), (1, 2, 4)}, {(1, 2, 3), (2, 3, 4)}], [{(2, 3, 4), (1, 2, 3)}, {(1, 2, 4), (1, 3, 4)}]]
check("lambda_2 lt_2 + lambda_3 lt_3 is a product of two factors with the printed minors, for both cells",
      [sets if not LABEL[P1].black[0] else sets[::-1], sets2 if not LABEL[P2].black[0] else sets2[::-1]] == printed)


def matrices_for(k, n, conditions, names):
    """Random real Lambda, Lambda-tilde whose minors satisfy the sign conditions."""
    def fits(kind, M, size):
        value = {}
        for (kd, I), b in names.items():
            if kd == kind:
                J = I if kind == "b" else [j for j in range(n) if j not in I]
                value[b] = det([[r[j] for j in J] for r in M], float) * (1 if kind == "b" else (-1) ** sum(I)) < 0
        for v in conditions.pivots.values():
            bits = [b for b in range(1, v.bit_length()) if v >> b & 1]
            if all(b in value for b in bits) and sum(value[b] for b in bits) % 2 != v & 1:
                return False
        return True
    out = []
    for kind, size in (("w", n - k + 1), ("b", k + 1)):
        for _ in range(20000):
            M = [[RND.uniform(-1, 1) for _ in range(n)] for _ in range(size)]
            if fits(kind, M, size):
                out.append(M)
                break
        else:
            return None
    return out


def disjoint_images(chosen, conditions):
    """Search for matrices with the right signs for which no sampled point is covered twice."""
    for _ in range(40):
        data = matrices_for(2, 5, conditions, GOOD[2, 5][1])
        if data and max(cover_counts([TILES[5][2][i] for i in chosen], 2, 5, data, 200)) == 1:
            return True
    return False


check("k = 2, n = 5: for each of the five triangulations there are matrices for which the images of the cells do not overlap",
      all(disjoint_images(*g) for g in GOOD[2, 5][0]))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
