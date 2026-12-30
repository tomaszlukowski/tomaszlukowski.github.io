#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2010.15858
D. Damgaard, L. Ferro, T. Lukowski, R. Moerman, "Momentum Amplituhedron meets Kinematic
Associahedron"

Run:   python check_2010.15858.py [points]
points   number of random kinematic points for each identity, 1 to 20 (default 3)

Only the standard library is needed (Python 3.8 or newer).  All identities are tested at
random points with exact arithmetic modulo the prime 2^61-1.  Differential forms are
evaluated on random tangent vectors, so that they become determinants of numbers.
"""
import random
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from itertools import combinations, permutations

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
        return 3
    if len(sys.argv) == 2 and sys.argv[1].isdigit() and 1 <= int(sys.argv[1]) <= 20:
        return int(sys.argv[1])
    print("usage: python check_2010.15858.py [points]   with points = 1,...,20")
    sys.exit(2)


POINTS = argument()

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


def sqrt(x):
    """A square root modulo P, or None."""
    r = pow(x, (P + 1) // 4, P)
    return r if r * r % P == x % P else None


def solve(M, b):
    """One solution x of M.x = b, or None."""
    n = len(M[0])
    R, piv = reduce_rows([list(r) + [c] for r, c in zip(M, b)])
    if n in piv:
        return None
    x = [0] * n
    for r, p in zip(R, piv):
        x[p] = r[n]
    return x


class D:
    """A number modulo P with its derivatives along the chosen tangent vectors."""
    def __init__(self, v, d):
        self.v, self.d = v % P, d

    def __add__(self, o):
        o = lift(o, self)
        return D(self.v + o.v, [(a + b) % P for a, b in zip(self.d, o.d)])
    __radd__ = __add__

    def __neg__(self):
        return D(-self.v, [-a % P for a in self.d])

    def __sub__(self, o):
        return self + -lift(o, self)

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, o):
        o = lift(o, self)
        return D(self.v * o.v, [(a * o.v + b * self.v) % P for a, b in zip(self.d, o.d)])
    __rmul__ = __mul__

    def inv(self):
        i = pow(self.v, -1, P)
        return D(i, [-a * i * i % P for a in self.d])

    def __truediv__(self, o):
        return self * lift(o, self).inv()

    def __rtruediv__(self, o):
        return self.inv() * o

    def __pow__(self, e):
        out = lift(1, self)
        for _ in range(abs(e)):
            out = out * self
        return out if e >= 0 else out.inv()

    def log(self):
        i = pow(self.v, -1, P)
        return [a * i % P for a in self.d]

    def root(self, sign=1):
        r = sqrt(self.v)
        if r is None:
            return None
        r = r * sign % P
        i = pow(2 * r, -1, P)
        return D(r, [a * i % P for a in self.d])

    def __eq__(self, o):
        o = lift(o, self)
        return self.v == o.v and self.d == o.d


def lift(x, like):
    return x if isinstance(x, D) else D(x, [0] * len(like.d))


def wedge(functions, start=0):
    """dlog f_1 ^ ... ^ dlog f_m on the tangent vectors number start, start+1, ..."""
    m = len(functions)
    return det([f.log()[start:start + m] for f in functions])


# ---------------------------------------------------------------- kinematics

def bracket(z, i, j):
    """<ij> or [ij] for particles numbered from 1."""
    return z[i - 1][0] * z[j - 1][1] - z[i - 1][1] * z[j - 1][0]


def random_spinors(n):
    lam = random_matrix(n, 2)
    K = kernel(tr(lam), n)
    return lam, tr(mul(random_matrix(2, n - 2), K))


def tangent(lam, lt):
    """A random tangent vector of the surface of momentum conservation."""
    n = len(lam)
    dl = random_matrix(n, 2)
    rhs = mul(tr(dl), lt)
    dlt = []
    for a in range(2):
        x = solve(tr(lam), [-rhs[b][a] for b in range(2)])
        y = mul(random_matrix(1, n - 2), kernel(tr(lam), n))[0]
        dlt.append([(p + q) % P for p, q in zip(x, y)])
    return dl, tr(dlt)


def scaling(lam, lt, a):
    """Tangent vector of t_a -> (1+e) t_a: lambda_a -> t_a lambda_a, lt_a -> lt_a/t_a."""
    n = len(lam)
    return ([[x if i == a - 1 else 0 for x in lam[i]] for i in range(n)],
            [[-x if i == a - 1 else 0 for x in lt[i]] for i in range(n)])


def with_tangents(lam, lt, vectors):
    n = len(lam)
    return ([[D(lam[i][a], [v[0][i][a] % P for v in vectors]) for a in range(2)] for i in range(n)],
            [[D(lt[i][a], [v[1][i][a] % P for v in vectors]) for a in range(2)] for i in range(n)])


def on_shell(n):
    """A random point with the derivatives along t_1,...,t_n and n-3 random directions."""
    lam, lt = random_spinors(n)
    return with_tangents(lam, lt, [scaling(lam, lt, a) for a in range(1, n + 1)] +
                         [tangent(lam, lt) for _ in range(n - 3)])


def cyc(i, n):
    return (i - 1) % n + 1


def planar(lam, lt):
    """X_{i,j} = s_{i,...,j-1} for the diagonals i < j of the n-gon."""
    n = len(lam)
    s = {(i, j): bracket(lam, i, j) * bracket(lt, i, j) for i, j in combinations(range(1, n + 1), 2)}
    return {(i, j): sum((s[p] for p in combinations(range(i, j), 2)), D(0, [0] * len(lam[0][0].d)))
            for i, j in combinations(range(1, n + 1), 2) if 2 <= j - i <= n - 2}


def R(z, i, j, k, l):
    return bracket(z, i, j) * bracket(z, k, l) / (bracket(z, i, l) * bracket(z, j, k))


section("1. Kinematic spaces")


def dimensions(n):
    """Dimensions of the spaces O_n, L_n, G_n."""
    lam, lt = random_spinors(n)
    vectors = [tangent(lam, lt) for _ in range(4 * n)]
    sl2 = []
    for a, b in ((0, 0), (0, 1), (1, 0)):
        for q in range(2):
            z = (lam, lt)[q]
            dz = [[0, 0] for _ in range(n)]
            for i in range(n):
                dz[i][a] = z[i][b]
                if a == b:
                    dz[i][1] = -z[i][1]
            sl2.append((dz, [[0, 0]] * n) if q == 0 else ([[0, 0]] * n, dz))
    flat = [sum(v[0], []) + sum(map(list, v[1]), []) for v in vectors + sl2 + [scaling(lam, lt, a) for a in range(1, n + 1)]]
    total, r1, r2 = rank(flat), rank(flat[4 * n:4 * n + 6]), rank(flat[4 * n:])
    X = planar(*with_tangents(lam, lt, vectors))
    return total - r1, total - r2, rank([x.d for x in X.values()]), len(X)


check("dim O_n = 4n-10, dim L_n = dim G_n = 3n-10 and dim K_n = n(n-3)/2 for n = 5,...,9",
      all(dimensions(n) == (4 * n - 10, 3 * n - 10, 3 * n - 10, n * (n - 3) // 2) for n in range(5, 10)))
check("n = 4: two Mandelstam variables, and all four <i i+1>,... give one cross-ratio",
      dimensions(4)[2:] == (2, 2))

ok = True
for _ in range(POINTS):
    a = [RND.randrange(P) for _ in range(5)]
    z = [[0, -1], [1, 0]]
    y, t = 1, 1
    for q in range(6):
        z.append([1, y])
        t = t * (a[q] if q < 5 else 0) % P
        y = (y + t) % P
    ok = ok and all(bracket(z, 1, i + 1) * bracket(z, i + 2, i + 3) % P ==
                    a[i - 1] * bracket(z, 1, i + 3) * bracket(z, i + 1, i + 2) % P for i in range(1, 6))
check("Fock-Goncharov matrix lambda: a_i = R_{1,i+1,i+2,i+3} (n = 8)", ok)


def variables(m):
    """m independent variables with their derivatives."""
    return [D(RND.randrange(1, P), [int(i == j) for j in range(m)]) for i in range(m)]


def conserved(lam, lt):
    zero = [0] * len(lam[0][0].d)
    return all(sum((lam[i][a] * lt[i][b] for i in range(len(lam))), D(0, zero)) == 0 for a in range(2) for b in range(2))


def four_point():
    t1, t2, t3, t4, a1, a2 = variables(6)
    o = D(0, [0] * 6)
    lam = [[o, -t1], [t2, o], [t3, t3], [t4, t4 * (1 + a1)]]
    lt = [[a2 / t1, (1 + a1) / t1], [-a2 / t2, -1 / t2], [a2 / t3, o], [o, 1 / t4]]
    X = planar(lam, lt)
    return conserved(lam, lt) and X[1, 3] == a1 * a2 and X[2, 4] == a2


check("n = 4: the printed lambda and lambda-tilde conserve momentum; s_12 = a_1 a_2, s_23 = a_2", four_point())


def five_point_matrices(R1, R2, B1, B2, s12, t):
    """The printed parametrization with R_1234, R_1345, Rbar_1234, Rbar_1345, s_12."""
    o = lift(0, R1)
    lam = [[o, -t[0]], [t[1], o], [t[2], t[2]], [t[3], t[3] * (1 + R1)], [t[4], t[4] * (1 + R1 + R1 * R2)]]
    d1 = R1 * B1 * ((R1 + 1) * B2 - R2 * (-R1 * B2 + B1 * (B2 + 1) + 1))
    d2 = R1 * B1 * (R2 - B2)
    n3 = R1 * (R2 * (B1 + 1) - B1 * B2) - B1 * B2
    lt = [[1 / t[0], o], [o, s12 / t[1]],
          [n3 / d1 / t[2], -s12 * n3 / d2 / t[2]],
          [(B1 + 1) * (B1 * (B2 + 1) - R1 * (R2 + 1)) / d1 / t[3], s12 * (R1 * (R2 + 1) - B1 * (B2 + 1)) / d2 / t[3]],
          [(B1 * (B2 + 1) + 1) * (R1 - B1) / d1 / t[4], s12 * (B1 - R1) / d2 / t[4]]]
    return lam, lt


ok = [True, True, True]
for _ in range(POINTS):
    v = variables(10)
    lam, lt = five_point_matrices(*v[:5], v[5:])
    ok[0] = ok[0] and conserved(lam, lt)
    ok[1] = ok[1] and R(lam, 1, 2, 3, 4) == v[0] and R(lam, 1, 3, 4, 5) == v[1] and planar(lam, lt)[1, 3] == v[4]
    ok[2] = ok[2] and R(lt, 1, 2, 3, 4) == v[2] and R(lt, 1, 3, 4, 5) == v[3]
check("n = 5: the printed matrices of App. A conserve momentum and have the stated cross-ratios and s_12", all(ok))


def inverse5(s12, s23, s34, s45, s51, sign):
    delta = (s23 * s34 + s12 * (s23 - s51) + s45 * (s51 - s34)) ** 2 - 4 * s12 * s23 * s34 * (s23 - s45 - s51)
    r = delta.root(sign)
    if r is None:
        return None
    a = s12 * s23 + s34 * s23 - s34 * s45 - s12 * s51 + s45 * s51
    b = s12 * s23 - s34 * s23 + s34 * s45 - s12 * s51 + s45 * s51
    e, f = 2 * s23 * (s23 - s45 - s51), 2 * s34 * s51
    return (a + r) / e, (b - r) / f, (a - r) / e, (b + r) / f


def mandelstams(lam, lt):
    """s_{i,i+1,...} by name, e.g. s['123']."""
    n, X = len(lam), planar(lam, lt)
    out = {"".join(str(cyc(q, n)) for q in range(i, j)): x for (i, j), x in X.items()}
    for (i, j), x in X.items():
        out["".join(str(cyc(q, n)) for q in range(j, i + n))] = x
    return out


ok = True
for _ in range(POINTS):
    lam, lt = on_shell(5)
    m = mandelstams(lam, lt)
    s = [m[q] for q in ("12", "23", "34", "45", "51")]
    here = (R(lam, 1, 2, 3, 4), R(lam, 1, 3, 4, 5), R(lt, 1, 2, 3, 4), R(lt, 1, 3, 4, 5))
    two = [inverse5(*s, q) for q in (1, -1)]
    ok = ok and None not in two and here in two and two[0] == two[1][2:] + two[1][:2] and two[0] != two[1]
check("n = 5: the two inverses of p_5; the sign of the square root exchanges R and Rbar", ok)

section("2. Canonical forms of the associahedron")


def triangulations(n):
    """All triangulations as ordered lists of diagonals with a sign: a flip replaces one
    diagonal in its place and changes the sign."""
    first = tuple((1, j) for j in range(3, n))
    found, todo = {frozenset(first): (first, 1)}, [first]

    def crossing(p, q):
        return p[0] < q[0] < p[1] < q[1] or q[0] < p[0] < q[1] < p[1]
    diagonals = [(i, j) for i, j in combinations(range(1, n + 1), 2) if 2 <= j - i <= n - 2]
    consistent = True
    while todo:
        T = todo.pop()
        sign = found[frozenset(T)][1]
        for q in range(len(T)):
            rest = T[:q] + T[q + 1:]
            for d in diagonals:
                if d != T[q] and d not in rest and not any(crossing(d, e) for e in rest):
                    new = T[:q] + (d,) + T[q + 1:]
                    key = frozenset(new)
                    if key not in found:
                        found[key] = (new, -sign)
                        todo.append(new)
                    else:
                        old, s = found[key]
                        order = [old.index(x) for x in new]
                        parity = (-1) ** sum(order[a] > order[b] for a, b in combinations(range(len(order)), 2))
                        consistent = consistent and s * parity == -sign
    return list(found.values()), consistent


TRI = {n: triangulations(n) for n in range(4, 9)}


def catalan(n):
    return 1 if n == 0 else catalan(n - 1) * 2 * (2 * n - 1) // (n + 1)


def assoc_form(X, start, n):
    """The canonical form of the associahedron on n-3 tangent vectors."""
    return sum(s * wedge([X[d] for d in T], start) for T, s in TRI[n][0]) % P


check("C_{n-2} vertices, with signs consistent under all flips (n = 4,...,8)",
      all(len(TRI[n][0]) == catalan(n - 2) and TRI[n][1] for n in TRI))


def random_X(n):
    return {d: D(RND.randrange(1, P), [RND.randrange(P) for _ in range(n - 3)])
            for d in [(i, j) for i, j in combinations(range(1, n + 1), 2) if 2 <= j - i <= n - 2]}


def projective(n):
    X = random_X(n)
    v = assoc_form(X, 0, n)
    f = D(RND.randrange(1, P), [RND.randrange(P) for _ in range(n - 3)])
    return assoc_form({d: x * f for d, x in X.items()}, 0, n) == v


check("the form is projective: invariant under X -> f(X) X (n = 4,...,7)", all(projective(n) for n in range(4, 8)))


def printed_assoc(X, n, last=-1):
    if n == 4:
        return wedge([X[1, 3] / X[2, 4]])
    if n == 5:
        return (wedge([X[1, 3] / X[2, 4], X[1, 3] / X[1, 4]]) + wedge([X[1, 3] / X[2, 5], X[3, 5] / X[2, 4]])) % P
    return (wedge([X[2, 4] / X[1, 3], X[1, 4] / X[4, 6], X[1, 5] / X[4, 6]])
            + wedge([X[2, 6] / X[1, 3], X[3, 6] / X[1, 3], X[4, 6] / X[3, 5]])
            - wedge([X[2, 6] / X[1, 5], X[2, 5] / X[3, 5], X[2, 4] / X[3, 5]])
            + last * wedge([X[2, 4] / X[1, 3], X[4, 6] / X[3, 5], X[2, 6] / X[1, 5]])) % P


def relative_sign(n, last=-1):
    signs = set()
    for _ in range(POINTS):
        X = random_X(n)
        a, b = printed_assoc(X, n, last), assoc_form(X, 0, n)
        signs.add(1 if a == b else -1 if (a + b) % P == 0 else 0)
    return signs.pop() if len(signs) == 1 else 0


SIGN = {n: relative_sign(n) for n in (4, 5, 6)}
check("the printed forms for n = 4 and 5 agree with the sum over triangulations, up to an overall sign",
      SIGN[4] and SIGN[5])
check("the same for n = 6 if the last of the four terms has a minus sign (it is printed with a plus)",
      SIGN[6] and relative_sign(6, 1) == 0)


def amplitude(n):
    """On H_n (all c_{ij} fixed) the form is the bi-adjoint amplitude times d^{n-3}X."""
    X = random_X(n)
    get = lambda i, j: X.get((min(i, j), max(i, j)))
    free = [(i, n) for i in range(2, n - 1)]
    # derivatives with respect to X_{i,n}: solve dc_{ij} = 0
    names = list(X)
    rows, rhs = [], []
    for i, j in combinations(range(1, n), 2):
        if j - i >= 2:
            row = [0] * len(names)
            for sign, a, b in ((1, i, j), (1, i + 1, j + 1), (-1, i, j + 1), (-1, i + 1, j)):
                d = (min(a, b), max(a, b))
                if d in X:
                    row[names.index(d)] += sign
            rows.append(row)
    grads = []
    for v in range(n - 3):
        M = rows + [[int(names[c] == f) for c in range(len(names))] for f in free]
        grads.append(solve(M, [0] * len(rows) + [int(w == v) for w in range(n - 3)]))
    Y = {d: D(x.v, [g[c] for g in grads]) for c, (d, x) in enumerate(X.items())}
    m = 0
    for T, _ in TRI[n][0]:
        p = 1
        for d in T:
            p = p * Y[d].v % P
        m += pow(p, -1, P)
    v = assoc_form(Y, 0, n)
    return v == m % P or (v + m) % P == 0


check("on H_n it is the sum over planar cubic graphs times d^{n-3}X (n = 4,...,8)", all(amplitude(n) for n in range(4, 9)))

section("3. Momentum amplituhedron forms and their reduction")


def omega_42(z):
    b = lambda i, j: bracket(z, i, j)
    return [b(1, 2) / b(1, 3), b(2, 3) / b(1, 3), b(3, 4) / b(1, 3), b(1, 4) / b(1, 3)]


def omega_n2(z, n):
    """The printed forms of the MHV sector: the variables in the printed order."""
    b = lambda i, j: bracket(z, i, j)
    if n == 4:
        return omega_42(z)
    if n == 5:
        pairs = [(1, 3, 1, 4), (3, 4, 1, 4), (4, 5, 1, 4), (5, 1, 1, 4), (1, 2, 1, 3), (2, 3, 1, 3)]
    else:
        pairs = [(1, 4, 1, 5), (4, 5, 1, 5), (5, 6, 1, 5), (6, 1, 1, 5), (1, 3, 1, 4), (3, 4, 1, 4), (1, 2, 1, 3), (2, 3, 1, 3)]
    return [b(i, j) / b(k, l) for i, j, k, l in pairs]


def reduce_form(functions, n):
    """omega from f*Omega = mu_n ^ omega + (lower degree in dt): Omega on the vectors
    t_2,...,t_n and on the n-3 others, divided by mu_n(t_2,...,t_n) = (-1)^(n-1)."""
    logs = [f.log() for f in functions]
    return (-1) ** (n - 1) * det([row[1:] for row in logs]) % P


def mhv_reduced(z, n):
    return wedge([R(z, 1, i, i + 1, i + 2) for i in range(2, n - 1)], n)


def mhv_signs(n, which):
    """Omega = sign * mu_n ^ omega for the printed forms, for angle or square brackets."""
    signs = set()
    for _ in range(POINTS):
        z = on_shell(n)[which]
        a, b = reduce_form(omega_n2(z, n), n) * (1 if n == 4 else -1), mhv_reduced(z, n)
        signs.add(1 if (a - b) % P == 0 else -1 if (a + b) % P == 0 else 0)
    return signs


check("f*Omega_{n,2} = mu_n ^ omega_{n,2} with omega_{n,2} = dlog R_1234 ^ dlog R_1345 ^ ... (n = 4, 5, 6)",
      all(mhv_signs(n, 0) == {1} for n in (4, 5, 6)))
check("f*Omega_{n,n-2} = +-mu_n ^ omega_{n,n-2} with Rbar (n = 4, 5, 6; the sign is (-1)^(n-1))",
      all(mhv_signs(n, 1) == {(-1) ** (n - 1)} for n in (4, 5, 6)))


def no_lower(n):
    """dt_1 ^ ... ^ dt_n never appears: Omega vanishes on all n scaling vectors."""
    lam, lt = on_shell(n)
    M = [f.log() for f in omega_n2(lam, n)]
    return rank([r[:n] for r in M]) == n - 1 and rank([r[n:] for r in M]) <= 2 * n - 4


check("the scaling vectors span only n-1 directions, so that mu_n is the top component", all(map(no_lower, (4, 5, 6))))

# BCFW cells.  A cell is reduced by removing one particle i, which either preserves the
# helicity (sigma(i-1) = i+1) or increases it (sigma(i+1) = i-1).


def remove_column(C, i):
    return [r[:i - 1] + r[i:] for r in C]


def row_space_without(C, i):
    """The vectors of the row space with w_i = 0, without this entry."""
    p = next(r for r in range(len(C)) if C[r][i - 1])
    q = pow(C[p][i - 1], -1, P)
    return remove_column([[(x - row[i - 1] * q * y) % P for x, y in zip(row, C[p])]
                          for r, row in enumerate(C) if r != p], i)


def soft_steps(f):
    """[(i, k')] for the inverse-soft particles of the cell."""
    n = len(f)
    out = []
    for i in range(1, n + 1):
        a, b = cyc(i - 1, n), cyc(i + 1, n)
        if (f[a - 1] - b) % n == 0:
            out.append((i, 2))
        if (f[b - 1] - a) % n == 0:
            out.append((i, 1))
    return out


def inverse_soft(f, lam, lt):
    """Canonical variables of the cell in the order of the paper, and the reduced form as a
    pair (sign, functions).  None if the cell is not constructible."""
    n = len(f)
    if n == 4:
        return (omega_42(lam), (1, [R(lam, 1, 2, 3, 4)])) if f == (3, 4, 5, 6) else None
    for i, kp in soft_steps(f):
        a, b = cyc(i - 1, n), cyc(i + 1, n)
        z, w = (lam, lt) if kp == 2 else (lt, lam)          # w is shifted
        ab = bracket(z, a, b)
        x, y = bracket(z, a, i) / ab, bracket(z, i, b) / ab
        new = [list(q) for q in w]
        for c in range(2):
            new[a - 1][c] = w[a - 1][c] + y * w[i - 1][c]
            new[b - 1][c] = w[b - 1][c] + x * w[i - 1][c]
        small_z, small_w = z[:i - 1] + z[i:], new[:i - 1] + new[i:]
        C = point(f)[0]
        g = permutation(remove_column(C, i) if kp == 2 else row_space_without(C, i))
        rest = inverse_soft(g, *((small_z, small_w) if kp == 2 else (small_w, small_z)))
        if rest is None:
            continue
        betas, (sign, reduced) = rest
        u = x / y
        weight = [q % P for q in u.log()[:n]]
        for beta in betas:
            for s in (1, -1):
                if all((p + s * q) % P == 0 for p, q in zip(weight, beta.log())):
                    return betas + [x, y], (sign * (-1) ** (n + i + kp), [u * beta ** s] + reduced)
        MISSING.append(f)
        return None
    return None


MISSING = []


def t_dual(n, J):
    """The cell of G_+(3,n) which is T-dual to the simplex J of the cyclic polytope (the
    cell of G_+(1,n) with the non-zero entries J)."""
    f = [next(b for b in range(a + 1, a + n + 1) if cyc(b, n) in J) if a in J else a for a in range(1, n + 1)]
    return tuple(f[(i + 1) % n] + n * ((i + 1) // n) for i in range(1, n + 1))


def bcfw_cells(n, start=1):
    """The cells {1, i, i+1, j, j+1} of the cyclic polytope: a triangulation for k = 3."""
    rest = [cyc(start + q, n) for q in range(1, n)]
    return [t_dual(n, {start, rest[i], rest[i + 1], rest[j], rest[j + 1]})
            for i in range(n - 2) for j in range(i + 2, n - 2)]


def reduced_values(k, lam, lt):
    """[(omega_sigma from the inverse-soft formula, the same from the contraction of Omega)]."""
    n = len(lam)
    if k == 2:
        return [(mhv_reduced(lam, n), None)]
    if k == n - 2:
        return [(mhv_reduced(lt, n), None)]
    if k == 3:
        a, b = lam, lt
    else:                                                    # k = n-3 by parity
        a, b = lt, lam
    out = []
    for f in bcfw_cells(n):
        got = inverse_soft(f, a, b)
        if got is None:
            return []
        betas, (sign, functions) = got
        out.append((sign * wedge(functions, n) % P, reduce_form(betas, n)))
    return out




def sector_sums(lam, lt):
    n = len(lam)
    return {k: sum(v for v, _ in reduced_values(k, lam, lt)) % P for k in range(2, n - 1)}


def scales(f, n):
    """Every ratio t_i/t_{i+1} appears, up to inversion, among the canonical variables."""
    betas = inverse_soft(f, *on_shell(n))[0]
    weights = [[q % P for q in b.log()[:n]] for b in betas]
    for i in range(n):
        w = [0] * n
        w[i], w[(i + 1) % n] = 1, P - 1
        if w not in weights and [-x % P for x in w] not in weights:
            return False
    return len(betas) == 2 * n - 4


ALL_CELLS = {n: sorted({f for q in range(1, n + 1) for f in bcfw_cells(n, q)}) for n in (5, 6, 7)}
check("BCFW cells for k = 3: 1, 3, 6 terms for n = 5, 6, 7, all of dimension 2n-4 and constructible by "
      "inverse-soft steps", [len(bcfw_cells(n)) for n in (5, 6, 7)] == [1, 3, 6] and
      all(helicity(f) == 3 and dim_C(f) == 2 * n - 4 and inverse_soft(f, *on_shell(n)) for n in ALL_CELLS for f in ALL_CELLS[n]))
check("their canonical variables contain all ratios t_i/t_{i+1} (up to inversion)",
      all(scales(f, n) for n in ALL_CELLS for f in ALL_CELLS[n]) and not MISSING)
check("the recursion for omega_sigma with (-1)^(n+i+k') agrees with the reduction of Omega_sigma",
      all(a == b for _ in range(POINTS) for n in (5, 6, 7) for k in range(3, n - 2)
          for a, b in reduced_values(k, *on_shell(n))))


def choices_agree(n):
    """The sum over the cells for different choices of the triangulation."""
    lam, lt = on_shell(n)
    values = set()
    for q in range(1, n + 1):
        total = 0
        for f in bcfw_cells(n, q):
            sign, functions = inverse_soft(f, lam, lt)[1]
            total += sign * wedge(functions, n)
        values.add(min(total % P, -total % P))
    return len(values) == 1 and 0 not in values


check("Omega_{6,3}: the sums over gamma_2, gamma_4, gamma_6 and gamma_1, gamma_3, gamma_5 agree; seven choices "
      "for n = 7", all(choices_agree(n) for n in (6, 7)))


def omega_63_printed(lam, lt):
    """The printed expression with the shifted spinors lambda_i -> sum_j lambda_j [ji]."""
    def shifted(gamma, hats):
        z = list(lam)
        for i in hats:
            z[i - 1] = [sum((lam[j - 1][c] * bracket(lt, j, i) for j in gamma if j != i), 0 * lam[0][0]) for c in range(2)]
        return z
    a, b, c = shifted((2, 3, 4), (2, 3, 4)), shifted((4, 5, 6), (4, 5, 6)), shifted((6, 1, 2), (6, 1, 2))
    return [wedge([R(a, 5, 6, 1, 2), R(a, 1, 5, 2, 4), R(a, 1, 2, 3, 4)], 6),
            wedge([R(b, 1, 2, 3, 6), R(b, 3, 1, 4, 6), R(b, 1, 4, 5, 6)], 6),
            wedge([R(c, 3, 4, 5, 6), R(c, 5, 4, 6, 2), R(c, 5, 6, 1, 2)], 6)]


def printed_63():
    """Each printed term is the reduced form of one of the cells gamma_1, gamma_3, gamma_5."""
    lam, lt = on_shell(6)
    mine = []
    for f in bcfw_cells(6, 2):
        sign, functions = inverse_soft(f, lam, lt)[1]
        mine.append(sign * wedge(functions, 6) % P)
    return sorted(omega_63_printed(lam, lt)) == sorted(mine)


check("the printed omega_{6,3}: its three terms are the reduced forms of three cells", all(printed_63() for _ in range(POINTS)))

section("4. The sum over helicity sectors is the associahedron form")


def main_relation(n):
    """Overall signs e_k with sum_k e_k omega_{n,k} = p_n* (associahedron form), or None."""
    found = None
    for _ in range(max(POINTS, 2)):
        lam, lt = on_shell(n)
        w, total = sector_sums(lam, lt), assoc_form(planar(lam, lt), n, n)
        good = set()
        for bits in range(1 << (n - 3)):
            e = [(-1) ** (bits >> q & 1) for q in range(n - 3)]
            if (sum(x * v for x, v in zip(e, w.values())) - total) % P == 0:
                good.add(tuple(e))
        found = good if found is None else found & good
    return found


check("n = 4 and 5: omega_4 = omega_{4,2}, omega_5 = omega_{5,2} + omega_{5,3}",
      main_relation(4) >= {(1,)} and main_relation(5) == {(1, 1)})
check("n = 6: omega_6 = omega_{6,2} + omega_{6,3} + omega_{6,4}", main_relation(6) == {(1, 1, 1)})
SIGNS7 = main_relation(7)
check("n = 7: omega_7 = omega_{7,2} + ... + omega_{7,5} with one choice of the four overall signs", len(SIGNS7) == 1)
print("        (signs of the k = 2,...,5 forms from the recursion: %s)" % " ".join("%+d" % x for x in next(iter(SIGNS7), ())))
check("with the printed overall signs the pull-back is +omega_n for n = 4 and -omega_n for n = 5 and 6",
      (SIGN[4], SIGN[5], SIGN[6]) == (1, -1, -1))

section("5. Push-forward to the Gram determinant surface")
# Momenta are 2x2 matrices lambda_i lt_i^T with 2 p.q = p00 q11 + p11 q00 - p01 q10 - p10 q01.


def momentum(lam, lt, i):
    return [lam[i - 1][a] * lt[i - 1][b] % P for a in range(2) for b in range(2)]


def dot2(p, q):
    return (p[0] * q[3] + p[3] * q[0] - p[1] * q[2] - p[2] * q[1]) % P


def vsum(*p):
    return [sum(x) % P for x in zip(*p)]


def normal(vectors):
    """The vector orthogonal to three vectors."""
    return kernel([[u[3], -u[2], -u[1], u[0]] for u in vectors], 4)[0]


def reflect(p, e):
    c = 2 * dot2(p, e) * pow(dot2(e, e), -1, P)
    return [(x - c * y) % P for x, y in zip(p, e)]


def spinors_of(momenta):
    """lambda and lt of null momenta."""
    lam, lt = [], []
    for p in momenta:
        row = p[:2] if any(p[:2]) else p[2:]
        q = 0 if row[0] else 1
        inv = pow(row[q], -1, P)
        lam.append([p[q] * inv % P, p[2 + q] * inv % P])
        lt.append(row)
    return lam, lt


def values(lam, lt):
    return {name: x.v for name, x in mandelstams(*with_tangents(lam, lt, [])).items()}


def two_particle(X, n, i, j):
    """s_ij of non-adjacent particles from the planar variables."""
    get = lambda a, b: 0 if (b - a) % n in (0, 1, n - 1) else X["".join(str(cyc(q, n)) for q in range(a, a + (b - a) % n))]
    return (get(i, j + 1) + get(i + 1, j) - get(i, j) - get(i + 1, j + 1)) % P


def gram(X, n, labels):
    return det([[0 if i == j else two_particle(X, n, min(i, j), max(i, j)) if (i - j) % n not in (1, n - 1)
                 else X["%d%d" % ((i, j) if (j - i) % n == 1 else (j, i))] for j in labels] for i in labels])


BASIS = {5: ["12", "23", "34", "45", "51"],
         6: ["12", "23", "34", "45", "56", "61", "123", "234"],
         7: ["12", "23", "34", "45", "56", "67", "71", "123", "234", "567", "671"]}


def solutions(n):
    """A random point of G_n: all momentum configurations with the given basis variables."""
    while True:
        lam, lt = random_spinors(n)
        p = [None] + [momentum(lam, lt, i) for i in range(1, n + 1)]
        if n == 5:
            return [(lam, lt)]
        # p_5 is fixed by its products with p_1, p_4 and p_2 + p_3 up to a reflection
        q5 = reflect(p[5], normal([p[1], p[4], vsum(p[2], p[3])]))
        if n == 6:
            return [(lam, lt), spinors_of(p[1:5] + [q5, [-x % P for x in vsum(*p[1:5], q5)]])]
        out = []
        for five in (p[5], q5):
            u = [five, vsum(*p[1:5], five), vsum(p[2], p[3], p[4], five)]
            old = [p[5], vsum(*p[1:6]), vsum(p[2], p[3], p[4], p[5])]
            e = normal(u)
            rhs = [dot2(p[6], w) for w in old]
            x = solve([[w[3], -w[2], -w[1], w[0]] for w in u], rhs)
            # (x + t e)^2 = 0
            a, b, c = dot2(e, e), 2 * dot2(x, e), dot2(x, x)
            r = sqrt(b * b - 4 * a * c)
            if r is None:
                break
            for sign in (1, -1):
                t = (-b + sign * r) * pow(2 * a, -1, P) % P
                six = [(y + t * z) % P for y, z in zip(x, e)]
                out.append(spinors_of(p[1:5] + [five, six, [-y % P for y in vsum(*p[1:5], five, six)]]))
        if len(out) == 4:
            return out


def lifted(lam, lt, dx):
    """Tangent vectors of the on-shell space which change the basis variables by dx."""
    n = len(lam)
    unit = []
    for q in range(4 * n):
        v = [[0, 0] for _ in range(2 * n)]
        v[q // 2][q % 2] = 1
        unit.append((v[:n], v[n:]))
    l, t = with_tangents(lam, lt, unit)
    M = mandelstams(l, t)
    rows = [M[name].d for name in BASIS[n]]
    zero = [0] * (4 * n)
    rows += [sum((l[i][a] * t[i][b] for i in range(n)), D(0, zero)).d for a in range(2) for b in range(2)]
    vectors = []
    for d in dx:
        x = solve(rows, d + [0] * 4)
        vectors.append(([x[2 * i:2 * i + 2] for i in range(n)], [x[2 * n + 2 * i:2 * n + 2 * i + 2] for i in range(n)]))
    return with_tangents(lam, lt, [scaling(lam, lt, a) for a in range(1, n + 1)] + vectors)


def push_forwards(n):
    """The solutions, sum over g_n^{-1} of omega_{n,k} and sum over h_n^{-1} of the associahedron form."""
    sols = solutions(n)
    dx = random_matrix(n - 3, len(BASIS[n]))
    nu, assoc, points = {k: 0 for k in range(2, n - 1)}, 0, []
    for lam, lt in sols:
        l, t = lifted(lam, lt, dx)
        assoc += assoc_form(planar(l, t), n, n)
        for pair in ((l, t), None):
            if pair is None:                     # the parity conjugate solution
                pair = lifted(lt, lam, dx)
            points.append(pair)
            for k, v in sector_sums(*pair).items():
                nu[k] += v
    return sols, nu, assoc % P, points


def same_basis(sols, n):
    X = [values(*s) for s in sols]
    return all(all(x[b] == X[0][b] for b in BASIS[n]) for x in X) and len({tuple(sorted(x.items())) for x in X}) == len(X)


def quadratic_in(name, X, n, labels, roots):
    """The Gram determinant is a quadratic polynomial in one variable with the given roots."""
    def at(v):
        Y = dict(X)
        for other in Y:
            if set(other) == set(name) or set(other) == set("1234567"[:n]) - set(name):
                Y[other] = v % P
        return gram(Y, n, labels)
    f = [at(v) for v in range(4)]
    third = (f[3] - 3 * f[2] + 3 * f[1] - f[0]) % P
    return third == 0 and (f[2] - 2 * f[1] + f[0]) % P != 0 and all(at(r) == 0 for r in roots)


ok = {n: [] for n in (5, 6, 7)}
SIX = []
for n in (5, 6, 7):
    for _ in range(POINTS):
        sols, nu, assoc, points = push_forwards(n)
        ok[n].append((same_basis(sols, n), nu, assoc))
        if n == 6:
            SIX.append((sols, nu, points))
check("n = 5: nu_{5,2} = nu_{5,3} = nu_5 and the sum is 2 nu_5",
      all(a and v[2] % P == w and v[3] % P == w for a, v, w in ok[5]))
check("n = 6: two solutions for s_345 from one Gram determinant, which is quadratic in s_345: #h_6 = 2",
      all(len(s) == 2 and quadratic_in("345", values(*s[0]), 6, (1, 2, 3, 4, 5), [values(*q)["345"] for q in s])
          for s, _, _ in SIX) and all(a for a, _, _ in ok[6]))
check("n = 6: nu_{6,2} + nu_{6,3} + nu_{6,4} = 2 nu_6 (four solutions of g_6)",
      all((sum(v.values()) - 2 * w) % P == 0 for _, v, w in ok[6]))
SEVEN = next(iter(SIGNS7))
check("n = 7: four solutions of h_7 and eight of g_7 for a basis without s_345, s_456, s_712; sum = 2 nu_7",
      all(a and (sum(e * x for e, x in zip(SEVEN, v.values())) - 2 * w) % P == 0 for a, v, w in ok[7]))


def deltas(m):
    s = lambda q: m[q]
    d1 = (s("12") ** 2 * (s("23") - s("234")) ** 2 + (s("23") * (s("34") - s("56")) + s("123") * (s("234") - s("34"))) ** 2
          + 2 * s("12") * (-(s("34") + s("56")) * s("23") ** 2
                           + (s("34") * (s("123") - 2 * s("56")) + (s("34") + s("56") + s("123")) * s("234")) * s("23")
                           + s("123") * (s("34") - s("234")) * s("234")))
    d2 = ((s("23") * s("56") - s("61") * s("56") + s("61") * s("123") - s("123") * s("234") + s("45") * (s("234") - s("56"))) ** 2
          - 4 * s("45") * s("56") * s("61") * (s("23") + s("56") - s("123") - s("234")))
    return d1, d2


def inverse6(m, r1, r2):
    s = lambda q: m[q]
    a = (s("12") * s("23") + s("23") * s("34") - s("23") * s("56") - s("34") * s("123") - s("12") * s("234")
         + s("123") * s("234") - r1) / (2 * s("23") * (s("23") + s("56") - s("123") - s("234")))
    b = ((-s("12") * s("23") + s("23") * s("34") + s("23") * s("56") - s("34") * s("123") + s("12") * s("234")
          - s("123") * s("234") - r1) / (2 * s("34") * (s("56") + s("61") - s("234")))
         * (s("23") * s("56") + s("45") * s("56") - s("56") * s("61") + s("61") * s("123") - s("45") * s("234")
            - s("123") * s("234") - r2) / (2 * (s("23") * s("56") - s("123") * s("234"))))
    c = (-s("23") * s("56") + s("45") * s("56") + s("56") * s("61") - s("61") * s("123") - s("45") * s("234")
         + s("123") * s("234") - r2) / (2 * s("45") * s("61"))
    return a, b, c


def gamma6(m):
    s12, s23, s34, s45, s56, s61, s123, s234 = (m[q] for q in BASIS[6])
    return ((s34 - s56) * s56 * s23 ** 2
            + (s56 * (s56 * s61 + s45 * (s56 - s234) - s123 * (s61 - 2 * s234))
               - s34 * (s56 * (s61 + s123) + s45 * (s56 - s234) + s123 * (s61 + s234))) * s23
            + s123 * ((s45 - s123) * s234 ** 2 + (-s56 * (s45 + s61) + s61 * s123 + s34 * (-s45 + 2 * s61 + s123)) * s234
                      + s34 * (s45 * s56 + s61 * (s123 - s56)))
            + s12 * ((s45 + s123) * s234 ** 2 - (s56 * (s45 - s61) + (s61 - 2 * s45) * s123 + s23 * (s45 + s56 + s123)) * s234
                     + s23 * (s56 * (s23 - s45 - s61) + s61 * s123)))


def six_point_formulas(points):
    """The printed inverses of g_6 and h_6 at the four solutions."""
    m = mandelstams(*points[0])
    d1, d2 = deltas(m)
    r1, r2 = d1.root(), d2.root()
    s14 = m["23"] + m["56"] - m["123"] - m["234"]
    q = m["23"] * m["56"] - m["123"] * m["234"]
    hits, parity, relative = [], True, set()
    for l, t in points:
        x = tuple(R(l, *c) for c in ((1, 2, 3, 4), (1, 3, 4, 5), (1, 4, 5, 6)))
        y = tuple(R(t, *c) for c in ((1, 2, 3, 4), (1, 3, 4, 5), (1, 4, 5, 6)))
        hit = [(u, v) for u in (1, -1) for v in (1, -1) if tuple(e.v for e in inverse6(m, u * r1, v * r2)) == tuple(e.v for e in x)]
        if len(hit) != 1:
            return False, False, False
        hits += hit
        parity = parity and (tuple(e.v for e in inverse6(m, -hit[0][0] * r1, -hit[0][1] * r2)) == tuple(e.v for e in y))
        s345 = mandelstams(l, t)["345"].v
        roots = [w for w in (1, -1) if ((gamma6(m) + w * r1 * r2) / (2 * s14 * q)).v == s345]
        relative.add(roots[0] * hit[0][0] * hit[0][1] if len(roots) == 1 else 0)
    # s_345 depends on the product of the two signs
    return len(set(hits)) == 4, parity, len(relative) == 1 and 0 not in relative


FORMULAS = [six_point_formulas(pts) for _, _, pts in SIX]
check("the printed R_1234, R_1345, R_1456 with Delta_1, Delta_2: the four signs give the four solutions", all(f[0] for f in FORMULAS))
check("Rbar follows from R by changing both signs", all(f[1] for f in FORMULAS))
check("s_345 = (Gamma +- sqrt(Delta_1 Delta_2))/(2 s_14 Q) with the printed Gamma", all(f[2] for f in FORMULAS))


def times(x, sign, y):
    return {k: x.get(k, 0) + sign * y.get(k, 0) for k in {**x, **y}}


def nu_62_terms(m, invert=lambda x: pow(x, -1, P)):
    """The printed nu_{6,2}: [(coefficient, [f_1, f_2, f_3])] for dlog f_1 ^ dlog f_2 ^ dlog f_3,
    where f is a product of powers of s_12,...,s_61, s_14 and Q.  m: values of the variables."""
    inverse = invert(m["123"] - m["234"])
    f = lambda name: {name: 1}
    s14, Q = f("14"), f("Q")

    def over(x, *y):
        for z in y:
            x = times(x, -1, z)
        return x

    def A(s12, s23, s34, s45, s56, s61):
        return [(1, [f(s12), f(s34), over(times(f(s45), 1, f(s61)), s14, f(s56))]),
                (m[s23] * inverse, [over(times(f(s12), 1, f(s34)), f(s23), f(s23)), over(s14, f(s23)), over(Q, s14, f(s56))])]

    def B(s12, s45, s123, s34, s61, s234):
        c = m[s123] * invert(m[s123] - m[s234])
        s23, s56 = "23", "56"
        return [(c, [over(f(s45), f(s12)), times(s14, 1, f(s23)), Q]),
                (-c, [over(f(s12), f(s56)), over(f(s56), f(s23)), Q]),
                (c, [f(s56), over(times(f(s12), 1, f(s34)), f(s23)), over(s14, Q)]),
                (-c, [f(s23), over(times(f(s45), 1, f(s61)), f(s56)), over(s14, Q)]),
                (1, [f(s12), f(s45), Q])]
    plus = A("12", "23", "34", "45", "56", "61") + B("12", "45", "123", "34", "61", "234")
    minus = A("45", "56", "61", "12", "23", "34") + B("34", "61", "234", "12", "45", "123")
    return plus + [(-c, t) for c, t in minus]


def nu_62_agrees(nu, points):
    m = {k: D(x.v, x.d[6:]) for k, x in mandelstams(*points[0]).items()}
    m["14"] = m["23"] + m["56"] - m["123"] - m["234"]
    m["Q"] = m["23"] * m["56"] - m["123"] * m["234"]
    logs = {k: x.log() for k, x in m.items()}
    total = 0
    for c, functions in nu_62_terms({k: x.v for k, x in m.items()}):
        total += c * det([[sum(e * logs[k][v] for k, e in f.items()) for v in range(3)] for f in functions])
    return (total - nu[2]) % P == 0 and (nu[2] - nu[4]) % P == 0


check("nu_{6,2} = nu_{6,4} is the printed combination of nu^(A) and nu^(B)", all(nu_62_agrees(nu, pts) for _, nu, pts in SIX))


def order(x):
    """The exponents of (e_1,e_2,e_3) = (10^-300, 10^-50, 10^-8) in the leading term of x."""
    q = 0
    x = abs(x)
    while x < Fr(1, 100):
        x, q = x * 100, q + 2
    while x >= 100:
        x, q = x / 100, q - 2
    a = round(q / 300)
    b = round((q - 300 * a) / 50)
    c = round((q - 300 * a - 50 * b) / 8)
    return [a, b, c]


def iterated_residues():
    """Residues at x_1 = 0, then x_2 = 0, then x_3 = 0 for the coordinates s_12,...,s_61 and
    s_123, s_234; s_123, s_14; or s_123, Q.  In the leading terms for e_1 << e_2 << e_3 each
    dlog f becomes the vector of the exponents of f."""
    out = {}
    six = ["12", "23", "34", "45", "56", "61"]
    small = [Fr(1, 10 ** 300), Fr(1, 10 ** 50), Fr(1, 10 ** 8)]
    for last in ("234", "14", "Q"):
        names = six + ["123", last]
        for flag in permutations(names, 3):
            if last != "234" and last not in flag:
                continue
            m = {k: small[flag.index(k)] if k in flag else Fr(RND.randint(100, 400), 100) + Fr(RND.randint(1, 999), 10 ** 6)
                 for k in names}
            if last == "14":
                m["234"] = m["23"] + m["56"] - m["123"] - m["14"]
            elif last == "Q":
                m["234"] = (m["23"] * m["56"] - m["Q"]) / m["123"]
            m["14"] = m["23"] + m["56"] - m["123"] - m["234"]
            m["Q"] = m["23"] * m["56"] - m["123"] * m["234"]
            orders = {k: order(x) for k, x in m.items()}
            total = Fr(0)
            for c, functions in nu_62_terms(m, lambda x: 1 / x):
                e = [[sum(w * orders[k][q] for k, w in f.items()) for q in range(3)] for f in functions]
                total += c * det3(e)
            out[flag, last] = round(total) if abs(total - round(total)) < Fr(1, 10 ** 5) else None
    return out


def det3(e):
    return (e[0][0] * (e[1][1] * e[2][2] - e[1][2] * e[2][1]) - e[0][1] * (e[1][0] * e[2][2] - e[1][2] * e[2][0])
            + e[0][2] * (e[1][0] * e[2][1] - e[1][1] * e[2][0]))


def residue_two(first, branch):
    """Residue at Q = 0 and s_14 = 0 (in the given order) and then at s_23 = s_56: the value
    of Q s_14 w nu(d/dQ, d/ds_14, d/dw), w = s_23 - s_56, close to this point."""
    getcontext().prec = 400
    order_ = ("Q", "14", "w") if first == "Q" else ("14", "Q", "w")
    c = dict(zip(order_, (Decimal(10) ** -150, Decimal(10) ** -50, Decimal(10) ** -10)))
    m = {k: Decimal(RND.randint(101, 399)) / 100 for k in ("12", "34", "45", "56", "61")}
    m["23"] = m["56"] + c["w"]
    total, prod = m["23"] + m["56"] - c["14"], m["23"] * m["56"] - c["Q"]       # of s_123 and s_234
    root = (total * total - 4 * prod).sqrt() * branch
    m.update({"123": (total + root) / 2, "234": (total - root) / 2, "14": c["14"], "Q": c["Q"]})
    logs = []
    for k in order_:
        dt, dp = {"w": 1, "14": -1, "Q": 0}[k], {"w": m["56"], "14": 0, "Q": -1}[k]
        d = {"123": (dp - m["123"] * dt) / (m["234"] - m["123"])}
        d.update({"234": dt - d["123"], "23": Decimal(k == "w"), "56": Decimal(0)})
        logs.append({**{x: d.get(x, 0) / m[x] for x in ("12", "23", "34", "45", "56", "61")},
                     "14": (d["23"] - d["123"] - d["234"]) / m["14"],
                     "Q": (d["23"] * m["56"] - d["123"] * m["234"] - m["123"] * d["234"]) / m["Q"]})
    value = sum(x * det3([[sum(w * l[k] for k, w in f.items()) for l in logs] for f in functions])
                for x, functions in nu_62_terms(m, lambda x: 1 / x))
    value *= c["Q"] * c["14"] * c["w"]
    return round(value) if abs(value - round(value)) < Decimal("0.0001") else None


RES = iterated_residues()
check("nu_{6,2}: subsequent residues at three of the poles s_i,i+1, s_14, Q (or at s_123 = 0, s_234 = 0) are 0 or +-1",
      set(RES.values()) == {-1, 0, 1})
check("nu_{6,2}: residues +-2 do occur, at Q = 0, s_14 = 0 and then s_23 = s_56",
      all(residue_two(a, b) == residue_two(a, -b) * -1 and abs(residue_two(a, b)) == 2 for a in ("Q", "14") for b in (1, -1)))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
