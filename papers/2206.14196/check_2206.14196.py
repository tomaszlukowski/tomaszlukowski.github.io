#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2206.14196
T. Lukowski, R. Moerman, J. Stalknecht, "Pushforwards via scattering equations with
applications to positive geometries"

Run:   python check_2206.14196.py [n]
n   largest number of particles for the scattering equations: 5, 6 or 7 (default 7)

Only the standard library is needed (Python 3.8 or newer).  The tool contains a small
implementation of Groebner bases.  All coefficients are exact numbers modulo the prime
2^61-1: the variables a (or X) take random values, and rational functions are compared there.
Derivatives with respect to a are exact as well: they follow from the implicit function theorem.
"""
import random
import sys
import time
from itertools import combinations, permutations

T0 = time.time()
passed = failed = 0
P = (1 << 61) - 1
RND = random.Random(2206)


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
    print("usage: python check_2206.14196.py [n]   with n = 5, 6 or 7")
    sys.exit(2)


NMAX = argument()


def inv(a):
    if a % P == 0:
        raise ZeroDivisionError
    return pow(a % P, P - 2, P)


def rnd():
    return RND.randrange(2, P)


# ---------------------------------------------------------------- matrices modulo P
def mm(A, B):
    cols = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) % P for c in cols] for r in A]


def ma(A, B, s=1):
    return [[(x + s * y) % P for x, y in zip(r, t)] for r, t in zip(A, B)]


def ms(c, A):
    return [[c * x % P for x in r] for r in A]


def identity(d, c=1):
    return [[c % P if i == j else 0 for j in range(d)] for i in range(d)]


def trace(A):
    return sum(A[i][i] for i in range(len(A))) % P


def solve_linear(A, B):
    """X with A X = B."""
    n = len(A)
    M = [[x % P for x in r] + [x % P for x in s] for r, s in zip(A, B)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c])
        M[c], M[p] = M[p], M[c]
        iv = inv(M[c][c])
        M[c] = [x * iv % P for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % P for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def minv(A):
    return solve_linear(A, identity(len(A)))


def det(M):
    M, d = [[x % P for x in r] for r in M], 1
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d = d * M[c][c] % P
        iv = inv(M[c][c])
        for r in range(c + 1, len(M)):
            f = M[r][c] * iv % P
            if f:
                M[r] = [(x - f * y) % P for x, y in zip(M[r], M[c])]
    return d % P


# ---------------------------------------------------------------- polynomials and Groebner bases
# A polynomial is a dictionary {exponents: coefficient}.
def padd(*terms):
    out = {}
    for c, f in terms:
        for m, x in f.items():
            v = (out.get(m, 0) + c * x) % P
            if v:
                out[m] = v
            else:
                out.pop(m, None)
    return out


def pmul(f, g):
    out = {}
    for a, x in f.items():
        for b, y in g.items():
            m = tuple(map(sum, zip(a, b)))
            out[m] = (out.get(m, 0) + x * y) % P
    return {m: v for m, v in out.items() if v}


def product(factors, n):
    out = {(0,) * n: 1}
    for f in factors:
        out = pmul(out, f)
    return out


def diff(f, i):
    return {m[:i] + (m[i] - 1,) + m[i + 1:]: m[i] * x % P for m, x in f.items() if m[i]}


def value(f, point):
    total = 0
    for m, x in f.items():
        for e, z in zip(m, point):
            if e:
                x = x * pow(z, e, P) % P
        total += x
    return total % P


def lex(m):
    return m


def grevlex(m):
    return (sum(m), tuple(-e for e in reversed(m)))


def monic(f, order):
    iv = inv(f[max(f, key=order)])
    return {m: x * iv % P for m, x in f.items()}


def remainder(f, G, order):
    """Normal form of f on division by the monic polynomials G = [(leading monomial, g), ...]"""
    f, out = dict(f), {}
    while f:
        m = max(f, key=order)
        c = f[m]
        for lead, g in G:
            if all(a <= b for a, b in zip(lead, m)):
                shift = tuple(b - a for a, b in zip(lead, m))
                for q, x in g.items():
                    t = tuple(map(sum, zip(q, shift)))
                    v = (f.get(t, 0) - c * x) % P
                    if v:
                        f[t] = v
                    else:
                        f.pop(t, None)
                break
        else:
            out[m] = c
            del f[m]
    return out


def groebner(F, order):
    """The reduced Groebner basis (Buchberger's algorithm)."""
    G = []
    for f in F:
        f = monic(f, order)
        G.append((max(f, key=order), f))
    pairs = list(combinations(range(len(G)), 2))
    lcm = lambda a, b: tuple(map(max, zip(a, b)))
    while pairs:
        pairs.sort(key=lambda p: order(lcm(G[p[0]][0], G[p[1]][0])), reverse=True)
        i, j = pairs.pop()
        a, b = G[i][0], G[j][0]
        if not any(x and y for x, y in zip(a, b)):
            continue
        top = lcm(a, b)
        s = padd((1, pmul({tuple(t - x for t, x in zip(top, a)): 1}, G[i][1])),
                 (-1, pmul({tuple(t - x for t, x in zip(top, b)): 1}, G[j][1])))
        r = remainder(s, G, order)
        if r:
            r = monic(r, order)
            G.append((max(r, key=order), r))
            pairs += [(q, len(G) - 1) for q in range(len(G) - 1)]
    divides = lambda a, b: all(x <= y for x, y in zip(a, b))
    G = [g for q, g in enumerate(G) if not any(divides(h[0], g[0]) and (h[0] != g[0] or r < q) for r, h in enumerate(G) if r != q)]
    out = []
    for lead, g in G:
        tail = {m: x for m, x in g.items() if m != lead}
        out.append((lead, {lead: 1, **remainder(tail, [h for h in G if h[0] != lead], order)}))
    return sorted(out, key=lambda g: order(g[0]), reverse=True)


def standard_basis(G, order):
    """Monomials that are not divisible by a leading monomial; None if there are infinitely many."""
    n = len(G[0][0])
    if any(not any(all(e == 0 for q, e in enumerate(g[0]) if q != i) for g in G) for i in range(n)):
        return None
    out, todo = set(), [(0,) * n]
    while todo:
        m = todo.pop()
        if m not in out and not any(all(a <= b for a, b in zip(g[0], m)) for g in G):
            out.add(m)
            todo += [m[:i] + (m[i] + 1,) + m[i + 1:] for i in range(n)]
    return sorted(out, key=order, reverse=True)


def unit(n, i):
    return tuple(int(q == i) for q in range(n))


class Ideal:
    def __init__(self, F, order=grevlex):
        self.F, self.order, self.n = F, order, len(next(iter(F[0])))
        self.G = groebner(F, order)
        self.B = standard_basis(self.G, order)
        self.d = len(self.B)
        self.T = [[self.coordinates({tuple(map(sum, zip(e, unit(self.n, i)))): 1}) for e in self.B] for i in range(self.n)]

    def coordinates(self, f):
        r = remainder(f, self.G, self.order)
        return [r.get(e, 0) for e in self.B]

    def at(self, f):
        """The polynomial f evaluated on the companion matrices."""
        powers = [[identity(self.d)] for _ in range(self.n)]
        out = [[0] * self.d for _ in range(self.d)]
        for m, x in f.items():
            term = identity(self.d, x)
            for i, e in enumerate(m):
                while len(powers[i]) <= e:
                    powers[i].append(mm(powers[i][-1], self.T[i]))
                if e:
                    term = mm(term, powers[i][e])
            out = ma(out, term)
        return out

    def at_determinant(self, rows):
        """The determinant of a matrix of polynomials, evaluated on the companion matrices."""
        A = [[self.at(f) for f in r] for r in rows]
        return matrix_determinant(A, self.d)


def matrix_determinant(A, d):
    """Determinant of a matrix whose entries are commuting d x d matrices (Laplace)."""
    known = {(): identity(d)}
    for r in range(1, len(A) + 1):
        for cols in combinations(range(len(A)), r):
            total = [[0] * d for _ in range(d)]
            for q, c in enumerate(cols):
                total = ma(total, mm(A[r - 1][c], known[cols[:q] + cols[q + 1:]]), (-1) ** (r - 1 + q))
            known[cols] = total
    return known[tuple(range(len(A)))]


def sign_of(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


section("1. The running example  I = <a1 z1 + a2 z2, a3 z2^2 - 1>")
a1, a2, a3 = rnd(), rnd(), 0
while not a3 or pow(a3, (P - 1) // 2, P) != 1:
    a3 = rnd()
i1, i2, i3 = inv(a1), inv(a2), inv(a3)
half = inv(2)
f1, f2 = {(1, 0): a1, (0, 1): a2}, {(0, 2): a3, (0, 0): P - 1}
EXPECT = {(1, 2): 0, (1, 3): i1 * i3 % P, (2, 3): -i2 * i3 % P}
root = pow(a3, (P + 1) // 4, P)
points = [(s * a2 * i1 * inv(root) % P, -s * inv(root) % P) for s in (1, -1)]
check("the two points of the variety", all(value(f, p) == 0 for f in (f1, f2) for p in points) and points[0] != points[1])
dfz = lambda p: [[a1, a2], [0, 2 * a3 * p[1]]]
dfa = lambda p: [[p[0], p[1], 0], [0, 0, p[1] ** 2]]
direct = {J: 0 for J in EXPECT}
ok = True
for p in points:
    # derivatives of xi = (-a2 xi2 / a1, xi2) with xi2^2 = 1/a3
    d2 = [0, 0, -p[1] * half * i3]
    d1 = [a2 * i1 * i1 * p[1], -i1 * p[1], -a2 * i1 * d2[2]]
    M = solve_linear(dfz(p), dfa(p))
    ok = ok and all((M[0][j] + d1[j]) % P == 0 == (M[1][j] + d2[j]) % P for j in range(3))
    for J in direct:
        u, v = J[0] - 1, J[1] - 1
        direct[J] = (direct[J] + (d1[u] * d2[v] - d1[v] * d2[u]) * inv(p[0] * p[1])) % P
check("d xi/d a = -(df/dz)^-1 df/da at both points", ok)
check("direct pushforward of dlog z1 ^ dlog z2: da1^da3/(a1 a3) - da2^da3/(a2 a3)", direct == EXPECT)
omega_J = {J: lambda p, J=J: inv(p[0] * p[1]) * inv(det(dfz(p))) * det([[r[j - 1] for j in J] for r in dfa(p)]) % P for J in EXPECT}
check("the coefficients 0, 1/(2 a1 a3), z2/(2 a1 a3 z1) before the sum",
      all(omega_J[1, 2](p) == 0 and omega_J[1, 3](p) == half * i1 * i3 % P and omega_J[2, 3](p) == p[1] * half * i1 * i3 * inv(p[0]) % P for p in points))
I = Ideal([f1, f2])
T1 = [[0, -a2 * i1 * i3 % P], [-a2 * i1 % P, 0]]
T2 = [[0, i3], [1, 0]]
check("Groebner basis {z1 + a2/a1 z2, z2^2 - 1/a3}, standard basis {z2, 1} and the companion matrices",
      len(I.G) == 2 and all(g in [h for _, h in I.G] for g in ({(1, 0): 1, (0, 1): a2 * i1 % P}, {(0, 2): 1, (0, 0): -i3 % P})) and I.B == [(0, 1), (0, 0)])
check("... T1 and T2 as printed", I.T == [T1, T2])
c = half * i1 * i3 % P
check("traces of the companion matrices give the same pushforward",
      trace(identity(2, c)) == EXPECT[1, 3] and trace(ms(c, mm(minv(T1), T2))) == EXPECT[2, 3])
dT1 = [[[0, a2 * i1 * i1 * i3], [a2 * i1 * i1, 0]], [[0, -i1 * i3], [-i1, 0]], [[0, a2 * i1 * i3 * i3], [0, 0]]]
dT2 = [[[0, 0], [0, 0]], [[0, 0], [0, 0]], [[0, -i3 * i3], [0, 0]]]
W = minv(mm(T1, T2))
ok = all(trace(mm(W, ma(mm(dT1[J[0] - 1], dT2[J[1] - 1]), mm(dT2[J[0] - 1], dT1[J[1] - 1]), -1))) == EXPECT[J] for J in EXPECT)
check("derivatives of companion matrices give the same pushforward", ok)


def bezoutian(F, n):
    """det B in the variables (z, y): 2n exponents."""
    def divided(f, j):               # (f(..., z_j, ...) - f(..., y_j, ...)) / (z_j - y_j)
        out = {}
        for m, x in f.items():
            left = [0 if q <= j else e for q, e in enumerate(m)]
            right = [e if q < j else 0 for q, e in enumerate(m)]
            for e in range(m[j]):
                u, v = left[:], right[:]
                u[j], v[j] = e, m[j] - 1 - e
                key = tuple(u + v)
                out[key] = (out.get(key, 0) + x) % P
        return out
    rows = [[divided(f, j) for j in range(n)] for f in F]
    total = {}
    for p in permutations(range(n)):
        total = padd((1, total), (sign_of(p), product([rows[i][p[i]] for i in range(n)], 2 * n)))
    return total


def dual_basis(I):
    """Delta_alpha (as polynomials in z), and the coefficients mu of 1 in this basis."""
    n = I.n
    big = [(g[0] + (0,) * n, {m + (0,) * n: x for m, x in g[1].items()}) for g in I.G] \
        + [((0,) * n + g[0], {(0,) * n + m: x for m, x in g[1].items()}) for g in I.G]
    order = lambda m: (I.order(m[:n]), I.order(m[n:]))
    r = remainder(bezoutian(I.F, n), big, order)
    delta = [{m[n:]: x for m, x in r.items() if m[:n] == e} for e in I.B]
    one = [int(e == (0,) * n) for e in I.B]
    D = [[f.get(e, 0) for f in delta] for e in I.B]           # columns: coordinates of Delta
    return delta, [r[0] for r in solve_linear(D, [[x] for x in one])]


def inverse_polynomial(I, q):
    """q_inv with q_inv q = 1 in the quotient ring, by linear algebra."""
    rows = [I.coordinates(pmul({e: 1}, q)) for e in I.B]
    x = solve_linear([list(r) for r in zip(*rows)], [[int(e == (0,) * I.n)] for e in I.B])
    return {e: v[0] for e, v in zip(I.B, x) if v[0]}


def dot(u, v):
    return sum(x * y for x, y in zip(u, v)) % P


delta, mu = dual_basis(I)
check("Bezoutian: the dual basis {a1 a3, a1 a3 z2} and mu = (1/(a1 a3), 0)",
      delta == [{(0, 0): a1 * a3 % P}, {(0, 1): a1 * a3 % P}] and mu == [i1 * i3 % P, 0])
block = lambda m: (m[0], grevlex(m[1:]))
J3 = groebner([{(0,) + m: x for m, x in f.items()} for f in (f1, f2)] + [{(1, 1, 1): 1, (0, 0, 0): P - 1}], block)
q_inv = {(0, 0): -a1 * a3 * i2 % P}
check("polynomial inverse of z1 z2: -a1 a3/a2, from the Groebner basis with w z1 z2 - 1",
      inverse_polynomial(I, {(1, 1): 1}) == q_inv and {(1, 0, 0): 1, (0, 0, 0): a1 * a3 * i2 % P} in [g for _, g in J3])
minor = {(1, 3): {(1, 2): 1}, (2, 3): {(0, 3): 1}, (1, 2): {}}
check("global duality of residues gives the same pushforward",
      all(dot(I.coordinates(pmul(q_inv, minor[J])), mu) == EXPECT[J] for J in EXPECT))

section("2. The methods for general ideals")


def random_ideal(n, degrees):
    F = []
    for i in range(n):
        f = {}
        for m in monomials(n, degrees[i]):
            f[m] = rnd()
        F.append(f)
    return F


def monomials(n, d):
    if n == 1:
        return [(e,) for e in range(d + 1)]
    return [(e,) + m for e in range(d + 1) for m in monomials(n - 1, d - e)]


def companion_derivative(I, dF):
    """dT_i for a change dF of the generators, for ideals with a constant standard basis.
    The identity z_i e = T_i e modulo I is differentiated: the points move by
    dz = -(df/dz)^-1 df, and functions on the variety are evaluated on the companion matrices."""
    n, d = I.n, I.d
    Jac = [[I.at(diff(f, i)) for i in range(n)] for f in I.F]
    big = [[Jac[r][c][i][j] for c in range(n) for j in range(d)] for r in range(n) for i in range(d)]
    rhs = [[-x for x in row] for f in dF for row in I.at(f)]
    X = solve_linear(big, rhs)
    dz = [X[i * d:(i + 1) * d] for i in range(n)]                  # dz_i as a function on V(I)

    def total(f):                                                   # derivative of f along dz
        out = [[0] * d for _ in range(d)]
        for i in range(n):
            out = ma(out, mm(I.at(diff(f, i)), dz[i]))
        return out
    # row alpha: z_i e_alpha - T_i[alpha,beta] e_beta = 0 on V(I); a function g(z) is the vector
    # of its coordinates, which is the row of the constant 1 in g(T)
    one = I.B.index((0,) * n)
    out = []
    for i in range(n):
        rows = []
        for q, e in enumerate(I.B):
            f = padd((1, {tuple(map(sum, zip(e, unit(n, i)))): 1}), *[(-I.T[i][q][b], {I.B[b]: 1}) for b in range(d)])
            rows.append(total(f)[one])
        out.append(rows)
    return out, dz


ok_comm = ok_sum = ok_alt = ok_dual = True
noncommuting = False
for n, degrees in ((2, (1, 2)), (2, (2, 2)), (2, (2, 3)), (3, (1, 2, 2)), (3, (2, 2, 2))):
    F = random_ideal(n, degrees)
    I = Ideal(F)
    size = 1
    for q in degrees:
        size *= q
    ok_comm = ok_comm and I.d == size and all(mm(a, b) == mm(b, a) for a in I.T for b in I.T)
    ok_comm = ok_comm and all(all(x == 0 for r in I.at(f) for x in r) for f in F)
    dF = [random_ideal(n, degrees) for _ in range(n)]                # n parameters a_j
    dT, dz = zip(*[companion_derivative(I, x) for x in dF])
    noncommuting = noncommuting or any(mm(dT[0][i], dT[1][j]) != mm(dT[1][j], dT[0][i]) for i in range(n) for j in range(n))
    r = random_ideal(n, (1,) * n)[0]
    weight = minv(I.at(r))                                           # omega(z) = 1/r(z)
    for p in range(1, n + 1):
        for II in combinations(range(n), p):
            for JJ in list(combinations(range(n), p))[:2]:
                left = matrix_determinant([[dz[j][i] for j in JJ] for i in II], I.d)
                right = [[0] * I.d for _ in range(I.d)]
                for s in permutations(range(p)):
                    term = identity(I.d, sign_of(s))
                    for q in range(p):
                        term = mm(term, dT[JJ[q]][II[s[q]]])
                    right = ma(right, term)
                ok_alt = ok_alt and trace(mm(weight, left)) == trace(mm(weight, right))
    if n == 2 or size <= 4:                                          # duality of residues for the top form
        delta, mu = dual_basis(I)
        jac = [[diff(f, i) for i in range(n)] for f in F]
        jdet = {}
        for s in permutations(range(n)):
            jdet = padd((1, jdet), (sign_of(s), product([jac[i][s[i]] for i in range(n)], n)))
        ok_dual = ok_dual and all((dot(I.coordinates(pmul({e: 1}, D)), mu) == int(a == b))
                                  for a, e in enumerate(I.B) for b, D in enumerate(delta))
        test = random_ideal(n, (2,) * n)[0]
        rinv = inverse_polynomial(I, r)
        ok_sum = ok_sum and trace(mm(I.at(test), weight)) == dot(I.coordinates(pmul(pmul(jdet, test), rinv)), mu)
check("companion matrices of random ideals commute, satisfy the equations, and have size d = product of the degrees", ok_comm)
check("their derivatives do not commute in general", noncommuting)
check("the trace formula with derivatives of companion matrices, for forms of all degrees p <= n = 2, 3", ok_alt)
check("the dual basis from the Bezoutian: Res(e_alpha Delta_beta) = delta_alpha,beta", ok_dual)
check("sums of rational functions over the variety: companion matrices and duality of residues agree", ok_sum)

F0 = [f1, f2]
DA = [[{(1, 0): 1}, {}], [{(0, 1): 1}, {}], [{}, {(0, 2): 1}]]
big_ok = True
ILEX = Ideal(F0, lex)
for j in range(3):
    # variables dz1 > dz2 > z1 > z2
    lift = lambda f: {(0, 0) + m: x for m, x in f.items()}
    total = [padd((1, lift(DA[j][l])), *[(1, pmul(lift(diff(F0[l], i)), {unit(4, i): 1})) for i in range(2)]) for l in range(2)]
    G = groebner([lift(f) for f in F0] + total, lex)
    basis = standard_basis(G, lex)
    big_ok = big_ok and basis == [(0, 0, 0, 1), (0, 0, 0, 0)]
    for i, exact in ((0, dT1[j]), (1, dT2[j])):
        for q, e in enumerate(basis):
            ez = e[2:]
            d_of = lambda f: padd(*[(1, pmul(lift(diff(f, k)), {unit(4, k): 1})) for k in range(2)])
            f = padd((1, d_of(pmul({ez: 1}, {unit(2, i): 1}))), *[(-ILEX.T[i][q][b], d_of({basis[b][2:]: 1})) for b in range(2)])
            r = remainder(f, G, lex)
            big_ok = big_ok and [r.get(b, 0) for b in basis] == [x % P for x in exact[q]]
check("derivatives from the implicit function theorem agree with the printed derivatives of T1 and T2",
      all(companion_derivative(ILEX, DA[j])[0] == [[[x % P for x in r] for r in M] for M in (dT1[j], dT2[j])] for j in range(3)))
check("the algorithm for the derivatives, a lex Groebner basis of I + dI/da_j, reproduces the derivatives of the example", big_ok)

section("3. Scattering equations and the associahedron")


def planar(n):
    """The pairs (i,j) of the non-vanishing X_ij, in lexicographic order."""
    return [(i, j) for i in range(1, n + 1) for j in range(i + 2, n + 1) if (i, j) != (1, n)]


check("numbering of the planar variables: X_ij = a_q with q = (i-1)n + j + delta_i1 - binom(i+2,2)",
      all((i - 1) * n + j + (i == 1) - (i + 2) * (i + 1) // 2 == q for n in range(4, 10) for q, (i, j) in enumerate(planar(n), 1)))


def subset_coefficients(n):
    """s_A as a linear function of X, for A inside {1, ..., n-1} or with n."""
    index = {p: q for q, p in enumerate(planar(n))}

    def two(i, j):
        out = {}
        for p, s in (((i, j + 1), 1), ((i + 1, j), 1), ((i, j), -1), ((i + 1, j + 1), -1)):
            p = tuple(sorted((((p[0] - 1) % n) + 1, ((p[1] - 1) % n) + 1)))
            if p in index:
                out[index[p]] = out.get(index[p], 0) + s
        return out
    return two


def scattering(n):
    """f_l = lim h_l/z_n at z_1 = 0, z_n-1 = 1, as {(planar index, monomial in z_2..z_n-2): c}"""
    two, out = subset_coefficients(n), []
    for l in range(1, n - 2):
        f = {}
        for A in combinations(range(2, n), l):          # z_1 = 0, and z_n is always present
            m = tuple(int(i in A) for i in range(2, n - 1))
            for i, j in combinations(A + (n,), 2):
                for q, s in two(i, j).items():
                    f[q, m] = f.get((q, m), 0) + s
        out.append({k: v for k, v in f.items() if v})
    return out


def at_kinematics(S, X):
    out = []
    for f in S:
        g = {}
        for (q, m), c in f.items():
            g[m] = (g.get(m, 0) + c * X[q]) % P
        out.append({m: v for m, v in g.items() if v})
    return out


def wrt_kinematics(S, q):
    return [{m: c % P for (r, m), c in f.items() if r == q} for f in S]


def triangulations(vertices):
    if len(vertices) < 3:
        return [()]
    a, b, out = vertices[0], vertices[-1], []
    for q in range(1, len(vertices) - 1):
        c = vertices[q]
        for u in triangulations(vertices[:q + 1]):
            for v in triangulations(vertices[q:]):
                out.append(u + v + ((a, c, b),))
    return out


def diagonals_of(t, n):
    return sorted({(x, y) for tri in t for x, y in combinations(tri, 2) if (x, y) in set(planar(n))})


def associahedron_form(n, X):
    """{J: coefficient} from the planar cubic graphs; the relative sign is -1 for each flip."""
    index = {p: q for q, p in enumerate(planar(n))}
    graphs = [tuple(diagonals_of(t, n)) for t in triangulations(tuple(range(1, n + 1)))]
    start = tuple((1, j) for j in range(3, n))
    sign, todo = {start: 1}, [start]
    known = {frozenset(g): g for g in graphs}
    while todo:
        g = todo.pop()
        for x in g:
            for h in known.values():
                if h not in sign and set(g) - {x} < set(h):
                    y = (set(h) - set(g)).pop()
                    moved = [y if d == x else d for d in g]
                    sign[h] = -sign[g] * sign_of([index[d] for d in moved])
                    todo.append(h)
    out = {}
    for g, s in sign.items():
        w = s
        for d in g:
            w = w * inv(X[index[d]]) % P
        out[tuple(index[d] for d in g)] = w % P
    return out


S4, S5 = scattering(4), scattering(5)


def expected(rows, n):
    """{(pair, monomial): coefficient} -> the format of scattering()"""
    index = {p: q for q, p in enumerate(planar(n))}
    return [{(index[p], m): c for m, terms in r.items() for p, c in terms.items()} for r in rows]


check("n = 4: f_1 = X13 - (X13 + X24) z2 and n = 5: f_1, f_2 as printed",
      S4 == expected([{(0,): {(1, 3): 1}, (1,): {(1, 3): -1, (2, 4): -1}}], 4)
      and S5 == expected([{(1, 0): {(1, 3): -1, (2, 5): -1, (3, 5): 1}, (0, 1): {(1, 3): 1, (1, 4): -1, (3, 5): -1}, (0, 0): {(1, 4): 1}},
                          {(1, 1): {(1, 4): -1, (2, 4): 1, (2, 5): -1}, (1, 0): {(1, 3): -1, (1, 4): 1, (2, 4): -1}, (0, 1): {(1, 3): 1}}], 5))
FACT = {4: 1, 5: 2, 6: 6, 7: 24}
ok_n = ok_form = ok_zero = ok_amp = ok_jacobian = ok_c = True
for n in range(4, NMAX + 1):
    X = [rnd() for _ in planar(n)]
    S, v = scattering(n), n - 3
    I = Ideal(at_kinematics(S, X))
    ok_n = ok_n and I.d == FACT[n]
    z = lambda i: {(0,) * v: 0} if i == 1 else {(0,) * v: 1} if i == n - 1 else {unit(v, i - 2): 1}
    gap = lambda i, j: padd((1, z(i)), (-1, z(j)))
    pt = product([gap(i + 1, i) if i == 1 else gap(i, i + 1) for i in range(1, n - 1)], v)       # z2 (z2-z3) ... (z_n-2 - 1)
    jac = [[diff(f, i) for i in range(v)] for f in I.F]
    base = minv(mm(I.at(pt), I.at_determinant(jac)))
    # J = subsets of planar variables; for n = 7 only a part of them is needed
    known = associahedron_form(n, X)
    subsets = list(combinations(range(len(X)), v))
    if n > 5:
        others = [J for J in subsets if J not in known]
        subsets = list(known) + RND.sample(others, min(len(others), 60 if n == 6 else 25))
        if n == 7:
            subsets = RND.sample(list(known), 20) + subsets[len(known):]
    derivative = {q: [I.at(f) for f in wrt_kinematics(S, q)] for q in {q for J in subsets for q in J}}
    signs = set()
    for J in subsets:
        D = matrix_determinant([[derivative[q][l] for q in J] for l in range(v)], I.d)
        c = trace(mm(base, D)) * (-1) ** n % P
        if J in known:
            signs.add(c * inv(known[J]) % P)
        else:
            ok_zero = ok_zero and c == 0
    ok_form = ok_form and signs == {(-1) ** n % P}
    # the amplitude: X_1j = b_j, X_ij = b_j - b_i+1 + C_ij
    index = {p: q for q, p in enumerate(planar(n))}
    x = lambda i, j: X[index[i, j]] if (i, j) in index else 0
    c_ = lambda i, j: x(i, j) + x(i + 1, j + 1) - x(i + 1, j) - x(i, j + 1)
    ok_c = ok_c and all((x(i, j) - x(1, j) + x(1, i + 1) - sum(c_(r, s) for r in range(1, i) for s in range(i + 1, j))) % P == 0 for i, j in index if i > 1)
    db = []
    for b in range(3, n):
        coefficient = {q: (int(j == b) if i == 1 else int(j == b) - int(i + 1 == b)) for (i, j), q in index.items()}
        db.append([padd(*[(c, wrt_kinematics(S, q)[l]) for q, c in coefficient.items()]) for l in range(v)])
    jb = {}
    for s in permutations(range(v)):
        if n < 7:
            jb = padd((1, jb), (sign_of(s), product([db[s[l]][l] for l in range(v)], v)))
    want = product([gap(i, j) for i in range(1, n - 2) for j in range(i + 2, n)], v)
    if n == 7:                   # compare at random points z
        for _ in range(3):
            p = [rnd() for _ in range(v)]
            ok_jacobian = ok_jacobian and (det([[value(db[b][l], p) for b in range(v)] for l in range(v)]) - (-1) ** (n + 1) * value(want, p)) % P == 0
    else:
        ok_jacobian = ok_jacobian and jb == padd(((-1) ** (n + 1), want))
    amplitude = 0
    for t in triangulations(tuple(range(1, n + 1))):
        w = 1
        for d in diagonals_of(t, n):
            w = w * inv(X[index[d]]) % P
        amplitude = (amplitude + w) % P
    ok_amp = ok_amp and (-trace(mm(base, I.at(want)))) % P == (-1) ** n * amplitude % P
check("the scattering equations have (n-3)! solutions (n <= %d)" % NMAX, ok_n)
check("the pushforward of the Parke-Taylor form is (-1)^n times the canonical form of the associahedron (n <= %d)" % NMAX, ok_form)
check("its other coefficients vanish" + (" (samples for n = 6, 7)" if NMAX > 5 else ""), ok_zero)
check("the constants c_ij: X_ij = X_1j - X_1,i+1 + C_ij", ok_c)
check("|d(J*f)/db| = (-1)^(n+1) prod (z_i - z_j), independent of b (n <= %d)" % NMAX, ok_jacobian)
check("the sum of A'_n over the solutions is (-1)^n m_n, m_n = sum over planar cubic graphs (n <= %d)" % NMAX, ok_amp)

ok = True
for n in (5, 6, 7, 8):
    zs = [rnd() for _ in range(n)]
    two, index = subset_coefficients(n), {p: q for q, p in enumerate(planar(n))}
    rows = []                                                # d h~_a / d b
    for a in range(1, n + 1):
        row = []
        for b in range(3, n):
            total = 0
            for c in range(1, n + 1):
                if c != a:
                    for q, s in two(min(a, c), max(a, c)).items():
                        i, j = planar(n)[q]
                        total += s * (int(j == b) if i == 1 else int(j == b) - int(i + 1 == b)) * inv(zs[a - 1] - zs[c - 1])
            row.append(total % P)
        rows.append(row)
    pt = 1
    for i in range(n):
        pt = pt * (zs[i] - zs[(i + 1) % n]) % P
    for q, r, s in combinations(range(1, n + 1), 3):
        left = det([rows[a - 1] for a in range(1, n + 1) if a not in (q, r, s)])
        right = (zs[q - 1] - zs[r - 1]) * (zs[r - 1] - zs[s - 1]) * (zs[s - 1] - zs[q - 1]) * inv(pt) * (-1) ** (n + q + r + s + 1)
        ok = ok and (left - right) % P == 0
check("the original scattering equations: |d h~/db| without the rows q, r, s is a Parke-Taylor factor (n <= 8)", ok)

section("4. Four and five points in detail")
X13, X24 = rnd(), rnd()
z2 = X13 * inv(X13 + X24) % P
check("n = 4: z2 = X13/(X13+X24), coefficients 1/X13 and -1/X24, and m_4 = 1/X13 + 1/X24",
      value(at_kinematics(S4, [X13, X24])[0], (z2,)) == 0
      and inv(z2 * (X13 + X24)) == inv(X13) and inv((z2 - 1) * (X13 + X24)) == -inv(X24) % P)
X13, X14, X24, X25, X35 = X = [rnd() for _ in range(5)]
I = Ideal(at_kinematics(S5, X))
Z2, Z3, ONE = (1, 0), (0, 1), (0, 0)
D1 = (X14 - X24 + X25) * (X13 - X14 - X35) % P
u, w = inv(X13 + X25 - X35), inv(X14 - X24 + X25)
y = inv(X13 - X14 - X35)
G_PRINTED = [{Z2: 1, Z3: (X14 + X35 - X13) * u % P, ONE: -X14 * u % P},
             {(0, 2): 1, Z3: (-2 + X25 * w - X35 * y - X13 * X24 * w * y) % P, ONE: X14 * (X13 - X14 + X24) * w * y % P}]
check("n = 5: the printed Groebner basis and the standard basis {z3, 1}", sorted(map(str, (sorted(g.items()) for _, g in I.G)))
      == sorted(map(str, (sorted(g.items()) for g in G_PRINTED))) and I.B == [Z3, ONE])
delta, mu = dual_basis(I)
check("the dual basis Delta_1, Delta_2 and mu = (1/Delta_1, 0)",
      delta == [{ONE: D1}, {Z3: D1, ONE: (-D1 - X14 * (X13 - X14 + X24) - X25 * X35) % P}] and mu == [inv(D1), 0])
DP = (X13 + X25 - X35) * (X14 - X24 + X25) % P
combine = lambda c, k: {ONE: c * inv(k) % P, Z2: -DP * inv(k) % P}
INV = [combine(X13 * (2 * X14 - X24 + X25) + X14 * (X25 - X35) + X24 * X35, X13 * X14),
       combine(X13 * X14 + X14 * X25 + X25 * X35, X25 * X35)]
INV.append({ONE: ((X14 + X25) * X13 * (X14 + X25) - X24 * X25 * (X13 - X14 - X35)) * inv(X14 * X24 * X25) % P,
            Z2: -(X14 + X25) * DP * inv(X14 * X24 * X25) % P})
DEN = [{Z2: 1}, {ONE: 1, Z3: P - 1}, {Z3: 1, Z2: P - 1}]
check("the three printed polynomial inverses of z2, 1-z3 and z3-z2", all(I.coordinates(pmul(q, i)) == [0, 1] for q, i in zip(DEN, INV)))
one_minus_z2 = {ONE: 1, Z2: P - 1}
first = lambda *f: I.coordinates(product(f, 2))[0]
pairs = {(1, 2): (first(one_minus_z2, INV[0]), -D1 * inv(X13 * X14)), (1, 5): (first(padd((-1, DEN[2])), INV[0], INV[1]), D1 * inv(X13 * X35)),
         (2, 3): (first(DEN[1], INV[2]), -D1 * inv(X14 * X24)), (3, 4): (first({Z2: 1}, INV[2]), -D1 * inv(X24 * X25)),
         (4, 5): (first({Z3: 1}, INV[1]), -D1 * inv(X25 * X35))}
check("the five printed coefficients of z3, which give omega_5", all(a == b % P for a, b in pairs.values()))
fz = [[diff(f, i) for i in range(2)] for f in I.F]
jac5 = padd((1, pmul(fz[0][0], fz[1][1])), (-1, pmul(fz[0][1], fz[1][0])))
fa = {q + 1: wrt_kinematics(S5, q) for q in range(5)}
pt5 = product([{Z2: 1}, {Z2: 1, Z3: P - 1}, {Z3: 1, ONE: P - 1}], 2)
row = {(1, 2): (one_minus_z2, {Z2: 1}), (1, 3): ({ONE: 1}, {ONE: 1}), (1, 4): ({ONE: P - 1}, {ONE: 1}),
       (1, 5): ({Z2: 1, Z3: P - 1}, pmul({Z2: 1}, DEN[1])), (2, 3): (DEN[1], DEN[2]), (2, 4): ({ONE: 1}, {ONE: 1}), (2, 5): ({ONE: P - 1}, {ONE: 1}),
       (3, 4): ({Z2: 1}, DEN[2]), (3, 5): ({ONE: 1}, {ONE: 1}), (4, 5): ({Z3: 1}, DEN[1])}
ok = True
for (i, j), (num, den) in row.items():
    m = padd((1, pmul(fa[i][0], fa[j][1])), (-1, pmul(fa[j][0], fa[i][1])))
    ok = ok and pmul(padd((-1, m)), den) == pmul(num, pt5)
check("the ten printed functions omega_J, times |df/dz|", ok)
mult = (X14 - X24 + X25) % P
jp = {ONE: ((X14 - X24) * (X14 + X35) - X13 * (2 * X14 - X24 + X25)) % P, Z2: mult * (X25 + X13 - X35) % P, Z3: mult * (X13 - X35 - X14) % P}
check("the printed |df/dz| for n = 5", jac5 == jp)
m5 = sum(inv(p * q) for p, q in ((X13, X14), (X14, X24), (X24, X25), (X13, X35), (X25, X35))) % P
numerator = pmul(one_minus_z2, {Z3: 1})
total = first(numerator, INV[0], padd((-1, INV[2])), padd((-1, INV[1])))
check("m_5: the coefficient of z3 is -Delta_1 times the five terms of the amplitude", total == -D1 * m5 % P)

section("5. Momentum amplituhedron and associahedron")


def bracket(M, i, j):
    return padd((1, pmul(M[0][i - 1], M[1][j - 1])), (-1, pmul(M[0][j - 1], M[1][i - 1])))


def poly(n, *terms):
    """poly(n, (c, i, j, ...)): c z_i z_j ... + ..."""
    out = {}
    for t in terms:
        m = [0] * n
        for i in t[1:]:
            m[i - 1] += 1
        out = padd((1, out), (t[0], {tuple(m): 1}))
    return out


def table(n, rows):
    return [[poly(n, *t) for t in r] for r in rows]


def planar_invariants(L, Lt, n, v):
    out = {}
    for i, j in planar(n):
        out[i, j] = padd(*[(1, pmul(bracket(L, p, q), bracket(Lt, p, q))) for p, q in combinations(range(i, j), 2)])
    return out


L4 = table(2, [[(), ((1,),), ((1,),), ((1,),)], [((-1,),), (), ((1,),), ((1,), (1, 1))]])
Lt4 = table(2, [[((1, 2),), ((-1, 2),), ((1, 2),), ()], [((1, 1), (1,)), ((-1,),), (), ((1,),)]])


def conserved(L, Lt, n):
    return all(padd(*[(1, pmul(L[a][i], Lt[b][i])) for i in range(n)]) == {} for a in range(2) for b in range(2))


Xi = planar_invariants(L4, Lt4, 4, 2)
check("n = 4: momentum conservation, X13 = z1 z2 and X24 = z2",
      conserved(L4, Lt4, 4) and Xi[1, 3] == poly(2, (1, 1, 2)) and Xi[2, 4] == poly(2, (1, 2)))
b = lambda i, j: bracket(L4, i, j)
check("n = 4: <12><34>/(<14><23>) = z1 up to a sign, so omega_4,2 = dlog z1 = dlog X13/X24",
      pmul(b(1, 2), b(3, 4)) in [padd((s, pmul(pmul(b(1, 4), b(2, 3)), {(1, 0): 1}))) for s in (1, -1)])
L5 = table(5, [[(), ((1,),), ((1,),), ((1,),), ((1,),)], [((-1,),), (), ((1,),), ((1,), (1, 1)), ((1,), (1, 1), (1, 1, 2))]])
Lt5 = table(5, [[((1, 3), (1, 4), (1, 1, 4)), ((-1, 3), (-1, 4)), ((1, 3),), ((1, 4),), ()],
                [((1,), (1, 1), (1, 1, 2), (1, 5)), ((-1,), (-1, 5)), ((1, 5),), (), ((1,),)]])
Xi = planar_invariants(L5, Lt5, 5, 5)
XP = {(1, 3): poly(5, (1, 1, 2, 3), (1, 1, 3), (1, 1, 2, 4), (-1, 1, 4, 5)), (1, 4): poly(5, (1, 1, 2, 4)),
      (2, 4): poly(5, (1, 3), (-1, 4, 5)), (2, 5): poly(5, (1, 3), (1, 1, 4), (1, 4)), (3, 5): poly(5, (-1, 1, 4, 5))}
check("n = 5: momentum conservation and the five printed generators of the ideal", conserved(L5, Lt5, 5) and Xi == XP)
order5 = [(1, 3), (1, 4), (2, 4), (2, 5), (3, 5)]
GEN = [padd((1, {(0,) * 5: X[q]}), (-1, Xi[p])) for q, p in enumerate(order5)]
I = Ideal(GEN, lex)
z5, one = unit(5, 4), (0,) * 5
i13, i14, _, i25, i35 = map(inv, X)
E1 = inv(X24 * (X14 - X24 + X25))
E2 = (X13 - X14 + X24) % P
E3 = inv(X13 * E2)
G5 = [{unit(5, 0): 1, z5: X14 * X25 * E1 % P, one: (X14 * X25 + X13 * (X24 - X25)) * E1 % P},
      {unit(5, 1): 1, z5: X14 * i35 % P},
      {unit(5, 2): 1, z5: -X14 * X25 * i13 % P, one: -(X13 * X24 + X14 * X35 - X24 * X35) * i13 % P},
      {unit(5, 3): 1, z5: -X14 * X25 * (X14 - X24) * E3 % P, one: -(X35 * (X14 - X24) ** 2 + X13 * X24 * (X14 - X24 + X25)) * E3 % P},
      {(0, 0, 0, 0, 2): 1, z5: (X13 * (X24 - X25) - X24 * X35 + X14 * (X25 + X35)) * i14 * i25 % P, one: -E2 * X35 * i14 * i25 % P}]
check("the printed lex Groebner basis and the standard basis {z5, 1}", [g for _, g in I.G] == G5 and I.B == [z5, one])
TP = [[[(X14 - X24) * X35 * E1, -E2 * X35 * E1], [-X14 * X25 * E1, -(X13 * X24 - X13 * X25 + X14 * X25) * E1]],
      [[(X13 * (X24 - X25) - X24 * X35 + X14 * (X25 + X35)) * i25 * i35, -E2 * i25], [-X14 * i35, 0]],
      [[(1 - X14 * i13) * X25, E2 * X35 * i13], [X14 * X25 * i13, X24 + (X14 - X24) * X35 * i13]],
      [[X14 * X25 * i13, (X14 - X24) * X35 * i13],
       [X14 * (X14 - X24) * X25 * E3, (X35 * (X14 - X24) ** 2 + X13 * X24 * (X14 - X24 + X25)) * E3]],
      [[(X13 * (X25 - X24) + X24 * X35 - X14 * (X25 + X35)) * i14 * i25, E2 * X35 * i14 * i25], [1, 0]]]
reduced = lambda M: [[x % P for x in r] for r in M]
check("the five printed companion matrices", [t == reduced(p) for t, p in zip(I.T, TP)] == [True] * 5)


def solutions(X):
    """The two printed solutions, for values where Delta is a square."""
    X13, X14, X24, X25, X35 = X
    disc = ((X13 * X24 - X13 * X25 + X14 * X25 - X14 * X35 + X24 * X35) ** 2 + 4 * X13 * X24 * X35 * (X14 - X24 + X25)) % P
    r = pow(disc, (P + 1) // 4, P)
    if r * r % P != disc:
        return None
    out = []
    for s in (r, -r):
        e = -s + X13 * (X24 + X25) - X14 * (X25 - X35) - X24 * X35
        out.append([(s - X13 * (X24 - X25) - X14 * (X25 - X35) - X24 * X35) * inv(2 * X24 * (X14 - X24 + X25)) % P,
                    (s + X13 * (X24 - X25) + X14 * (X25 + X35) - X24 * X35) * inv(2 * X25 * X35) % P,
                    e * inv(2 * X13) % P,
                    ((X14 - X24) * e + 2 * X13 * X24 * X25) * inv(2 * X13 * (X13 - X14 + X24)) % P,
                    (-s - X13 * (X24 - X25) - X14 * (X25 + X35) + X24 * X35) * inv(2 * X14 * X25) % P])
    return out


found = None
while found is None:
    XS = [rnd() for _ in range(5)]
    found = solutions(XS)
check("the printed solutions with square roots satisfy the five equations",
      all((value(Xi[p], sol) - x) % P == 0 for sol in found for p, x in zip(order5, XS)))
OT = mm(minv(I.T[0]), minv(I.T[1]))
OP = reduced([[X25 * i13, (X14 - X24) * X35 * i13 * i14],
              [(X14 - X24) * X25 * E3, (X35 * (X14 - X24) ** 2 + X13 * X24 * (X14 - X24 + X25)) * E3 * i14]])
check("omega(T) = (T1 T2)^-1 as printed", OT == OP)
dT = [companion_derivative(I, [{one: 1} if l == q else {} for l in range(5)])[0] for q in range(5)]
comm = lambda i, j: ma(mm(dT[i][0], dT[j][1]), mm(dT[i][1], dT[j][0]), -1)
check("the printed matrix of derivatives for J = {1,2}", comm(0, 1) == reduced([[E1, 0], [(X24 - X25) * E1 * i35, 0]]))
want5 = {(0, 1): inv(X13 * X14), (0, 4): -inv(X13 * X35), (1, 2): inv(X14 * X24), (2, 3): inv(X24 * X25), (3, 4): inv(X25 * X35)}
push = {J: trace(mm(OT, comm(*J))) for J in combinations(range(5), 2)}
ok2 = all(push[J] == want5.get(J, 0) % P for J in push)
check("the pushforward of omega_5,2 = dlog z1 ^ dlog z2 is the associahedron form", ok2)


def dlog_ratio(M, up, down):
    """dz-coefficients of dlog of a ratio of brackets, evaluated on the companion matrices"""
    out = []
    for i in range(5):
        t = [[0] * I.d for _ in range(I.d)]
        for s, group in ((1, up), (-1, down)):
            for p, q in group:
                f = bracket(M, p, q)
                t = ma(t, mm(I.at(diff(f, i)), minv(I.at(f))), s)
        out.append(t)
    return out


dZ = [companion_derivative(I, [{one: 1} if l == q else {} for l in range(5)])[1] for q in range(5)]
FORMS = {}
for label, M in (("2", L5), ("3", Lt5)):
    u = dlog_ratio(M, ((1, 2), (3, 4)), ((1, 4), (2, 3)))
    w = dlog_ratio(M, ((1, 3), (4, 5)), ((1, 5), (3, 4)))

    def along(form, q):
        out = [[0] * I.d for _ in range(I.d)]
        for i in range(5):
            out = ma(out, mm(form[i], dZ[q][i]))
        return out
    U, V = [along(u, q) for q in range(5)], [along(w, q) for q in range(5)]
    FORMS[label] = {(i, j): trace(ma(mm(U[i], V[j]), mm(U[j], V[i]), -1)) for i, j in combinations(range(5), 2)}
check("omega_5,2 and omega_5,3 from cross-ratios: both pushforwards are the associahedron form, so half of the sum is as well",
      all(FORMS[q][J] == want5.get(J, 0) % P for q in FORMS for J in push))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
