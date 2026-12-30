# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2610.06772
"de Sitter Wavefunction from Quadrangular Polylogarithms: Polygon Graphs"
by L. Ferro, T. Lukowski, S. Paranjape, L. Ren, M. Spradlin, A. Volovich, H.-C. Weng and Y.-Q. Zhang.

Run:   python check_2610.06772.py        (polygons with up to 4 sites)
       python check_2610.06772.py 2      (up to 2; 2, 3 and 4 are possible)

Needs Python 3.8 or newer and nothing else.  Symbols are compared modulo the prime 2^61 - 1, after
contracting each entry with random numbers.  Functions are compared numerically.
"""
import math
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations

T0 = time.time()
if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] not in ("2", "3", "4")):
    print("usage: python check_2610.06772.py [n]   with n = 2, 3 or 4")
    sys.exit(2)
NMAX = int(sys.argv[1]) if len(sys.argv) == 2 else 4
RND = random.Random(2610)
PRIME = 2 ** 61 - 1
passed = failed = 0


def section(title):
    print("\n" + title, flush=True)


def check(text, ok):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print("  %s  %s" % ("PASS" if ok else "FAIL", text), flush=True)


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1, abs(a), abs(b))


# ------------------------------------------------- products of the cluster variables Delta_xy
# Vertices are the numbers 1, 2, ... and -1, -2, ... for the barred ones.  A letter is a pair (a, b) with
# 0 < a < b for Delta_ab or (a, -b) for Delta_{a bar b}.  A product is (sign, (letter, power), ...).
def times(*ms):
    sign, powers = 1, defaultdict(int)
    for m in ms:
        sign *= m[0]
        for p, k in m[1:]:
            powers[p] += k
    return (sign,) + tuple(sorted((p, k) for p, k in powers.items() if k))


def inverse(m):
    return (m[0],) + tuple((p, -k) for p, k in m[1:])


def D(x, y):
    a, b = abs(x), abs(y)
    if a == b:
        raise ValueError("a main diagonal, or no chord")
    sign, letter = (1, (a, b)) if a < b else (-1, (b, a))
    return (sign, ((letter if (x > 0) == (y > 0) else (letter[0], -letter[1])), 1))


def q(a, b, c, d):
    """The cross-ratio q_{abcd} = Delta_ab Delta_cd / (Delta_bc Delta_da)."""
    return times(D(a, b), D(c, d), inverse(times(D(b, c), D(d, a))))


def w(a, b):
    return times((-1,), D(a, b), inverse(D(a, -b)))


POINT, WEIGHT, TABLE = {}, {}, {}


def minor(p):
    for i in p:
        if abs(i) not in POINT:
            POINT[abs(i)] = RND.randrange(PRIME)
    v = POINT[abs(p[1])] - POINT[p[0]]
    return (v if p[1] > 0 else 1 - v) % PRIME


def modular(m):
    v = m[0]
    for p, k in m[1:]:
        v = v * pow(minor(p), k % (PRIME - 1), PRIME) % PRIME
    return v % PRIME


def up_to_sign(v):
    return min(v, PRIME - v)


@lru_cache(None)
def one_minus(m):
    """1 - m as a list of (letter, power).  The numerator is recognised if it is 1, a letter or a product of
    two letters; otherwise it becomes a new letter."""
    labels = sorted({abs(i) for p, _ in m[1:] for i in p})
    if tuple(labels) not in TABLE:
        pairs = [p for a, b in combinations(labels, 2) for p in ((a, b), (a, -b))]
        t = {1: ()}
        t.update({up_to_sign(minor(p)): (p,) for p in pairs})
        t.update({up_to_sign(minor(a) * minor(b) % PRIME): (a, b) for i, a in enumerate(pairs) for b in pairs[i:]})
        TABLE[tuple(labels)] = t
    below = (1,) + tuple((p, -k) for p, k in m[1:] if k < 0)
    v = up_to_sign((1 - modular(m)) * modular(below) % PRIME)
    if v == 0:
        raise ValueError("1 - z = 0")
    return tuple((a, 1) for a in TABLE[tuple(labels)].get(v, (v,))) + tuple((p, -k) for p, k in below[1:])


def number(k, letters):
    """The entry log(product of letters) at position k."""
    total = 0
    for a, power in letters:
        if (k, a) not in WEIGHT:
            WEIGHT[k, a] = RND.randrange(PRIME)
        total += power * WEIGHT[k, a]
    return total


@lru_cache(None)
def li_symbol(ms, zs, A):
    """Symbol of the multiple polylogarithm Li_{m_1...m_d}(z_1, ..., z_d), sum over n_1 < ... < n_d."""
    if not ms:
        return 1
    k, B, total = A[-1], A[:-1], 0
    for i, m in enumerate(ms):
        z = zs[i]
        if m > 1:
            total += li_symbol(ms[:i] + (m - 1,) + ms[i + 1:], zs, B) * number(k, z[1:])
            continue
        left = zs[1:] if i == 0 else zs[:i - 1] + (times(zs[i - 1], z),) + zs[i + 1:]
        rest = ms[:i] + ms[i + 1:]
        log1 = number(k, one_minus(z))
        total -= li_symbol(rest, left, B) * log1
        if i + 1 < len(ms):
            total += li_symbol(rest, zs[:i] + (times(z, zs[i + 1]),) + zs[i + 2:], B) * (log1 - number(k, z[1:]))
    return total % PRIME


@lru_cache(None)
def li_symbol(ms, zs, A):
    """Symbol of the multiple polylogarithm Li_{m_1...m_d}(z_1, ..., z_d), sum over n_1 < ... < n_d."""
    if not ms:
        return 1
    k, B, total = A[-1], A[:-1], 0
    for i, m in enumerate(ms):
        z = zs[i]
        if m > 1:
            total += li_symbol(ms[:i] + (m - 1,) + ms[i + 1:], zs, B) * number(k, z[1:])
            continue
        left = zs[1:] if i == 0 else zs[:i - 1] + (times(zs[i - 1], z),) + zs[i + 1:]
        rest = ms[:i] + ms[i + 1:]
        log1 = number(k, one_minus(z))
        total -= li_symbol(rest, left, B) * log1
        if i + 1 < len(ms):
            total += li_symbol(rest, zs[:i] + (times(z, zs[i + 1]),) + zs[i + 2:], B) * (log1 - number(k, z[1:]))
    return total % PRIME


# ------------------------------------------------- numerical values
@lru_cache(None)
def poles(ms, zs):
    """Li_{m_1...m_d}(z_1, ..., z_d) as an iterated integral on [0, 1]: the list of the forms dt/(a - t), with
    None for dt/t, the innermost one first; a = 1/(z_i z_{i+1} ... z_d)."""
    out = []
    for i, m in enumerate(ms):
        out += [1 / math.prod(zs[i:])] + [None] * (m - 1)
    return out


@lru_cache(None)
def li(ms, zs, order=60):
    """Value of the multiple polylogarithm on the main branch, for all arguments for which no pole lies on the
    path: Taylor series around several points between 0 and 1."""
    forms = poles(ms, zs)
    bad = [a for a in forms if a is not None]
    if any(abs(a.imag) < 1e-13 and 0 < a.real <= 1 for a in map(complex, bad)):
        raise ValueError("a pole on the path")
    start = [1.0] + [0.0] * len(forms)
    c = 0.0
    while c < 1:
        radius = min([abs(a - c) for a in bad] + ([c] if c else []))
        step = min(1 - c, 0.5 * radius)
        series = [1.0] + [0.0] * order
        ends = [1.0]
        for f, first in zip(forms, start[1:]):
            new, g = [first], 0.0                  # coefficients times powers of the step
            if f is None and c == 0:
                new += [series[j] / j for j in range(1, order + 1)]
            else:
                b = step / (f - c if f is not None else c)
                s = b if f is not None else -b
                for j in range(order):
                    g = b * series[j] + s * g
                    new.append(g / (j + 1))
            series = new
            ends.append(sum(new))
        start, c = ends, (1.0 if step == 1 - c else c + step)
    return start[-1]


class Point:
    """Numerical values of the letters for given differences z_a - z_1."""

    def __init__(self, z):
        self.z = z

    def value(self, m):
        v = m[0]
        for (a, b), k in m[1:]:
            d = self.z[abs(b)] - self.z[a]
            v = v * (d if b > 0 else 1 - d) ** k
        return v


# ------------------------------------------------- weighted symbols
# A word is a tuple of (product, weight).  Linear combinations are dictionaries.
def dot(a, b):
    return (times(a[0], b[0]), a[1] + b[1])


@lru_cache(None)
def star_words(u, v):
    if not u or not v:
        return {u + v: 1}
    out = defaultdict(int)
    for first, rest in ((u[0], star_words(u[1:], v)), (v[0], star_words(u, v[1:])), (dot(u[0], v[0]), star_words(u[1:], v[1:]))):
        for w, c in rest.items():
            out[(first,) + w] += c
    return dict(out)


def star(S, T):
    out = defaultdict(int)
    for u, a in S.items():
        for v, b in T.items():
            for w, c in star_words(u, v).items():
                out[w] += a * b * c
    return {w: c for w, c in out.items() if c}


def quadrangles(P):
    """Quadrangles that contain the root edge (first, last), with the three polygons on their other sides."""
    for i in range(1, len(P) - 2, 2):
        for j in range(i + 1, len(P) - 1, 2):
            yield (P[0], P[i], P[j], P[-1]), (P[:i + 1], P[i:j + 1], P[j:])


def name(labels, p):
    """Label at position p of the 4n-gon (a_1, ..., a_2n, bar a_1, ..., bar a_2n)."""
    h = len(labels)
    return labels[p - 1] if p <= h else -labels[p - h - 1]


@lru_cache(None)
def branch(labels, P):
    """T^A of an alternating polygon, given by its positions, whose root edge is (first, last)."""
    if len(P) == 2:
        return {(): 1}
    out = defaultdict(int)
    for quad, parts in quadrangles(P):
        letter = q(*[name(labels, p) for p in quad])
        for u, c in star(star(branch(labels, parts[0]), branch(labels, parts[1])), branch(labels, parts[2])).items():
            if P[0] % 2 == 1:
                out[u + ((inverse(letter), 1),)] -= c
            else:
                out[u + ((letter, 1),)] += c
                if u:
                    out[u[:-1] + (dot(u[-1], (letter, 1)),)] += c
    return {u: c for u, c in out.items() if c}


def crB(labels, S):
    """The letter of a central polygon, given by the positions of the first half of its vertices."""
    k, h = len(S) // 2, len(labels)
    S = list(S) + [p + h for p in S]
    if S[0] % 2 == 0:
        S = S[1:] + S[:1]
    v = [name(labels, p) for p in S] * 2
    return times(((-1) ** (k + 1),), *[D(v[2 * j - 1], v[2 * j]) for j in range(1, k + 1)],
                 *[inverse(D(v[2 * j], v[2 * j + 1])) for j in range(1, k + 1)])


def centrals(h):
    """First halves of the central polygons of the polygon with 2h vertices."""
    for k in range(1, h // 2 + 1):
        for S in combinations(range(1, h + 1), 2 * k):
            if all((b - a) % 2 == 1 for a, b in zip(S, S[1:])):
                yield S


def sides(S, h):
    ends = list(S) + [S[0] + h]
    return [tuple(range(a, b + 1)) for a, b in zip(ends, ends[1:])]


def one_central(labels, S):
    """Sum of t^B over the partial quadrangulations with central polygon S."""
    F = {(): 1}
    for P in sides(S, len(labels)):
        F = star(F, branch(labels, P))
    letter = (crB(labels, S), len(S) // 2)
    return {u + (letter,): (-1) ** (len(labels) // 2) * c for u, c in F.items()}


@lru_cache(None)
def TB(labels):
    """The weighted symbol T^B of (a_1, ..., a_2n, bar a_1, ..., bar a_2n), labels = (a_1, ..., a_2n)."""
    out = defaultdict(int)
    for S in centrals(len(labels)):
        for u, c in one_central(labels, S).items():
            out[u] += c
    return {u: c for u, c in out.items() if c}


def word_symbol(u, A):
    return li_symbol(tuple(m for _, m in u), tuple(z for z, _ in u), A)


def sym(T, A):
    """Contracted symbol of Li(T)."""
    return sum(c * word_symbol(u, A) for u, c in T.items()) % PRIME


def num(T, at):
    return sum(c * li(tuple(m for _, m in u), tuple(at.value(z) for z, _ in u)) for u, c in T.items())


# ------------------------------------------------- wavefunction coefficients from tubings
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


@lru_cache(None)
def tubing_symbol(G):
    """Symbol of the wavefunction coefficient from the differential equations of the tubings, normalised by
    psi_1 = log X_1 for one site without edges: {word of linear functions: coefficient}."""
    terms = []
    for sign, E in G.cuts():

        @lru_cache(None)
        def F(tau):
            if not tau:
                return {(): 1}
            out = defaultdict(int)
            for T in tau:
                R = G.region(E, tau, T)
                for S in [T] + G.children(tau, T):
                    for u, a in F(tuple(U for U in tau if U != S)).items():
                        out[u + (R,)] += a if S == T else -a
            return {u: c for u, c in out.items() if c}

        terms += [(sign, F(tau)) for tau in G.maximal(E)]
    return add(*terms)


def cycle(n):
    return Graph("C%d" % n, n, tuple((i, (i + 1) % n) for i in range(n)))


def path(n):
    return Graph("P%d" % n, n, tuple((i, i + 1) for i in range(n - 1)))


def tubing_flat(G, x):
    """The flat-space coefficient as a sum over cuts and tubings."""
    return sum(sign / math.prod(value(G.H(E, T), x) for T in tau) for sign, E in G.cuts() for tau in G.maximal(E))


def gap_forms(n):
    """X Delta_{a a+1} for a = 1, ..., 2n-1, and X Delta_{1 bar 2n}, in terms of X_1..X_n, Y_12, ..., Y_n1."""
    out = []
    for i in range(n):
        v = [0] * (2 * n)
        v[i] = 1
        v[n + i] += 1
        v[n + (i - 1) % n] += 1
        out.append(tuple(v))
        out.append(tuple(-2 if a == n + i else 0 for a in range(2 * n)))
    return out


@lru_cache(None)
def dictionary(n):
    """Linear function -> letter, for the variables X Delta; the sum of all X is the letter None."""
    gaps = gap_forms(n)
    total = tuple(map(sum, zip(*gaps)))
    out = {total: None}
    for a, b in combinations(range(1, 2 * n + 1), 2):
        v = tuple(map(sum, zip(*gaps[a - 1:b - 1])))
        out[v] = (a, b)
        out[tuple(s - t for s, t in zip(total, v))] = (a, -b)
    return out


def positions(n, x):
    """The numbers z_a - z_1 at a point x = (X_1, ..., X_n, Y_12, ..., Y_n1)."""
    total, z = sum(x[:n]), {1: 0 * x[0]}
    for a, g in enumerate(gap_forms(n)[:-1], 1):
        z[a + 1] = z[a] + value(g, x) / total
    return z


def polygon_number(n, A):
    """Contracted symbol of the polygon from the tubings, in the letters Delta and X."""
    names = dictionary(n)
    total = 0
    for u, c in tubing_symbol(cycle(n)).items():
        for k, a in zip(A, u):
            letters = (("X", 1),) + (((names[a], 1),) if names[a] else ())
            c = c * number(k, letters) % PRIME
        total += c
    return total % PRIME


def gauss(m):
    """Nodes and weights of Gauss-Legendre integration on [0, 1]."""
    out = []
    for i in range(m):
        x = math.cos(math.pi * (i + 0.75) / (m + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, m + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = m * (x * p1 - p0) / (x * x - 1)
            step = p1 / dp
            x -= step
            if abs(step) < 1e-15:
                break
        out.append(((1 - x) / 2, 1 / ((1 - x * x) * dp * dp)))
    return out


def half_line(step, low, high):
    """Nodes and weights on [0, infinity): the trapezoidal rule in u for x = exp(u)."""
    us = [low + step * i for i in range(int((high - low) / step) + 1)]
    return [(math.exp(u), step * math.exp(u)) for u in us]


def li2(x):
    if x > 1:
        raise ValueError("dilogarithm with argument larger than 1")
    if x < -1:
        return -math.pi ** 2 / 6 - math.log(-x) ** 2 / 2 - li2(1 / x)
    if x < 0:
        return -li2(x / (x - 1)) - math.log(1 - x) ** 2 / 2
    if x == 1:
        return math.pi ** 2 / 6
    if x > 0.5:
        return math.pi ** 2 / 6 - math.log(x) * math.log(1 - x) - li2(1 - x)
    s, p = 0.0, 1.0
    for k in range(1, 60):
        p *= x
        s += p / k ** 2
    return s


def merged(n, x):
    """The recursion of the polygon: (coefficient, arguments of psi_{n-1}, letters, first label removed)."""
    X, Y, out = list(x[:n]), list(x[n:]), []

    def Xpm(j, s, t):
        return X[j] + s * Y[j - 1] + t * Y[j]

    for j in range(n):
        new = list(X)
        new[j - 1] = new[j - 1] + Xpm(j, 1, -1) / 2
        new[(j + 1) % n] = new[(j + 1) % n] + Xpm(j, -1, 1) / 2
        edge = [-Xpm(j, -1, -1) / 2]
        edges = Y[1:n - 1] + edge if j == 0 else Y[:j - 1] + edge + Y[j + 1:]
        out.append((1, new[:j] + new[j + 1:] + edges,
                    ((Xpm(j, 1, -1), 1), (Xpm(j, -1, 1), 1), (Xpm(j, -1, -1), -1), (Xpm(j, 1, 1), -1)), 2 * j + 1))
        k = (j + 1) % n
        if k:
            sites, edges = X[:j] + [X[j] + X[k]] + X[k + 1:], Y[:j] + Y[j + 1:]
        else:
            sites, edges = X[1:n - 1] + [X[j] + X[0]], Y[1:n - 1] + Y[:1]
        out.append((-1, sites + edges, ((Xpm(j, 1, -1), 1), (Xpm(k, -1, 1), 1), (Xpm(j, 1, 1), -1), (Xpm(k, 1, 1), -1)), 2 * j + 2))
    return out


def psi_recursive(n, x, nodes):
    """psi_n without polylogarithms: the recursion integrated along X_v + t from t = infinity, where psi_n vanishes."""
    if n == 1:
        return math.log(x[0] / (x[0] + 2 * x[1]))
    total, size = 0.0, sum(x[:n]) / n
    for u, wt in nodes:
        t = size * u / (1 - u)
        s = sum(c * sum(k / a for a, k in letters) * psi_recursive(n - 1, new, nodes)
                for c, new, letters, _ in merged(n, [a + t for a in x[:n]] + list(x[n:])))
        total -= wt * size / (1 - u) ** 2 * s
    return total


def beside(n, x, side):
    """QLi^B_n with a small imaginary part of the X."""
    return num(TB(full(n)), Point(positions(n, [complex(a, side * 1e-7 * (1 + 0.3 * i)) if i < n else a for i, a in enumerate(x)])))


def QLiB(n, x):
    """QLi^B_n at energies x; if a single term is on a branch cut, the mean of the values on the two sides."""
    try:
        return num(TB(full(n)), Point(positions(n, x)))
    except ValueError:
        return (beside(n, x, 1) + beside(n, x, -1)) / 2


def without(n, i):
    """The labels 1, ..., 2n without i and i+1; for i = 2n they are 3, ..., 2n-1, bar 2."""
    return tuple(a for a in range(1, 2 * n + 1) if a not in (i, i + 1)) if i < 2 * n else tuple(range(3, 2 * n)) + (-2,)


def lab(n, i):
    """Label with number i in the cyclic order, i = 0, ..., 4n+1."""
    return name(tuple(range(1, 2 * n + 1)), (i - 1) % (4 * n) + 1)


def around(n, i):
    return [lab(n, i + a) for a in (-1, 0, 1, 2)]


def QLi1(sign, quad, k):
    """Contracted symbol of QLi^+_1 = log(1-q) and QLi^-_1 = -log(1-1/q)."""
    return number(k, one_minus(q(*quad))) if sign > 0 else -number(k, one_minus(inverse(q(*quad))))


def full(n):
    return tuple(range(1, 2 * n + 1))


def equal_up_to_sign(*ms):
    return times(*ms)[1:] == ()


SLOTS = tuple(range(1, NMAX + 1))
UP_TO = "n = 1 to %d" % NMAX
FROM2 = "n = 2 to %d" % NMAX if NMAX > 2 else "n = 2"

section("1. Cluster algebras of type B")


def crosses(h, p, r):
    """Whether the chords of two letters, or their images under the rotation, cross in the polygon with 2h vertices."""

    def images(c):
        a, b = c[0], c[1] if c[1] > 0 else -c[1] + h
        return [{a, b}, {(a + h - 1) % (2 * h) + 1, (b + h - 1) % (2 * h) + 1}]

    for s in images(p):
        a, b = sorted(s)
        for t in images(r):
            c, d = sorted(t)
            if a < c < b < d or c < a < d < b:
                return True
    return False


def all_letters(h):
    """The variables on 2h points: boundary, main diagonals, others."""
    edges = [(a, a + 1) for a in range(1, h)] + [(1, -h)]
    mains = [(a, -a) for a in range(1, h + 1)]
    rest = [p for a, b in combinations(range(1, h + 1), 2) for p in ((a, b), (a, -b)) if p not in edges]
    return edges, mains, rest


counts = []
for m in range(1, 6):
    edges, mains, rest = all_letters(m + 1)
    chords = mains + rest
    good = {p: {r for r in chords if r != p and not crosses(m + 1, p, r)} for p in chords}
    found = []

    def extend(chosen, options):
        if not options and not any(set(chosen) <= good[r] for r in chords):
            found.append(chosen)
        for i, p in enumerate(options):
            extend(chosen + [p], [r for r in options[i + 1:] if r in good[p]])

    extend([], chords)
    counts.append((len(chords), len(edges), len(found), {len(c) for c in found}, {sum(p in mains for p in c) for c in found}))
check("m(m+1) mutable and m+1 frozen variables, binom(2m, m) clusters with m variables each, m = 1 to 5",
      [c[:4] for c in counts] == [(m * (m + 1), m + 1, math.comb(2 * m, m), {m}) for m in range(1, 6)])
check("every cluster contains exactly one main diagonal", all(c[4] == {1} for c in counts))
quads = [[lab(3, i) for i in c] for c in combinations(range(1, 12), 4) if c[3] - c[0] < 6]
check("q_{ijkl} = q_{bar i bar j bar k bar l} and 1 - q_{ijkl} = q_{ikjl} for all i, j, k, l in one half of the 12-gon",
      all(q(*c) == q(*[-i for i in c]) and (1 - modular(q(*c)) - modular(q(c[0], c[2], c[1], c[3]))) % PRIME == 0 for c in quads))
check("the self-conjugate cross-ratio is the square of w_ab", all(
    times(D(a, b), D(-a, -b), inverse(times(D(b, -a), D(-b, a)))) == times(w(a, b), w(a, b)) for a, b in combinations(range(1, 7), 2)))
fan = [(1, -1), (1, 4), (2, 4)]
check("the example of B_3: compatible variables, q_1234 = - Delta_12 Delta_34 / (Delta_23 Delta_14), w_14 = - Delta_14 / Delta_{bar 1 4}",
      not any(crosses(4, a, b) for a, b in combinations(fan, 2)) and
      q(1, 2, 3, 4) == (-1, ((1, 2), 1), ((1, 4), -1), ((2, 3), -1), ((3, 4), 1)) and w(1, 4) == (-1, ((1, -4), -1), ((1, 4), 1)))

section("2. Weighted symbols")


@lru_cache(None)
def quadrangulations(size):
    return 1 if size == 2 else sum(math.prod(quadrangulations(len(p)) for p in parts) for _, parts in quadrangles(tuple(range(size))))


def by_type(n):
    out = defaultdict(int)
    for S in centrals(2 * n):
        out[len(S) // 2, max(len(p) for p in sides(S, 2 * n))] += math.prod(quadrangulations(len(p)) for p in sides(S, 2 * n))
    return dict(out)


check("1, 5 and 28 partial quadrangulations for n = 1, 2, 3", [sum(by_type(n).values()) for n in (1, 2, 3)] == [1, 5, 28])
check("the 28 are 18 with a thin and 3 with a thick central quadrilateral, 6 with a central octagon, and the 12-gon",
      by_type(3) == {(1, 6): 18, (1, 4): 3, (2, 4): 6, (3, 2): 1})


def Q(text):
    """'234a' -> q_{2 3 4 bar 1}; the letters a, b, ... stand for bar 1, bar 2, ..."""
    return q(*["abcdef".index(c) * -1 - 1 if c in "abcdef" else int(c) for c in text])


def W(*letters):
    return tuple(letters)


def L(*factors, weight=1):
    return (times(*factors), weight)


check("n = 1: T^B = -[1/w_12, 1]", TB((1, 2)) == {W(L(inverse(w(1, 2)))): -1})
printed2 = {W(L(Q("234a")), L(inverse(w(1, 2)))): 1, W(L(inverse(Q("34ab"))), L(w(2, 3))): -1, W(L(Q("4abc")), L(inverse(w(3, 4)))): 1,
            W(L(inverse(Q("1234"))), L(inverse(w(1, 4)))): -1, W(L(w(2, 3), inverse(Q("34ab")), weight=2)): 1}
check("n = 2: the five printed words", TB(full(2)) == printed2)
T3 = TB(full(3))
i12, i14 = L(inverse(w(1, 2))), L(inverse(w(1, 4)))
C1 = {W(L(Q("2345")), L(Q("256a")), i12): -1, W(L(Q("2345"), Q("256a"), weight=2), i12): -1}
L1 = {W(L(Q("456a")), L(inverse(Q("1234"))), i14): 1, W(L(inverse(Q("1234"))), L(Q("456a")), i14): 1,
      W(L(Q("456a"), inverse(Q("1234")), weight=2), i14): 1}
O1 = {W(L(Q("456a")), L(w(2, 3), inverse(Q("34ab")), weight=2)): -1}
P1 = {W(L(w(2, 3), inverse(times(Q("3456"), Q("36ab"))), weight=3)): -1}
check("n = 3: the printed terms for C_1, L_1, O_1 and P", all(T3.get(u) == c for part in (C1, L1, O1, P1) for u, c in part.items()) and
      one_central(full(3), (1, 4)) == L1 and one_central(full(3), (1, 2, 3, 4)) == O1 and one_central(full(3), full(3)) == P1)
check("all words of T^B have weight n, %s" % UP_TO, all(sum(m for _, m in u) == n for n in SLOTS for u in TB(full(n))))
print("        partial quadrangulations and words: " + ", ".join("%d and %d" % (sum(by_type(n).values()), len(TB(full(n)))) for n in SLOTS))


def rewritten(R):
    """The other form of T^A, a sum over all root polygons Q."""
    out, labels = defaultdict(int), full(9)
    for r in range(1, len(R) // 2):
        for inner in combinations(range(1, len(R) - 1), 2 * r):
            S = (0,) + inner + (len(R) - 1,)
            if any((b - a) % 2 == 0 for a, b in zip(S, S[1:])) or (R[0] % 2 == 1 and r > 1):
                continue
            F = {(): 1}
            for a, b in zip(S, S[1:]):
                F = star(F, branch(labels, R[a:b + 1]))
            v = [R[i] for i in S]
            qQ = times(*[q(v[0], v[2 * i - 1], v[2 * i], v[2 * i + 1]) for i in range(1, r + 1)])
            letter, c0 = ((qQ, r), 1) if R[0] % 2 == 0 else ((inverse(qQ), 1), -1)
            for u, c in F.items():
                out[u + (letter,)] += c0 * c
    return {u: c for u, c in out.items() if c}


branches = [tuple(range(a, a + 2 * h)) for h in range(2, 6) for a in (1, 2)]
check("the rewritten branches: a sum over all root polygons, up to 10 vertices, both parities",
      all(rewritten(R) == branch(full(9), R) for R in branches))


def K(T):
    """The coproduct without the part E: {weighted word: contracted logarithm}."""
    out = defaultdict(int)
    for u, c in T.items():
        for i, (z, m) in enumerate(u):
            if m > 1:
                out[u[:i] + ((z, m - 1),) + u[i + 1:]] += c * number(1, z[1:])
                continue
            log1 = number(1, one_minus(z))
            if i:
                out[u[:i - 1] + ((times(u[i - 1][0], z), u[i - 1][1]),) + u[i + 1:]] -= c * log1
            if i + 1 < len(u):
                out[u[:i] + ((times(z, u[i + 1][0]), u[i + 1][1]),) + u[i + 2:]] += c * (log1 - number(1, z[1:]))
    return {u: v % PRIME for u, v in out.items() if v % PRIME}


def K_star(KU, V):
    out = defaultdict(int)
    for u, a in KU.items():
        for v, b in V.items():
            for x, c in star_words(u, v).items():
                out[x] += a * b * c
    return out


ok = True
for U, V in (({W(L(Q("2345")), L(w(1, 2), weight=2)): 1}, {W(L(Q("1234"))): 1}),
             ({W(L(Q("2345"))): 2, W(L(w(3, 4), weight=2)): 1}, {W(L(Q("1236"), weight=3), L(Q("3456"))): 1})):
    left, a, b = K(star(U, V)), K_star(K(U), V), K_star(K(V), U)
    ok = ok and all((left.get(u, 0) - a.get(u, 0) - b.get(u, 0)) % PRIME == 0 for u in set(left) | set(a) | set(b))
check("K obeys the Leibniz rule for the quasi-shuffle product", ok)
check("K annihilates the branches, up to 10 vertices", all(not K(branch(full(9), R)) for R in branches))
check("K annihilates T^B, %s, already for weighted words" % UP_TO, all(not K(TB(full(n))) for n in SLOTS))
ok = True
for n in range(2, NMAX + 1):
    E, expected = defaultdict(int), defaultdict(int)
    for u, c in TB(full(n)).items():
        if u[0][1] == 1:
            E[u[1:], u[0][0]] += c
    for i in range(1, 2 * n + 1):
        quad = q(*around(n, i))
        for u, c in TB(without(n, i)).items():
            expected[u, quad if i % 2 == 1 else inverse(quad)] += -c if i % 2 == 1 else c
    ok = ok and {k: c for k, c in E.items() if c} == dict(expected)
check("E T^B is the sum over the 2n boundary quadrilaterals, %s, for weighted words" % FROM2, ok)


def at_polygon(P):
    """The function i -> P(i) for a polygon given as a list."""
    return lambda i: P[(i - 1) % len(P)]


ok_odd = ok_even = True
for size in (8, 10, 12):
    z, s = at_polygon(tuple(range(1, size + 1))), size
    r = lambda *idx: q(*[z(i) for i in idx])
    ok_odd = ok_odd and equal_up_to_sign(r(4, s, s - 3, 1), inverse(r(4, s, s - 1, 1)), inverse(r(2, s, s - 3, 1)), r(2, s, s - 1, 1))
    qQ = [r(1, 2 * i, 2 * i + 1, 2 * i + 2) for i in range(1, s // 2)]
    ok_even = ok_even and equal_up_to_sign(*qQ, *[inverse(r(1, 2 * j + 1, 2 * j, s)) for j in range(1, s // 2)],
                                           *[r(1, 2 * j + 3, 2 * j, s) for j in range(1, s // 2 - 1)],
                                           *[inverse(r(2 * j, 2 * j - 1, 2 * j + 1, 2 * j + 2)) for j in range(1, s // 2)],
                                           *[r(2 * j + 2, 2 * j + 1, 2 * j + 3, 2 * j) for j in range(1, s // 2 - 1)])
r = q
ok_odd6 = equal_up_to_sign(r(2, 6, 5, 1), r(3, 2, 4, 5), *map(inverse, (r(2, 6, 3, 1), r(4, 5, 3, 6), r(4, 6, 5, 1), r(2, 3, 1, 4))))
ok_even6 = equal_up_to_sign(r(1, 5, 2, 6), r(4, 3, 5, 2), r(1, 2, 3, 4), r(1, 4, 5, 6),
                            *map(inverse, (r(1, 3, 2, 6), r(4, 3, 5, 6), r(1, 5, 4, 6), r(2, 1, 3, 4))))
check("the printed final entries for odd branches cancel, 8, 10 and 12 vertices", ok_odd)
check("the printed final entries for odd branches cancel, hexagon", ok_odd6)
check("the printed final entries for even branches cancel, 8, 10 and 12 vertices", ok_even)
check("the printed final entries for even branches cancel, hexagon", ok_even6)
ok = True
for k in (2, 3, 4):
    S = at_polygon(full(k) + tuple(-a for a in full(k)))
    J = range(1, k + 1)
    ok = ok and equal_up_to_sign(crB(full(k), full(k)), *[D(S(2 * j - 1), S(2 * j)) for j in J],
                                 *[inverse(D(S(2 * j - 1), S(2 * j + 2))) for j in J],
                                 *[q(S(2 * j + 1), S(2 * j), S(2 * j + 2), S(2 * j - 1)) for j in J],
                                 *[inverse(q(S(2 * j), S(2 * j + 1), S(2 * j + 3), S(2 * j + 2))) for j in J])
check("the printed final entries for a central polygon with 8, 12 and 16 vertices cancel", ok)

section("3. The functions")


def direct_series(ms, zs, N=400):
    f = [1.0] + [0.0] * N
    for m, z in zip(ms, zs):
        g, run = [0.0] * (N + 1), 0.0
        for k in range(1, N + 1):
            run += f[k - 1]
            g[k] = run * z ** k / k ** m if abs(z) < 1 else 0.0
        f = g
    return sum(f)


samples = [((1, 1), (0.6, -0.7)), ((2, 1), (-0.5, 0.8)), ((1, 2, 1), (0.7, 0.8, -0.75)), ((1, 1, 1, 1), (0.8, 0.7, -0.8, 0.6))]
check("the numerical values of the multiple polylogarithms agree with the sums", all(close(li(m, z), direct_series(m, z), 1e-12) for m, z in samples))


def coproduct(ms, zs, rates):
    """d/ds of Li_{ms}(zs) from the printed coproduct formula, if d log z_i / ds = rates[i]."""
    total, d = 0.0, len(ms)
    for i, m in enumerate(ms):
        dlog, dlog1 = rates[i], -zs[i] * rates[i] / (1 - zs[i])           # of z_i and 1 - z_i
        if m > 1:
            total -= li(ms[:i] + (m - 1,) + ms[i + 1:], zs) * -dlog
            continue
        rest = ms[:i] + ms[i + 1:]
        left = zs[1:] if i == 0 else zs[:i - 1] + (zs[i - 1] * zs[i],) + zs[i + 1:]
        total += (li(rest, left) if rest else 1) * -dlog1
        if i + 1 < d:
            total += li(rest, zs[:i] + (zs[i] * zs[i + 1],) + zs[i + 2:]) * (-dlog + dlog1)
    return total


ok = True
for ms, zs in samples + [((1, 3), (-1.7, 0.4)), ((1, 1, 2), (0.5, -2.5, 0.9))]:
    rates = [RND.uniform(-1, 1) for _ in ms]

    def moved(s):
        return li(ms, tuple(z * math.exp(s * v) for z, v in zip(zs, rates)))

    e = 5e-4
    numeric = (8 * (moved(e) - moved(-e)) - moved(2 * e) + moved(-2 * e)) / (12 * e)
    ok = ok and close(numeric, coproduct(ms, zs, rates), 1e-7)
check("the general coproduct formula, as numerical derivatives", ok)


def energies(n, big=1.0):
    return [RND.uniform(1, 4) for _ in range(n)] + [RND.uniform(0.2, 0.9) * big for _ in range(n)]


def Li(ms, *zs):
    return li(tuple(ms), tuple(zs))


ok1 = ok2 = ok_wrong = True
for _ in range(4):
    at = Point(positions(3, energies(3)))
    v = at.value
    ok1 = ok1 and close(num(TB((1, 2)), at), -Li((1,), 1 / v(w(1, 2)))) and close(num(TB((1, 2)), at), -math.log(v(D(1, 2))))
    A, B, C, G = 1, 4, 5, 6
    form = (Li((1, 1), v(q(B, C, G, -A)), 1 / v(w(A, B))) - Li((1, 1), 1 / v(q(C, G, -A, -B)), v(w(B, C)))
            + Li((1, 1), v(q(G, -A, -B, -C)), 1 / v(w(C, G))) - Li((1, 1), 1 / v(q(A, B, C, G)), 1 / v(w(A, G)))
            + Li((2,), v(w(B, C)) / v(q(C, G, -A, -B))))
    ok2 = ok2 and close(num(TB((A, B, C, G)), at), form)
    d = v(D(1, 2))
    if d > 0.5:
        ok_wrong = ok_wrong and close(-Li((1,), -1 / v(w(1, 2))), math.log((2 * d - 1) / d))
check("QLi^B_1 = -Li_1(1/w_ab) = log(1/Delta_ab)", ok1)
check("QLi^B_2 is the printed combination of four Li_{1,1} and one Li_2", ok2)
other = one_minus(times((-1,), inverse(w(1, 2))))
check("with the other sign of w the function would be log((2 Delta - 1)/Delta), and 2 Delta - 1 is not a letter",
      ok_wrong and any(isinstance(p, int) for p, _ in other) and
      (modular((1,)) - modular(times((-1,), inverse(w(1, 2)))) - (2 * minor((1, 2)) - 1) * pow(minor((1, 2)), -1, PRIME)) % PRIME == 0)
ok_sym = all(sym(TB(tuple(range(3, 2 * n + 1)) + (-1, -2)), SLOTS[:n]) == sym(TB(full(n)), SLOTS[:n]) for n in SLOTS)
ok_num = True
for n in SLOTS:
    x = energies(n)
    at = Point(positions(n, [complex(a, 1e-3 * i) for i, a in enumerate(x)]))
    ok_num = ok_num and close(num(TB(full(n)), at), num(TB(tuple(range(3, 2 * n + 1)) + (-1, -2)), at))
check("rotation by two vertices does not change the function, %s, symbols" % UP_TO, ok_sym)
check("the same for the functions, numerically", ok_num)

section("4. Kinematics and the recursion")


def variable(x, y):
    """The variable of the chord (x, y), without the sign from the order of its ends."""
    return (1,) + D(x, y)[1:]


ok = ok_letters = True
for n in SLOTS:
    x = [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(2 * n)]
    X, Y, S = x[:n], x[n:], sum(x[:n])
    val = Point(positions(n, x)).value
    gaps = [val(D(a, a + 1)) for a in range(1, 2 * n)] + [val(D(1, -2 * n))]
    ok = ok and gaps[-1] == -2 * Y[-1] / S and sum(gaps) == 1
    ok = ok and all(1 - val(D(a, b)) == sum(gaps[b - 1:]) + sum(gaps[:a - 1]) for a, b in combinations(full(n), 2))
    for i in range(1, n + 1):
        for j in range(i, n + 1):
            for s, t in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                a, b = 2 * i - (1 if s == 1 else 2), 2 * j + (0 if t == 1 else 1)
                if b - a < 2 * n:
                    ok_letters = ok_letters and (sum(X[i - 1:j]) + s * Y[i - 2] + t * Y[j - 1]) / S == val(variable(lab(n, a), lab(n, b)))
check("the map from X and Y to Delta, and Delta_ab + Delta_{a bar b} = 1, %s" % UP_TO, ok)
check("all letters X_ij^{++}, X_ij^{+-}, X_ij^{-+}, X_ij^{--} are variables Delta", ok_letters)
x = [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(4)]
val, (X1, X2, Y12, Y21) = Point(positions(2, x)).value, x
bubble = {(1, 2): X1 + Y12 + Y21, (2, 3): -2 * Y12, (3, 4): X2 + Y12 + Y21, (1, 3): X1 - Y12 + Y21, (2, 4): X2 - Y12 + Y21,
          (1, 4): X1 + X2 + 2 * Y21, (1, -2): X2 - Y12 - Y21, (3, -4): X1 - Y12 - Y21, (2, -3): X1 + X2 + 2 * Y12,
          (1, -3): X2 + Y12 - Y21, (2, -4): X1 + Y12 - Y21, (1, -4): -2 * Y21}
check("the dictionary for the 2-gon", all(val(D(*p)) == v / (X1 + X2) for p, v in bubble.items()))
ok_shift = ok_final = True
for n in range(2, NMAX + 1):
    x = [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(2 * n)]
    val = Point(positions(n, x)).value
    for c, new, letters, i in merged(n, x):
        small, rest = Point(positions(n - 1, new)).value, without(n, i)
        ok_shift = ok_shift and all(small(D(a, b)) == val(variable(rest[a - 1], rest[b - 1])) and
                                    small(D(a, -b)) == val(variable(rest[a - 1], -rest[b - 1]))
                                    for a, b in combinations(range(1, 2 * n - 1), 2))
        quad = q(*around(n, i))
        ratio = math.prod(a ** k for a, k in letters)
        ok_final = ok_final and ratio == 1 - val(quad if c == 1 else inverse(quad))
check("the shifted kinematics are the points without i and i+1, for i = 1, ..., 2n, %s" % FROM2, ok_shift)
check("the logarithms in the recursion are log(1-q) and log(1-1/q) of the boundary quadrilaterals", ok_final)
for n in SLOTS:
    a, b = sym(TB(full(n)), SLOTS[:n]), polygon_number(n, SLOTS[:n])
    check("n = %d: the symbol of QLi^B_%d is the symbol from the cuts and tubings (%d words)" % (n, n, len(tubing_symbol(cycle(n)))), a == b)
ok = ok_xy = True
for n in range(2, NMAX + 1):
    k = SLOTS[n - 1]
    total = sum(sym(TB(without(n, i)), SLOTS[:n - 1]) * QLi1(1 if i % 2 == 1 else -1, around(n, i), k) for i in range(1, 2 * n + 1))
    ok = ok and total % PRIME == sym(TB(full(n)), SLOTS[:n])
    units = [merged(n, [Fr(int(a == b)) for b in range(2 * n)]) for a in range(2 * n)]
    names, total = dictionary(n), 0
    for t in range(2 * n):
        c = units[0][t][0]
        part = 0
        for u, a in tubing_symbol(cycle(n - 1)).items():
            for slot, form in zip(SLOTS, u):
                letter = names[tuple(value(form, units[e][t][1]) for e in range(2 * n))]
                a = a * number(slot, (("X", 1),) + (((letter, 1),) if letter else ())) % PRIME
            part += a
        total += c * part * sum(units[0][t][2][m][1] * number(k, ((names[tuple(units[e][t][2][m][0] for e in range(2 * n))], 1),)) for m in range(4))
    ok_xy = ok_xy and (total - polygon_number(n, SLOTS[:n])) % PRIME == 0
check("the symbol obeys the recursion as a sum over i with QLi_1(i-1, i, i+1, i+2), %s" % FROM2, ok)
check("the symbol from the tubings obeys the recursion in X and Y, %s" % FROM2, ok_xy)
ok = ok_count = True
for n in SLOTS:
    names = dictionary(n)
    chords = [{names[a] for a in u if names[a]} for u in tubing_symbol(cycle(n))]
    edges, mains, rest = all_letters(2 * n)
    used = set().union(*chords)
    ok = ok and not any(crosses(2 * n, a, b) for u in chords for a, b in combinations(sorted(u), 2))
    spurious = {(2 * a, 2 * a + 1) for a in range(1, n)} | {(1, -2 * n)}
    ok_count = ok_count and used == set(edges + rest) - spurious
check("the letters of each word belong to one cluster, %s" % UP_TO, ok)
check("all variables occur in the symbol except the n frozen ones proportional to Y", ok_count)

section("5. Values of the functions")
x = energies(1)
line = half_line(0.6, -24, 25)
check("n = 1: the integral is log(X_1/(X_1+2Y_11)) = QLi^B_1", close(QLiB(1, x), math.log(x[0] / (x[0] + 2 * x[1]))) and
      close(sum(wt * -2 * x[1] / ((x[0] + 2 * x[1] + a) * (x[0] + a)) for a, wt in line), QLiB(1, x)))


def chain2(a, b, y):
    """The flat-space coefficients of the chains, with a factor -2Y for each edge."""
    return -2 * y / ((a + b) * (a + y) * (b + y))


def chain3(a, b, c, p, r):
    return 4 * p * r * (a + 2 * b + c + p + r) / ((a + b + c) * (a + b + r) * (b + c + p) * (a + p) * (b + p + r) * (c + r))


def flat2(a, b, p, r):
    """Sum over the edge j that is cut; its energy is added to the X of the two ends."""
    return (chain2(b + p, a + p, r) * -2 * p + chain2(a + r, b + r, p) * -2 * r) / (a + b)


def flat3(a, b, c, p, r, s):
    return (chain3(b + p, c, a + p, r, s) * -2 * p + chain3(c + r, a, b + r, s, p) * -2 * r + chain3(a + s, b, c + s, p, r) * -2 * s) / (a + b + c)


GL = gauss(40)
x2, x3 = [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(4)], [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(6)]
check("the flat-space function as a sum over the n edges is (-1)^n times the sum over all cuts and tubings, n = 2, 3",
      flat2(*x2) == tubing_flat(cycle(2), x2) and flat3(*x3) == -tubing_flat(cycle(3), x3))
ok = ok_flat = True
for _ in range(3):
    x = energies(2)
    v = QLiB(2, x)
    ok = ok and close(v, psi_recursive(2, x, GL), 1e-9)
    direct = sum(w1 * w2 * flat2(x[0] + a, x[1] + b, x[2], x[3]) for a, w1 in line for b, w2 in line)
    ok_flat = ok_flat and close(v, direct, 1e-8)
check("n = 2: QLi^B_2 solves the recursion and vanishes for large X, no constant is missing", ok)
check("n = 2: it is the integral of the flat-space function over both energies", ok_flat)
if NMAX >= 3:
    ok = True
    for _ in range(2):
        x = energies(3)
        v = QLiB(3, x)
        ok = ok and close(v, psi_recursive(3, x, GL), 1e-9)
    check("n = 3: QLi^B_3 solves the recursion and vanishes for large X", ok)
    line = half_line(0.9, -20, 20)
    direct = sum(w1 * w2 * w3 * flat3(x[0] + a, x[1] + b, x[2] + c, *x[3:]) for a, w1 in line for b, w2 in line for c, w3 in line)
    check("n = 3: it is the three-dimensional integral of the flat-space function", close(v, direct, 1e-7))
if NMAX >= 4:
    x = energies(4)
    v = QLiB(4, x)
    r = psi_recursive(4, x, gauss(12))
    check("n = 4: QLi^B_4 solves the recursion, integrated three times numerically", close(v, r, 1e-9))
    on_cut = None
    while on_cut is None:
        x = [RND.uniform(1, 4) for _ in range(4)] + [RND.choice((0.05, 1)) * RND.uniform(0.3, 1) for _ in range(4)]
        try:
            num(TB(full(4)), Point(positions(4, x)))
        except ValueError:
            on_cut = x
    r = psi_recursive(4, on_cut, gauss(12))
    check("n = 4: where single terms are on a branch cut (this happens for small Y), the sum is the same on both sides, and correct",
          all(close(beside(4, on_cut, side), r, 1e-6) for side in (1, -1)) and close(QLiB(4, on_cut), r, 1e-8))
ok = True
for n in SLOTS:
    for i in range(n):
        x = energies(n)
        sizes = []
        for y in (1e-3, 1e-6):
            x[n + i] = y
            sizes.append(abs(QLiB(n, x)))
        ok = ok and sizes[1] < 1e-3 and sizes[1] < sizes[0] / 50
check("QLi^B_n vanishes if one of the Y goes to 0, %s" % UP_TO, ok)

section("6. Printed symbols")


def tensor(*terms):
    """Contracted value of a sum of c * a (x) b with products of letters as entries."""
    return sum(c * math.prod(number(k + 1, m) for k, m in enumerate(ms)) for c, ms in terms) % PRIME


def psi2_terms(a, b, c, d):
    """The printed symbol of psi_2 in cross-ratios."""
    return [(1, (one_minus(inverse(w(a, b))), one_minus(q(b, c, d, -a)))), (-1, (one_minus(inverse(w(a, d))), one_minus(q(b, c, d, a)))),
            (1, (one_minus(inverse(w(c, d))), one_minus(q(-b, -c, d, -a)))), (-1, (one_minus(w(b, c)), one_minus(q(-b, c, d, -a))))]


def R(pair):
    return D(*pair)[1:]


S2 = sym(TB(full(2)), SLOTS[:2])
check("S(psi_2) in cross-ratios", tensor(*psi2_terms(1, 2, 3, 4)) == S2)


def ratio(top, bottom):
    return times(times(*[D(*p) for p in top]), inverse(times(*[D(*p) for p in bottom])))[1:]


single = [(1, (R((1, 2)), ratio([(3, 4), (1, -2)], [(2, 4), (1, -3)]))), (1, (R((2, -3)), ratio([(1, -3), (2, -4)], [(1, 2), (3, 4)]))),
          (1, (R((3, 4)), ratio([(1, 2), (3, -4)], [(1, 3), (2, -4)]))), (1, (R((1, 4)), ratio([(1, 3), (2, 4)], [(1, 2), (3, 4)])))]
check("S(psi_2) in the letters Delta", tensor(*single) == S2)
if NMAX >= 3:
    three = [(1, (3, 4, 5, 6), (-6, 1, 2, 3)), (-1, (1, 4, 5, 6), (2, 3, 4, 1)), (1, (1, 2, 5, 6), (2, 3, 4, 5)), (-1, (1, 2, 3, 6), (4, 5, 6, 3)),
             (1, (1, 2, 3, 4), (4, 5, 6, -1)), (-1, (3, 4, 5, -2), (6, -1, -2, 5))]
    total = sum(c * sym(TB(p), SLOTS[:2]) * number(3, one_minus(q(*r))) for c, p, r in three) % PRIME
    check("S(psi_3) from the six printed terms", total == sym(TB(full(3)), SLOTS[:3]))
    total = sum(c * sym(TB(p), SLOTS[:2]) * -number(3, one_minus(z)) for c, p, z in (
        (-1, (3, 4, 5, 6), q(-6, 1, 2, 3)), (1, (1, 4, 5, 6), inverse(q(1, 2, 3, 4))), (-1, (1, 2, 5, 6), q(2, 3, 4, 5)),
        (1, (1, 2, 3, 6), inverse(q(3, 4, 5, 6))), (-1, (1, 2, 3, 4), q(4, 5, 6, -1)), (1, (3, 4, 5, -2), inverse(q(5, 6, -1, -2))))) % PRIME
    check("the recursion for psi_3 with Li_1", total == sym(TB(full(3)), SLOTS[:3]))

section("7. The chain as a limit")


def shifted_chains(n):
    """The recursion of the chain: (coefficient, linear map for the arguments of psi_{n-1}, letters)."""

    def unit(i):
        return tuple(1 if a == i else 0 for a in range(2 * n - 1))

    def comb(*terms):
        return tuple(sum(c * v[a] for c, v in terms) for a in range(2 * n - 1))

    zero = (0,) * (2 * n - 1)
    X = [zero] + [unit(i) for i in range(n)]
    Y = [zero] + [unit(n + i) for i in range(n - 1)] + [zero]         # Y[i] is Y_{i,i+1}

    def Xpm(i, s, t):
        return comb((1, X[i]), (s, Y[i - 1]), (t, Y[i]))

    XX, YY = X[1:], Y[1:n]
    out = [(1, [comb((1, X[2]), (1, Y[1]))] + XX[2:] + YY[1:], ((Xpm(1, 0, -1), 1), (Xpm(1, 0, 1), -1))),
           (-1, [comb((1, X[1]), (1, X[2]))] + XX[2:] + YY[1:], ((Xpm(1, 0, -1), 1), (Xpm(1, 0, 1), -1)))]
    half = Fr(1, 2)
    for i in range(2, n):
        mm, pm, mp, pp = Xpm(i, -1, -1), Xpm(i, 1, -1), Xpm(i, -1, 1), Xpm(i, 1, 1)
        out.append((1, XX[:i - 2] + [comb((1, X[i - 1]), (half, pm)), comb((1, X[i + 1]), (half, mp))] + XX[i + 1:]
                    + YY[:i - 2] + [comb((-half, mm))] + YY[i:], ((pm, 1), (mp, 1), (pp, -1), (mm, -1))))
        out.append((-1, XX[:i - 1] + [comb((1, X[i]), (1, X[i + 1]))] + XX[i + 1:] + YY[:i - 1] + YY[i:], ((pm, 1), (pp, -1))))
        out.append((-1, XX[:i - 2] + [comb((1, X[i - 1]), (1, X[i]))] + XX[i:] + YY[:i - 2] + YY[i - 1:], ((mp, 1), (pp, -1))))
    last = ((Xpm(n, -1, 0), 1), (Xpm(n, 1, 0), -1))
    out += [(1, XX[:n - 2] + [comb((1, X[n - 1]), (1, Y[n - 1]))] + YY[:n - 2], last),
            (-1, XX[:n - 2] + [comb((1, X[n - 1]), (1, X[n]))] + YY[:n - 2], last)]
    return out


@lru_cache(None)
def float_shifts(n):
    return [(c, [tuple(map(float, f)) for f in args], letters) for c, args, letters in shifted_chains(n)]


def li2(x):
    if x > 1:
        raise ValueError("dilogarithm with argument larger than 1")
    if x < -1:
        return -math.pi ** 2 / 6 - math.log(-x) ** 2 / 2 - li2(1 / x)
    if x < 0:
        return -li2(x / (x - 1)) - math.log(1 - x) ** 2 / 2
    if x == 1:
        return math.pi ** 2 / 6
    if x > 0.5:
        return math.pi ** 2 / 6 - math.log(x) * math.log(1 - x) - li2(1 - x)
    s, p = 0.0, 1.0
    for k in range(1, 60):
        p *= x
        s += p / k ** 2
    return s


def chain_recursive(n, x, nodes):
    """psi_n of the chain, normalised by psi_1 = log X_1, x = (X_1, ..., X_n, Y_12, ...)."""
    if n == 2:
        a, b, y = x
        s = a + b
        return li2(1.0) - li2((a - y) / s) - li2((b - y) / s) - math.log((a + y) / s) * math.log((b + y) / s)
    total, size = 0.0, sum(x[:n]) / n
    for u, wt in nodes:
        t = size * u / (1 - u)
        point = [a + t for a in x[:n]] + list(x[n:])
        s = sum(c * sum(k * sum(f[:n]) / value(f, point) for f, k in letters) * chain_recursive(n - 1, [value(f, point) for f in args], nodes)
                for c, args, letters in float_shifts(n))
        total -= wt * size / (1 - u) ** 2 * s
    return total


def opened(n, x, big):
    """Energies of the polygon for the chain with energies x: X_1 and X_n are shifted by -Y_n1 = -big."""
    out = list(x[:n]) + list(x[n:]) + [big]
    out[0] -= big
    out[n - 1] -= big
    return out


x3 = [float(v) for v in energies(3)[:5]]
check("flat space, n = 2 and 3: after the shift the limit is the chain",
      close(flat2(*opened(2, x3[:3], 1e9)), chain2(*x3[:3]), 1e-7) and close(flat3(*opened(3, x3, 1e9)), chain3(*x3), 1e-7))
ok = True
for n in range(2, NMAX + 1):
    x = energies(n)[:2 * n - 1]
    big = 1e9
    val = Point(positions(n, opened(n, x, big))).value
    Y = [0] + x[n:] + [0]
    ok = ok and all(close(val(D(2 * a - 1, 2 * a)) * big, (x[a - 1] + Y[a - 1] + Y[a]) / -2, 1e-6) for a in range(1, n + 1))
    ok = ok and all(close(val(D(2 * a, 2 * a + 1)) * big, Y[a], 1e-6) for a in range(1, n)) and close(val(D(1, -2 * n)), 1, 1e-6)
check("the limits of the variables Delta", ok)
ok_symbol = True
for n in range(2, NMAX + 1):
    A, polygon, chain = SLOTS[:n], 0, 0
    names = {letter: form for form, letter in dictionary(n).items()}
    for u, c in tubing_symbol(cycle(n)).items():
        for k, a in zip(A, u):
            letter = dictionary(n)[a]
            if letter and letter[1] > 0:                  # Delta_ab -> (linear function of the chain) / (-2 Y_n1)
                form = names[letter]
                form = form[:-1] + (form[-1] - form[0] - form[n - 1],)
                ok = ok and form[-1] == 0
                c = c * number(k, ((form[:-1], 1), ("Y_n1", -1), ("X", 1))) % PRIME
            else:
                c = c * number(k, (("X", 1),)) % PRIME
        polygon += c
    for u, c in tubing_symbol(path(n)).items():
        chain += c * math.prod(number(k, ((a, 1),)) for k, a in zip(A, u))
    ok_symbol = ok_symbol and (polygon + chain) % PRIME == 0
check("the symbol of the polygon becomes minus the symbol of the chain normalised by psi_1 = log X_1, %s" % FROM2, ok and ok_symbol)
d2 = [(1, (R((1, 2)), ratio([(3, 4)], [(2, 4)]))), (1, (R((3, 4)), ratio([(1, 2)], [(1, 3)]))),
      (1, (R((1, 4)), ratio([(1, 3), (2, 4)], [(1, 2), (3, 4)])))]
chain_letters = {(1, 2): (1, 0, 1), (3, 4): (0, 1, 1), (2, 4): (0, 1, -1), (1, 3): (1, 0, -1), (1, 4): (1, 1, 0)}
direct = sum(c * math.prod(number(k + 1, [(chain_letters[p], e) for p, e in m]) for k, m in enumerate(ms)) for c, ms in d2)
other = sum(c * math.prod(number(k + 1, ((a, 1),)) for k, a in enumerate(u)) for u, c in tubing_symbol(path(2)).items())
check("the printed limit of S(psi_2) in both forms; it is minus the symbol of the chain in 2605.06542", (direct + other) % PRIME == 0 and
      tensor(*d2) == tensor((1, (ratio([(1, 2)], [(1, 4)]), ratio([(3, 4)], [(2, 4)]))), (1, (ratio([(3, 4)], [(1, 4)]), ratio([(1, 2)], [(1, 3)])))))


def minors(sign, top, bottom):
    return times((sign,), *[D(*p) for p in top], *[inverse(D(*p)) for p in bottom])


check("the printed arguments of psi_2 in the letters Delta", TB(full(2)) == {
    W(L(minors(1, [(2, 3), (4, -1)], [(3, 4), (-1, 2)])), L(minors(-1, [(-1, 2)], [(1, 2)]))): 1,
    W(L(minors(1, [(4, -1), (-2, 3)], [(3, 4), (1, 2)])), L(minors(-1, [(2, 3)], [(-2, 3)]))): -1,
    W(L(minors(1, [(4, -1), (2, 3)], [(1, 2), (-3, 4)])), L(minors(-1, [(-3, 4)], [(3, 4)]))): 1,
    W(L(minors(1, [(2, 3), (4, 1)], [(1, 2), (3, 4)])), L(minors(-1, [(-1, 4)], [(1, 4)]))): -1,
    W(L(minors(-1, [(2, 3), (4, -1)], [(1, 2), (3, 4)]), weight=2)): 1})
# For real positive Y_n1 the sum of the shifted X passes through zero on the way to the limit; the functions are
# therefore continued analytically and Y_n1 goes to infinity in a complex direction.
FAR = [1e7 * complex(math.cos(angle), math.sin(angle)) for angle in (0.8, 2)]
x = energies(2)[:3]
a, b = (x[1] - x[2]) / (x[1] + x[2]), (x[0] - x[2]) / (x[0] + x[2])
printed = li2(a) + li2(b) - li2(a * b) - math.pi ** 2 / 6
check("n = 2: the limit of the function is the printed combination of dilogarithms with - pi^2/6",
      all(close(num(TB(full(2)), Point(positions(2, opened(2, x, big)))), printed, 1e-5) for big in FAR))
x0, y0 = 0.37, -1e7
log_y = 0.5 * math.log(x0 * (1 - y0)) ** 2
check("the printed behaviour of Li_{1,1} and Li_2 for large arguments", close(Li((1, 1), x0, y0), log_y + li2(1 - x0), 1e-5) and
      close(Li((2,), y0), -0.5 * math.log(-y0) ** 2 - math.pi ** 2 / 6, 1e-5) and abs(Li((1, 1), -3e7, 1e-7)) < 1e-5)
ok = True
for n in range(2, NMAX + 1):
    x = energies(n)[:2 * n - 1]
    r = -chain_recursive(n, x, gauss(24))
    vs = [num(TB(full(n)), Point(positions(n, opened(n, x, big)))) for big in FAR]
    ok = ok and all(close(v, r, 1e-5) for v in vs)
check("the limit of the functions is minus the chain in the same normalisation, computed from its recursion, %s" % FROM2, ok)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
