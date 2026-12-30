# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2605.06542
"De Sitter wavefunction from quadrangular polylogarithms: chain graphs"
by L. Ferro, T. Lukowski, L. Ren, M. Spradlin, A. Volovich, H.-C. Weng and Y.-Q. Zhang.

Run:   python check_2605.06542.py        (chains with up to 5 sites)
       python check_2605.06542.py 3      (up to 3; 3, 4 and 5 are possible)

Needs Python 3.8 or newer and nothing else.  Symbols are compared modulo the prime 2^61 - 1, after
contracting each entry with random numbers.  Functions are compared numerically.
"""
import cmath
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
    print("usage: python check_2605.06542.py [n]   with n = 3, 4 or 5")
    sys.exit(2)
NMAX = int(sys.argv[1]) if len(sys.argv) == 2 else 5
RND = random.Random(2605)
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


# ---------------------------------------------------------------- products of the minors Delta_ij
# A product is (sign, ((i, j), power), ...) with i < j; Delta_ji = -Delta_ij.


def times(*ms):
    sign, powers = 1, defaultdict(int)
    for m in ms:
        sign *= m[0]
        for p, k in m[1:]:
            powers[p] += k
    return (sign,) + tuple(sorted((p, k) for p, k in powers.items() if k))


def inverse(m):
    return (m[0],) + tuple((p, -k) for p, k in m[1:])


def D(i, j):
    return (1, ((i, j), 1)) if i < j else (-1, ((j, i), 1))


def q(a, b, c, d):
    """The cross-ratio q_{abcd} = Delta_ab Delta_cd / (Delta_bc Delta_da)."""
    return times(D(a, b), D(c, d), inverse(times(D(b, c), D(d, a))))


def q_polygon(S):
    """q_S = product of q_{S(1), S(2i), S(2i+1), S(2i+2)}."""
    return times(*[q(S[0], S[2 * i - 1], S[2 * i], S[2 * i + 1]) for i in range(1, len(S) // 2)])


# ---------------------------------------------------------------- symbols
# A symbol is a function A -> number, where A is a tuple of positions, one for each entry: the entry
# at position k is replaced by a random number W[k, letter].  Two symbols are equal if and only if
# these numbers agree, up to an accident with probability about 10^-17.
POINT = {}
WEIGHT = {}
TABLE = {}


def minor(p):
    for i in p:
        if i not in POINT:
            POINT[i] = RND.randrange(1, PRIME)
    return (POINT[p[1]] - POINT[p[0]]) % PRIME


@lru_cache(None)
def modular(m):
    v = m[0]
    for p, k in m[1:]:
        v = v * pow(minor(p), k % (PRIME - 1), PRIME) % PRIME
    return v % PRIME


def up_to_sign(v):
    return min(v, PRIME - v)


@lru_cache(None)
def one_minus(m):
    """1 - m as a list of (letter, power).  The numerator is recognised if it is 1, a minor or a product of
    two minors; otherwise it becomes a new letter."""
    labels = sorted({i for p, _ in m[1:] for i in p})
    if tuple(labels) not in TABLE:
        pairs = list(combinations(labels, 2))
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


# ---------------------------------------------------------------- numerical values
class Series:
    """Values of functions at a point z = {label: number}; None stands for the point at infinity."""

    def __init__(self, z):
        self.z = z

    def minor(self, p):
        a, b = self.z[p[0]], self.z[p[1]]
        return b - a if a is not None and b is not None else 1.0 if b is None else -1.0

    def value(self, m):
        v = m[0]
        for p, k in m[1:]:
            v *= self.minor(p) ** k
        return v

    def li(self, ms, zs):
        return li_scaled(ms, tuple(self.value(z) for z in zs))


@lru_cache(None)
def li_scaled(ms, zs):
    """Series in the variables p_i = z_i z_{i+1} ... z_d, which are all smaller than 1: with
    n_i = j_1 + ... + j_i the summand is a product of p_i^{j_i}."""
    d = len(ms)
    p = [math.prod(zs[i:]) for i in range(d)]
    worst = max(map(abs, p))
    if worst > 0.97:
        raise ValueError("no convergence")
    N = 3 * d if worst == 0 else min(3000, int(-42 / math.log(worst)) + 10 * d)
    f = [1.0] + [0.0] * N          # f[n] = sum over n_1 < ... < n_i = n
    for i in range(d):
        g, run = [0.0] * (N + 1), 0.0
        for n in range(1, N + 1):
            run = (run + f[n - 1]) * p[i]
            g[n] = run / n ** ms[i]
        f = g
    return sum(f)


# ---------------------------------------------------------------- weighted symbols
# A word is a tuple of (product of formal cross-ratios, weight); a formal product is a sorted tuple of
# (quadrangle, power).  Linear combinations are dictionaries.
def dot(a, b):
    return (tuple(sorted(a[0] + b[0])), a[1] + b[1])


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


@lru_cache(None)
def T(P):
    """The weighted symbol T_P of an alternating polygon."""
    if len(P) == 2:
        return {(): 1}
    out = defaultdict(int)
    for quad, parts in quadrangles(P):
        rest = star(star(T(parts[0]), T(parts[1])), T(parts[2]))
        letter = (((quad, 1 if P[0] % 2 == 0 else -1),), 1)
        for w, c in rest.items():
            if P[0] % 2 == 0:
                out[(letter,) + w] -= c
            else:
                out[(letter,) + w] += c
                if w:
                    out[(dot(letter, w[0]),) + w[1:]] += c
    return {w: c for w, c in out.items() if c}


def li_terms(k, S):
    """Li^R_0 and Li^R_1 of a combination of words: {(weights, arguments): coefficient}."""
    out = defaultdict(int)
    for w, c in S.items():
        args = tuple(a for a, _ in w)
        ms = tuple(m for _, m in w)
        if k == 0:
            out[ms, args] += c
        else:
            for i, m in enumerate(ms):
                out[ms[:i] + (m + 1,) + ms[i + 1:], args] -= m * c
    return out


@lru_cache(None)
def qli_terms(sign, k, labels):
    """QLi^+_k or QLi^-_k of the points: {(weights, arguments): coefficient}, arguments as products of minors."""
    n = len(labels) // 2
    if n == 1:
        return {((), ()): 1} if k == 0 else {}
    start = 0 if sign > 0 else 1
    name = dict(zip(range(start, start + 2 * n), labels))
    out = defaultdict(int)
    for (ms, args), c in li_terms(k - n + 1, T(tuple(name))).items():
        zs = tuple(times(*[q(*[name[i] for i in quad]) if e == 1 else inverse(q(*[name[i] for i in quad])) for quad, e in a])
                   for a in args)
        out[ms, zs] += c
    return {t: c for t, c in out.items() if c}


# ---------------------------------------------------------------- expressions
# An expression is a list of (coefficient, factors); a factor is ("qli", sign, k, labels), ("log", product)
# or ("li", weights, arguments).
def factor_weight(f):
    return 1 if f[0] == "log" else f[2] if f[0] == "qli" else sum(f[1])


def factor_symbol(f, A):
    if f[0] == "log":
        return number(A[0], f[1][1:])
    if f[0] == "li":
        return li_symbol(f[1], f[2], A)
    return sum(c * li_symbol(ms, zs, A) for (ms, zs), c in qli_terms(*f[1:]).items()) % PRIME


def factor_value(f, at):
    if f[0] == "log":
        return cmath.log(at.value(f[1]))       # some of the cross-ratios are negative
    if f[0] == "li":
        return at.li(f[1], f[2])
    return sum(c * at.li(ms, zs) for (ms, zs), c in qli_terms(*f[1:]).items())


@lru_cache(None)
def product_symbol(factors, A):
    """Symbol of a product: the sum over all ways to distribute the positions."""
    if not factors:
        return 0 if A else 1
    f = factors[0]
    if len(factors) == 1:
        return factor_symbol(f, A) if len(A) == factor_weight(f) else 0
    return sum(factor_symbol(f, B) * product_symbol(factors[1:], tuple(a for a in A if a not in B))
               for B in combinations(A, factor_weight(f))) % PRIME


def sym(expr, A):
    return sum(c * product_symbol(fs, A) for c, fs in expr) % PRIME


def num(expr, at):
    return sum(c * math.prod([factor_value(f, at) for f in fs]) for c, fs in expr)


def plus(*terms):
    return [(c * a, fs) for c, expr in terms for a, fs in expr]


def mul(*exprs):
    out = [(1, ())]
    for e in exprs:
        out = [(a * b, fs + gs) for a, fs in out for b, gs in e]
    return out


def QLi(sign, k, labels):
    labels = tuple(labels)
    if len(labels) == 2:
        return [(1, ())] if k == 0 else []
    return [(1, (("qli", sign, k, labels),))]


def Log(m):
    return [(1, (("log", m),))]


def Li(ms, *zs):
    return [(1, (("li", tuple(ms), tuple(zs)),))]


def dissections(P):
    """All dissections of the polygon P into even polygons, the one with the root edge first."""
    if len(P) == 2:
        return [[]]
    out = []
    for r in range(1, len(P) // 2):
        for inner in combinations(range(1, len(P) - 1), 2 * r):
            S = (0,) + inner + (len(P) - 1,)
            if all((b - a) % 2 == 1 for a, b in zip(S, S[1:])):
                parts = [[]]
                for a, b in zip(S, S[1:]):
                    parts = [x + y for x in parts for y in dissections(P[a:b + 1])]
                out += [[tuple(P[i] for i in S)] + x for x in parts]
    return out


def F(labels):
    """The function F_n of the paper, as a sum over dissections."""
    labels = tuple(labels)
    n = len(labels) // 2
    out = []
    for parts in dissections(tuple(range(2 * n))):
        S = [[labels[i] for i in part] for part in parts]
        k, h = len(parts) - 1, len(S[0]) // 2
        root = plus((1, QLi(1, h, S[0])), (1, mul(QLi(1, h - 1, S[0]), Log(q_polygon(S[0])))))
        rest = [QLi((-1) ** part[0], len(part) // 2 - 1, s) for part, s in zip(parts[1:], S[1:])]
        out = plus((1, out), ((-1) ** (k + n), mul(root, *rest)))
    return out


def psi(points):
    """psi_n = F_n(2n+1, 1, ..., 2n-1) - F_n(2n, 1, ..., 2n-1) + F_n(2n, 2n+1, 2, ..., 2n-1) with the
    2n+1 points given."""
    p = (None,) + tuple(points)
    n = len(points) // 2
    middle = p[2:2 * n]
    return plus((1, F((p[2 * n + 1], p[1]) + middle)), (-1, F((p[2 * n], p[1]) + middle)), (1, F((p[2 * n], p[2 * n + 1]) + middle)))


# ---------------------------------------------------------------- chain graphs
# X_1..X_n, Y_12, ... are given as one list; a linear function is a tuple of coefficients.  A site is
# (coefficients of X, ...).  The symbol of psi_n comes from sums over tubings, without polylogarithms.
def path_tubings(edges, n):
    """Maximal sets of nested or non-adjacent intervals of the chain in which the other edges are cut."""

    @lru_cache(None)
    def build(i, j):
        if i > j:
            return [()]
        return [((i, j),) + a + b for k in range(i, j + 1) for a in build(i, k - 1) for b in build(k + 1, j)]

    out, start = [()], 0
    for k in range(n):
        if k == n - 1 or k not in edges:
            out = [a + b for a in out for b in build(start, k)]
            start = k + 1
    return out


def interval(n, edges, t):
    """Tube function: sum of the X plus the Y of the edges that end on the interval."""
    v = [1 if t[0] <= a <= t[1] else 0 for a in range(n)] + [0] * (n - 1)
    for e in range(n - 1):
        ends = (t[0] <= e <= t[1]) + (t[0] <= e + 1 <= t[1])
        if e not in edges or ends == 1:
            v[n + e] = ends
    return tuple(v)


@lru_cache(None)
def chain_symbol(n):
    """The symbol of psi_n with psi_1 = log X_1: {word of linear functions: coefficient}."""
    total = defaultdict(int)
    for r in range(n):
        for cut in combinations(range(n - 1), r):
            edges = tuple(e for e in range(n - 1) if e not in cut)

            @lru_cache(None)
            def symbol(tau):
                if not tau:
                    return {(): 1}
                out = defaultdict(int)
                for t in tau:
                    inner = [s for s in tau if s != t and t[0] <= s[0] and s[1] <= t[1]]
                    children = [s for s in inner if not any(u != s and u[0] <= s[0] and s[1] <= u[1] for u in inner)]
                    region = interval(n, edges, t)
                    for s in children:
                        region = tuple(a - b for a, b in zip(region, interval(n, edges, s)))
                    for s in [t] + children:
                        for w, c in symbol(tuple(u for u in tau if u != s)).items():
                            out[w + (region,)] += c if s == t else -c
                return {w: c for w, c in out.items() if c}

            for tau in path_tubings(edges, n):
                for w, c in symbol(tau).items():
                    total[w] += (-1) ** r * c
    return {w: c for w, c in total.items() if c}


def positions(n):
    """The points z_1, ..., z_{2n} as linear functions."""
    z = [(0,) * (2 * n - 1)]
    for i in range(1, n + 1):
        for s in ((1, -1) if i < n else (0,)):
            v = [1 if a < i else 0 for a in range(n)] + [0] * (n - 1)
            if s:
                v[n + i - 1] = s
            z.append(tuple(v))
    return z


@lru_cache(None)
def as_pairs(n):
    """Linear function -> pair (i, j) with z_j - z_i equal to it."""
    z = positions(n)
    return {tuple(b - a for a, b in zip(z[i], z[j])): (i + 1, j + 1) for i, j in combinations(range(2 * n), 2)}


def uplift(n, pair):
    """Delta_ij -> Delta_ij / (Delta_i,2n+1 Delta_j,2n+1), which is the rule for ratios in the paper."""
    return ((pair, 1), ((pair[0], 2 * n + 1), -1), ((pair[1], 2 * n + 1), -1))


def chain_number(n, A):
    """The contracted symbol of psi_n, written in cross-ratios of 2n+1 points."""
    names = as_pairs(n)
    total = 0
    for w, c in chain_symbol(n).items():
        for k, a in zip(A, w):
            c = c * number(k, uplift(n, names[a])) % PRIME
        total += c
    return total % PRIME


def value(form, x):
    return sum(a * b for a, b in zip(form, x))


def flat(n, x):
    """The flat-space wavefunction coefficient of the chain."""
    total = 0
    for r in range(n):
        for cut in combinations(range(n - 1), r):
            edges = tuple(e for e in range(n - 1) if e not in cut)
            for tau in path_tubings(edges, n):
                total += (-1) ** r / math.prod(value(interval(n, edges, t), x) for t in tau)
    return total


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


SHIFTS = {n: [(c, [tuple(map(float, f)) for f in args], letters) for c, args, letters in shifted_chains(n)] for n in range(2, 6)}


def psi_recursive(n, x, nodes):
    """psi_n without polylogarithms of the paper: the recursion integrated along X_v + t from t = infinity, where psi_n
    vanishes; n = 1 is the logarithm (only differences of logarithms enter), n = 2 a known dilogarithm."""
    if n == 1:
        return math.log(x[0])
    if n == 2:
        a, b, y = x
        s = a + b
        return li2(1.0) - li2((a - y) / s) - li2((b - y) / s) - math.log((a + y) / s) * math.log((b + y) / s)
    total = 0.0
    size = sum(x[:n]) / n
    for u, w in nodes:
        t = size * u / (1 - u)
        point = [a + t for a in x[:n]] + list(x[n:])
        s = 0.0
        for c, args, letters in SHIFTS[n]:
            rate = sum(k * sum(f[:n]) / value(f, point) for f, k in letters)
            s += c * rate * psi_recursive(n - 1, [value(f, point) for f in args], nodes)
        total -= w * size / (1 - u) ** 2 * s
    return total


def kinematics(n):
    """Energies for which all series converge: larger X at the two ends."""
    if n == 4:
        ranges = [(3.8, 4.2), (0.8, 1), (0.8, 1), (3.8, 4.2)] + [(0.17, 0.23)] * 3
        return [RND.uniform(*r) for r in ranges]
    X = [RND.uniform(3, 4) if i in (0, n - 1) else RND.uniform(1, 1.4) for i in range(n)]
    return X + [RND.uniform(0.1, 0.4) for _ in range(n - 1)]


def at_chain(n, x):
    z = {i + 1: float(value(f, x)) for i, f in enumerate(positions(n))}
    z[2 * n + 1] = None
    return Series(z)


SLOTS = tuple(range(1, NMAX + 1))

section("1. The two-site chain")
x = [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(3)]


def tensor(*terms):
    """Contracted value of a sum of c * a (x) b (x) ... with products of minors as entries."""
    return sum(c * math.prod(number(k + 1, m[1:]) for k, m in enumerate(ms)) for c, ms in terms) % PRIME


def r4(i, j, k, l):
    """Delta_ij Delta_kl"""
    return times(D(i, j), D(k, l))


def over(a, b):
    return times(a, inverse(b))


def one_minus_q(*abcd):
    """1 - q_{abcd} = Delta_ac Delta_bd / (Delta_cb Delta_da)"""
    a, b, c, d = abcd
    return times(D(a, c), D(b, d), inverse(times(D(c, b), D(d, a))))


raw = as_pairs(2)
words2 = {tuple(raw[a] for a in w): c for w, c in chain_symbol(2).items()}


def expand(*terms):
    """Sum of c * a (x) b (x) ... as {word of pairs: coefficient}."""
    out = defaultdict(int)
    for c, ms in terms:
        for choice in product(*[m[1:] for m in ms]):
            out[tuple(p for p, _ in choice)] += c * math.prod(k for _, k in choice)
    return {w: c for w, c in out.items() if c}


check("S(psi_2) in minors of the 2 x 5 matrix, from the sum over tubings",
      words2 == expand((1, (over(D(1, 2), D(1, 4)), over(D(2, 4), D(3, 4)))), (1, (over(D(3, 4), D(1, 4)), over(D(1, 3), D(1, 2))))))
three = [((1, (over(r4(1, 2, 4, 5), r4(1, 4, 2, 5)), over(r4(2, 4, 3, 5), r4(3, 4, 2, 5)))),
          (1, (over(r4(3, 4, 1, 5), r4(1, 4, 3, 5)), over(r4(1, 3, 2, 5), r4(1, 2, 3, 5))))),
         ((1, (over(r4(2, 3, 1, 5), r4(1, 2, 3, 5)), over(r4(1, 3, 2, 5), r4(1, 2, 3, 5)))),
          (-1, (over(r4(1, 4, 2, 3), r4(3, 4, 1, 2)), over(r4(1, 3, 2, 4), r4(3, 4, 1, 2)))),
          (1, (over(r4(2, 3, 4, 5), r4(2, 5, 3, 4)), over(r4(2, 4, 3, 5), r4(2, 5, 3, 4))))),
         ((1, (q(5, 1, 2, 3), one_minus_q(5, 1, 2, 3))), (-1, (q(4, 1, 2, 3), one_minus_q(4, 1, 2, 3))),
          (1, (q(4, 5, 2, 3), one_minus_q(4, 5, 2, 3))))]
check("the three printed forms with cross-ratios are equal, and agree with the rule for the uplift",
      all(expand(*t) == expand(*three[0]) for t in three) and tensor(*three[0]) == chain_number(2, (1, 2)))
check("1 - q_{abcd} = Delta_ac Delta_bd / (Delta_cb Delta_da)",
      all((1 - modular(q(*t)) - modular(one_minus_q(*t))) % PRIME == 0 for t in ((5, 1, 2, 3), (4, 1, 2, 3), (4, 5, 2, 3))))


def cross(p, r):
    (a, b), (c, d) = sorted((p, r))
    return a < c < b < d


def total_compatible(words):
    return not any(cross(p, r) for w in words for p, r in combinations(w, 2))


first_term = expand(three[0][0])
check("the first form is not compatible term by term, Delta_14 (x) Delta_25 has coefficient 1; the second form is",
      first_term.get(((1, 4), (2, 5))) == 1 and all(total_compatible(expand(t)) for t in three[1]))
check("the letter Delta_23 = -2Y cancels", all((2, 3) not in w for w in expand(*three[1])) and
      all((2, 3) in {p for w in expand(t) for p in w} for t in three[1]))


def F2(a, b, c, d):
    return plus((1, Li((2,), q(a, b, c, d))), (-1, mul(Li((1,), q(a, b, c, d)), Log(q(a, b, c, d)))))


psi2 = plus((1, F2(5, 1, 2, 3)), (-1, F2(4, 1, 2, 3)), (1, F2(4, 5, 2, 3)))
check("the symbol of psi_2 = F_2(5,1,2,3) - F_2(4,1,2,3) + F_2(4,5,2,3)", sym(psi2, (1, 2)) == chain_number(2, (1, 2)))
GL = gauss(48)
ok = ok_known = ok_const = True
for _ in range(4):
    x = kinematics(2)
    at = at_chain(2, x)
    v = num(psi2, at)
    line = half_line(0.6, -24, 25)
    direct = sum(w1 * w2 * flat(2, [x[0] + a, x[1] + b, x[2]]) for a, w1 in line for b, w2 in line)
    ok = ok and close(v, direct, 1e-8)
    ok_known = ok_known and close(v, psi_recursive(2, x, None))
    qs = [at.value(q(*t)) for t in ((5, 1, 2, 3), (4, 1, 2, 3), (4, 5, 2, 3))]
    ok_const = ok_const and close(-li2(1 - qs[0]) + li2(1 - qs[1]) - li2(1 - qs[2]) + math.pi ** 2 / 6, v)
check("psi_2 is the integral of the flat-space function over both energies (two-dimensional numerical integral)", ok)
check("psi_2 equals the usual combination of dilogarithms, with its constant", ok_known)
check("the form with Li_2(1-q) differs only by a constant, pi^2/6", ok_const)
check("F_2(a,b,c,d) = F_2(d,c,b,a)", q(1, 2, 3, 4) == q(4, 3, 2, 1))

section("2. The three-site chain")


def F3_symbol(a, b, c, d, e, f):
    t = [(1, (a, b, c, f), (c, d, e, f)), (-1, (a, b, c, d), (a, d, e, f)), (-1, (a, b, e, f), (c, d, e, b)),
         (1, (a, d, e, f), (a, b, c, d)), (-1, (c, d, e, f), (a, b, c, f)), (1, (c, d, e, b), (a, b, e, f))]
    return [(s, (q(*u), one_minus_q(*u), one_minus_q(*v))) for s, u, v in t]


def F3(a, b, c, d, e, f):
    hexagon = (a, b, c, d, e, f)
    return plus((-1, QLi(1, 3, hexagon)), (-1, mul(QLi(1, 2, hexagon), Log(times(q(a, b, c, d), q(a, d, e, f))))),
                (-1, mul(F2(a, b, c, f), Li((1,), q(c, d, e, f)))), (-1, mul(F2(a, d, e, f), Li((1,), q(a, b, c, d)))),
                (1, mul(F2(a, b, e, f), Li((1,), inverse(q(b, c, d, e))))))


hexes = [(1, (7, 1, 2, 3, 4, 5)), (-1, (6, 1, 2, 3, 4, 5)), (1, (6, 7, 2, 3, 4, 5))]
check("S(psi_3) has 104 terms", len(chain_symbol(3)) == 104)
check("S(psi_3) from the printed six terms of S(F_3)",
      sum(c * tensor(*F3_symbol(*h)) for c, h in hexes) % PRIME == chain_number(3, (1, 2, 3)))
check("the printed S(F_3) is the symbol of the printed function F_3", all(sym(F3(*h), (1, 2, 3)) == tensor(*F3_symbol(*h)) for _, h in hexes))
terms3 = [expand(t) for _, h in hexes for t in F3_symbol(*h)]
check("S(F_3): each of the six terms contains only compatible letters", all(total_compatible(t) for t in terms3))
check("each of the three F_3 contains the letters Delta_23 and Delta_45, which cancel in S(psi_3)",
      all({(2, 3), (4, 5)} <= {p for w in expand(*F3_symbol(*h)) for p in w} for _, h in hexes) and
      not {(2, 3), (4, 5)} & {as_pairs(3)[a] for w in chain_symbol(3) for a in w})
psi3 = plus(*[(c, F3(*h)) for c, h in hexes])
ok = True
for _ in range(3):
    x = kinematics(3)
    v = num(psi3, at_chain(3, x))
    ok = ok and close(v, psi_recursive(3, x, GL))
direct = 0.0
line = half_line(0.8, -20, 20)
for a, w1 in line:
    for b, w2 in line:
        for c, w3 in line:
            y = [x[0] + a, x[1] + b, x[2] + c] + x[3:]
            A, B, C, P, Q = y
            f = 4 * P * Q * (A + 2 * B + C + P + Q) / ((A + B + C) * (A + B + Q) * (B + C + P) * (A + P) * (B + P + Q) * (C + Q))
            direct += w1 * w2 * w3 * f
check("psi_3 = F_3(7,1,2,3,4,5) - F_3(6,1,2,3,4,5) + F_3(6,7,2,3,4,5) solves the recursion and vanishes for large X", ok)
x3 = [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(5)]
A, B, C, P, Q = x3
known = 4 * P * Q * (A + 2 * B + C + P + Q) / ((A + B + C) * (A + B + Q) * (B + C + P) * (A + P) * (B + P + Q) * (C + Q))
check("psi_3 = - (three-dimensional numerical integral of the flat-space function)", known == flat(3, x3) and close(v, -direct, 1e-6))

section("3. Weighted symbols and quadrangular polylogarithms")


def formal(text):
    """'0125 | 2345' -> word; '-1234' is the inverse, products are written with *; an optional ^2 is the weight."""
    word = []
    for letter in text.split("|"):
        body, _, m = letter.strip().partition("^")
        word.append((tuple(sorted((tuple(map(int, f.lstrip("-"))), -1 if f[0] == "-" else 1) for f in body.split("*"))), int(m or 1)))
    return tuple(word)


def words(**signs):
    return {formal(t): s for s, ts in ((1, signs.get("plus", ())), (-1, signs.get("minus", ()))) for t in ts}


check("the quadrilaterals", T((0, 1, 2, 3)) == words(minus=["0123"]) and T((1, 2, 3, 4)) == words(plus=["-1234"]))
check("the even hexagon", T((0, 1, 2, 3, 4, 5)) == words(plus=["0125|2345", "0345|0123"], minus=["0145|-1234"]))
check("the odd hexagon", T((1, 2, 3, 4, 5, 6)) == words(plus=["-1234*-1456^2", "-1236*-3456^2", "-1236|-3456", "-1456|-1234"],
                                                       minus=["-1256*2345^2", "-1256|2345"]))
check("21 terms for the even octagon and 48 for the odd one", (len(T(tuple(range(8)))), len(T(tuple(range(1, 9))))) == (21, 48))
O = tuple(range(8))
root = {t: s for t, s in quadrangles(O)}
check("the even octagon from its six root quadrangles, with the printed signs", T(O) == {
    w: c for w, c in ((k, sum(s * star(star(T(p[0]), T(p[1])), T(p[2])).get(k[1:], 0) for t, p in root.items() for s in [-1]
                              if k[0] == (((t, 1),), 1))) for k in T(O)) if c} and set(root) == {
    (0, 1, 6, 7), (0, 1, 2, 7), (0, 5, 6, 7), (0, 3, 6, 7), (0, 1, 4, 7), (0, 3, 4, 7)})
for sign, k, value_ in ((1, 1, (-1, 1)), (1, 2, (1, 1)), (-1, 1, (1, -1)), (-1, 2, (-1, -1))):
    z = q(1, 2, 3, 4) if value_[1] == 1 else inverse(q(1, 2, 3, 4))
    if qli_terms(sign, k, (1, 2, 3, 4)) != {((k,), (z,)): value_[0]}:
        check("QLi of a quadrangle", False)
        break
else:
    check("QLi^+_k = (-1)^k Li_k(q), QLi^-_k = (-1)^{k+1} Li_k(1/q) for a quadrangle, k = 1, 2", True)


def printed_li(lines):
    """Lines like '+ 1,2 abeh efgh/bcde' as {(weights, arguments): coefficient} with a, b, ... = 1, 2, ..."""
    out = defaultdict(int)
    for line in lines:
        s, ms, *args = line.split()
        zs = []
        for a in args:
            top, *below = a.split("/")
            ms_top = [] if top == "1" else top.split("*")
            zs.append(times(*[q(*["abcdefgh".index(c) + 1 for c in f]) for f in ms_top],
                            *[inverse(q(*["abcdefgh".index(c) + 1 for c in f])) for f in below]))
        out[tuple(map(int, ms.split(","))), tuple(zs)] += int(s + "1") if len(s) == 1 else int(s)
    return dict(out)


H6, O8 = tuple(range(1, 7)), tuple(range(1, 9))
check("QLi^+_2 and QLi^-_2 of a hexagon",
      qli_terms(1, 2, H6) == printed_li(["+ 1,1 abcf cdef", "- 1,1 abef 1/bcde", "+ 1,1 adef abcd"]) and
      qli_terms(-1, 2, H6) == printed_li(["+ 2 1/abcd/adef", "+ 1,1 1/abcf 1/cdef", "- 1,1 1/abef bcde", "+ 1,1 1/adef 1/abcd"]))
check("QLi^+_3 and QLi^-_3 of a hexagon",
      qli_terms(1, 3, H6) == printed_li(["- 2,1 abcf cdef", "- 1,2 abcf cdef", "+ 2,1 abef 1/bcde", "+ 1,2 abef 1/bcde", "- 2,1 adef abcd",
                                         "- 1,2 adef abcd"]) and
      qli_terms(-1, 3, H6) == printed_li(["-2 3 1/abcd/adef", "- 2,1 1/abcf 1/cdef", "- 1,2 1/abcf 1/cdef", "+ 2,1 1/abef bcde",
                                          "+ 1,2 1/abef bcde", "- 2,1 1/adef 1/abcd", "- 1,2 1/adef 1/abcd"]))
check("QLi^+_3 of an octagon, 19 terms", qli_terms(1, 3, O8) == printed_li([
    "+ 1,2 abeh efgh/bcde", "- 1,2 abgh 1/bcde/befg", "- 1,2 adeh abcd*efgh", "+ 1,2 adgh abcd/defg", "- 1,1,1 abch cdeh efgh",
    "+ 1,1,1 abch cdgh 1/defg", "- 1,1,1 abch cfgh cdef", "+ 1,1,1 abeh 1/bcde efgh", "+ 1,1,1 abeh efgh 1/bcde",
    "- 1,1,1 abgh 1/bcdg 1/defg", "+ 1,1,1 abgh 1/bcfg cdef", "- 1,1,1 abgh 1/befg 1/bcde", "- 1,1,1 adeh abcd efgh",
    "- 1,1,1 adeh efgh abcd", "+ 1,1,1 adgh abcd 1/defg", "+ 1,1,1 adgh 1/defg abcd", "- 1,1,1 afgh abcf cdef",
    "+ 1,1,1 afgh abef 1/bcde", "- 1,1,1 afgh adef abcd"]))
counts = [len(qli_terms(s, k, O8)) for s, k in ((-1, 3), (1, 4), (-1, 4))]
check("QLi^-_3, QLi^+_4 and QLi^-_4 of an octagon have 26, 53 and 66 terms", counts == [26, 53, 66])
if counts != [26, 53, 66]:
    print("        found:", counts)

section("4. Coproducts")


def T_product(sign, P, i, j, m):
    return mul(QLi(sign, (i - 1) // 2 + m[0], P[:i + 1]), QLi(-sign, (j - i - 1) // 2 + m[1], P[i:j + 1]),
               QLi(sign, (len(P) - j) // 2 - 1 + m[2], P[j:]))


ok_top = ok_low = ok_range = True
for n in range(2, NMAX + 1):
    P = tuple(range(1, 2 * n + 1))
    for sign in (1, -1):
        A, B, k = SLOTS[:n - 1], SLOTS[:n - 2], SLOTS[n - 1]
        inner = [(i, j) for i in range(1, 2 * n - 1, 2) for j in range(i + 1, 2 * n - 1, 2)]
        first = [q(P[0], P[2 * i - 1], P[2 * i], P[2 * i + 1]) for i in range(1, n)]
        right = -sign * sym(QLi(sign, n - 1, P), A) * number(k, times(*first)[1:])
        for i, j in inner:
            last = sym(QLi(sign, 1, (P[0], P[i], P[j], P[-1])), (k,))
            right += last * sum(sym(T_product(sign, P, i, j, m), A) for m in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
        ok_top = ok_top and sym(QLi(sign, n, P), SLOTS[:n]) == right % PRIME
        low = [(i, sym(T_product(sign, P, i, j, (0, 0, 0)), B) * sym(QLi(sign, 1, (P[0], P[i], P[j], P[-1])), (k,))) for i, j in inner]
        left = sym(QLi(sign, n - 1, P), B + (k,))
        ok_low = ok_low and left == sum(v for _, v in low) % PRIME
        ok_range = ok_range and left != sum(v for i, v in low if i > 1) % PRIME
SIZES = "2n = 4 to %d points" % (2 * NMAX)
check("the coproduct of QLi_n on 2n points, both signs, %s" % SIZES, ok_top)
check("the coproduct of QLi_{n-1} on 2n points, with the sum over 0 < i < j < 2n-1", ok_low)
check("the printed range 1 < i < j < 2n for this sum leaves out terms", ok_range)
ok = ok_last = True
for n in range(3, NMAX + 1):
    P = tuple(range(1, 2 * n + 1))
    total = other = 0
    for i in range(2 * n):
        rest = tuple(P[a] for a in range(2 * n) if a not in (i, (i + 1) % (2 * n)))
        last = sym(QLi((-1) ** (i - 1), 1, [P[(i + a) % (2 * n)] for a in (-1, 0, 1, 2)]), (SLOTS[n - 1],))
        total += sym(F(rest), SLOTS[:n - 1]) * last
        other += sym(F(rest if i < 2 * n - 1 else rest[-1:] + rest[:-1]), SLOTS[:n - 1]) * last
    left = sym(F(P), SLOTS[:n])
    ok = ok and left == other % PRIME
    ok_last = ok_last and left != total % PRIME
check("the recursion for the coproduct of F_n, if the last term is F_{n-1}(2n-2, 1, ..., 2n-3)", ok)
check("in the last term the order (1, ..., 2n-2) of the points would be wrong", ok_last)
check("F_n(2, 3, ..., 2n-1, 0, 1) = F_n(0, ..., 2n-1) for the symbols",
      all(sym(F(tuple(range(2, 2 * n)) + (0, 1)), SLOTS[:n]) == sym(F(range(2 * n)), SLOTS[:n]) for n in range(2, NMAX + 1)))
flipped = True
for p in range(2, NMAX + 1):
    swapped = [(-c * (-1) ** sum(f[0] == "log" for f in fs), tuple(("qli", -f[1]) + f[2:] if f[0] == "qli" else f for f in fs))
               for c, fs in F(range(1, 2 * p + 1))]
    flipped = flipped and sym(F((2 * p,) + tuple(range(1, 2 * p))), SLOTS[:p]) == sym(swapped, SLOTS[:p])
check("the identity for F_p(2p, 1, ..., 2p-1), with QLi^+ and QLi^- exchanged", flipped)


def F_recursive(labels, memo=None):
    """F_n from the recursion in which every S_i shares an edge with S_0."""
    n = len(labels) // 2
    top = plus((1, QLi(1, n, labels)), (1, mul(QLi(1, n - 1, labels), Log(q_polygon(labels)))))
    for parts in dissections(tuple(range(2 * n))):
        S0 = parts[0]
        if len(parts) > 1 and all(any(p[0] == a and p[-1] == b for a, b in zip(S0, S0[1:])) for p in parts[1:]):
            rest = [QLi((-1) ** p[0], len(p) // 2 - 1, [labels[i] for i in p]) for p in parts[1:]]
            top = plus((1, top), ((-1) ** (1 + len(S0) // 2), mul(F_recursive([labels[i] for i in S0]), *rest)))
    return [((-1) ** n * c, fs) for c, fs in top]


def collect(expr):
    out = defaultdict(int)
    for c, fs in expr:
        out[tuple(sorted(fs, key=repr))] += c
    return {fs: c for fs, c in out.items() if c}


check("the recursion for F_n and the closed formula agree term by term", all(collect(F_recursive(list(range(2 * n)))) == collect(F(range(2 * n)))
                                                                            for n in range(2, NMAX + 1)))
check("F_2, F_3, F_4 have 1, 4 and 21 terms", [len(dissections(tuple(range(2 * n)))) for n in (2, 3, 4)] == [1, 4, 21] and
      sorted(len(d) for d in dissections(tuple(range(8)))) == [1] + [2] * 8 + [3] * 12)
check("the general formula gives the F_2 and F_3 of sections 1 and 2",
      sym(F((1, 2, 3, 4)), (1, 2)) == sym(F2(1, 2, 3, 4), (1, 2)) and sym(F(H6), (1, 2, 3)) == sym(F3(*H6), (1, 2, 3)))

section("5. The recursion for chains")
ok_symbol = ok_columns = ok_q = ok_q2 = ok_simple = True
for n in range(2, NMAX + 1):
    A, k, names = SLOTS[:n - 1], SLOTS[n - 1], as_pairs(n)
    total = 0
    x = [Fr(RND.randint(20, 90), RND.randint(1, 9)) for _ in range(2 * n - 1)]
    z = [value(f, x) for f in positions(n)]
    small = chain_symbol(n - 1)
    removed = []
    for c, args, letters in shifted_chains(n):
        y = [value(f, x) for f in args]
        new = [value(f, y) for f in positions(n - 1)]
        gaps = [i for i in range(2 * n - 1) if [v - z[0 if i else 2] for v in z[:i] + z[i + 2:]] == new]
        ok_columns = ok_columns and len(gaps) == 1
        gap = gaps[0]
        removed.append(gap + 1)
        left = 0
        points = [i + 1 for i in range(2 * n) if i not in (gap, gap + 1)]
        for w, a in small.items():
            for slot, form in zip(A, w):
                i, j = as_pairs(n - 1)[form] if n > 2 else (1, 2)
                a = a * number(slot, uplift(n, (points[i - 1], points[j - 1]))) % PRIME
            left += a
        total += c * left * sum(e * number(k, uplift(n, names[f])) for f, e in letters)
    ok_symbol = ok_symbol and total % PRIME == chain_number(n, SLOTS[:n])
    ok_simple = ok_simple and set(removed) == set(range(1, 2 * n))
    # the arguments of the logarithms as cross-ratios
    Y = [0] + x[n:] + [0]
    at = {i + 1: v for i, v in enumerate(z)}
    big = 2 * n + 1

    def cr(a, b, c, d):
        def m(i, j):
            return at[j] - at[i] if big not in (i, j) else 1 if j == big else -1
        return Fr(m(a, b) * m(c, d)) / (m(b, c) * m(d, a))

    for i in range(1, n + 1):
        X = {(s, t): x[i - 1] + s * Y[i - 1] + t * Y[i] for s in (1, -1) for t in (1, -1)}
        if i < n:
            ok_q = ok_q and X[1, -1] / X[1, 1] == cr(2 * i - 1, 2 * i + 1, big, 2 * i)
        if i > 1:
            ok_q = ok_q and X[-1, 1] / X[1, 1] == cr(2 * i - 2, 2 * i, 2 * i - 1, big)
        if 1 < i < n:
            ok_q = ok_q and X[1, -1] * X[-1, 1] / (X[1, 1] * X[-1, -1]) == cr(2 * i - 1, 2 * i + 1, 2 * i - 2, 2 * i)
        if i < n:
            ok_q2 = ok_q2 and cr(2 * i - 1, 2 * i + 1, big, 2 * i) * cr(2 * i, 2 * i + 2, 2 * i + 1, big) == cr(2 * i - 1, 2 * i + 1, 2 * i + 2, 2 * i)
CHAINS = "n = 2 to %d" % NMAX
check("the recursion for psi_n in terms of X and Y holds for the symbols, %s" % CHAINS, ok_symbol)
check("the shifted chains are the points z_1, ..., z_{2n} without two neighbours, and each pair i, i+1 occurs", ok_columns and ok_simple)
check("the arguments of the logarithms as cross-ratios", ok_q)
check("the identity that combines two of them", ok_q2)


def remove(points, i):
    n2 = len(points)
    return [points[a] for a in range(n2) if a not in (i, (i + 1) % n2)]


ok = ok_f = True
for n in range(2, NMAX + 1):
    P = tuple(range(1, 2 * n + 2))
    total = 0
    for i in range(1, 2 * n):
        last = sym(QLi((-1) ** (i - 1), 1, [P[(i - 1 + a) % (2 * n + 1)] for a in (-1, 0, 1, 2)]), (SLOTS[n - 1],))
        rest = remove(P, i - 1)
        if n == 2:      # psi_1 = log X_1 with the uplift: log Delta_12 - log Delta_13 - log Delta_23
            f = number(1, ((tuple(rest[:2]), 1), ((rest[0], rest[2]), -1), ((rest[1], rest[2]), -1)))
        else:
            f = sym(psi(rest), SLOTS[:n - 1])
        total += f * last
    ok = ok and total % PRIME == chain_number(n, SLOTS[:n])
    t = [sym(QLi(-1, 1, p), (1,)) for p in ((2 * n - 1, 2 * n + 1, 1, 2), (2 * n - 1, 2 * n, 1, 2), (2 * n - 1, 2 * n, 2 * n + 1, 2))]
    ok_f = ok_f and (t[0] - t[1] + t[2]) % PRIME == 0
check("the recursion as a sum over i with QLi_1(i-1, i, i+1, i+2)", ok)
check("the identity between three QLi^-_1 that cancels the terms with i = 0", ok_f)

section("6. The main formula")
for n in range(2, NMAX + 1):
    check("n = %d: the symbol of the formula is the symbol of the chain (%d words)" % (n, len(chain_symbol(n))),
          sym(psi(range(1, 2 * n + 2)), SLOTS[:n]) == chain_number(n, SLOTS[:n]))
x1 = 1.7
check("n = 1: psi_1 = log X_1 from the three logarithms", close(math.log(-1 / -1) + math.log(x1), psi_recursive(1, [x1], None)) and
      -times(D(3, 1))[0] * times(D(2, 1))[0] == -1)
ok = ok_uplift = True
for n in range(2, min(NMAX, 4) + 1):
    names = as_pairs(n)
    ok = ok and total_compatible([tuple(names[a] for a in w) for w in chain_symbol(n)])
    full = defaultdict(int)
    for w, c in chain_symbol(n).items():
        for choice in product(*[uplift(n, names[a]) for a in w]):
            full[tuple(p for p, _ in choice)] += c * math.prod(e for _, e in choice)
    ok_uplift = ok_uplift and total_compatible([w for w, c in full.items() if c])
    if n == 2:
        ok_uplift = ok_uplift and {w: c for w, c in full.items() if c} == expand(*three[0])
check("all letters of a word are compatible on 2n points, n = 2 to %d" % min(NMAX, 4), ok)
check("the same on 2n+1 points, after the uplift to cross-ratios", ok_uplift)
ok = True
for _ in range(3):
    x = kinematics(3)
    ok = ok and close(num(psi(range(1, 8)), at_chain(3, x)), psi_recursive(3, x, GL))
check("n = 3: the general formula as a function, no constant is missing", ok)
if NMAX >= 4:
    x = kinematics(4)
    check("n = 4: the same, with the recursion integrated twice numerically", close(num(psi(range(1, 10)), at_chain(4, x)),
                                                                                 psi_recursive(4, x, gauss(22)), 1e-7))
SOFT = {(2, 0): [3.3, 3.6, 0], (3, 0): [3.3, 1.1, 3.6, 0, 0.2], (3, 1): [3.3, 1.1, 3.6, 0.3, 0],
        (4, 0): [7.56, 0.87, 1.07, 6.07, 0, 0.32, 0.16], (4, 1): [3.68, 0.77, 1.1, 7.17, 0.32, 0, 0.55],
        (4, 2): [8.25, 2.07, 1.37, 7.11, 0.79, 0.57, 0]}
ok = True
for n in range(2, min(NMAX, 4) + 1):
    for i in range(n - 1):
        sizes = []
        for y in (1e-3, 1e-6):
            x = list(SOFT[n, i])
            x[n + i] = y
            at = at_chain(n, x)
            P = tuple(range(1, 2 * n + 2))
            parts = [F((P[-1], 1) + P[1:2 * n - 1]), F((2 * n, 1) + P[1:2 * n - 1]), F((2 * n, P[-1]) + P[1:2 * n - 1])]
            sizes.append(max(abs(num(f, at)) for f in parts))
        ok = ok and sizes[1] < 1e-3 and sizes[1] < sizes[0] / 50
check("each F_n, and so psi_n, vanishes if one of the Y goes to 0, n = 2 to %d" % min(NMAX, 4), ok)

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
