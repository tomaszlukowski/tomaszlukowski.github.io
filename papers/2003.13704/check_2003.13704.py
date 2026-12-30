#!/usr/bin/env python3
# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""Checks for arXiv:2003.13704
L. Ferro, T. Lukowski, R. Moerman, "From Momentum Amplituhedron Boundaries to
Amplitude Singularities and Back"

Run:   python check_2003.13704.py [nmax]
nmax   the largest n for which the boundaries are derived from the definition of the
       momentum amplituhedron, 5, 6 or 7 (default 6; 7 takes about a minute and adds the diagrams for n = 8)

Only the standard library is needed (Python 3.8 or newer).  This is an independent
implementation: it does not use the Mathematica package of the paper.  Dimensions of
images are ranks of Jacobians at random points modulo a prime.
"""
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations, product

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
        return 6
    if len(sys.argv) == 2 and sys.argv[1] in ("5", "6", "7"):
        return int(sys.argv[1])
    print("usage: python check_2003.13704.py [nmax]   with nmax = 5, 6 or 7")
    sys.exit(2)


NMAX = argument()

# ---------------------------------------------------------------- printed tables
# Table 1: number of boundaries of dimension 0, 1, 2, ...
TABLE = {
    (4, 2): [6, 12, 10, 4, 1],
    (5, 2): [10, 30, 40, 30, 15, 5, 1],
    (6, 2): [15, 60, 110, 120, 90, 50, 21, 6, 1],
    (6, 3): [20, 90, 180, 215, 180, 114, 54, 15, 1],
    (7, 2): [21, 105, 245, 350, 350, 266, 161, 77, 28, 7, 1],
    (7, 3): [35, 210, 560, 910, 1050, 938, 665, 350, 119, 21, 1],
    (8, 2): [28, 168, 476, 840, 1050, 1008, 784, 504, 266, 112, 36, 8, 1],
    (8, 3): [56, 420, 1400, 2870, 4200, 4788, 4424, 3262, 1820, 720, 188, 28, 1],
    (8, 4): [70, 560, 1960, 4200, 6426, 7672, 7420, 5696, 3264, 1280, 300, 32, 1]}
# Table 2: coefficients of (-x)^0, (-x)^1, ... in F_{n,k}(x)
GENERATING = {
    (9, 2): [36, 252, 840, 1764, 2646, 3066, 2898, 2304, 1554, 882, 414, 156, 45, 9, 1],
    (9, 3): [84, 756, 3024, 7476, 13230, 18270, 20622, 19152, 14322, 8370, 3726, 1227, 279, 36, 1],
    (9, 4): [126, 1260, 5460, 14490, 27468, 40656, 49140, 48618, 38298, 23049, 10089, 3003, 540, 45, 1],
    (10, 2): [45, 360, 1380, 3360, 5880, 7980, 8862, 8340, 6765, 4740, 2850, 1452, 615, 210, 55, 10, 1],
    (10, 3): [120, 1260, 5880, 17010, 35280, 57120, 75852, 84120, 77490, 58440, 35640, 17412, 6705, 1955, 395, 45, 1],
    (10, 4): [210, 2520, 13020, 41160, 92862, 163380, 235410, 281940, 277890, 220662, 137835, 65990, 23385, 5780, 880, 60, 1],
    (10, 5): [252, 3150, 16800, 54600, 126420, 228102, 336840, 412980, 415890, 336220, 212285, 101240, 34740, 7915, 1045, 65, 1],
    (11, 2): [55, 495, 2145, 5940, 11880, 18480, 23562, 25542, 24057, 19855, 14355, 9042, 4917, 2277, 880, 275, 66, 11, 1],
    (11, 3): [165, 1980, 10560, 34980, 83160, 154308, 235158, 301620, 326997, 297990, 226908, 143913, 75735, 32692, 11275, 2959, 539, 55, 1],
    (11, 4): [330, 4620, 27720, 101640, 265650, 540540, 901362, 1259412, 1475562, 1435005, 1143780, 738067, 380402, 153527, 46849, 10109, 1342, 77, 1],
    (11, 5): [462, 6930, 43890, 168630, 460152, 975744, 1693230, 2457840, 2984520, 2996972, 2450437, 1602986, 820512, 318197, 88924, 16522, 1782, 88, 1],
    (12, 2): [66, 660, 3190, 9900, 22275, 39072, 56232, 68904, 73656, 69564, 58278, 43252, 28314, 16236, 8074, 3432, 1221, 352, 78, 12, 1]}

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


# ---------------------------------------------------------------- Grassmann algebra
# An element is {bit mask of generators: coefficient}.

def gmul(x, y):
    out = defaultdict(Fr)
    for a, u in x.items():
        for b, v in y.items():
            if not a & b:
                swaps = sum(bin(a >> i + 1).count("1") for i in range(12) if b >> i & 1)
                out[a | b] += (-1) ** swaps * u * v
    return {m: c for m, c in out.items() if c}


def gadd(*terms):
    out = defaultdict(Fr)
    for c, x in terms:
        for m, v in x.items():
            out[m] += c * v
    return {m: c for m, c in out.items() if c}


def eta(i):
    return {1 << i: Fr(1)}


def integrate(i, x):
    """Berezin integral over eta_i, with the differential acting from the left."""
    return {m ^ 1 << i: (-1) ** bin(m & (1 << i) - 1).count("1") * c for m, c in x.items() if m >> i & 1}


def frac():
    return Fr(RND.randint(1, 40), RND.randint(1, 40))


def br(a, b):
    return a[0] * b[1] - a[1] * b[0]


def comb2(x, a, y, b):
    return [x * p + y * q for p, q in zip(a, b)]


def spinors(n):
    return [[RND.choice((-1, 1)) * frac() for _ in range(2)] for _ in range(n)]


ANGLES = [(Fr(3, 5), Fr(4, 5)), (Fr(12, 13), Fr(5, 13)), (Fr(8, 17), Fr(15, 17)), (Fr(20, 29), Fr(21, 29))]
# pairs (sqrt(z), sqrt(1-z))

section("1. Splitting functions and soft limits")


def three_gluons(h, lam, lt):
    """Parke-Taylor three-point amplitude for the helicities h, with the given spinors."""
    minus = [i for i in range(3) if h[i] < 0]
    plus = [i for i in range(3) if h[i] > 0]
    z, pair = (lam, minus) if len(minus) == 2 else (lt, plus)
    if len(pair) != 2:
        return Fr(0)
    return br(z[pair[0]], z[pair[1]]) ** 4 / (br(z[0], z[1]) * br(z[1], z[2]) * br(z[2], z[0]))


def split_plus(h1, h2, a1, a2):
    """A_3(1,2,P^+)/P_12^2 without the vanishing bracket, for general alpha_1, alpha_2.
    Returns (coefficient, which bracket vanishes)."""
    l1, l2 = spinors(2)
    P3 = comb2(1 / a1, l1, 1 / a2, l2)                     # the independent pair of spinors
    x = br(l1, l2)
    # with two positive helicities the angle brackets vanish and [12] = x, otherwise opposite
    amp = three_gluons((h1, h2, 1), [l1, l2, P3], [l1, l2, P3])
    return amp / x


ok = general = True
for s, c in ANGLES:
    for h1, h2, want in ((1, -1, c ** 4), (-1, 1, s ** 4), (-1, -1, 1), (1, 1, 0)):
        ok = ok and split_plus(h1, h2, 1 / s, 1 / c) == Fr(want) / (s * c)
for _ in range(5):
    a1, a2 = frac(), frac()
    general = general and split_plus(1, -1, a1, a2) == a1 / a2 ** 3
check("A_3(1+,2-,P+)/P^2 = alpha_1/alpha_2^3 /<12> with three-particle special kinematics", general)
check("Split_+(z; 1,2) for the helicities +-, -+, --, ++", ok)


def one_line(h1, h2, hP, s, c):
    return split_plus(h1 * hP, h2 * hP, 1 / s, 1 / c)       # Split_- by parity


def super_split(kind, s, c):
    """The printed super-splitting functions for one value of A (eta_1, eta_2, eta_3 = 0,1,2),
    without the prefactor 1/sqrt(z(1-z))/bracket."""
    e = [eta(i) for i in range(3)]
    if kind == -1:
        return gadd((1, gmul(e[0], e[1])), (c, gmul(e[0], e[2])), (-s, gmul(e[1], e[2])))
    return gadd((1, e[2]), (-s, e[0]), (-c, e[1]))


ok = True
for _ in range(6):
    a1, a2 = frac(), frac()
    l1, l2 = spinors(2)
    l3 = comb2(1 / a1, l1, 1 / a2, l2)
    x = br(l1, l2)
    Q = gadd((x, gmul(eta(0), eta(1))), (br(l1, l3), gmul(eta(0), eta(2))), (br(l2, l3), gmul(eta(1), eta(2))))
    want = gadd((x, gmul(eta(0), eta(1))), (x / a2, gmul(eta(0), eta(2))), (-x / a1, gmul(eta(1), eta(2))))
    ok = ok and Q == want and x ** 4 / (x * br(l2, l3) * br(l3, l1) * x) == a1 * a2
    # A_{3,1}: delta([12] eta_3 + [23] eta_1 + [31] eta_2)
    d = gadd((x, eta(2)), (br(l2, l3), eta(0)), (br(l3, l1), eta(1)))
    ok = ok and d == gadd((x, eta(2)), (-x / a1, eta(0)), (-x / a2, eta(1)))
check("super-splitting functions from the delta functions of A_{3,2} and A_{3,1}", ok)

ok = True
for s, c in ANGLES:
    for kind in (-1, 0):
        f = super_split(kind, s, c)
        for h in product((1, -1), repeat=3):
            # the states 1 and 2 have eta^4 for negative helicity.  The exchanged state has
            # eta_3^4 (after the integration) when the other amplitude carries no eta_3
            mask = sum(1 << i for i in range(3) if h[i] < 0)
            coefficient = f.get(mask, Fr(0)) ** 4 / (s * c)
            wanted = one_line(h[0], h[1], h[2], s, c)
            bracket = -1 if sum(x < 0 for x in h) == 2 else 0
            if sum(x < 0 for x in h) in (1, 2):
                ok = ok and coefficient == (wanted if bracket == kind else 0)
check("their eta_i^4 components are the splitting functions of gluons", ok)


def mhv(points, lam, etas):
    """MHV superamplitude for one value of A: (delta^2(Q), 1/(<12><23>...))."""
    Q = gadd(*[(br(lam[i], lam[j]), gmul(etas[i], etas[j])) for i, j in combinations(points, 2)])
    d = Fr(1)
    for i, j in zip(points, points[1:] + points[:1]):
        d *= br(lam[i], lam[j])
    return Q, 1 / d


ok = soft = True
for n in (4, 5, 6):
    for s, c in ANGLES[:2]:
        lam = spinors(n + 1)                                # the last one is P
        lam[0], lam[1] = [s * x for x in lam[n]], [c * x for x in lam[n]]
        E = [eta(i) for i in range(n + 1)]
        # coefficient of the pole 1/<12> of A_n and the product Split_0 x A_{n-1}
        Q = gadd(*[(br(lam[i], lam[j]), gmul(E[i], E[j])) for i, j in combinations(range(n), 2)])
        d = Fr(1)
        for i in range(1, n):
            d *= br(lam[i], lam[(i + 1) % n])
        left, f = mhv([n] + list(range(2, n)), lam, E)
        split = gadd((1, E[n]), (-s, E[0]), (-c, E[1]))
        ok = ok and integrate(n, gmul(split, left)) == Q and 1 / d == f / (s * c)
    lam = spinors(n)
    lam[1] = [Fr(0), Fr(0)]
    E = [eta(i) for i in range(n)]
    Q = gadd(*[(br(lam[i], lam[j]), gmul(E[i], E[j])) for i, j in combinations(range(n), 2)])
    soft = soft and Q == mhv([0] + list(range(2, n)), lam, E)[0]
    direction = spinors(1)[0]                               # lambda_2 = epsilon * direction
    full = br(lam[0], direction) * br(direction, lam[2])
    rest = [0] + list(range(2, n))
    d = Fr(1)
    for i, j in zip(rest[1:], rest[2:] + rest[:1]):
        d *= br(lam[i], lam[j])
    soft = soft and 1 / (full * d) == br(lam[0], lam[2]) / full * mhv(rest, lam, E)[1]
check("MHV superamplitudes for n = 4, 5, 6: the limit <12> -> 0 gives Split_0 x A_{n-1}", ok)
check("MHV superamplitudes for n = 4, 5, 6: the soft limit <13>/(<12><23>) A_{n-1}", soft)

ok = True
for (s, c), (w, v) in product(ANGLES, ANGLES):              # z = s^2, w -> w^2
    Pp, _ = spinors(2)
    l1, l2 = [s * x for x in Pp], [c * x for x in Pp]
    l3 = [v / w * x for x in l2]
    # <12> and <23> are both zero; the ratio <13>/<23> = lambda_1/lambda_2 is finite
    ok = ok and 1 / (s * c) == 1 / s ** 2 * (l1[0] / l2[0])
check("two collinear limits: 1/sqrt(z(1-z))/<12> = <13>/(z <12><23>), independent of w", ok)
check("z -> 1: Split_0 gives (eta_P - eta_1); Split_{-1} gives -eta_2 (eta_P + eta_1), the printed sign "
      "of eta_1 is different", super_split(0, Fr(1), Fr(0)) == gadd((1, eta(2)), (-1, eta(0)))
      and super_split(-1, Fr(1), Fr(0)) == gmul(eta(1), gadd((-1, eta(2)), (-1, eta(0)))))


def fourier(f):
    """Fourier transform in eta_1, eta_2, eta_3 (bits 0-2) to tilde-eta (bits 3-5)."""
    e = {0: Fr(1)}
    for i in range(3):
        e = gmul(e, gadd((1, {0: Fr(1)}), (1, gmul(eta(i), eta(i + 3)))))
    out = gmul(f, e)
    for i in range(3):
        out = integrate(i, out)
    return {m >> 3: v for m, v in out.items()}


def proportional(x, y):
    m = next(iter(y))
    return x.keys() == y.keys() and all(x[q] * y[m] == y[q] * x[m] for q in y) and abs(x[m]) == abs(y[m])


check("non-chiral superspace: the Fourier transform exchanges the products of Split_0 and Split_{-1}",
      all(proportional(fourier(super_split(a, s, c)), super_split(-1 - a, s, c)) for a in (0, -1) for s, c in ANGLES))

section("2. Boundaries from the definition of the momentum amplituhedron")
DATA = {}


def data(a, b, name):
    if (a, b, name) not in DATA:
        DATA[a, b, name] = random_matrix(a, b)
    return DATA[a, b, name]


def image(f):
    """dim_M from the definition, Yt = C.Lt^T and Y = Cperp.L^T, together with the
    spinors lambda = Yperp.L and lambda-tilde = Ytperp.Lt, for which <Y i j> and [Yt i j]
    are the 2x2 minors."""
    n, k, (C, dC) = len(f), helicity(f), point(f)
    Ltt = tr(data(k + 2, n, "Lt"))
    Lt = tr(kernel(data(k - 2, n, "Lperp"), n) if k > 2 else [[int(i == j) for j in range(n)] for i in range(n)])
    Cp = kernel(C, n)
    lt = mul(Ltt, tr(kernel(mul(C, Ltt), k + 2)))
    lam = mul(Lt, tr(kernel(mul(Cp, Lt), n - k + 2)))
    if not dC:
        return 0, lam, lt
    # dCperp.C^T = -Cperp.dC^T is solved with a right inverse R of C, C.R = 1
    red, piv = reduce_rows([row + [int(i == j) for j in range(k)] for i, row in enumerate(C)])
    Rt = [[0] * n for _ in range(k)]
    for row, p in zip(red, piv):
        for i in range(k):
            Rt[i][p] = row[n + i]
    tangent = []
    for d in dC:
        dCp = [[-x % P for x in r] for r in mul(mul(Cp, tr(d)), Rt)]
        tangent.append(sum(mul(d, lt), []) + sum(mul(dCp, lam), []))
    return rank(tangent), lam, lt


def bracket(z, i, j):
    return (z[i][0] * z[j][1] - z[i][1] * z[j][0]) % P


def vanishing(lam, lt):
    """Vanishing <Y i i+1> ('a',i), [Yt i i+1] ('s',i) and S_{i..j} ('S',i,j)."""
    n = len(lam)
    out = {(q, i + 1) for q, z in (("a", lam), ("s", lt)) for i in range(n) if not bracket(z, i, (i + 1) % n)}
    for i, j in combinations(range(n), 2):
        if 3 <= j - i <= n - 3 and sum(bracket(lam, x, y) * bracket(lt, x, y)
                                       for x, y in combinations(range(i, j), 2)) % P == 0:
            out.add(("S", i + 1, j))
    return out


MINORS, DIM = {}, {}


def inside(f, g):
    return MINORS[f] & MINORS[g] == MINORS[f]


def stratification(n, k):
    """The recursive procedure of Section 3.1: {dimension: cells}."""
    by_dim, zero = defaultdict(list), {}
    for f in cells(k, n):
        MINORS[f] = minors_of_cell(f)
        DIM[f], lam, lt = image(f)
        by_dim[DIM[f]].append(f)
        if DIM[f] == 2 * n - 5:
            zero[f] = vanishing(lam, lt)
    out = {2 * n - 4: [top_cell(n, k)]}
    for d in range(2 * n - 5, -1, -1):
        keep = []
        for f in sorted(by_dim[d], key=lambda f: -dim_C(f)):
            if not any(inside(f, g) for g in keep):
                keep.append(f)
        if d == 2 * n - 5:
            out[d] = [f for f in keep if zero[f]]
        else:
            out[d] = [f for f in keep if sum(inside(f, g) for g in out[d + 1]) >= 2]
    return out, zero


CASES = [(n, k) for n in range(4, NMAX + 1) for k in range(2, n - 1)]
STRATA, ZERO = {}, {}
for case in CASES:
    STRATA[case], ZERO[case] = stratification(*case)


def counts(case):
    return [len(STRATA[case][d]) for d in range(2 * case[0] - 3)]


def table(case):
    n, k = case
    return TABLE[n, min(k, n - k)]


check("dim M_{n,k} = 2n-4 and (Yperp L).(Ytperp Lt) = 0 (n <= 8)",
      all(d == 2 * n - 4 and not any(map(any, mul(tr(lam), lt))) for n in range(4, 9) for k in range(2, n - 1)
          for d, lam, lt in [image(top_cell(n, k))]))
check("dim_C >= dim_M for all cells (n <= %d)" % NMAX, all(dim_C(f) >= d for f, d in DIM.items()))


def expected_facets(n, k):
    out = [{("a", i)} for i in range(1, n + 1) if k < n - 2] + [{("s", i)} for i in range(1, n + 1) if k > 2]
    if 2 < k < n - 2:
        out += [{("S", i, j - 1)} for i, j in combinations(range(1, n + 1), 2) if 3 <= j - i <= n - 3]
    return out


def facet_match(case):
    n, k = case
    got = [ZERO[case][f] for f in STRATA[case][2 * n - 5]]
    if (n, k) == (4, 2):                      # <i i+1> and [i+2 i+3] vanish together
        return len(got) == 4 and all({("a", i), ("s", (i + 1) % 4 + 1)} in got for i in range(1, 5))
    want = expected_facets(n, k)
    if k in (2, n - 2):
        kind = "a" if k == 2 else "s"
        got = [{z for z in g if z[0] == kind} for g in got]
    return len(got) == len(want) and all(w in got for w in want)


check("facets: one each for <Y i i+1> = 0, [Yt i i+1] = 0 and S_{i...j} = 0 (n <= %d)" % NMAX,
      all(facet_match(c) for c in CASES))
check("Table 1 for n <= %d: numbers of boundaries from the recursive procedure" % NMAX,
      all(counts(c) == table(c) for c in CASES))
check("k = 2 and k = n-2: the boundaries are all cells of the positive Grassmannian (n <= %d)" % NMAX,
      all(sorted(sum(STRATA[n, k].values(), [])) == sorted(cells(k, n)) and
          all(DIM[f] == dim_C(f) for f in cells(k, n)) for n, k in CASES if k in (2, n - 2)))

ok = True
for n in range(5, 9):
    for k in range(2, n - 2):                 # a black lollipop at i, next to the top cell of A_{n-1,k}
        for i in range(1, n + 1):
            others = [j for j in range(1, n + 1) if j != i]
            f = {i: i}
            for q, a in enumerate(others):
                b = others[(q + k) % (n - 1)]
                f[a] = a + (b - a) % n
            f = tuple(f[a] for a in range(1, n + 1))
            d, lam, lt = image(f)
            ok = ok and helicity(f) == k and d == 2 * n - 6 and vanishing(lam, lt) >= {("a", i), ("a", (i - 2) % n + 1)}
            ok = ok and (n == 5 or not any(q == "s" for q, *_ in vanishing(lam, lt)))
check("soft limits: a lollipop has codimension two and lies on <Y i-1 i> = 0 = <Y i i+1> (n <= 8)", ok)


def eulerian(case):
    """Every interval of the poset (with the empty face added) has as many elements of even
    as of odd dimension."""
    elements = sorted(sum(STRATA[case].values(), []), key=lambda f: DIM[f])
    below, above = [0] * len(elements), [0] * len(elements)
    for i, f in enumerate(elements):
        for j in range(i + 1):
            if inside(elements[j], f):
                below[i] |= 1 << j
                above[j] |= 1 << i
    even = sum(1 << i for i, f in enumerate(elements) if DIM[f] % 2 == 0)
    for i, f in enumerate(elements):
        x = below[i]
        if 2 * bin(x & even).count("1") - bin(x).count("1") != 1:        # interval from the empty face
            return False
        while x:
            j = x.bit_length() - 1
            x ^= 1 << j
            if j != i:
                y = below[i] & above[j]
                if 2 * bin(y & even).count("1") != bin(y).count("1"):
                    return False
    return True


check("the poset of boundaries is Eulerian: " + ", ".join("M_{%d,%d}" % c for c in CASES if c[0] <= 6),
      all(eulerian(c) for c in CASES if c[0] <= 6))

section("3. Boundaries as graphs")
# A connected piece with at least three legs is a planar tree of top cells (n_j,k_j), joined by
# internal edges.  Neighbouring white vertices k_j = 1 are merged (and also black ones,
# k_j = n_j-1), which removes the copies related by flip moves.


def compositions(legs, parts):
    if parts == 1:
        yield (legs,)
        return
    for i in range(1, len(legs) - parts + 2):
        for rest in compositions(legs[i:], parts - 1):
            yield (legs[:i],) + rest


def kinds(d):
    return [(1, "w"), (d - 1, "b")] + [(k, "g") for k in range(2, d - 1)]


_trees = {}


def subtrees(legs):
    """Rooted trees with the given legs: a leg (an integer) or (k, colour, children)."""
    if len(legs) == 1:
        return [legs[0]]
    if legs not in _trees:
        out = []
        for parts in range(2, len(legs) + 1):
            for split in compositions(legs, parts):
                for children in product(*map(subtrees, split)):
                    for k, colour in kinds(parts + 1):
                        if colour == "g" or all(isinstance(t, int) or t[1] != colour for t in children):
                            out.append((k, colour, children))
        _trees[legs] = out
    return _trees[legs]


def tree_data(t):
    """(sum of k_j - 1, sum of 2 n_j - 5) over the vertices of a rooted tree."""
    if isinstance(t, int):
        return 0, 0
    q = [tree_data(c) for c in t[2]]
    # a vertex with n_j legs and k_j = 1 or n_j-1 stands for n_j - 2 trivalent ones: dimension n_j - 1
    d = len(t[2]) + 1
    return t[0] - 1 + sum(x for x, _ in q), (2 * d - 5 if t[1] == "g" else d - 2) + sum(y for _, y in q)


def trips(root, t):
    """The permutation of a tree: a trip which enters a vertex (n_j,k_j) at the leg a leaves it
    at the leg a + k_j."""
    def leaves_from(t):
        """The leg at the end of a trip which enters the subtree t through its root."""
        return t if isinstance(t, int) else leaves_from(t[2][t[0] - 1])

    result = {}

    def walk(t, out):
        """out() is the leg reached by a trip which leaves the subtree t through its root."""
        if isinstance(t, int):
            result[t] = out()
            return
        k, _, ch = t
        m = len(ch) + 1                                    # leg 0 is the root, i+1 is child i
        for i, c in enumerate(ch):
            j = (i + 1 + k) % m
            walk(c, out if j == 0 else (lambda j=j: leaves_from(ch[j - 1])))
    walk(t, lambda: root)
    result[root] = leaves_from(t)
    return result


_pieces = {}


def pieces(legs):
    """Connected pieces on the legs: list of (trips, lifted fixed point, k, dim)."""
    if legs not in _pieces:
        if len(legs) == 1:
            out = [({legs[0]: legs[0]}, 0, 0, 0), ({legs[0]: legs[0]}, 1, 1, 0)]
        elif len(legs) == 2:
            out = [({legs[0]: legs[1], legs[1]: legs[0]}, 0, 1, 1)]
        else:
            out = []
            for t in subtrees(legs[1:]):
                k, d = tree_data(t)
                out.append((trips(legs[0], t), 0, k + 1, d + 1))
        _pieces[legs] = out
    return _pieces[legs]


def forests(legs):
    """All planar collections of connected pieces: (trips, k, dim)."""
    if not legs:
        yield {}, 0, 0
        return
    first, rest = legs[0], legs[1:]
    for size in range(len(rest) + 1):
        for chosen in combinations(range(len(rest)), size):
            block = (first,) + tuple(rest[i] for i in chosen)
            gaps, start = [], 0
            for i in chosen + (len(rest),):
                gaps.append(rest[start:i])
                start = i + 1
            for (p, loop, k, d) in pieces(block):
                for fill in product(*(list(forests(g)) for g in gaps)):
                    perm = {a: (b, loop) for a, b in p.items()}
                    for q, _, _ in fill:
                        perm.update(q)
                    yield perm, k + sum(x[1] for x in fill), d + sum(x[2] for x in fill)


def decorated(perm):
    n = len(perm)
    return tuple(a + (b - a) % n + (n if a == b and loop else 0) for a, (b, loop) in sorted(perm.items()))


GRAPHS = defaultdict(dict)


def all_graphs(n):
    if (n, 0) not in GRAPHS:
        total = Counter()
        for perm, k, d in forests(tuple(range(1, n + 1))):
            f = decorated(perm)
            total[n] += 1
            GRAPHS[n, k][f] = d
        GRAPHS[n, "number"] = total[n]
    return GRAPHS


for n in range(4, NMAX + 1):
    all_graphs(n)
check("different graphs have different permutations, and k is the helicity (n <= %d)" % NMAX,
      all(sum(len(GRAPHS[n, k]) for k in range(n + 1)) == GRAPHS[n, "number"] and
          all(helicity(f) == k for k in range(n + 1) for f in GRAPHS[n, k]) for n in range(4, NMAX + 1)))
check("the graphs are exactly the boundaries found from the definition (n <= %d)" % NMAX,
      all(set(GRAPHS[c]) == set(sum(STRATA[c].values(), [])) for c in CASES))
check("dim_M = sum of (2 n_j - 4) - (p-1), plus 1 for each line, for all of them",
      all(GRAPHS[c][f] == DIM[f] for c in CASES for f in GRAPHS[c]))


def example():
    """The printed example with 15 legs: A_{5,2}-A_{4,2}, A_{4,2}, a line and two lollipops."""
    # clockwise from the top: 1..4 on A_{5,2}, 5 white lollipop, 6,7,8 on A_{4,2}, 9 black
    # lollipop, 10..13 on the other A_{4,2}, 14-15 the line
    perm = {a: (b, 0) for a, b in trips(1, (2, "g", (2, 3, 4, (2, "g", (6, 7, 8))))).items()}
    perm.update({a: (b, 0) for a, b in trips(10, (2, "g", (11, 12, 13))).items()})
    perm.update({5: (5, 1), 9: (9, 0), 14: (15, 0), 15: (14, 0)})
    return decorated(perm)


check("the printed example has dim_M = 14 (n = 15, k = 7)", helicity(example()) == 7 and image(example())[0] == 14)

section("4. Generating functions")
# Numbers of graphs from generating functions.  A polynomial in q (dimension) and y
# (helicity) is stored as one integer, q = 2^64 and y = q^40.  Series are lists in the
# number of legs.
QQ, YY = 1 << 64, 1 << 64 * 40


def series_mul(a, b, n):
    out = [0] * (n + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(n + 1 - i):
                if b[j]:
                    out[i + j] += x * b[j]
    return out


def boundary_series(n, q, y, times=series_mul, one=1):
    """Sum over all graphs with up to n legs of q^dim y^k."""
    W, B, G = ([0] * (n + 1) for _ in range(3))
    x = [0, one] + [0] * (n - 1)

    def plus(*s):
        return [sum(t[1:], t[0]) for t in zip(*s)]
    for size in range(2, n):              # each step makes one more order correct
        new = [[0] * (n + 1) for _ in range(3)]
        for which, base in enumerate((plus(x, B, G), plus(x, W, G), plus(x, W, B, G))):
            power = base
            for d in range(3, n + 1):
                power = times(power, base, n)
                if which == 0:
                    weight = q ** (d - 2)
                elif which == 1:
                    weight = (y * q) ** (d - 2)
                else:
                    weight = sum(y ** (k - 1) for k in range(2, d - 1)) * q ** (2 * d - 5) if d > 3 else 0
                for i in range(n + 1):
                    if power[i]:
                        new[which][i] += weight * power[i]
        W, B, G = new
    pieces = [0, one * (1 + y), one * y * q] + [0] * (n - 2)
    for i, t in enumerate(plus(W, B, G)[:n]):
        if t:
            pieces[i + 1] += y * q * t
    N = [one] + [0] * n                  # N = 1 + sum_m pieces_m x^m N^m: planar arrangements
    for _ in range(n):
        new, power = [one] + [0] * n, [one] + [0] * n
        for m in range(1, n + 1):
            power = times(power, N, n)
            for i in range(n + 1 - m):
                if power[i] and pieces[m]:
                    new[i + m] += pieces[m] * power[i]
        N = new
    return N


def unpack(x, n, k):
    x = x >> 64 * 40 * k & YY - 1
    return [x >> 64 * d & QQ - 1 for d in range(2 * n - 3)]


SERIES = boundary_series(12, QQ, YY)
check("Table 1, n = 4,...,8: all nine rows", all(unpack(SERIES[n], n, k) == v for (n, k), v in TABLE.items()))
for n in (9, 10, 11, 12):
    todo = {c: v for c, v in GENERATING.items() if c[0] == n}
    check("Table 2, n = %d: " % n + ", ".join("F_{%d,%d}" % c for c in todo),
          all(unpack(SERIES[n], n, k) == v for (_, k), v in todo.items()))
check("F_{n,k} = F_{n,n-k} (n <= 12)", all(unpack(SERIES[n], n, k) == unpack(SERIES[n], n, n - k)
                                          for n in range(4, 13) for k in range(2, n - 1)))
check("the explicit graphs give the same numbers (n <= %d)" % NMAX,
      all([sum(1 for d in GRAPHS[c].values() if d == e) for e in range(2 * c[0] - 3)] == unpack(SERIES[c[0]], *c)
          for c in CASES))


def cells_by_dimension(k, n):
    c = Counter(map(dim_C, cells(k, n)))
    return [c[d] for d in range(max(c) + 1)]


check("F_{n,2} counts the cells of G_+(2,n) (n <= 8)",
      all(unpack(SERIES[n], n, 2) == cells_by_dimension(2, n) for n in range(4, 9)))
check("F_{n,k}(1) = 1 for the printed functions",
      all(sum((-1) ** d * c for d, c in enumerate(v)) == 1 for v in list(TABLE.values()) + list(GENERATING.values())))

# Euler characteristic: q = -1, polynomials in y as integers with signed digits
EULER = 24
Y2 = 1 << 80
series = boundary_series(EULER, -1, Y2)


def signed_digits(x, number):
    out = []
    for _ in range(number):
        d = x % Y2
        d -= Y2 if d >= Y2 // 2 else 0
        out.append(d)
        x = (x - d) // Y2
    return out + [x]


check("beyond the paper: Euler characteristic 1 for all k and all n <= %d" % EULER,
      all(signed_digits(series[n], n + 1) == [1] * (n + 1) + [0] for n in range(1, EULER + 1)))

section("5. Le-diagrams")


def le_diagrams(k, n):
    """All diagrams in a k x (n-k) box: no 0 has a + above it and a + to its left."""
    out = []

    def build(rows, width):
        if len(rows) == k:
            out.append(tuple(rows))
            return
        for w in range(width + 1):
            for bits in range(1 << w):
                r = "".join("+" if bits >> i & 1 else "0" for i in range(w))
                if all(x == "+" or "+" not in r[:i] or all(q[i] == "0" for q in rows)
                       for i, x in enumerate(r)):
                    build(rows + [r], w)
    build([], n - k)
    return out


def le_permutation(rows, n):
    """Decorated permutation of a Le-diagram from its pipe dream: a pipe goes straight at 0
    and turns at +, from the lower right border to the upper left one."""
    k, label, step, row_label, column_label = len(rows), 0, n - len(rows), [], {}
    for r in rows:
        while step > len(r):
            step, label = step - 1, label + 1
            column_label[step] = label
        label += 1
        row_label.append(label)
    while step > 0:
        step, label = step - 1, label + 1
        column_label[step] = label
    height = {c: sum(len(r) > c for r in rows) for c in column_label}
    f = [0] * n

    def follow(r, c, left):
        while r >= 0 and c >= 0:
            if rows[r][c] == "+":
                left = not left
            if left:
                c -= 1
            else:
                r -= 1
        return row_label[r] if c < 0 else column_label[c]
    for r in range(k):
        a, b = row_label[r], follow(r, len(rows[r]) - 1, True)
        f[a - 1] = b, 1
    for c, a in column_label.items():
        f[a - 1] = follow(height[c] - 1, c, False), 0
    return tuple(a + (b - a) % n + (n if b == a and pivot else 0) for a, (b, pivot) in enumerate(f, 1))


ok = True
for k, n in ((1, 4), (2, 4), (2, 5), (3, 5), (3, 6)):
    perms = {le_permutation(d, n): d for d in le_diagrams(k, n)}
    ok = ok and len(perms) == len(le_diagrams(k, n)) and set(perms) == set(cells(k, n))
    ok = ok and all(dim_C(f) == "".join(d).count("+") for f, d in perms.items())
check("Le-diagrams and decorated permutations are in bijection; dim_C = number of +", ok)

BAD3 = [("+*+", "*++", "++"), ("+*+", "*++", "+++"), ("*+*", "+++", "*++")]
BAD4 = ("+00+", "00++", "0++", "++")


def matches(pattern, rows, columns, d):
    """The entries of d at the given rows and columns fit the pattern and are not all +."""
    full = True
    for r, p in zip(rows, pattern):
        for c, x in zip(columns, p):
            if c >= len(d[r]) or x not in ("*", d[r][c]):
                return False
            full = full and d[r][c] == "+"
        if len(p) < len(columns):
            if columns[len(p)] < len(d[r]):              # here the box must be missing
                return False
            full = False
    return not full


def contains(patterns, d):
    """One of the patterns appears on some rows and columns of the diagram."""
    return any(matches(p, rows, cols, d) for p in patterns for rows in combinations(range(len(d)), len(p))
               for cols in combinations(range(len(d[0])), len(p[0])))


all_graphs(6)
missing = {d for d in le_diagrams(3, 6) if le_permutation(d, 6) not in GRAPHS[6, 3]}
check("M_{6,3}: the cells which are not boundaries are the 14 of the three printed Le-diagrams",
      len(missing) == 14 and all(contains(BAD3, d) for d in missing) and
      not any(contains(BAD3, d) for d in set(le_diagrams(3, 6)) - missing))


def compare(k, n, patterns):
    """Diagrams which are (not boundaries without a pattern, boundaries with a pattern)."""
    all_graphs(n)
    a, b = [], []
    for d in le_diagrams(k, n):
        is_boundary, bad = le_permutation(d, n) in GRAPHS[n, k], contains(patterns, d)
        if is_boundary == bad:
            (b if bad else a).append(d)
    return a, b


check("M_{7,3}: a cell is not a boundary exactly when its diagram contains one of the three",
      compare(3, 7, BAD3) == ([], []))
if NMAX == 7:
    check("M_{8,3}: the same", compare(3, 8, BAD3) == ([], []))
    check("M_{8,4}: the three diagrams find all but one of the cells which are not boundaries, and "
          "this one is the printed diagram", compare(4, 8, BAD3) == ([BAD4], []))

print("\nSummary: %d passed, %d failed   (%.0f s)" % (passed, failed, time.time() - T0))
sys.exit(1 if failed else 0)
