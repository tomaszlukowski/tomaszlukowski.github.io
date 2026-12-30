# SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski
"""
Checks for arXiv:1805.01301
L. Ferro, T. Lukowski, M. Parisi,
"Amplituhedron meets Jeffrey-Kirwan residue"

Usage:  python check_1805.01301.py
        python check_1805.01301.py 100

The optional number (between 45 and 100, default 45) selects the cyclic
polytopes C(n,m): all those with at most this many triangulations are tested.

Only the standard library is needed. All arithmetic is exact (fractions).
"""
import itertools, math, random, sys, time
from fractions import Fraction as Fr

LIMIT = 45
if len(sys.argv) > 1:
    if len(sys.argv) > 2 or not sys.argv[1].isdigit() or not 45 <= int(sys.argv[1]) <= 100:
        print("The argument must be a whole number between 45 and 100.")
        sys.exit(2)
    LIMIT = int(sys.argv[1])

start = time.time()
rnd = random.Random(180501301)
passed = failed = 0


def section(title):
    print("\n" + title)


def report(name, ok, detail=""):
    global passed, failed
    passed, failed = passed + bool(ok), failed + (not ok)
    print(("  PASS  " if ok else "  FAIL  ") + name)
    if detail:
        print("          " + detail)
    sys.stdout.flush()


# ---------------------------------------------------------------- linear algebra

def det(m):
    m, d = [list(map(Fr, r)) for r in m], Fr(1)
    for i in range(len(m)):
        p = next((r for r in range(i, len(m)) if m[r][i]), None)
        if p is None:
            return Fr(0)
        if p != i:
            m[i], m[p], d = m[p], m[i], -d
        d *= m[i][i]
        for r in range(i + 1, len(m)):
            f = m[r][i] / m[i][i]
            if f:
                m[r] = [x - f * y for x, y in zip(m[r], m[i])]
    return d


def inverse(m):
    n = len(m)
    a = [list(map(Fr, r)) + [Fr(i == j) for j in range(n)] for i, r in enumerate(m)]
    for i in range(n):
        p = next(r for r in range(i, n) if a[r][i])
        a[i], a[p] = a[p], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for r in range(n):
            if r != i and a[r][i]:
                a[r] = [x - a[r][i] * y for x, y in zip(a[r], a[i])]
    return [r[n:] for r in a]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def whole(v):
    """The positive multiple of v with coprime integer entries."""
    den = math.lcm(*[Fr(x).denominator for x in v])
    v = [int(x * den) for x in v]
    g = math.gcd(*v) or 1
    return tuple(x // g for x in v)


def mul(a, b):
    cols = list(zip(*b))
    return [[dot(r, c) for c in cols] for r in a]


def positive(n, d):
    """n points in d dimensions with positive ordered minors (points are numbered from 1; entry 0 is empty)."""
    t = list(itertools.accumulate(Fr(rnd.randint(2, 9), rnd.randint(2, 5)) for _ in range(n)))
    z = [[x ** p for p in range(d)] for x in t]
    for _ in range(2):
        for i in range(d - 1):
            a, b = Fr(rnd.randint(1, 5), 7), Fr(rnd.randint(1, 5), 9)
            for row in z:
                row[i + 1] += a * row[i]
                row[i] += b * row[i + 1]
    return [None] + z


def inside(z, k):
    """A point Y = C.Z with positive C, as k rows."""
    n = len(z) - 1
    c = [[Fr(rnd.randint(1, 9), rnd.randint(1, 4)) for _ in range(n)]] if k == 1 else [list(r) for r in zip(*positive(n, k)[1:])]
    size = [Fr(10) ** rnd.randint(-2, 2) for _ in range(n)]        # rescaled columns, to reach all parts of the amplituhedron
    return mul([[x * s for x, s in zip(row, size)] for row in c], z[1:])


def br(z, ids, y=()):
    """The bracket <Y ids> or <ids>."""
    return det(list(y) + [z[i] for i in ids])


def bracket(z, y, ids):
    """[i_1 ... i_{m+1}] with the indices in the given order."""
    m, r = len(ids) - 1, br(z, ids) ** (len(ids) - 1)
    for s in range(m + 1):
        r /= br(z, (ids[s:] + ids[:s])[:m], y)
    return r


def inversions(p):
    return sum(a > b for a, b in itertools.combinations(p, 2))


# ---------------------------------------------------------------- charges, cones, chambers

class Charges:
    """beta_i(x) = beta_i.x + alpha_i for i = 1..n, with all bases and cones."""

    def __init__(self, beta, alpha, prefactor=Fr(1)):
        self.n, self.r = len(beta) - 1, len(beta[1])
        self.beta, self.alpha, self.pre = beta, alpha, prefactor
        self.dual = {}
        for a in itertools.combinations(range(1, self.n + 1), self.r):
            # row j of the dual basis gives the coefficient of beta_{a_j} in eta
            self.dual[a] = list(zip(*inverse([beta[i] for i in a])))
        # the same up to positive factors, as integers, for fast sign tests
        self.sign = {a: [whole(v) for v in d] for a, d in self.dual.items()}
        self.res = {}

    def cones(self, eta):
        """All bases whose cone contains eta; None if eta is not generic."""
        eta, out = whole(eta), []
        for a, d in self.sign.items():
            c = [dot(v, eta) for v in d]
            if 0 in c:
                return None
            if min(c) > 0:
                out.append(a)
        return frozenset(out)

    def residue(self, a):
        """1/|det(beta_A)| Product 1/beta_j(x_A), including the prefactor of the form."""
        if a not in self.res:
            xa = [-sum(self.alpha[i] * self.dual[a][j][p] for j, i in enumerate(a)) for p in range(self.r)]
            out = self.pre / abs(det([self.beta[i] for i in a]))
            for j in range(1, self.n + 1):
                if j not in a:
                    out /= dot(self.beta[j], xa) + self.alpha[j]
            self.res[a] = out
        return self.res[a]

    def jk(self, chamber):
        return sum(self.residue(a) for a in chamber)

    def direction(self):
        return [rnd.randint(-99, 99) for _ in range(self.r)]

    def spread(self):
        """A point in a random cone, with coefficients of very different sizes."""
        a = rnd.choice(list(self.dual))
        c = [Fr(10) ** rnd.randint(-3, 3) * rnd.randint(1, 9) for _ in a]
        return [sum(x * self.beta[i][p] for x, i in zip(c, a)) for p in range(self.r)]

    def neighbour(self, eta, d):
        """First chamber behind the first wall on the ray eta + t d."""
        cross = {}
        for w in {max(w, tuple(-x for x in w)) for v in self.sign.values() for w in v}:
            a, b = dot(w, eta), dot(w, d)
            if a * b < 0:
                cross[Fr(-a, b)] = cross.get(Fr(-a, b), 0) + 1
        here, old = sorted(cross), self.cones(eta)
        for lo, hi in zip(here, here[1:] + here[-1:]):
            t = (lo + hi) / 2 if hi > lo else lo + 1
            for k in range(1, 9):       # a simple fraction between the two walls
                s = t.limit_denominator(10 ** k)
                if lo < s and (s < hi or hi == lo):
                    t = s
                    break
            new = whole([x + t * y for x, y in zip(eta, d)])
            c = self.cones(new)
            if cross[lo] > 1:            # two walls at once: not a neighbour
                return None
            if c is not None and c != old:
                return c, new
        return None

    def chambers(self, rays):
        """Walk from chamber to chamber along random rays: {chamber: eta} and the pairs of neighbours."""
        eta = self.direction()
        while self.cones(eta) is None:
            eta = self.direction()
        first = self.cones(eta)
        seen, todo, edges = {first: eta}, [first], set()
        while todo:
            c = todo.pop()
            for _ in range(rays):
                goal, eta = self.spread(), seen[c]
                size = Fr(sum(abs(x) for x in eta)) / sum(abs(x) for x in goal)
                step = self.neighbour(eta, whole([size * x - y for x, y in zip(goal, eta)]))
                if step is None:
                    continue
                new, e = step
                edges.add(frozenset((c, new)))
                if new not in seen:
                    top = max(abs(x) for x in e)
                    small = [round(Fr(10 ** 6 * x, top)) for x in e]
                    seen[new] = small if self.cones(small) == new else e
                    todo.append(new)
        return seen, edges


def gale(z, y=None):
    """Charges from formula (Zperp) and, for a given Y, the constant terms and the prefactor 1/<n-m..n>."""
    n, d = len(z) - 1, len(z[1])
    r, last = n - d, list(range(n - d + 1, n + 1))
    den = br(z, last)
    beta, alpha = [None], [None]
    for i in range(1, n + 1):
        if i <= r:
            beta.append([Fr(i == a) for a in range(1, r + 1)])
            alpha.append(Fr(0))
        else:
            beta.append([-br(z, [a if j == i else j for j in last]) / den for a in range(1, r + 1)])
            alpha.append(det([y[0] if j == i else z[j] for j in last]) / den if y else Fr(0))
    return Charges(beta, alpha, 1 / abs(den))


def others(n, a):
    return tuple(i for i in range(1, n + 1) if i not in a)


def simplices(n, chamber):
    return frozenset(others(n, a) for a in chamber)


def all_triangulations(n, m):
    """All triangulations of C(n,m) connected by bistellar flips, found without charges."""
    parts = []
    for s in itertools.combinations(range(1, n + 1), m + 2):
        faces = [frozenset(s[:i] + s[i + 1:] for i in range(p, m + 2, 2)) for p in (0, 1)]
        parts += [tuple(faces), tuple(faces[::-1])]
    first = frozenset(s for s in standard(n, m))
    seen, todo = {first}, [first]
    while todo:
        t = todo.pop()
        for a, b in parts:
            if a <= t:
                new = (t - a) | b
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
    return seen


def standard(n, m):
    """The representations of Omega printed in Section 2.3."""
    if m == 1:
        return [(i, i + 1) for i in range(1, n)]
    if m == 2:
        return [(1, i, i + 1) for i in range(2, n)]
    if m == 3:
        return [(i, i + 1, j, j + 1) for i in range(1, n - 2) for j in range(i + 2, n)]
    return [(1, i, i + 1, j, j + 1) for i in range(2, n - 2) for j in range(i + 2, n)]


# sign between c > 0 inside a simplex and the bracket [i_1 ... i_{m+1}]
SIGN = {1: -1, 2: 1, 3: 1, 4: 1}


def omega(z, y, simp, m):
    return sum(bracket(z, y, s) for s in simp)


print("arXiv:1805.01301  -  checks")

section("1. Charges and the Gale transform")
ok = True
for n, m in [(4, 2), (5, 2), (7, 2), (7, 3), (8, 4), (5, 1)]:
    z = positive(n, m + 1)
    y = inside(z, 1)
    q = gale(z, y)
    x = [Fr(rnd.randint(-9, 9), 7) for _ in range(q.r)]
    c = [dot(q.beta[i], x) + q.alpha[i] for i in range(1, n + 1)]
    ok &= mul([c], z[1:]) == y and c[:q.r] == x
    ok &= all(v == 0 for row in mul(list(zip(*q.beta[1:])), z[1:]) for v in row)
report("the charges solve Y = Sum c_i Z_i and are the Gale transform of Z", ok)
z = positive(4, 3)
y = inside(z, 1)
b = lambda *ids: br(z, ids)
by = lambda *ids: br(z, ids, y)
x = Fr(5, 7)
q = gale(z, y)
printed = [x, by(3, 4) / b(2, 3, 4) - x * b(1, 3, 4) / b(2, 3, 4), -by(2, 4) / b(2, 3, 4) + x * b(1, 2, 4) / b(2, 3, 4), by(2, 3) / b(2, 3, 4) - x * b(1, 2, 3) / b(2, 3, 4)]
report("the printed form omega for n = 4, m = 2, with prefactor 1/<234>", printed == [dot(q.beta[i], [x]) + q.alpha[i] for i in range(1, 5)] and q.pre == 1 / b(2, 3, 4),
       "the general formula for omega_{n,1} omits this prefactor, 1/<n-m .. n>")
z5, z6 = positive(5, 3), positive(6, 5)
b5, b6 = (lambda *i: br(z5, i)), (lambda *i: br(z6, i))
q5, q6 = gale(z5), gale(z6)
ok = q5.beta[3:] == [[-b5(1, 4, 5) / b5(3, 4, 5), -b5(2, 4, 5) / b5(3, 4, 5)], [b5(1, 3, 5) / b5(3, 4, 5), b5(2, 3, 5) / b5(3, 4, 5)], [-b5(1, 3, 4) / b5(3, 4, 5), -b5(2, 3, 4) / b5(3, 4, 5)]]
ok &= q6.beta[1:] == [[(-1) ** i * b6(*[j for j in range(1, 7) if j != i + 1]) / b6(2, 3, 4, 5, 6)] for i in range(6)]
z3, z4 = positive(3, 2), positive(4, 2)
b3, b4 = (lambda *i: br(z3, i)), (lambda *i: br(z4, i))
ok &= gale(z3).beta[1:] == [[1], [-b3(1, 3) / b3(2, 3)], [b3(1, 2) / b3(2, 3)]]
ok &= gale(z4).beta[3:] == [[-b4(1, 4) / b4(3, 4), -b4(2, 4) / b4(3, 4)], [b4(1, 3) / b4(3, 4), b4(2, 3) / b4(3, 4)]]
report("the printed charges for (n,m) = (5,2), (6,4), (3,1), (4,1)", ok)


def clockwise(vectors):
    """Each vector lies clockwise of the previous one, and all together make one turn."""
    v = vectors + vectors[:1]
    turn = all(a[0] * c[1] - a[1] * c[0] < 0 for a, c in zip(v, v[1:]))
    return turn and abs(sum(math.atan2(float(a[0] * c[1] - a[1] * c[0]), float(dot(a, c))) for a, c in zip(v, v[1:])) + 2 * math.pi) < 1e-6


def ten(beta):
    return [[(-1) ** i * v for v in beta[(i - 1) % 5 + 1]] for i in range(1, 11)]


report("n = 5, m = 2: -b1, b2, -b3, b4, -b5, b1, -b2, b3, -b4, b5 are ordered clockwise", all(clockwise(ten(gale(positive(5, 3)).beta)) for _ in range(20)), "20 random sets of positive data")
ok = True
for n, m in [(5, 2), (6, 2), (7, 4), (6, 3)]:
    q = gale(positive(n, m + 1))
    for _ in range(200):
        c = q.cones(q.direction())
        ok &= c is None or len(c) > 0
report("every generic eta lies in at least one cone", ok, "200 random eta for each of (n,m) = (5,2), (6,2), (7,4), (6,3)")

section("2. JK-residue, chambers and triangulations for k = 1")
ok = True
for m in (1, 2, 3, 4):
    z = positive(m + 3, m + 1)
    y = inside(z, 1)
    q = gale(z, y)
    ok &= all(q.residue(a) == SIGN[m] * bracket(z, y, others(m + 3, a)) for a in q.dual)
report("the residue at the pole of a basis A is the bracket of the other m + 1 points", ok, "m = 1, 2, 3, 4; for m = 1 with the opposite sign")
KNOWN = {1: lambda n: 2 ** (n - 2), 2: lambda n: math.comb(2 * n - 4, n - 2) // (n - 1), 3: lambda n: {4: 1, 5: 2, 6: 6, 7: 25, 8: 138}.get(n, 999), 4: lambda n: {5: 1, 6: 2, 7: 7, 8: 40}.get(n, 999)}
CASES = [(n, m) for m in (1, 2, 3, 4) for n in range(m + 2, 11) if KNOWN[m](n) <= LIMIT]
data = {}
for m in (1, 2, 3, 4):
    counts, same, equal, proper = [], True, True, True
    for n in [n for n, mm in CASES if mm == m]:
        z = positive(n, m + 1)
        y = inside(z, 1)
        q = gale(z, y)
        flips = all_triangulations(n, m)
        # enough rays to find every neighbour; more if a chamber is still missing
        for rays in (12, 40, 150):
            ch, edges = q.chambers(rays)
            if len(ch) >= len(flips):
                break
        data[n, m] = (z, y, q, ch, edges)
        tri = {simplices(n, c) for c in ch}
        counts.append((n, len(ch)))
        same &= tri == flips and len(ch) == KNOWN[m](n)
        target = SIGN[m] * omega(z, y, standard(n, m), m)
        equal &= all(q.jk(c) == target for c in ch)
        points = [inside(z, 1) for _ in range(5)]
        for p in points:
            pq = gale(z, p)
            full = {others(n, a) for a in q.dual if all(dot(pq.beta[j], [-sum(pq.alpha[i] * pq.dual[a][t][s] for t, i in enumerate(a)) for s in range(pq.r)]) + pq.alpha[j] > 0 for j in others(n, a))}
            proper &= all(len(full & t) == 1 for t in tri)
    txt = ", ".join(f"n = {n}: {c}" for n, c in counts)
    report(f"m = {m}: chambers = triangulations of C(n,{m}), with the number given in the paper", same, txt)
    report(f"m = {m}: the JK-residue is the same in every chamber and equals the printed Omega", equal)
    report(f"m = {m}: in every chamber, each of 5 points of the polytope lies in exactly one simplex", proper)

section("3. Bistellar flips and the secondary polytope")
FLIPS = {1: [[(1, 3)], [(1, 2), (2, 3)]],
         2: [[(1, 2, 3), (1, 3, 4)], [(1, 2, 4), (2, 3, 4)]],
         3: [[(1, 2, 3, 5), (1, 3, 4, 5)], [(1, 2, 3, 4), (1, 2, 4, 5), (2, 3, 4, 5)]],
         4: [[(1, 2, 3, 4, 5), (1, 2, 3, 5, 6), (1, 3, 4, 5, 6)], [(1, 2, 3, 4, 6), (1, 2, 4, 5, 6), (2, 3, 4, 5, 6)]]}
ok = grt = True
for m, (left, right) in FLIPS.items():
    n = m + 4
    z = positive(n, m + 1)
    y = inside(z, 1)
    q = gale(z, y)
    for s in itertools.combinations(range(1, n + 1), m + 2):
        side = [sum(bracket(z, y, tuple(s[i - 1] for i in b)) for b in part) for part in (left, right)]
        ok &= side[0] == side[1]
        # divisors D_l = beta_{j_l} for the complement of s, and the product of the others: residues with signs add to zero
        j = others(n, s)
        grt &= sum(q.residue(tuple(sorted(j + (i,)))) * (1 if det([q.beta[l] for l in j + (i,)]) > 0 else -1) for i in s) == 0
report("the printed identities for m = 1, 2, 3, 4", ok, "all choices of indices for n = m + 4")
report("they are the global residue theorem for the divisors D_l = beta_{j_l}", grt)


def flips_between(ts, m):
    """Pairs of triangulations related by one flip."""
    pairs = set()
    ts = set(ts)
    for t in ts:
        for s in {tuple(sorted(set(a) | set(b))) for a, b in itertools.combinations(t, 2) if len(set(a) | set(b)) == m + 2} | ({(a[0], x, a[1]) for a in t for x in range(a[0] + 1, a[1])} if m == 1 else set()):
            faces = [frozenset(s[:i] + s[i + 1:] for i in range(p, m + 2, 2)) for p in (0, 1)]
            for a, b in (faces, faces[::-1]):
                if a <= t and (t - a) | b in ts:
                    pairs.add(frozenset((t, (t - a) | b)))
    return pairs


graph = {}
ok = True
for (n, m), (z, y, q, ch, edges) in data.items():
    graph[n, m] = flips_between([simplices(n, c) for c in ch], m)
    ok &= {frozenset(simplices(n, c) for c in e) for e in edges} <= graph[n, m]
report("neighbouring chambers are related by one flip", ok, "all neighbours met on the random rays")
degree = lambda n, m: [sum(t in e for e in graph[n, m]) for t in {t for e in graph[n, m] for t in e}]


def connected(e):
    e = [set(x) for x in e]
    group = set(e[0])
    while True:
        new = group.union(*[x for x in e if x & group])
        if new == group:
            return group == set().union(*e)
        group = new


polygon = [c for c in data if c[0] == c[1] + 3]
report("n = m + 2: two triangulations; n = m + 3: the flips form an n-gon", all(len(data[c][3]) == 2 for c in data if c[0] == c[1] + 2) and all(len(data[c][3]) == c[0] and set(degree(*c)) == {2} and connected(graph[c]) for c in polygon), "(n,m) = " + ", ".join(map(str, polygon)))
label = lambda t: frozenset(i for a in t for i in a)
report("m = 1: a hypercube; triangulations are subsets of {2,..,n-1} and flips change one element", all({frozenset(map(label, e)) for e in graph[c]} == {frozenset((frozenset(s) | {1, c[0]}, frozenset(s) ^ {x} | {1, c[0]})) for r in range(c[0] - 1) for s in itertools.combinations(range(2, c[0]), r) for x in range(2, c[0])} for c in data if c[1] == 1))
sizes = lambda c: {len(x) for x in data[c][3]}
report("the number of cones around eta: n - 2 for m = 2, (n-3)(n-4)/2 for m = 4", all(sizes(c) == {c[0] - 2 if c[1] == 2 else (c[0] - 3) * (c[0] - 4) // 2} for c in data if c[1] in (2, 4)))
ok = all(abs(len(a) - len(b)) == 1 for c in data if c[1] == 3 for a, b in map(tuple, graph[c]))
report("m = 3: the number of simplices changes by one in every flip", ok, "C(7,3) has triangulations with " + ", ".join(map(str, sorted(sizes((7, 3))))) + " simplices")
ok = True
for (n, m), (z, y, q, ch, edges) in data.items():
    # GKZ vectors, whose convex hull is the secondary polytope, for the points in the chart with first coordinate 1
    zz = [None] + [[v / p[0] for v in p] for p in z[1:]]
    qq = gale(zz)
    vol = {s: br(zz, s) for s in itertools.combinations(range(1, n + 1), m + 1)}
    gkz = {c: [sum(vol[s] for s in simplices(n, c) if i in s) for i in range(1, n + 1)] for c in ch}
    if n == m + 4 and m > 2:
        sample = rnd.sample(list(ch), min(12, len(ch)))
    else:
        sample = list(ch)
    for c in sample:
        # the same chamber for the rescaled points: beta_i becomes proportional to z_i1 beta_i
        a = min(c)
        co = [dot(v, ch[c]) / z[i][0] for v, i in zip(q.dual[a], a)]
        eta = [sum(x * qq.beta[i][p] for x, i in zip(co, a)) for p in range(qq.r)]
        ok &= qq.cones(eta) == c
        height = [-x for x in eta] + [0] * (m + 1)
        value = {d: dot(height, g) for d, g in gkz.items()}
        ok &= sorted(value, key=value.get)[-1] == c and sorted(value.values())[-1] > sorted(value.values())[-2]
report("the chamber fan is the normal fan of the secondary polytope", ok, "in the direction eta the GKZ vector of the chamber of eta is the strict maximum")
walls = {c: max(degree(*c)) for c in data if c[0] > c[1] + 3}
report("chambers with more walls than dimensions exist for m = 3, n = 7, but not for m = 2", walls[7, 3] > 3 and all(set(degree(*c)) == {c[0] - 3} for c in data if c[1] == 2),
       "largest number of walls, for (n,m): " + ", ".join(f"{c}: {w}" for c, w in walls.items() if c[1] != 1) + "; the dimension is n - m - 1")

section("4. Printed examples")
z = positive(5, 3)
y = inside(z, 1)
q = gale(z, y)
PENTAGON = {(1, 4): ([(1, 2), (1, 4), (3, 4)], [(5, 3, 4), (5, 2, 3), (5, 1, 2)]), (4, 2): ([(4, 2), (1, 2), (4, 5)], [(3, 5, 1), (3, 4, 5), (3, 1, 2)]),
            (2, 5): ([(2, 5), (4, 5), (2, 3)], [(1, 3, 4), (1, 2, 3), (1, 4, 5)]), (5, 3): ([(5, 3), (2, 3), (5, 1)], [(4, 1, 2), (4, 5, 1), (4, 2, 3)]),
            (3, 1): ([(3, 1), (5, 1), (3, 4)], [(2, 4, 5), (2, 3, 4), (2, 5, 1)])}
ok = True
for (i, j), (cones, terms) in PENTAGON.items():
    c = q.cones([a + b for a, b in zip(q.beta[i], q.beta[j])])
    ok &= c == {tuple(sorted(x)) for x in cones} and simplices(5, c) == {tuple(sorted(t)) for t in terms} and omega(z, y, terms, 2) == q.jk(c)
report("n = 5, m = 2: the five chambers, their cones, and the five printed representations", ok)
report("the flip [523] + [512] = [351] + [312]", omega(z, y, [(5, 2, 3), (5, 1, 2)], 2) == omega(z, y, [(3, 5, 1), (3, 1, 2)], 2))
z = positive(4, 3)
q = gale(z)
report("n = 4, m = 2: [234] + [241] for eta > 0 and [134] + [123] for eta < 0", simplices(4, q.cones([1])) == {(2, 3, 4), (1, 2, 4)} and simplices(4, q.cones([-1])) == {(1, 3, 4), (1, 2, 3)})
q = gale(positive(6, 5))
report("n = 6, m = 4: the two printed representations", simplices(6, q.cones([1])) == {(2, 3, 4, 5, 6), (1, 2, 4, 5, 6), (1, 2, 3, 4, 6)} and simplices(6, q.cones([-1])) == {(1, 3, 4, 5, 6), (1, 2, 3, 5, 6), (1, 2, 3, 4, 5)})


def cyclic(n, m):
    return {frozenset(tuple(sorted((i + r - 1) % n + 1 for i in s)) for s in standard(n, m)) for r in range(n)}


tri = {c: {simplices(c[0], x) for x in data[c][3]} for c in data}
report("n = 7, m = 4: the seven triangulations are the cyclic images of Sum [1 i i+1 j j+1]", tri[7, 4] == cyclic(7, 4))
report("n = 4, 5, m = 2: all are cyclic images of Sum [1 i i+1]; for n = 6 there are others", tri[4, 2] == cyclic(4, 2) and tri[5, 2] == cyclic(5, 2) and tri[6, 2] > cyclic(6, 2) and frozenset({(1, 2, 3), (1, 3, 5), (1, 5, 6), (3, 4, 5)}) in tri[6, 2] - cyclic(6, 2), "among them [123] + [135] + [156] + [345]")

section("5. Conjugate polytopes, n - m - k = 1")
wrap = lambda i, k, n: tuple((i + s - 1) % n + 1 for s in range(k))


def conjugate(z, y, ids):
    """The conjugate bracket of i_1 .. i_{m+1}."""
    n, k = len(z) - 1, len(y)
    j = others(n, ids)
    rest = lambda s: others(n, s)
    num = det([[br(z, rest(wrap(b, k, n)), y[:a] + y[a + 1:]) for b in j] for a in range(k)]) ** (len(ids) - 1)
    for i in ids:
        l = wrap(i, k, n)
        entry = lambda a, b: Fr(0) if b in wrap(a, k, n) else br(z, rest(wrap(a, k, n) + (b,)), y)
        num /= (-1) ** ((k + 1) * inversions(j + (l[0],))) * det([[entry(a, b) for b in l] for a in j])
    return num


def conjugate_charges(z, y):
    """The consecutive minors of C as linear functions of t_a = c_{a1}, where C.Z = Y."""
    n, k = len(z) - 1, len(y)
    inv = inverse(z[2:])
    p, w = mul(y, inv), mul([z[1]], inv)[0]
    c = lambda t: [[t[a]] + [p[a][i] - t[a] * w[i] for i in range(n - 1)] for a in range(k)]
    minor = lambda i, t: det([[row[s - 1] for s in sorted(wrap(i, k, n))] for row in c(t)])
    zero = [0] * k
    alpha = [None] + [minor(i, zero) for i in range(1, n + 1)]
    beta = [None] + [[minor(i, [int(a == b) for b in range(k)]) - alpha[i] for a in range(k)] for i in range(1, n + 1)]
    t = [Fr(rnd.randint(-9, 9), 5) for _ in range(k)]
    linear = all(minor(i, t) == dot(beta[i], t) + alpha[i] for i in range(1, n + 1))
    return Charges(beta, alpha, 1 / abs(br(z, list(range(2, n + 1)))) ** k), c, linear


z = positive(5, 4)
y = inside(z, 2)
by = lambda *ids: br(z, ids, y)
cap = lambda a, b: br(z, a, y[:1]) * br(z, b, y[1:]) - br(z, a, y[1:]) * br(z, b, y[:1])
report("the example [1,2,4] conjugate for n = 5, k = 2, m = 2", conjugate(z, y, (1, 2, 4)) == cap((1, 2, 5), (2, 3, 4)) ** 2 / (by(1, 2) * by(2, 5) * by(5, 1) * by(2, 3) * by(3, 4) * by(4, 2)))
q, c, lin = conjugate_charges(z, y)
b = lambda *ids: br(z, ids)
basis = inverse([q.beta[1], q.beta[2]])
inbasis = [list(v) for v in mul(q.beta[1:], basis)]
den = by(4, 5) * b(1, 3, 4, 5)
printed = [[1, 0], [0, 1], [-by(1, 5) * b(1, 2, 4, 5) / den, cap((1, 2, 5), (3, 4, 5)) / den], [-cap((1, 2, 3), (1, 4, 5)) / den, cap((1, 2, 3), (3, 4, 5)) / den], [cap((2, 3, 4), (1, 4, 5)) / den, -by(3, 4) * b(2, 3, 4, 5) / den]]
report("the printed charges for n = 5, k = 2, m = 2", inbasis == printed)
ok = True
for _ in range(20):
    zz = positive(5, 4)
    qq = conjugate_charges(zz, inside(zz, 2))[0]
    ok &= clockwise(ten([None] + [list(v) for v in mul(qq.beta[1:], inverse([qq.beta[1], qq.beta[2]]))]))
report("they are ordered in the same way as for k = 1", ok, "20 random sets of positive data")
kermit = lambda a, b: cap(a, b) ** 2 / (by(a[0], a[1]) * by(a[1], a[2]) * by(a[2], a[0]) * by(b[0], b[1]) * by(b[1], b[2]) * by(b[2], b[0]))
known = sum(kermit((1, i, i + 1), (1, j, j + 1)) for i, j in ((2, 3), (2, 4), (3, 4)))
report("Omega_{5,2}^(2) agrees with the known sum over pairs of triangles (1,i,i+1), (1,j,j+1)", sum(conjugate(z, y, s) for s in standard(5, 2)) == known)
CONJ = [(n, m) for n, m in data if m in (2, 4) and n - m - 1 > 1]
ok_res, ok_ch, ok_sum, ok_tile, ok_lin = True, True, True, True, True
for n, m in CONJ:
    k = n - m - 1
    z = positive(n, n - 1)
    y = inside(z, k)
    q, c, lin = conjugate_charges(z, y)
    ok_lin &= lin
    sign = -1 if (k, m) == (3, 2) else 1        # overall sign of the printed brackets
    ok_res &= all(q.residue(a) == sign * conjugate(z, y, others(n, a)) for a in (q.dual if len(q.dual) < 40 else rnd.sample(list(q.dual), 20)))
    target = sign * sum(conjugate(z, y, s) for s in standard(n, m))
    old = data[n, m][3]
    new = {}
    for rays in (12, 40, 150):
        new = q.chambers(rays)[0]
        if len(new) >= len(old):
            break
    ok_ch &= set(new) == set(old)
    ok_sum &= all(q.jk(x) == target for x in new)
    for trial in range(3):
        qp, cp, _ = (q, c, 0) if trial == 0 else conjugate_charges(z, inside(z, k))
        hit = set()
        for a, d in qp.dual.items():
            t = [-sum(qp.alpha[i] * d[s][p] for s, i in enumerate(a)) for p in range(k)]
            if all(dot(qp.beta[j], t) + qp.alpha[j] > 0 for j in others(n, a)):
                m0 = cp(t)
                if all(det([[r[s] for s in cols] for r in m0]) >= 0 for cols in itertools.combinations(range(n), k)):
                    hit.add(a)
        ok_tile &= all(len(hit & x) == 1 for x in new)
names = "(n,k,m) = " + ", ".join(f"({n},{n - m - 1},{m})" for n, m in CONJ)
report("the consecutive minors are linear on the solutions of the delta functions", ok_lin, names)
report("each residue is the conjugate bracket of Section 2.4", ok_res, "for k = 3, m = 2 with the opposite overall sign")
report("the chambers are the same as for the cyclic polytope C(n,m)", ok_ch)
report("the JK-residue is the same in every chamber and equals the printed sum of conjugate brackets", ok_sum)
report("in every chamber, each of 3 points of the amplituhedron lies in exactly one generalized triangle", ok_tile)


def rank(m):
    return next((r for r in range(min(len(m), len(m[0])), 0, -1) if any(det([[m[i][j] for j in co] for i in ro]) for ro in itertools.combinations(range(len(m)), r) for co in itertools.combinations(range(len(m[0])), r))), 0)


def crossing(s, t):
    """Do two triangles of a convex polygon overlap?  They do if two sides cross, or if they are equal."""
    return any((a < c < b < d) or (c < a < d < b) for a, b in itertools.combinations(sorted(s), 2) for c, d in itertools.combinations(sorted(t), 2)) or s == t


z = positive(5, 4)
q, c, _ = conjugate_charges(z, inside(z, 2))
ok, shapes = True, []
for a, d in q.dual.items():
    m0 = c([-sum(q.alpha[i] * d[s][p] for s, i in enumerate(a)) for p in range(2)])
    rows = [t for t in itertools.combinations(range(1, 6), 3) if rank([[r[s - 1] for s in others(5, t)] for r in m0]) <= 1]
    pairs = [(s, t) for s, t in itertools.combinations(rows, 2) if not crossing(s, t)]
    ok &= len(pairs) > 0
    shapes.append(min(len(set(s) | set(t)) for s, t in pairs) if pairs else 0)
report("n = 5, k = 2: each of the 10 generalized triangles is a pair of non-intersecting triangles", ok and sorted(shapes) == [4] * 5 + [5] * 5, "five pairs share an edge, five share a vertex")

section("6. Odd m: the conjugate amplituhedron A_{4,2}^(1)")
z = positive(4, 3)
seen = {a: 0 for a in itertools.combinations(range(1, 5), 2)}
N = 400
single = same = True
for _ in range(N):
    y = inside(z, 2)
    q, c, _ = conjugate_charges(z, y)
    for a, d in q.dual.items():
        m0 = c([-sum(q.alpha[i] * d[s][p] for s, i in enumerate(a)) for p in range(2)])
        seen[a] += all(det([[r[s] for s in cols] for r in m0]) >= 0 for cols in itertools.combinations(range(4), 2))
y = inside(z, 2)
q, c, _ = conjugate_charges(z, y)
ch = q.chambers(20)[0]
report("six cells of dimension two have full-dimensional images, and none covers the amplituhedron", all(0 < v < N for v in seen.values()), "fraction of " + str(N) + " random points covered: " + ", ".join(f"{v / N:.2f}" for v in seen.values()))
one = [x for x in ch if len(x) == 1]
report("the JK prescription has a chamber inside a single cone, so it cannot give the volume function", len(one) == 1 and len({q.jk(x) for x in ch}) == 1, f"{len(ch)} chambers; the residue in all of them equals that of one generalized triangle")

print(f"\nSummary: {passed} passed, {failed} failed   ({time.time() - start:.0f} s)")
sys.exit(1 if failed else 0)
