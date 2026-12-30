"""Finite reference implementation for first-order queries on graphs.

Seven standard-library suites compare the constructions with direct finite
semantics. They do not certify the asymptotic work or delay bounds.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product, permutations
from math import comb, factorial, inf, isqrt
from fractions import Fraction
from random import Random

if not __debug__:
    raise RuntimeError("assertions must be enabled")
rng = Random(628360)
checks = Counter()
INF = inf


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    checks[name] += 1


def pairs(n):
    return list(combinations(range(n), 2))


def matrix(n, mask):
    a = [[0] * n for _ in range(n)]
    for h, (i, j) in enumerate(pairs(n)):
        a[i][j] = a[j][i] = (mask >> h) & 1
    return a


def dist(g):
    n = len(g)
    a = [[0 if i == j else 1 if g[i][j] else INF
          for j in range(n)] for i in range(n)]
    for z in range(n):
        for i in range(n):
            for j in range(n):
                a[i][j] = min(a[i][j], a[i][z] + a[z][j])
    return a


def subsets(x):
    x = tuple(x)
    for t in range(len(x)+1):
        yield from combinations(x, t)


def partitions(s):
    if not s:
        yield ()
        return
    for tail in partitions(s[1:]):
        yield ((s[0],),) + tail
        for j in range(len(tail)):
            b = (s[0],) + tail[j]
            yield tuple(sorted((b,) + tail[:j] + tail[j+1:]))


def group(xs, key):
    d = defaultdict(list)
    for i in xs:
        d[key(i)].append(i)
    return tuple(sorted(tuple(v) for v in d.values()))


def owners(part):
    return {x: i for i, block in enumerate(part) for x in block}


def vc(rows, n):
    return max([-1] + [m.bit_count() if hasattr(int, 'bit_count') else bin(m).count('1')
                       for m in range(1 << n)
                       if len({x & m for x in rows}) == 2**bin(m).count('1')])


def test_traces():
    for n in range(1, 4):
        for rows in subsets(range(1 << n)):
            d = vc(rows, n)
            ne = 0
            for j in range(n):
                for b in (0, 1):
                    layer = [x for x in rows if (x >> j) & 1 == b and x ^ (1 << j) in rows]
                    ne += len(layer)
                    if layer:
                        check("VC drop", vc(layer, n) < d)
            check("Hamming", ne <= 2 * d * len(rows))
    for m in range(1, 9):
        for _ in range(30):
            families = [set(rng.sample(range(1 << m), rng.randint(1, min(40, 1 << m))))
                        for _ in range(3)]
            start = sum(map(len, families))
            bound = Fraction()
            for k in range(m, 0, -1):
                losses = [sum(len(f) - len({x & ~(1 << j) for x in f}) for f in families)
                          for j in range(k)]
                h = sum(sum(bin(x ^ y).count("1") == 1 for x, y in combinations(f, 2))
                        for f in families)
                check("deletion totals", h == sum(losses))
                bound += Fraction(h, k)
                j = losses.index(min(losses))
                families = [{(x & ((1 << (k-1))-1) & ~(1 << j)) |
                             (((x >> (k-1)) & 1) << j if j < k-1 else 0) for x in f}
                            for f in families]
            check("grouped reduction", start-3 <= bound and all(len(f) == 1 for f in families))
    for h in range(10):
        p = Fraction(1, 2**(h+1))
        for size in range(2**h, 2**(h+1)):
            check("private labels", size * p * (1-p)**(size-1) >= Fraction(1, 8))
    for t in range(3, 9):
        for D in range(2*t, 65):
            prob = Fraction(comb(D, 2), D*D*comb(t, 2)) * Fraction(D-1, D)**(D-2)
            check("density constant", prob >= Fraction(1, 16*comb(t, 2)))
    for n in range(1, 5):
        # Exact two-step reduction expectation with t=3 and D=3.
        x = max(3, n)
        rows = [set(rng.sample(range(x), 3)) for _ in range(x)]
        val = Fraction()
        gamma = Fraction(1, 16*3*18)
        for U in subsets(range(x)):
            e = {tuple(sorted(row.intersection(U))) for row in rows if len(row.intersection(U)) == 2}
            val += (len(e)-3*gamma*len(U))*Fraction(2**(x-len(U)), 3**x)
        check("density expectation", val >= gamma*x)


class Sample:
    def __init__(self, n, B):
        self.n, self.B = n, B
        self.h = [0]*n
        self.reset = [0]*n
        self.blocks = (tuple(range(n)),)
        self.cols, self.kept = [], []

    def push(self, col):
        n, B = self.n, self.B

        def weight(i):
            a, b = divmod(self.h[i], B)
            return (1 << a)*(B+b)

        before = sum(weight(i) for i in range(n))
        split = [group(block, lambda v: col[v]) for block in self.blocks]
        minority = [x for sub in split if len(sub) == 2 for x in min(sub, key=len)]
        take = sum(weight(i) for i in minority) >= n*n*B
        self.cols.append(col)
        if take:
            self.kept.append(col)
            self.blocks = tuple(sorted(block for sub in split for block in sub))
            for v in minority:
                self.reset[v] += 1
                self.h[v] = 0
        else:
            for v in minority:
                self.h[v] += 1
        after = sum(weight(i) for i in range(n))
        check("weight", after-before <= (-n*n*B//2 if take else n*n))
        check("sample rate", len(self.kept)*B <= 2*len(self.cols))
        check("trace partition", self.blocks == group(range(n), lambda i: tuple(a[i] for a in self.kept)))
        for i in range(n):
            assert 2**self.reset[i] <= n
        return take

    def finish(self):
        for block in self.blocks:
            for x, y in combinations(block, 2):
                diff = sum(c[x] != c[y] for c in self.cols)
                check("misses", diff <= 2*(1+self.n.bit_length())*self.B*(2+2*self.n.bit_length()))


def part(g, S):
    return group(range(len(g)), lambda x: tuple((x == y, g[x][y]) for y in sorted(S)))


def levels(g, S, H):
    p = [part(g, S)]
    for _ in range(H-1):
        old = owners(p[-1])
        p.append(group(range(len(g)), lambda x: (old[x],
            tuple(frozenset(g[x][v] for v in c) for c in p[-1]))))
    return p


def update(g, parts, column):
    n = len(g)
    # Refine lower parts, splitting again only on changed upper signatures.
    old = parts
    pi = owners(old[0])
    new = [group(range(n), lambda x: (pi[x], x == column, g[x][column]))]
    for t in range(1, len(old)):
        counts = {}
        for b in old[t-1]:
            kids = [u for u in new[-1] if u[0] in b]
            big = max(kids, key=len)
            for x in range(n):
                v = sum(g[x][y] for y in b)
                for c in kids:
                    if c != big:
                        counts[x, c] = sum(g[x][y] for y in c)
                        v -= counts[x, c]
                counts[x, big] = v
                check("small side", all(len(k)*2 <= len(b) for k in kids if k != big))
        co, po = owners(new[-1]), owners(old[t])
        new.append(group(range(n), lambda x: (co[x], po[x],
            tuple((counts[x, c] > 0, counts[x, c] < len(c)) for c in new[-1]))))
    return new


def lift_partition(g, P):
    T = sorted(min(c) for c in P)
    pi = owners(P)
    Q = group(range(len(g)), lambda x: (pi[x], tuple(g[x][y] for y in T)))
    D = [[-1]*len(g) for _ in g]
    for X in P:
        for Y in P:
            for U in group(X, lambda x: g[x][min(Y)]):
                for V in group(Y, lambda y: g[min(X)][y]):
                    a, b = g[U[0]][min(Y)], g[min(X)][V[0]]
                    if a == b:
                        z = a if any(g[x][y] == a for x in U for y in V) else 1-a
                    else:
                        choices = []
                        if all(any(g[x][y] == a for x in U) for y in V):
                            choices.append(a)
                        if all(any(g[x][y] == b for y in V) for x in U):
                            choices.append(b)
                        z = min(choices)
                    for x in U:
                        for y in V:
                            D[x][y] = z
    check("symmetric", all(D[i][j] == D[j][i] in (0, 1) for i in range(len(g)) for j in range(len(g))))
    check("constant rectangle", all(len({D[x][y] for x in U for y in V}) == 1 for U in Q for V in Q))
    return Q, D


def check_default(g, P):
    _, D = lift_partition(g, P)
    for X in P:
        for Y in P:
            for bit in (0, 1):
                for x in X:
                    reached = {x}
                    for step in range(5):
                        target = Y if step % 2 == 0 else X
                        reached = {v for v in target if any(g[u][v] == bit for u in reached)}
                    check("five steps", all(y in reached for y in Y if x != y and D[x][y] == bit and g[x][y] != bit))


def plane_sum(columns):
    """Balanced addition of row bits. The tuple is least significant plane first."""
    level = [(x,) for x in columns]
    assert level
    level.extend([(0,)] * ((1 << (len(level)-1).bit_length()) - len(level)))
    while len(level) > 1:
        merged = []
        for left, right in zip(level[::2], level[1::2]):
            out, carry = [], 0
            for a, b in zip(left, right):
                out.append(a ^ b ^ carry)
                carry = (a & b) | ((a ^ b) & carry)
            merged.append(tuple(out + [carry]))
        level = merged
    return level[0]


def plane_difference(left, right, mask):
    assert len(left) == len(right)
    out, borrow = [], 0
    for a, b in zip(left, right):
        out.append(a ^ b ^ borrow)
        borrow = ((a ^ mask) & b) | ((mask ^ a ^ b) & borrow)
    assert borrow == 0
    return tuple(out)


def check_count_split(g, children):
    n = len(g)
    width = (n+1).bit_length()
    # ceil(log2(n+2)) rows per word, with zero padding in the last word.
    mask = (1 << width) - 1
    keep, *moved = sorted(children, key=len, reverse=True)
    parent = tuple(v for child in children for v in child)
    for start in range(0, n, width):
        rows = g[start:start+width]
        columns = [sum(row[v] << i for i, row in enumerate(rows)) for v in parent]
        packed = dict(zip(parent, columns))

        def counts(part):
            ones = plane_sum([packed[v] for v in part])
            # Rounding the number of leaves up can create a redundant carry.
            assert not any(ones[width:])
            ones = ones[:width]
            return ones + (0,) * (width - len(ones))

        def compare(part, ones):
            nonzero, not_full = 0, 0
            for j, word in enumerate(ones):
                nonzero |= word
                not_full |= word ^ (mask if (len(part) >> j) & 1 else 0)
            for i, row in enumerate(rows):
                value = sum(((word >> i) & 1) << j for j, word in enumerate(ones))
                expected = sum(row[v] for v in part)
                check("row count", value == expected)
                check("occurrence flags", ((nonzero >> i) & 1, (not_full >> i) & 1)
                      == (expected > 0, expected < len(part)))

        remaining = counts(parent)
        compare(parent, remaining)
        for child in moved:
            delta = counts(child)
            compare(child, delta)
            remaining = plane_difference(remaining, delta, mask)
        compare(keep, remaining)


def test_structure():
    # Include two- and many-way splits, carries, borrows and partial last chunks.
    for n in range(2, 5):
        for bits in range(1 << len(pairs(n))):
            g = matrix(n, bits)
            for children in partitions(tuple(range(n))):
                check_count_split(g, children)
    generator = Random(194)
    for n in (7, 8, 9, 15, 16, 17, 31, 32, 33, 65, 127, 128, 129):
        for row_kind in (0, 1, 2):
            g = [[row_kind if row_kind < 2 else generator.randrange(2)
                  for _ in range(n)] for _ in range(n)]
            for k in (2, 3, n):
                check_count_split(g, group(range(n), lambda x: x % k))
            check_count_split(g, (tuple(range(0, n, 3)), tuple(range(1, n, 3))))

    for n in range(2, 5):
        for bits in range(1 << len(pairs(n))):
            g = matrix(n, bits)
            for P in partitions(tuple(range(n))):
                check_default(g, P)
            for S in subsets(range(n)):
                old = levels(g, set(S), 3)
                for v in set(range(n))-set(S):
                    check("incremental", update(g, old, v) == levels(g, set(S)|{v}, 3))
    for n in (8, 19, 48, 96):
        for B in (1, 2, 4, 8, 32):
            for mode in (0, 1, 2):
                obj = Sample(n, B)
                for j in range(n):
                    col = [rng.randrange(2) if mode == 0 else i == 0 for i in range(n)]
                    if mode == 2:
                        for block in obj.blocks:
                            for v in block[:len(block)//2]:
                                col[v] = 1
                    checks["selected"] += obj.push(tuple(col))
                obj.finish()
    assert checks["selected"] > 0
    for _ in range(60):
        n = 10
        g = matrix(n, rng.randrange(1 << len(pairs(n))))
        # Directly generate a saturated refinement at aggressive thresholds.
        A = set(rng.sample(range(n), 2))
        S = set()
        rep_seen = set()
        sample = Sample(n, rng.randint(1, 3))
        H = rng.randint(1, 3)
        L = rng.randint(0, 2)
        while True:
            R = levels(g, A|S, H)[-1]
            for v in sorted({min(c) for c in R}-rep_seen):
                rep_seen.add(v)
                if sample.push(tuple(g[v])):
                    S.add(v)
            for block in sample.blocks:
                if not S.intersection(block):
                    S.add(block[0])
            if R != levels(g, A|S, H)[-1]:
                continue
            mixed = [v for v in range(n) if sum(len({g[v][x] for x in c}) == 2 for c in R) > L]
            if not mixed:
                break
            assert mixed[0] not in S
            S.add(mixed[0])
        assert rep_seen == {min(c) for c in R}
        Q = part(g, S)
        F = [[0]*n for _ in g]
        for X in Q:
            w = min(S.intersection(next(set(bl) for bl in sample.blocks if X[0] in bl)))
            for Y in Q:
                a, b = [x for x in X if x in rep_seen], [y for y in Y if y in rep_seen]
                default = int(2*sum(g[x][y] for x in a for y in b) > len(a)*len(b))
                assert len({g[w][v] for v in Y}) == 1
                for x in X:
                    for y in Y:
                        F[x][y] = int(x != y and g[x][y] != default)
        pi = owners(R)
        h = max(len({pi[y] for y in range(n) if F[x][y]}) for x in range(n))
        d = dist(F)
        for x in range(n):
            check("radius growth", sum(any(d[x][v] <= H for v in c) for c in part(g, A|S)) <= (1+h)**H)
    for _ in range(120):
        n = 9
        g = matrix(n, rng.randrange(1 << len(pairs(n))))
        R = group(range(n), lambda v: v//2)
        pi = owners(R)
        Q = group(range(n), lambda v: pi[v]//2)
        qi = owners(Q)
        H = [[rng.randrange(2) for __ in Q] for _ in Q]
        h = max(len({pi[y] for y in range(n) if g[x][y] != H[qi[x]][qi[y]]}) for x in range(n))
        reps = [{min(c) for c in R if c[0] in b} for b in Q]
        D = [[int(2*sum(g[x][y] for x in X for y in Y) > len(X)*len(Y)) for Y in reps] for X in reps]
        actual = max(len({pi[y] for y in range(n) if g[x][y] != D[qi[x]][qi[y]]}) for x in range(n))
        check("symmetrization", actual <= 3*h)


def radius(t):
    return 12**t


def cutoff(t):
    return 2*radius(t)


def clip(x, limit):
    return x if x <= limit else INF


def comps(k, adjacent):
    remain = set(range(k))
    out = []
    while remain:
        seen = {min(remain)}
        while True:
            add = {v for v in remain-seen if any(adjacent(v, w) for w in seen)}
            if not add:
                break
            seen.update(add)
        remain.difference_update(seen)
        out.append(tuple(sorted(seen)))
    return tuple(out)


def propagate(n, joins, labels, limit):
    result = [{labels[v]: 0} for v in range(n)]
    for step in range(1, min(limit, n)+1):
        new = [dict(row) for row in result]
        for A, B in joins:
            ys = {c for y in B for c in result[y]}
            for x in A:
                for c in ys:
                    new[x].setdefault(c, step)
        if result == new:
            break
        result = new
    return result


class Engine:
    """Direct semantics and an independent table algorithm on the same stages."""
    def __init__(self, g, cuts, h, marks=None, group_limit=None):
        self.g, self.n, self.h = g, len(g), h
        self.V = range(self.n)
        self.marks = tuple(marks) if marks is not None else (0,)*self.n
        self.M = group_limit or (h+1)
        self.cap = cutoff(h)
        self.q, self.default = [], []
        zero = [[0]*self.n for _ in g]
        if cuts == "two gaps":
            assert self.n >= 14
            links = [[0]*self.n for _ in g]
            for u in (3, 7):
                links[u][u+1] = links[u+1][u] = 1
            self.q = [tuple((v,) for v in self.V)]*3
            self.default = [g, zero, links]
        elif cuts is None:
            # Isolate the interface. One arbitrary graph, then a complete join.
            self.q = [tuple((v,) for v in self.V), (tuple(self.V),)]
            self.default = [g, zero]
        else:
            for S in cuts:
                Q, D = lift_partition(g, part(g, S))
                self.q.append(Q)
                self.default.append(D)
        self.s = len(self.q)
        self.q.append((tuple(self.V),))
        self.default.append(zero)
        self.co = [owners(P) for P in self.q]
        self.J, self.old_min, self.parents = [], [], []
        self.A, self.R, self.d, self.maps, self.short = [], [], [], [], []
        self.R.append(zero)
        rects = []
        for i in range(self.s+1):
            if i:
                j = i-1
                parents = tuple(self.co[i][u[0]] for u in self.q[j])
                assert all(self.co[i][v] == parents[self.co[j][v]] for v in self.V)
                self.parents.append(parents)
                J = tuple((a, b) for a, X in enumerate(self.q[j]) for b, Y in enumerate(self.q[j])
                          if (a != b or len(X)>1) and (i == self.s or
                              self.default[j][X[0]][Y[0]] != self.default[i][X[0]][Y[0]]))
                self.J.append(J)
                rects.extend((self.q[j][a], self.q[j][b]) for a, b in J)
                self.R.append([[int(x != y and (self.R[j][x][y] or
                    (self.co[j][x], self.co[j][y]) in J)) for y in self.V] for x in self.V])
                check("rectangular update", all(self.R[i][x][y] ==
                    int(i == self.s or any(g[x][y] != self.default[k][x][y] for k in range(i+1)))
                    for x, y in pairs(self.n)))
                self.old_min.append(tuple(tuple(min(self.maps[j][v][c] for v in X)
                    for c in range(len(self.q[j]))) for X in self.q[j]))
            self.d.append(dist(self.R[i]))
            self.A.append(tuple(rects))
            z = propagate(self.n, rects, self.co[i], self.cap)
            m = [tuple(z[x].get(c, INF) for c in range(len(self.q[i]))) for x in self.V]
            check("hop propagation", all(m[x][c] == clip(min(self.d[i][x][y] for y in X), self.cap)
                for x in self.V for c, X in enumerate(self.q[i])))
            self.maps.append(m)
            if i:
                for x in self.V:
                    a, b = self.relax(i-1, self.maps[i-1][x])
                    check("relax", b == m[x] and all(a[c] ==
                        clip(min(self.d[i][x][w] for w in X), self.cap) for c, X in enumerate(self.q[i-1])))
                M = self.maps[i-1]
                mm = propagate(self.n, rects, M, self.cap)
                table = {}
                for ls in mm:
                    for u, v in product(ls, repeat=2):
                        key = (u, v)
                        if key not in table:
                            table[key] = self.jump(i-1, u, v)
                self.short.append(table)
            check("pair oracle", all(self.pair(i, x, y) == clip(self.d[i][x][y], self.cap)
                                     for x in self.V for y in self.V))
        self.ids, self.data = {}, []
        self.tag, self.pieces, self.unary = {}, {}, {}
        self.active = {}
        self.cache = []
        for method in ("direct", "project", "combine", "lift", "options"):
            fn = lru_cache(None)(getattr(self, method))
            setattr(self, method, fn)
            self.cache.append(fn)
        for t in range(h+1):
            if t:
                self.group(t)
            for i in range(self.s+1):
                for x in self.V:
                    if i == 0:
                        self.unary[i, t, x] = self.base(t, (x,))
                    else:
                        self.unary[i, t, x] = self.lift(self.unary[i-1, t, x])
                    check("singleton lift", self.unary[i, t, x] == self.direct(i, t, (x,)))
        self.access, self.totals, self.transitions = {}, {}, {}

    def clear(self):
        for fn in self.cache:
            fn.cache_clear()
        self.ids.clear()
        self.data.clear()

    def relax(self, j, m):
        a = list(m)
        for _ in range(min(self.cap, self.n)):
            b = a.copy()
            for u, v in self.J[j]:
                for c, d in enumerate(self.old_min[j][v]):
                    b[c] = min(b[c], clip(a[u]+1+d, self.cap))
            if b == a:
                break
            a = b
        new = [INF]*len(self.q[j+1])
        for c, k in enumerate(self.parents[j]):
            new[k] = min(new[k], a[c])
        return tuple(a), tuple(new)

    def jump(self, j, m, n):
        after = self.relax(j, m)[0]
        return clip(min([INF]+[after[u]+1+n[v] for u, v in self.J[j]]), self.cap)

    def pair(self, i, x, y):
        a = 0 if x == y else INF
        for j in range(i):
            a = min(a, self.short[j].get((self.maps[j][x], self.maps[j][y]), INF))
        return a

    def group(self, t):
        for x in self.V:
            self.tag[self.s, t, x] = ()
        d = cutoff(t-1)
        for j in reversed(range(self.s)):
            classes = defaultdict(list)
            for x in self.V:
                classes[self.unary[j, t-1, x], self.tag[j+1, t, x]].append(x)
            for (beta, mu), vs in classes.items():
                rest = vs[:]
                groups = []
                while rest:
                    pick = []
                    for z in rest:
                        if all(self.pair(j, z, w) > 2*d for w in pick):
                            pick.append(z)
                            if len(pick) > self.M:
                                break
                    if len(pick) <= self.M:
                        break
                    groups.append(tuple(pick))
                    for z in pick:
                        rest.remove(z)
                        self.tag[j, t, z] = (0,) + mu
                residue = defaultdict(list)
                for z in rest:
                    u = next(k for k, w in enumerate(pick, 1) if self.pair(j, z, w) <= 2*d)
                    self.tag[j, t, z] = (u,) + mu
                    residue[u].append(z)
                pieces = {u: (pick[u-1], tuple(v)) for u, v in residue.items()}
                check("diameter", all(self.d[j][z][w] <= 4*d for _, r in pieces.values() for z in r for w in r))
                self.pieces[j, t, beta, mu] = (groups, pieces)
            labels = [(self.unary[j, t-1, z], self.tag[j+1, t, z]) for z in self.V]
            visible = propagate(self.n, self.A[j], labels, radius(t))
            for _, v in self.J[j]:
                self.active[j, t, v] = {key for y in self.q[j][v] for key in visible[y]}

    def put(self, j, t, root, pairs_, lower, exts):
        rec = (j, t, tuple(root), tuple(tuple(r) for r in pairs_), lower,
               tuple(frozenset(ls) for ls in exts))
        if rec not in self.ids:
            self.ids[rec] = len(self.data)
            self.data.append(rec)
        return self.ids[rec]

    def base(self, t, x):
        assert len(set(x)) == 1
        unary = [(self.co[0][v], self.marks[v], self.maps[0][v]) for v in x]
        D = [[(0, 0, 0)]*len(x) for v in x]
        lower, entries = None, ()
        if t:
            lower = self.base(t-1, x)
            item = self.base(t-1, x+(x[0],)), self.tag[0, t, x[0]]
            entries = [[item] for _ in x]
        return self.put(0, t, unary, D, lower, entries)

    def direct(self, j, t, x):
        # Independent Floyd distances and explicit quantification, no product or lifting.
        root = [(self.co[j][v], self.marks[v],
                tuple(clip(min(self.d[j][v][w] for w in C), self.cap) for C in self.q[j]))
                for v in x]
        D = [[(clip(self.d[j][v][w], cutoff(t)), self.R[j][v][w],
               self.R[j][v][w]*self.g[v][w]) for w in x] for v in x]
        lower, entries = None, ()
        if t:
            lower = self.direct(j, t-1, x)
            entries = [[(self.direct(j, t-1, x+(z,)), self.tag[j, t, z]) for z in self.V
                        if self.d[j][v][z] <= radius(t)] for v in x]
        return self.put(j, t, root, D, lower, entries)

    def project(self, rec, I):
        j, t, root, D, lower, exts = self.data[rec]
        if I == tuple(range(len(root))):
            return rec
        if t:
            lower = self.project(lower, I)
            exts = [[(self.project(u, I+(len(root),)), tag) for u, tag in exts[i]] for i in I]
        return self.put(j, t, [root[i] for i in I], [[D[i][k] for k in I] for i in I], lower, exts)

    def combine(self, a, b):
        j, t, r, D, low, E = self.data[a]
        k, s, u, F, sub, H = self.data[b]
        assert (j, t) == (k, s)
        m, n = len(r), len(u)
        P = [line+((INF, 0, 0),)*n for line in D] + [((INF, 0, 0),)*m+line for line in F]
        ext = []
        if t:
            order = tuple(range(m))+tuple(range(m+1, m+n+1))+(m,)
            for ls in E:
                ext.append([(self.project(self.combine(c, sub), order), w) for c, w in ls])
            for ls in H:
                ext.append([(self.combine(low, c), w) for c, w in ls])
            low = self.combine(low, sub)
        return self.put(j, t, r+u, P, low, ext)

    def product_key(self, key):
        (indices, a), *tail = key
        for I, b in tail:
            indices = indices+I
            a = self.combine(a, b)
        return self.project(a, tuple(indices.index(i) for i in range(len(indices))))

    def advance(self, rec):
        j, t, root, D, _, _ = self.data[rec]
        unary = [(self.parents[j][c], m, self.relax(j, U)[1]) for c, m, U in root]
        P = []
        for a, (x, _, U) in enumerate(root):
            row = []
            for b, (y, _, V) in enumerate(root):
                d, resolved, bit = D[a][b]
                if d != 0 and not resolved and (x, y) in self.J[j]:
                    resolved = 1
                    bit = self.default[j][self.q[j][x][0]][self.q[j][y][0]]
                row.append((clip(min(d, self.jump(j, U, V)), cutoff(t)), resolved, bit))
            P.append(row)
        return unary, P

    def candidates(self, rec):
        j, t, root, _, _, ext = self.data[rec]
        visible = set().union(*ext)
        near = set()
        seen = defaultdict(set)
        d = cutoff(t-1)
        for u, tag in visible:
            beta = self.project(u, (len(root),))
            blocked = any(k[0] <= d for k in self.data[u][3][-1][:-1])
            seen[beta, tag[1:]].add((tag[0], blocked))
            if blocked:
                near.add((u, tag))
        query = set(seen)
        for _, _, m in root:
            cost = self.relax(j, m)[0]
            for a, b in self.J[j]:
                if cost[a] < radius(t):
                    # The old suffix must fit in the radius left after the join.
                    for beta, mu in self.active[j, t, b]:
                        suffix = self.data[beta][2][0][2][b]
                        if cost[a] + 1 + suffix <= radius(t):
                            query.add((beta, mu))
        far = {}
        for beta, mu in query:
            groups, pieces = self.pieces[j, t, beta, mu]
            valid = [0] if groups else []
            for k in pieces:
                if (k, False) in seen[beta, mu] or (k, True) not in seen[beta, mu]:
                    valid.append(k)
            if valid:
                far[beta, mu] = tuple(valid)
        return near, far

    def lift(self, rec):
        j, t, root, _, low, ext = self.data[rec]
        U, P = self.advance(rec)
        out = []
        if t:
            newlow = self.lift(low)
            _, far = self.candidates(rec)
            for k, (_, _, m) in enumerate(root):
                ls = set()
                for c, tag in set().union(*ext):
                    w = self.data[c][2][-1][2]
                    if (c, tag) in ext[k] or self.jump(j, m, w) <= radius(t):
                        ls.add((self.lift(c), tag[1:]))
                for beta, mu in far:
                    w = self.data[beta][2][0][2]
                    if self.jump(j, m, w) <= radius(t):
                        ls.add((self.lift(self.combine(low, beta)), mu))
                        checks["far lifts"] += 1
                out.append(ls)
            low = newlow
        return self.put(j+1, t, U, P, low, out)


    def components(self, rec):
        _, _, r, d, _, _ = self.data[rec]
        return comps(len(r), lambda a, b: d[a][b][0] < INF)

    def extract(self, start, length, t):
        # Walk successive anchor lists, then forget the auxiliary ranks.
        todo = {start}
        for j in range(1, length):
            more = set()
            for u in todo:
                for child, _ in set().union(*self.data[u][5]):
                    if any(z[0] <= cutoff(t) for z in self.data[child][3][-1][:-1]):
                        more.add(child)
            todo = more
        result = set()
        for r in todo:
            while self.data[r][1] > t:
                r = self.data[r][4]
            for order in permutations(range(length)):
                result.add(self.project(r, order))
        return result

    def tables(self, t, p):
        assert t+p-1 <= self.h
        for m in range(1, p+1):
            self.totals[0, t, m] = Counter(self.base(t, (v,)*m) for v in self.V)
        for i in range(1, self.s+1):
            j = i-1
            a = [self.unary[j, t+p-1, v] for v in self.V]
            local = propagate(self.n, self.A[i], a, (p-1)*cutoff(t))
            extracted = {(start, m): self.extract(start, m, t) for start in set(a) for m in range(1, p+1)}
            for m in range(1, p+1):
                keys = {}
                for ls in local:
                    avail = {r: set().union(*(extracted[b, r] for b in ls)) for r in range(1, m+1)}
                    for pi in partitions(tuple(range(m))):
                        for blocks in product(*(avail[len(I)] for I in pi)):
                            key = tuple(zip(pi, blocks))
                            if key in keys:
                                continue
                            P = self.product_key(key)
                            D = self.advance(P)[1]
                            if len(comps(m, lambda x, y: D[x][y][0] < INF)) == 1:
                                keys[key] = P
                potentials = Counter()
                for key in keys:
                    value = 1
                    for I, record in key:
                        value *= self.totals[j, t, len(I)][record]
                    assert value
                    potentials[key] = value
                answer = Counter()
                steps = []
                for key in sorted(keys, key=len):
                    P = keys[key]
                    w = potentials[key]
                    check("nonnegative", w >= 0)
                    if w == 0:
                        checks["ghost removed"] += 1
                        continue
                    new = self.lift(P)
                    self.access[i, t, key] = (P, new)
                    answer[new] += w
                    targets = []
                    for pieces in product(*(tuple(partitions(I)) for I, _ in key)):
                        pi = tuple(sorted(sum(pieces, ())))
                        if len(pi) > len(key):
                            refined = tuple((I, self.project(P, I)) for I in pi)
                            if refined in keys:
                                potentials[refined] -= w
                                targets.append(refined)
                                checks["proper subtraction"] += 1
                    steps.append((key, new, targets))
                self.transitions[i, t, m] = steps
                self.totals[i, t, m] = answer
                brute, oldkeys = Counter(), Counter()
                for x in product(self.V, repeat=m):
                    if len(comps(m, lambda u, v: self.d[i][x[u]][x[v]] <= cutoff(t))) > 1:
                        continue
                    rec = self.direct(i, t, x)
                    brute[rec] += 1
                    prev = self.direct(j, t, x)
                    oldkeys[tuple((I, self.project(prev, I)) for I in self.components(prev))] += 1
                    check("prefix lookup", self.read(i, t, x) == (prev, rec))
                check("signed counts", brute == answer and dict(oldkeys) == {k: v for k, v in potentials.items() if v})
                if i == self.s:
                    assert sum(answer.values()) == self.n**m

    def read(self, i, t, x):
        if not i:
            return None, self.base(t, x)
        pi = comps(len(x), lambda u, v: self.pair(i-1, x[u], x[v]) <= cutoff(t))
        key = tuple((I, self.read(i-1, t, tuple(x[k] for k in I))[1]) for I in pi)
        return self.access[i, t, key]

    def options(self, P):
        j, t, root, _, lower, _ = self.data[P]
        near, far = self.candidates(P)
        table = defaultdict(list)
        for u, tag in near:
            k = next(v for v, c in enumerate(self.data[u][3][-1][:-1]) if c[0] <= cutoff(t-1))
            table[self.lift(u), tag[1:]].append(("near", u, tag, k))
        for (beta, mu), indices in far.items():
            u = self.combine(lower, beta)
            for label in indices:
                table[self.lift(u), mu].append(("far", u, (label,)+mu, beta))
        return table

    def listing(self, i, t, x, T, mu):
        # The calls to direct and brute checks are instrumentation only.
        wanted = {z for z in self.V if self.direct(i, t-1, x+(z,)) == T and self.tag[i, t, z] == mu}
        check("valid call", len(self.components(self.direct(i, t, x))) == 1 and
              all(min(self.d[i][w][z] for w in x) <= radius(t) for z in wanted))
        if i == 0:
            candidate = self.base(t-1, x+(x[0],)), self.tag[0, t, x[0]]
            emitted = [x[0]] if candidate == (T, mu) else []
            check("base iterator", set(emitted) == wanted)
            return emitted
        j, d = i-1, cutoff(t-1)
        P = self.read(i, t, x)[0]
        emitted = []
        for mode, u, nu, dest in self.options(P).get((T, mu), ()):
            k = None
            if mode == "near":
                k = dest
                checks["near recursion"] += 1
            else:
                groups, pieces = self.pieces[j, t, dest, mu]
                if nu[0] == 0:
                    block = []
                    for grp in groups:
                        good = [z for z in grp if all(self.pair(j, v, z) > d for v in x)]
                        check("productive group", bool(good))
                        block.extend(good)
                else:
                    center, row = pieces[nu[0]]
                    k = next((v for v in range(len(x)) if self.pair(j, x[v], center) <= 3*d), None)
                    if k is None:
                        block = list(row)
                        checks["direct piece"] += 1
                    else:
                        checks["piece recursion"] += 1
            if k is not None:
                I = next(C for C in self.components(P) if k in C)
                if len(I) < len(x):
                    checks["dropped coordinate"] += 1
                block = self.listing(j, t, tuple(x[v] for v in I), self.project(u, I+(len(x),)), nu)
            check("nonempty option", bool(block))
            emitted.extend(block)
        check("iterator bijection", len(emitted) == len(wanted) and set(emitted) == wanted)
        return emitted

    def formula(self, code, phi):
        mode, *args = phi
        _, rank, root, D, _, ext = self.data[code]
        if mode == 'edge':
            return bool(D[args[0]][args[1]][2])
        if mode == 'eq':
            return D[args[0]][args[1]][0] == 0
        if mode == 'mark':
            return bool(root[args[0]][1])
        if mode == 'not':
            return not self.formula(code, args[0])
        if mode == 'and':
            return all(self.formula(code, a) for a in args)
        assert mode == 'exists' and rank > 0
        return any(self.formula(child, args[0]) for child, _ in ext[0])

    def grouped(self, q, p, phi, position):
        # Transpose only the linear count recurrence. Keys with zero mass vanish.
        modulus = 1 << (p * (self.n+1).bit_length())
        factor = Counter()
        for rec in self.totals[self.s, q, p]:
            if self.formula(rec, phi):
                factor[rec, position] = 1
        for i in range(self.s, 0, -1):
            for m in range(1, p+1):
                back = Counter()
                for key, new, targets in reversed(self.transitions[i, q, m]):
                    for at in range(m):
                        a = factor[new, at] - sum(back[target, at] for target in targets)
                        back[key, at] = a % modulus
                        for I, rec in key:
                            if at in I:
                                dest = (rec, I.index(at))
                            else:
                                a = a * self.totals[i-1, q, len(I)][rec] % modulus
                        factor[dest] = (factor[dest] + a) % modulus
        return [sum(factor[self.base(q, (v,)*m), k]
                    for m in range(1, p+1) for k in range(m)) % modulus
                for v in self.V]

    def query(self, q, p, phi):
        def brute(x, f):
            k, *a = f
            if k == 'edge':
                return self.g[x[a[0]]][x[a[1]]]
            if k == 'eq':
                return x[a[0]] == x[a[1]]
            if k == 'mark':
                return self.marks[x[a[0]]]
            if k == 'not':
                return not brute(x, a[0])
            if k == 'and':
                return all(brute(x, e) for e in a)
            return any(brute(x+(z,), a[0]) for z in self.V)

        def viable(u, left):
            if not left:
                return self.formula(u, phi)
            return any(viable(child, left-1) for child, _ in self.data[u][5][0])

        def visit(x, code):
            if len(x) == p:
                yield x
                return
            for c, tag in self.data[code][5][0]:
                assert tag == ()
                if viable(c, p-len(x)-1):
                    for z in self.listing(self.s, q+p-len(x), x, c, ()):
                        yield from visit(x+(z,), c)

        total = sum(w for u, w in self.totals[self.s, q, p].items() if self.formula(u, phi))
        out = []
        for v in self.V:
            c = self.unary[self.s, q+p-1, v]
            if viable(c, p-1):
                out.extend(visit((v,), c))
        correct = {x for x in product(self.V, repeat=p) if brute(x, phi)}
        check("FO query", total == len(out) == len(correct) and set(out) == correct)
        for k in range(p):
            by_vertex = Counter(x[k] for x in correct)
            check("by coordinate", self.grouped(q, p, phi, k) == [by_vertex[v] for v in self.V])
        return total


def test_transfer():
    count = 0
    for n in (2, 3, 4):
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            basic = (n == 4 and mask not in {0, 19, 41, 54, 63})
            p = 2 if basic else 3
            h = 2 if basic else 4
            E = Engine(g, [range(n), [0], []], h, [int(x == 1) for x in range(n)])
            E.tables(0, p)
            E.tables(1, p-1)
            E.query(0, 2, ('eq', 0, 0))
            E.query(0, 2, ('edge', 0, 1))
            E.query(0, 2, ('and', ('eq', 0, 1), ('not', ('mark', 0))))
            if not basic:
                E.tables(2, 1)
                E.query(0, 3, ('not', ('eq', 0, 2)))
                E.query(0, 3, ('and', ('edge', 0, 1), ('edge', 1, 2), ('not', ('edge', 0, 2))))
                E.query(1, 2, ('exists', ('and', ('edge', 0, 2), ('edge', 2, 1))))
                E.query(1, 2, ('not', ('exists', ('and', ('mark', 2), ('edge', 2, 1)))))
                E.query(2, 1, ('not', ('exists', ('not', ('exists', ('and', ('edge', 1, 2), ('mark', 2)))))))
            E.clear()
            count += 1
    check("exhaustive graphs", count == 74)
    for n, g in [(4, matrix(4, 41)), (5, matrix(5, 0)), (6, matrix(6, 0)),
                 (6, [[int((i < 3 <= j and i <= j-3) or (j < 3 <= i and j <= i-3))
                       for j in range(6)] for i in range(6)])]:
        E = Engine(g, None, 2, group_limit=3)
        E.tables(0, 2)
        E.tables(1, 1)
        E.query(0, 2, ('eq', 1, 1))
        E.query(0, 2, ('and', ('not', ('eq', 0, 1)), ('not', ('edge', 0, 1))))
        E.clear()
    # Equal terminal singleton records need not determine the number of neighbors.
    g = [[int((i < 2) != (j < 2)) for j in range(5)] for i in range(5)]
    E = Engine(g, None, 1)
    E.tables(0, 2)
    edge = ('edge', 0, 1)
    check("equal records", len({E.unary[E.s, 1, v] for v in E.V}) == 1)
    check("unequal degrees", E.grouped(0, 2, edge, 0) == [3, 3, 2, 2, 2])
    E.clear()
    # An old suffix longer than the rank-zero pair cutoff. Two shortcuts are essential.
    g = [[int(abs(i-j) == 1 and min(i, j) not in (3, 7)) for j in range(14)] for i in range(14)]
    E = Engine(g, "two gaps", 1)
    assert E.maps[1][12][8] == 4 and E.d[1][0][12] == INF
    assert E.jump(1, E.maps[1][0], E.maps[1][12]) == 12
    assert E.jump(1, E.maps[1][0], E.maps[1][13]) == 13
    truncated = tuple(clip(d, cutoff(0)) for d in E.maps[1][12])
    assert E.jump(1, E.maps[1][0], truncated) == INF
    record = E.data[E.unary[2, 1, 0]]
    check("long suffix", {E.data[u][2][-1][0] for u, _ in record[5][0]} == set(range(13)))
    options = E.options(E.unary[1, 1, 0])
    check("total shortcut length", {E.data[u][2][-1][0] for u, _ in options} == set(range(13)))
    E.clear()
    # The leaves have a distinct nonneighbor. The center has none.
    E = Engine(matrix(3, 3), None, 1)
    E.tables(1, 1)
    target = E.direct(E.s, 0, (1, 2))
    old = E.read(E.s, 1, (0,))[0]
    check("missing index", (target, ()) not in E.options(old))
    check("empty fiber", E.listing(E.s, 1, (0,), target, ()) == [])
    check("no index inserted", (target, ()) not in E.options(old))
    check("empty base record", E.listing(0, 1, (0,), E.base(0, (1, 1)), E.tag[0, 1, 1]) == [])
    check("empty base tag", E.listing(0, 1, (0,), E.base(0, (0, 0)), (0, 0)) == [])
    check("disconnected at high rank", dist(matrix(2, 0))[0][1] > cutoff(14))
    E.clear()
    # Connected tuples, including two repeated positions, at positive quantifier rank.
    E = Engine(matrix(3, 5), [range(3), (0, 1), (0,), ()], 5, (1, 0, 1))
    E.tables(1, 3)
    E.tables(2, 2)
    E.tables(3, 1)
    E.query(1, 3, ('exists', ('and', ('not', ('eq', 0, 3)), ('edge', 3, 2), ('mark', 3))))
    E.query(1, 3, ('exists', ('and', ('eq', 0, 3), ('not', ('eq', 0, 3)))))
    E.clear()
    for name in ("ghost removed", "proper subtraction", "piece recursion", "productive group",
                 "direct piece", "near recursion", "dropped coordinate", "far lifts"):
        assert checks[name] > 0, name


def closure(g, A, C, r):
    V = tuple(range(len(g)))
    d = dist(g)
    B = tuple(x for x in V if any(d[x][z] <= r for z in C))
    assert not set(A).intersection(B)
    Xs = group(A, lambda x: tuple(g[x][y] for y in B))
    Ys = group(B, lambda y: tuple(g[x][y] for x in A))
    tests = {c[0] for c in Xs+Ys}
    for X in Xs:
        for Y in Xs+(tuple(y for y in V if y not in B),):
            covering = [S for S in subsets(Y) if all(any(g[x][y] for y in S) for x in X)]
            covering += [S for S in subsets(X) if all(any(not g[x][y] for x in S) for y in Y)]
            tests.update(min(covering, key=len))
    P = owners(part(g, tests))
    for X in Xs:
        for Y in Xs+(tuple(y for y in V if y not in B),):
            left = [v for v in V if P[v] in {P[x] for x in X} and all(not g[v][y] for y in Y)]
            right = [v for v in V if P[v] in {P[y] for y in Y} and all(g[v][x] for x in X)]
            check("prohibition", not (left and right))
    flip = {tuple(sorted((P[x], P[y]))) for x in A for y in B if g[x][y]}
    F = [[int(u != v and (g[u][v] ^ (tuple(sorted((P[u], P[v]))) in flip))) for v in V] for u in V]
    e = dist(F)
    check("separating flip", all(e[x][y] > r+1 for x in C for y in A))
    check("old ball", all(x in B or all(e[x][v] > r for v in C) for x in V))
    check("earlier layers", all(min(d[x][v] for v in C) >= r or
                min(d[x][v] for v in C) == min(e[x][v] for v in C) for x in V))


def test_closure():
    for n in (2, 3, 4):
        V = tuple(range(n))
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            D = dist(g)
            for A in subsets(V):
                for C in subsets(tuple(x for x in V if x not in A)):
                    if not A or not C:
                        continue
                    for r in range(3):
                        if all(D[x][y] > r for x in A for y in C):
                            closure(g, A, C, r)
            for rows in subsets(V):
                if not rows:
                    continue
                # Check the maximum array extension argument for radius one.
                for a, b in permutations(V, 2):
                    cells = [(y, z) for y in V for z in V if g[a][y] and not g[b][y] and g[b][z]]
                    choices = [(u, y, z) for u in rows for y, z in cells if D[u][y] <= 1 and D[u][z] <= 1]

                    @lru_cache(None)
                    def longest(old):
                        extra = [(u, y, z) for u, y, z in choices if all(D[u][w] > 1 for w in old)]
                        return max([old] + [longest(old+(y, z)) for u, y, z in extra], key=len)

                    chosen = longest(())
                    check("grid rows", not any(all(D[u][w] > 1 for w in chosen) for u, _, _ in choices))
                    longest.cache_clear()
    for a, b in product((False, True), repeat=2):
        for m in range(2, 10):
            for earlier in (a, b):
                bit = lambda i, j: i == j or (earlier and i < j)
                check("cleaned lines", all((bit(i, j) and (not earlier or not bit(i+1, j))) ==
                                            (i == j) for i in range(m-1) for j in range(m-1)))
    for k in range(1, 6):
        # Sample inequality used in the VC argument at an explicit cutoff.
        m = 512*k*k
        check("sampling", 4*m < m*m and 2*(2*m+1)**k < 2**(m//4))


def test_groups():
    # Long paths test the exact 2d, 3d, 5d, 6d boundaries and visibility.
    for n in (5, 18, 32):
        for d in (1, 2, 3):
            V = list(range(n))
            for _ in range(80):
                rng.shuffle(V)
                prefix = V[:rng.randint(1, 4)]
                c = rng.choice(V)
                piece = [v for v in V if abs(v-c) <= 2*d and rng.randrange(2)] or [c]
                visible = [v for v in piece if any(abs(x-v) <= 6*d for x in prefix)]
                far = lambda y: all(abs(y-x) > d for x in prefix)
                check("far criterion", (not visible or any(map(far, visible))) == any(map(far, piece)))
                for x in prefix:
                    if abs(c-x) <= 3*d:
                        check("piece bound", all(abs(x-v) <= 5*d for v in piece))
                        check("omission", all(abs(v-w) > d for v in piece for w in prefix if abs(w-x)>12*d))
    for d in (1, 2):
        V = range(13)
        for group_ in combinations(V, 3):
            if min(y-x for x, y in combinations(group_, 2)) > 2*d:
                check("scatter", all(any(all(abs(x-v)>d for x in args) for v in group_)
                                     for args in product(V, repeat=2)))


def test_hardness():
    # Guarding the free variables and interpreting edges through private witnesses.
    for n in range(5):
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            old = tuple(range(n))
            cells = [(u, v) for u, v in pairs(n) if g[u][v]]
            domain = tuple(range(n+len(cells)))
            for k in range(1, 4):
                direct = sum(all(g[u][v] for u, v in combinations(S, 2)) for S in combinations(old, k))
                code = sum(all(x < n for x in assignment) and
                    all(x != y and any(x in E and y in E for E in cells)
                        for x, y in combinations(assignment, 2))
                    for assignment in product(domain, repeat=k))
                check("guarded count", code == factorial(k)*direct)
    for r in range(1, 5):
        m = 5
        for mode in ("star", "clique", "half"):
            layers = [[(0, x, -1) for x in range(m)]] + [
                [(l, x, y) for x, y in product(range(m), repeat=2)] for l in range(1, r+1)
            ] + [[(r+1, -1, y) for y in range(m)]]

            def edge(u, v):
                (a, x, y), (b, i, j) = sorted((u, v))
                if a == b:
                    return mode == "clique" and u != v and ((a == 1 and x == i) or (a == r and y == j))
                if b != a+1:
                    return False
                if a == 0:
                    return x == i or (mode == "half" and x <= i)
                if b == r+1:
                    return y == j or (mode == "half" and j <= y)
                return (x, y) == (i, j)

            for X in layers:
                check("within flip", any(all(not edge(u, v) for u, v in combinations(U, 2))
                                         for U in combinations(X, 3)))
            for X, Y in combinations(layers, 2):
                check("cross flip", any(all(not edge(u, v) for u in U for v in V)
                                        for U in combinations(X, 2) for V in combinations(Y, 2)))
            cycle = [layers[0][0]] + [L[0] for L in layers[1:-1]] + [layers[-1][0]]
            cycle += [L[m] for L in reversed(layers[1:-1])] + [layers[0][1]]
            cycle += [L[m+1] for L in layers[1:-1]] + [layers[-1][1]]
            cycle += [L[1] for L in reversed(layers[1:-1])]
            check("crossing cycle", len(set(cycle)) == 4*(r+1) and
                  all(edge(u, v) for u, v in zip(cycle, cycle[1:]+cycle[:1])))
    for n in range(2, 65):
        for g in (1, 2, 4, 8):
            for b in (2, 3, 7):
                if n >= 8*b*g:
                    check("shrink", 1+Fraction(n, 4*b) <= Fraction(n, b)*(1-Fraction(1, 4*b)))
        for a in range(1, 5):
            check("radius slack", 5*cutoff(a-1) <= radius(a) and 2*cutoff(a-1) < cutoff(a))
    for c, e in product(range(1, 12), repeat=2):
        l = 4*c*e+1
        check("budget arithmetic", Fraction(5, 4) + Fraction(c*e, l) + Fraction(e, 8*(e+1)) +
              Fraction(1, 8) < 2)


def shrink_once(g, A, H, b, attempt=None):
    n = len(g)
    if attempt is None:
        attempt = isqrt(b-1) + 1
    if len(A) < 8*b*attempt:
        if len(part(g, A)) <= 8*b*attempt*attempt:
            return set()
        return None
    obj = Sample(n, 32*b*attempt*attempt)
    sample = set()
    anchors = {0}
    added = set()
    S = {0}
    feed = set()
    while len(S)*b <= len(A):
        R = levels(g, A|S, H)[-1]
        reps = {min(u) for u in R}
        assert feed <= reps
        for c in sorted(reps-feed):
            feed.add(c)
            if obj.push(tuple(g[c])):
                sample.add(c)
                for block in obj.blocks:
                    if anchors.isdisjoint(block):
                        anchors.add(block[0])
                assert len(anchors) == len(obj.blocks)
        if not (sample | anchors) <= S:
            S.update(sample | anchors)
            continue
        mixed = [v for v in range(n) if sum(len({g[v][x] for x in U}) == 2 for U in R) > 8*b*attempt]
        if not mixed:
            Q = part(g, S)
            pi = owners(Q)
            # Determine the directed discrepancies by actual row scans.
            s = [next(iter(anchors.intersection(next(set(k) for k in obj.blocks if C[0] in k))))
                 for C in Q]
            mismatch = max(sum(any(g[v][y] != g[s[pi[v]]][y] for y in X) for X in R)
                           for v in range(n))
            Y = [[min(U) for U in R if min(U) in C] for C in Q]
            majority = [[int(2*sum(g[x][y] for x in U for y in V) > len(U)*len(V))
                         for V in Y] for U in Y]
            F = [[int(x != y and g[x][y] != majority[pi[x]][pi[y]]) for y in range(n)] for x in range(n)]
            actual = max(sum(any(F[v][x] for x in U) for U in R) for v in range(n))
            check("landmark mismatch", actual <= 3*mismatch)
            D = dist(F)
            check("damper", all(sum(any(D[x][y] <= H for y in U) for U in part(g, A)) <=
                           (1+3*mismatch)**H for x in range(n)))
            checks["mixed additions"] += len(added)
            return S
        u = mixed[0]
        assert u not in S
        check("mix progress", len(levels(g, A|S|{u}, H)[-1])-len(R) > 8*b*attempt)
        added.add(u)
        S.add(u)
    return None


def test_chains():
    for n in (20, 36, 54):
        for mode in range(3):
            g = [[0]*n for _ in range(n)]
            for u, v in pairs(n):
                if mode == 0:
                    bit = rng.randrange(2)
                elif mode == 1:
                    bit = int(u < n//2 <= v and u <= v-n//2)
                else:
                    bit = int(v == u+1)
                g[u][v] = g[v][u] = bit
            seq = [set(range(n))]
            while seq[-1]:
                S = shrink_once(g, seq[-1], 2, 2)
                if S is None:
                    S = set()  # Finish the chain even after a failed guess.
                check("halving", len(S)*2 <= len(seq[-1]))
                seq.append(S)
            Q = [lift_partition(g, part(g, set().union(*seq[i:])))[0] for i in range(len(seq))]
            for finer, coarser in zip(Q, Q[1:]):
                idx = owners(coarser)
                check("nested colors", all(len({idx[v] for v in block}) == 1 for block in finer))
    # Force a mixed row to split many cells with the literal thresholds.
    n = 58
    g = [[0]*n for _ in range(n)]
    for v in range(18):
        for w in (18+v, 36+v):
            g[v][w] = g[w][v] = 1
        g[56][18+v] = g[18+v][56] = 1
    S = shrink_once(g, set(range(18)), 1, 2, attempt=1)
    check("mixed pivot", 56 in S and 2*len(S) <= 18)
    assert checks["mixed additions"] > 0
    # A deliberately poor guess. The empty tail still gives a coarsening.
    n = 37
    g = matrix(n, 0)
    for i in range(5):
        for j in range(32):
            g[i][j+5] = g[j+5][i] = (j >> i) & 1
    check("rejected guess", shrink_once(g, set(range(5)), 1, 2, attempt=1) is None)
    check("single guess", shrink_once(g, set(range(5)), 1, 2) == set())
    for n in (4, 17, 23, 129, 1025):
        shift = max(1, (n.bit_length()-1)//4)
        bits = max(1, (n*n).bit_length())
        chunk = 1 << shift
        keys = {(rng.randrange(n*n), rng.randrange(n*n)): j for j in range(80)}
        tree = [None]*chunk

        def digits(k):
            return [(x >> r) % chunk for x in k for r in range(0, bits, shift)]

        for key, idx in keys.items():
            v = tree
            ds = digits(key)
            for d in ds[:-1]:
                if v[d] is None:
                    v[d] = [None]*chunk
                v = v[d]
            v[ds[-1]] = idx
        for key in list(keys)+[(i, 0) for i in range(n)]:
            v = tree
            for d in digits(key):
                if v is None:
                    break
                v = v[d]
            check("trie key", keys.get(key) == v and len(digits(key)) <= 32)



def main():
    for suite in (test_traces, test_structure, test_chains, test_closure, test_groups, test_transfer, test_hardness):
        suite()
        print("PASS", suite.__name__, flush=True)
    print(" ".join("%s=%d" % (k, v) for k, v in sorted(checks.items())))
    print("PASS finite comparisons only")


if __name__ == "__main__":
    main()
