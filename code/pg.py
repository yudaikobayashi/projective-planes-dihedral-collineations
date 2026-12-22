# The Desarguesian plane PG(2, q) for small q (standard library only): fields, points, lines, collineations
# given by matrices or by point permutations, orbits with stabilisers, linear characters.
import itertools

_IRRED = {4: (2, [1, 1, 1]), 8: (2, [1, 1, 0, 1]), 9: (3, [1, 0, 1])}   # x^2+x+1, x^3+x+1, x^2+1 (low degree first)


class Field:
    def __init__(self, q):
        self.q = q
        if q in _IRRED:
            pr, poly = _IRRED[q]
            k = len(poly) - 1
            def dec(a):
                return [(a // pr ** i) % pr for i in range(k)]
            def enc(d):
                return sum(c * pr ** i for i, c in enumerate(d))
            def pmul(x, y):
                r = [0] * (2 * k - 1)
                for i, a in enumerate(x):
                    for j, b in enumerate(y):
                        r[i + j] = (r[i + j] + a * b) % pr
                for i in range(2 * k - 2, k - 1, -1):
                    c = r[i]
                    if c:
                        for j in range(k + 1):
                            r[i - k + j] = (r[i - k + j] - c * poly[j]) % pr
                return r[:k]
            self.char = pr
            self.add = [[enc([(x + y) % pr for x, y in zip(dec(a), dec(b))]) for b in range(q)] for a in range(q)]
            self.mul = [[enc(pmul(dec(a), dec(b))) for b in range(q)] for a in range(q)]
        else:
            assert all(q % d for d in range(2, q))
            self.char = q
            self.add = [[(a + b) % q for b in range(q)] for a in range(q)]
            self.mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def dot(self, u, v):
        s = 0
        for x, y in zip(u, v):
            s = self.add[s][self.mul[x][y]]
        return s

    def sqrt_minus_one(self):
        m1 = self.neg[1]
        return next((x for x in range(self.q) if self.mul[x][x] == m1), None)


class Plane:
    def __init__(self, q):
        F = self.F = Field(q)
        self.q = q
        self.pts = sorted({self.normv(v) for v in itertools.product(range(q), repeat=3) if any(v)})
        self.idx = {v: i for i, v in enumerate(self.pts)}
        self.v = len(self.pts)
        assert self.v == q * q + q + 1
        # line with coordinates l: points x with l.x = 0; lines indexed like points
        self.lines = [frozenset(i for i, x in enumerate(self.pts) if F.dot(l, x) == 0) for l in self.pts]
        self.lidx = {L: i for i, L in enumerate(self.lines)}

    def normv(self, v):
        F = self.F
        for c in v:
            if c:
                i = F.inv[c]
                return tuple(F.mul[i][x] for x in v)
        raise ValueError(v)

    def normm(self, M):
        F = self.F
        for r in M:
            for c in r:
                if c:
                    i = F.inv[c]
                    return tuple(tuple(F.mul[i][x] for x in row) for row in M)

    def mmul(self, X, Y):
        F = self.F
        return tuple(tuple(F.dot(X[i], [Y[k][j] for k in range(3)]) for j in range(3)) for i in range(3))

    def apply(self, M, x):
        F = self.F
        return self.normv(tuple(F.dot(M[i], x) for i in range(3)))

    def point_perm(self, M):
        return [self.idx[self.apply(M, x)] for x in self.pts]

    def line_perm(self, g):
        return [self.lidx[frozenset(g[i] for i in L)] for L in self.lines]

    def closure(self, gens):
        I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        gens = [self.normm(g) for g in gens]
        G, idx = [I], {I: 0}
        i = 0
        while i < len(G):
            for g in gens:
                h = self.normm(self.mmul(G[i], g))
                if h not in idx:
                    idx[h] = len(G)
                    G.append(h)
            i += 1
        return G, idx

    def perspectivity(self, c, a):
        """involutory perspectivity with centre c and axis a (coordinate vectors) as a point permutation, or None"""
        F = self.F
        d = F.dot(a, c)
        if self.q % 2:
            if d == 0:
                return None
            f = F.neg[F.mul[F.add[1][1]][F.inv[d]]]          # x -> x - 2 (a.x)/(a.c) c
        else:
            if d != 0:
                return None
            f = 1                                              # x -> x + (a.x) c
        out = []
        for x in self.pts:
            t = F.mul[f][F.dot(a, x)]
            out.append(self.idx[self.normv(tuple(F.add[xi][F.mul[t][ci]] for xi, ci in zip(x, c)))])
        return out

    def centre_axis(self, g):
        """centre (point index) and axis (line index) of a perspectivity given as a point permutation"""
        gl = self.line_perm(g)
        ax = [l for l, L in enumerate(self.lines) if all(g[i] == i for i in L)]
        ce = [i for i in range(self.v) if all(gl[l] == l for l, L in enumerate(self.lines) if i in L)]
        assert len(ax) == 1 and len(ce) == 1, (len(ax), len(ce))
        return ce[0], ax[0]


def compose(g, h):
    """g after h"""
    return [g[x] for x in h]


def power(g, k):
    x = list(range(len(g)))
    for _ in range(k):
        x = compose(g, x)
    return x


def perm_order(g):
    from math import gcd
    seen = [False] * len(g)
    o = 1
    for x in range(len(g)):
        if not seen[x]:
            L, y = 0, x
            while not seen[y]:
                seen[y] = True
                y = g[y]
                L += 1
            o = o * L // gcd(o, L)
    return o


def orbits(perms):
    """perms: list of permutations forming a group. returns [(representative, length, stabiliser as frozenset of indices)]"""
    N = len(perms[0])
    seen = [False] * N
    out = []
    for x in range(N):
        if seen[x]:
            continue
        O = {g[x] for g in perms}
        for y in O:
            seen[y] = True
        out.append((x, len(O), frozenset(i for i, g in enumerate(perms) if g[x] == x)))
    return out


def linear_characters(mul, gens):
    """all homomorphisms G -> {+1, -1}; mul = multiplication table, gens = generator indices, identity index 0"""
    N = len(mul)
    chars = []
    for vals in itertools.product([1, -1], repeat=len(gens)):
        chi = {0: 1}
        stack = [0]
        ok = True
        while stack and ok:
            a = stack.pop()
            for g, s in zip(gens, vals):
                b = mul[a][g]
                if b not in chi:
                    chi[b] = chi[a] * s
                    stack.append(b)
                elif chi[b] != chi[a] * s:
                    ok = False
                    break
        if ok and len(chi) == N and all(chi[mul[a][b]] == chi[a] * chi[b] for a in range(N) for b in range(N)):
            chars.append(chi)
    return chars
