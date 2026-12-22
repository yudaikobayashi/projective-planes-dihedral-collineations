# Quadratic forms over K+ = Q(zeta_p)^+ (p an odd prime) whose entries lie in Q* . theta^{0,1},
# theta = 2 - zeta^2 - zeta^-2 = -(zeta - zeta^-1)^2 (totally positive, N(theta) = p, K = K+(sqrt(-theta))).
# These are the forms of Lemma D:  <p>^S + <2p, 2p theta>^R.
#
# Local Hilbert symbols at a prime  r  of K+ above the rational prime r (the same at all primes above r,
# because every Galois conjugate of theta is theta times a square of K+):
#   (x, y)      = (x, y)_r ^ d_r                    x, y rational, d_r = local degree [K+_r : Q_r]
#   (x, -theta) = (-1)^{v_r(x)} if r is inert in K/K+ (r != p; ord_p(r) even), else 1;
#                 at r = p: the Legendre symbol of x / p^{v_p(x)}   (p is a norm from K, theta is a uniformiser)
#   (x, theta)  = (x, -theta)(x, -1),   (theta, theta) = (-1, theta)
# Global square classes:  x in K+*^2 iff x in Q*^2, or p = 1 (mod 4) and x in p Q*^2;
#                         x theta in K+*^2 iff p = 3 (mod 4) and x in p Q*^2.
# Isometry: Hasse-Minkowski over K+ (all entries are totally positive, so the real places agree).
from forms import factor, primes_of, sqfree, hilbert, mult_order, pstar, legendre, is_prime
from functools import lru_cache


class KPlus:
    def __init__(self, p):
        assert is_prime(p) and p > 2
        self.p = p
        self.deg = (p - 1) // 2

    @lru_cache(maxsize=None)
    def local_degree(self, r):
        if r == self.p:
            return self.deg
        o = mult_order(r, self.p)
        return o // 2 if o % 2 == 0 else o

    def nprimes(self, r):
        """number of primes of K+ above r"""
        return 1 if r == self.p else self.deg // self.local_degree(r)

    def inert_in_K(self, r):
        return r != self.p and mult_order(r, self.p) % 2 == 0

    # ---- symbols
    def s_xy(self, x, y, r):
        h = hilbert(x, y, r)
        return h if self.local_degree(r) % 2 else 1

    def s_x_minus_theta(self, x, r):
        p = self.p
        v, u = 0, x
        while u % r == 0:
            u //= r
            v += 1
        if r == p:
            return legendre(u, p)
        return -1 if (v % 2 and self.inert_in_K(r)) else 1

    def s_x_theta(self, x, r):
        return self.s_x_minus_theta(x, r) * self.s_xy(x, -1, r)

    def s_theta_theta(self, r):
        return self.s_x_theta(-1, r)

    def sym(self, a, b, r):
        """(x theta^s, y theta^t) at a prime above r"""
        (x, s), (y, t) = a, b
        h = self.s_xy(x, y, r)
        if t % 2:
            h *= self.s_x_theta(x, r)
        if s % 2:
            h *= self.s_x_theta(y, r)
        if s % 2 and t % 2:
            h *= self.s_theta_theta(r)
        return h

    # ---- square classes and forms
    def is_square(self, a):
        x, t = sqfree(a[0]), a[1] % 2
        if x < 0:
            return False
        if t == 0:
            return x == 1 or (self.p % 4 == 1 and x == self.p)
        return self.p % 4 == 3 and x == self.p

    @staticmethod
    def norm(f):
        out = {}
        for (x, t), k in f.items():
            assert k >= 0 and k == int(k)
            if k:
                key = (sqfree(x), t % 2)
                out[key] = out.get(key, 0) + int(k)
        return out

    @staticmethod
    def mul(a, b):
        return (sqfree(a[0] * b[0]), (a[1] + b[1]) % 2)

    def disc(self, f):
        d = (1, 0)
        for a, k in self.norm(f).items():
            if k % 2:
                d = self.mul(d, a)
        return d

    def hasse(self, f, r):
        c, d = 1, (1, 0)
        for a, k in sorted(self.norm(f).items()):
            if (k * (k - 1) // 2) % 2:
                c *= self.sym(a, a, r)
            if k % 2:
                c *= self.sym(d, a, r)
                d = self.mul(d, a)
        return c

    def isometric(self, f, g):
        f, g = self.norm(f), self.norm(g)
        if sum(f.values()) != sum(g.values()):
            return False
        assert all(x > 0 for x, t in list(f) + list(g))      # totally positive entries only
        if not self.is_square(self.mul(self.disc(f), self.disc(g))):
            return False
        rs = {2, self.p}
        for x, t in list(f) + list(g):
            rs |= primes_of(x)
        return all(self.hasse(f, r) == self.hasse(g, r) for r in rs)

    @staticmethod
    def scale(n, f):
        return {(n * x, t): k for (x, t), k in f.items() if k}

    def lemma_d_ok(self, n, qP, qL=None):
        """Lemma D:  n * q_P ~ q_L over K+"""
        if qL is None:
            qL = qP
        return self.isometric(self.scale(n, qP), qL)


def lemma_d_form(p, S, R, scale_by=1):
    """<c p>^S + <2cp, 2cp theta>^R  (c = scale_by)"""
    c = scale_by
    return {(c * p, 0): S, (2 * c * p, 0): R, (2 * c * p, 1): R}


# ---------------------------------------------------------------- closed forms (number theory)
def norm_from_K(n, p):
    """n in N_{K/K+}(K*), K = Q(zeta_p): every prime r != p dividing n to an odd power has ord_p(r) odd.
    (The condition at the prime above p then holds by the product formula; see selftest.)"""
    return all(mult_order(r, p) % 2 == 1 for r, e in factor(n).items() if r != p and e % 2)


def splits_in_L(r, p):
    """r not dividing 2p: the primes of K+ above r split in L = K+(sqrt(theta)) = Q(zeta_4p)^+
    iff (r = 1 mod 4 and ord_p(r) odd) or (r = 3 mod 4 and ord_p(r) = 2 mod 4)   [sharp criterion]"""
    o = mult_order(r, p)
    return (r % 4 == 1 and o % 2 == 1) or (r % 4 == 3 and o % 4 == 2)


def norm_from_L_unramified(n, p):
    return all(splits_in_L(r, p) for r, e in factor(n).items() if r not in (2, p) and e % 2)


def _splits_group(r, p, which):
    """decomposition group of r in (Z/4p)* intersected with Gal(Q(zeta_4p)/K+) = {g : g = +-1 mod p},
    inside the subgroup fixing E:  K: g = 1 mod p;  K+(i): g = 1 mod 4;  L: g = -1 mod 4p or 1."""
    m = 4 * p
    D, x = set(), 1
    while True:
        x = x * r % m
        D.add(x)
        if x == 1:
            break
    H0 = {g for g in D if g % p in (1, p - 1)}
    if which == 'K':
        return all(g % p == 1 for g in H0)
    if which == 'i':
        return all(g % 4 == 1 for g in H0)
    return all(g in (1, m - 1) for g in H0)


def selftest(seed=7):
    import random
    rnd = random.Random(seed)
    results = []
    # (1) p = 3: K+ = Q and theta = 3
    k3 = KPlus(3)
    for _ in range(2000):
        x = rnd.choice([-1, 1]) * rnd.randint(1, 300)
        y = rnd.choice([-1, 1]) * rnd.randint(1, 300)
        s, t = rnd.randint(0, 1), rnd.randint(0, 1)
        for r in (2, 3, 5, 7, 11, 13):
            assert k3.sym((x, s), (y, t), r) == hilbert(x * 3 ** s, y * 3 ** t, r), (x, s, y, t, r)
    results.append('p = 3 (K+ = Q, theta = 3): symbols agree with the rational Hilbert symbol')
    # (2) norm formula and (3) product formula over K+, p <= 31
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        K = KPlus(p)
        for _ in range(300):
            x = rnd.choice([-1, 1]) * rnd.randint(1, 2000)
            for r in sorted({2, p} | primes_of(x)):
                g = K.nprimes(r)
                assert K.s_x_minus_theta(x, r) ** g == hilbert(x, pstar(p), r), (p, x, r)   # prod (x,-theta) = (x, N(-theta))
                assert K.s_x_theta(x, r) ** g == hilbert(x, p, r), (p, x, r)                # prod (x, theta) = (x, N(theta))
            a = (rnd.choice([-1, 1]) * rnd.randint(1, 500), rnd.randint(0, 1))
            b = (rnd.choice([-1, 1]) * rnd.randint(1, 500), rnd.randint(0, 1))
            prod = hilbert(a[0], b[0], -1) ** K.deg          # real places (theta > 0 everywhere)
            for r in sorted({2, p} | primes_of(a[0]) | primes_of(b[0])):
                prod *= K.sym(a, b, r) ** K.nprimes(r)
            assert prod == 1, (p, a, b)
    results.append('norm formula (product over the primes above r of (x, -theta) = (x, p*)_r) and product formula over K+: ok for p <= 31')
    # (4) the square classes:  prod_j theta_j = p  and  theta_j / theta = u_j^2,  u_j real, in Z[zeta_p] exactly
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        def mulz(a, b):
            c = [0] * p
            for i, ai in enumerate(a):
                if ai:
                    for j, bj in enumerate(b):
                        if bj:
                            c[(i + j) % p] += ai * bj
            return c
        def red(a):                                     # modulo 1 + zeta + ... + zeta^{p-1}
            return [ai - a[-1] for ai in a]
        def th(j):
            c = [0] * p
            c[0] += 2
            c[(2 * j) % p] -= 1
            c[(-2 * j) % p] -= 1
            return c
        prod = [1] + [0] * (p - 1)
        for j in range(1, (p - 1) // 2 + 1):
            prod = mulz(prod, th(j))
            u = [0] * p
            for k in range(-(j - 1), j, 2):
                u[k % p] += 1
            assert red(u) == red([u[(-i) % p] for i in range(p)])          # u_j is real
            assert red(mulz(mulz(u, u), th(1))) == red(th(j))                # theta_j = u_j^2 theta
        assert red(prod) == red([p] + [0] * (p - 1))
    results.append('prod_j theta_j = p and theta_j = u_j^2 theta in Z[zeta_p] (p <= 23), so p = theta^((p-1)/2) mod squares')
    # (5) splitting of unramified primes: group computation in (Z/4p)* against the closed forms and the symbols
    cnt = 0
    for p in [q for q in range(3, 80) if is_prime(q)]:
        K = KPlus(p)
        for r in [q for q in range(3, 400) if is_prime(q) and q != p]:
            gK, gi, gL = _splits_group(r, p, 'K'), _splits_group(r, p, 'i'), _splits_group(r, p, 'L')
            assert gK == (mult_order(r, p) % 2 == 1) == (K.s_x_minus_theta(r, r) == 1), (p, r)
            assert gL == splits_in_L(r, p) == (K.s_x_theta(r, r) == 1), (p, r)
            assert gi == (K.s_xy(r, -1, r) == 1), (p, r)
            cnt += 1
    results.append('splitting of %d pairs (r, p), r odd: group computation in (Z/4p)* = closed forms (K, L sharp) = symbols' % cnt)
    # (6) the condition at the prime above p is implied by the unramified ones (n in N(K/K+))
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        K = KPlus(p)
        for n in range(2, 3000):
            if norm_from_K(n, p):
                assert K.s_x_minus_theta(n, p) == 1, (n, p)
                assert all(hilbert(n, pstar(p), q) == 1 for q in {2, p} | primes_of(n))   # hence (n, p*)_q = 1
    results.append('n in N(K/K+) at unramified primes => condition at p and (n, p*)_q = 1 for all q (n < 3000, p <= 29)')
    return results


if __name__ == "__main__":
    for line in selftest():
        print(line)
    print("OK")
