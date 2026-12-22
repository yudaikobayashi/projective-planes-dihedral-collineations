# Rational arithmetic and rational quadratic forms used by all checks (standard library only).
#
# Integers:
#   factor(n), primes_of(n), sqfree(n), is_square(n), is_prime(n), is_prime_power(n)
#   mult_order(a, p)            multiplicative order of a modulo the prime p
#   pstar(p)                    p* = (-1)^((p-1)/2) p
#   hilbert(a, b, q)            Hilbert symbol (a, b)_q, q a prime or q = -1 (the real place)
#   hilbert_ok(a, b)            (a, b)_q = 1 for every place q
#   br_ok(n)                    Bruck-Ryser: n = 1, 2 (mod 4) => n is a sum of two squares
# Diagonal forms over Q are dictionaries {a: multiplicity}, a a non-zero integer:
#   isometric(f, g)             Hasse-Minkowski (dimension, discriminant, Hasse invariants, signature)
#   sign_ok(n, fP, fL)          Lemma F (sign-character lemma):  n*phi_P ~ phi_L
#   sign_ok_formula(n, f)       closed form when phi_P = phi_L = f:
#                               m odd: n a square;  m even: (n, (-1)^{m/2} d)_q = 1 for all q
#   lenz_block_ok(n, DP, DL)    Lenz-Block (trivial character):  n*D_P + <1>  ~  D_L + <n>
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=None)
def _factor(x):
    f = {}
    d = 2
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return tuple(sorted(f.items()))


def factor(n):
    """prime factorisation of |n| as a dict {prime: exponent} (trial division)"""
    return dict(_factor(abs(n)))


def primes_of(n):
    return set(factor(n))


def is_prime(n):
    return n > 1 and factor(n) == {n: 1}


def is_prime_power(n):
    return n > 1 and len(factor(n)) == 1


def is_square(x):
    return x >= 0 and isqrt(x) ** 2 == x


@lru_cache(maxsize=None)
def sqfree(x):
    """the square-free integer in the square class of the non-zero integer x"""
    s = 1 if x > 0 else -1
    for r, e in factor(x).items():
        if e % 2:
            s *= r
    return s


@lru_cache(maxsize=None)
def mult_order(a, p):
    a %= p
    assert a != 0
    k, x = 1, a
    while x != 1:
        x = x * a % p
        k += 1
    return k


def pstar(p):
    return p if p % 4 == 1 else -p


def _split(a, p):
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k, a


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


@lru_cache(maxsize=None)
def hilbert(a, b, p):
    """Hilbert symbol (a, b)_p for non-zero integers a, b; p prime, or p = -1 for the real place."""
    if p == -1:
        return -1 if (a < 0 and b < 0) else 1
    al, u = _split(a, p)
    be, v = _split(b, p)
    if p == 2:
        eps = lambda x: ((x - 1) // 2) % 2
        om = lambda x: ((x * x - 1) // 8) % 2
        s = (eps(u) * eps(v) + al * om(v) + be * om(u)) % 2
        return -1 if s else 1
    r = -1 if (al * be) % 2 and p % 4 == 3 else 1
    if be % 2:
        r *= legendre(u, p)
    if al % 2:
        r *= legendre(v, p)
    return r


def bad_places(a, b):
    ps = sorted({2} | primes_of(a) | primes_of(b)) + [-1]
    return [q for q in ps if hilbert(a, b, q) != 1]


def hilbert_ok(a, b):
    return not bad_places(a, b)


def br_ok(n):
    return n % 4 in (0, 3) or hilbert_ok(n, -1)


def sum_two_squares(n):
    """n = x^2 + y^2 with x, y rational (equivalently integers)"""
    return hilbert_ok(n, -1)


# ---------------------------------------------------------------- forms with multiplicities
def fnorm(f):
    out = {}
    for a, k in f.items():
        assert k >= 0 and k == int(k), (a, k)
        if k:
            s = sqfree(a)
            out[s] = out.get(s, 0) + int(k)
    return out


def fadd(*fs):
    out = {}
    for f in fs:
        for a, k in f.items():
            if k:
                out[a] = out.get(a, 0) + k
    return out


def scale(n, f):
    return {n * a: k for a, k in f.items() if k}


def fdim(f):
    return sum(f.values())


def fdisc(f):
    d = 1
    for a, k in fnorm(f).items():
        if k % 2:
            d = sqfree(d * a)
    return d


def fhasse(f, p):
    """Hasse invariant prod_{i<j} (a_i, a_j)_p.  c(phi + psi) = c(phi) c(psi) (d phi, d psi),
    c(<a>^k) = (a, a)^{k(k-1)/2}, d(<a>^k) = a^k."""
    c, d = 1, 1
    for a, k in sorted(fnorm(f).items()):
        if (k * (k - 1) // 2) % 2:
            c *= hilbert(a, a, p)
        if k % 2:
            c *= hilbert(d, a, p)
            d = sqfree(d * a)
    return c


def isometric(f, g):
    f, g = fnorm(f), fnorm(g)
    if fdim(f) != fdim(g) or fdisc(f) != fdisc(g):
        return False
    if sum(k for a, k in f.items() if a < 0) != sum(k for a, k in g.items() if a < 0):
        return False
    ps = {2}
    for a in list(f) + list(g):
        ps |= primes_of(a)
    return all(fhasse(f, p) == fhasse(g, p) for p in ps)


def sign_ok(n, fP, fL=None):
    """Lemma F: the sign component of a character with kernel K requires n*phi_P ~ phi_L over Q,
    phi_P = sum of <|O|> over point orbits O whose stabiliser lies in K (phi_L likewise)."""
    if fL is None:
        fL = fP
    return isometric(scale(n, fP), fL)


def sign_ok_formula(n, f):
    m = fdim(f)
    if m % 2:
        return is_square(n)
    t = fdisc(f) * (-1 if (m // 2) % 2 else 1)
    return hilbert_ok(n, t)


def lenz_block_ok(n, DP, DL=None):
    """Lenz-Block (trivial character): D_P, D_L = all point / line orbit lengths with multiplicities."""
    if DL is None:
        DL = DP
    return isometric(fadd(scale(n, DP), {1: 1}), fadd(DL, {n: 1}))


# ---------------------------------------------------------------- self-test
def _hasse_naive(lst, p):
    c = 1
    for i in range(len(lst)):
        for j in range(i + 1, len(lst)):
            c *= hilbert(lst[i], lst[j], p)
    return c


def selftest(trials=3000, seed=1):
    import random
    rnd = random.Random(seed)
    for _ in range(trials):
        a = rnd.choice([-1, 1]) * rnd.randint(1, 500)
        b = rnd.choice([-1, 1]) * rnd.randint(1, 500)
        c = rnd.choice([-1, 1]) * rnd.randint(1, 500)
        ps = sorted({2} | primes_of(a) | primes_of(b) | primes_of(c)) + [-1]
        prod = 1
        for p in ps:
            h = hilbert(a, b, p)
            prod *= h
            assert h == hilbert(b, a, p)
            assert hilbert(a * c, b, p) == h * hilbert(c, b, p)      # bilinearity
            assert hilbert(a, -a, p) == 1
            if a != 1:
                assert hilbert(a, 1 - a, p) == 1
        assert prod == 1, (a, b)                                      # product formula
    for _ in range(trials):
        lst = [rnd.choice([1, 2, 3, 5, 6, 7, 10, 14, 15, -1, -3]) for _ in range(rnd.randint(1, 9))]
        f = {}
        for a in lst:
            f[a] = f.get(a, 0) + 1
        for p in (2, 3, 5, 7):
            assert fhasse(f, p) == _hasse_naive(lst, p), (lst, p)
        m = rnd.randint(1, 8)
        g = {}
        for _ in range(m):
            a = rnd.randint(1, 60)
            g[a] = g.get(a, 0) + 1
        n = rnd.randint(2, 60)
        assert sign_ok(n, g) == sign_ok_formula(n, g), (n, g)
    for n in range(1, 400):
        assert sum_two_squares(n) == any(is_square(n - x * x) for x in range(isqrt(n) + 1)), n
        assert hilbert_ok(n, 2) == any(is_square(n + 2 * y * y) for y in range(200)), n
    br = [n for n in range(2, 31) if not br_ok(n)]
    lb = [n for n in range(2, 31) if not lenz_block_ok(n, {1: n * n + n + 1})]
    return br, lb


if __name__ == "__main__":
    br, lb = selftest()
    print("forms.py self-test: product formula, bilinearity, (a,-a) = (a,1-a) = 1, Hasse invariant with multiplicities,")
    print("  closed formula = Hasse-Minkowski, sums of two squares and x^2 - 2y^2 (n < 400) against direct search: ok")
    print("Bruck-Ryser exceptions n <= 30:", br)
    print("Lenz-Block for the trivial group fails for n <= 30:", lb)
    ok = br == lb == [6, 14, 21, 22, 30]
    print("OK" if ok else "FAIL")
    if not ok:
        raise SystemExit(1)
