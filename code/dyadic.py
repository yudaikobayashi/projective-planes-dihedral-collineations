# Dyadic part of Theorem B (even) by brute force, independent of the symbol formulas in kplus.py.
# For a unit c of an unramified extension O of Z_2, x^2 + y^2 = c is solvable in O iff it is solvable modulo 8
# (one of x, y is then a unit and c - y^2 is a unit square mod 8, hence a square).
#  (i)  -1 is a sum of two squares in the unramified extension of Q_2 of degree f   iff  f is even  (f = 1..6)
#  (ii) theta = 4 - eta^2 (eta = zeta_p + zeta_p^-1) is a sum of two squares in Z[eta]/8   iff  f+ is even,
#       f+ = order of 2 in F_p^* / {+-1} = local degree of K+ at 2;  p = 3, 5, 7, 11, 13.
#  This is (-1, theta)_q = 1 at the primes q of K+ above 2, used in the proof of Theorem B (even).
from forms import mult_order
from kplus import KPlus


def ring_mul(f, d):
    """multiplication in Z[x]/(8, f), f monic of degree d (coefficient list, low degree first, length d+1)"""
    def mul(a, b):
        r = [0] * (2 * d - 1)
        for i in range(d):
            ai = a[i]
            if ai:
                for j in range(d):
                    r[i + j] += ai * b[j]
        for i in range(2 * d - 2, d - 1, -1):
            c = r[i]
            if c:
                for j in range(d + 1):
                    r[i - d + j] -= c * f[j]
        return tuple(x % 8 for x in r[:d])
    return mul


def elements(d):
    if d == 0:
        yield ()
        return
    for rest in elements(d - 1):
        for a in range(8):
            yield rest + (a,)


def sum_of_two_squares_mod8(f, c):
    d = len(f) - 1
    mul = ring_mul(f, d)
    sq = {mul(a, a) for a in elements(d)}
    return any(tuple((ci - si) % 8 for ci, si in zip(c, s)) in sq for s in sq)


def irreducible_mod2(f_bits, deg):
    """f as an integer bit mask over GF(2), degree deg: no factor of degree 1..deg//2"""
    def pmod(a, b):
        db = b.bit_length() - 1
        while a and a.bit_length() - 1 >= db:
            a ^= b << (a.bit_length() - 1 - db)
        return a
    for g in range(2, 1 << (deg // 2 + 1)):
        if g.bit_length() - 1 >= 1 and pmod(f_bits, g) == 0:
            return False
    return True


def minpoly_eta(p):
    """minimal polynomial of eta = zeta + zeta^-1:  1 + sum_{k=1}^{(p-1)/2} D_k(x),  D_0 = 2, D_1 = x, D_{k+1} = x D_k - D_{k-1}"""
    d = (p - 1) // 2
    D = [[2], [0, 1]]
    for k in range(1, d):
        nxt = [0] + D[k]
        prev = D[k - 1] + [0] * (len(nxt) - len(D[k - 1]))
        D.append([a - b for a, b in zip(nxt, prev)])
    P = [0] * (d + 1)
    P[0] = 1
    for k in range(1, d + 1):
        for i, c in enumerate(D[k]):
            P[i] += c
    assert P[d] == 1
    return P


def main():
    ok = True
    print("(i) -1 = x^2 + y^2 in the unramified extension of Q_2 of degree f (claim: iff f even)")
    for f in range(1, 7):
        if f == 1:
            poly = [1, 1]
        else:
            fb = next(b for b in range((1 << f) + 1, 1 << (f + 1), 2) if irreducible_mod2(b, f))
            poly = [(fb >> i) & 1 for i in range(f + 1)]
        res = sum_of_two_squares_mod8(poly, tuple([7] + [0] * (f - 1)))
        good = res == (f % 2 == 0)
        ok &= good
        print("   f = %d: %s  (claim %s)  %s" % (f, res, f % 2 == 0, "ok" if good else "FAIL"))
    print("(ii) theta = 4 - eta^2 a sum of two squares in Z[eta]/8 (claim: iff f+ even; also = (-1, theta) from kplus.py)")
    for p in (3, 5, 7, 11, 13):
        d = (p - 1) // 2
        P = minpoly_eta(p)
        mul = ring_mul(P, d)
        eta = tuple([0, 1] + [0] * (d - 2)) if d >= 2 else (None,)
        if d == 1:                                     # p = 3: eta = -1
            th = (3 % 8,)
        else:
            e2 = mul(eta, eta)
            th = tuple(((4 if i == 0 else 0) - e2[i]) % 8 for i in range(d))
        o = mult_order(2, p)
        fplus = o // 2 if o % 2 == 0 else o
        res = sum_of_two_squares_mod8(P, th)
        sym = KPlus(p).sym((-1, 0), (1, 1), 2) == 1
        good = res == (fplus % 2 == 0) == sym
        ok &= good
        print("   p = %2d: f+ = %d, solvable mod 8: %s, symbol (-1, theta) = 1: %s  %s" % (p, fplus, res, sym, "ok" if good else "FAIL"))
    print("OK" if ok else "FAIL")
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
