# Theorem A, Corollaries A1 and A3, Theorem A'' : orbit tables -> forms (direct Hasse-Minkowski) against the closed forms.
#
# Generic D_p (centres and axes of the p involutions pairwise distinct): P = common point of the axes,
# l = line of the centres, a' = |Fix(rho) on l minus P| (even), A = a'/2.  Subtypes:
#   (G1) P not on l, a' = 0, p | n+1;   (G2) P not on l, p | n-1, a' = 2 + 2pj;   (G3) P on l, n odd, p | n, a' = n (mod p).
# Orbits (self-dual): P;  A orbits of length 2 (stabiliser <rho>);  S of length p (S = n+1 for n odd, n for n even);
#   R = (n^2 + n - a' - pS) / (2p) regular orbits.
# Sign component (Lemma F, kernel <rho>):  phi = <2>^A + <2p>^R.
# Lemma D (K+ = Q(zeta_p)^+):              q = <p>^S + <2p, 2p theta>^R.
# Closed forms.  (a) (n, (-1)^{N/2} (p*)^A)_q = 1 for all q, N = pR + A; for n passing Bruck-Ryser: A even or (n, p*)_q = 1.
#   K+ part: A even, or n in N(K/K+) (n = 0, 3 mod 4), n in N(L/K+) (n = 1 mod 4, sharp splitting criterion).
#   Theorem A as stated (unified): A even, or every prime r != p dividing n to an odd power has ord_p(r) odd.
from forms import (factor, is_square, is_prime, br_ok, hilbert_ok, sign_ok, pstar, mult_order, primes_of)
from kplus import KPlus, lemma_d_form, norm_from_K, norm_from_L_unramified

NMAX = 1000
KP = {}


def K(p):
    if p not in KP:
        KP[p] = KPlus(p)
    return KP[p]


def generic_cases(n):
    """all (p, subtype, a', A, R, S) for the generic type of D_p in a plane of order n"""
    S = n + 1 if n % 2 else n
    out = []
    ps = sorted({p for p in primes_of(n - 1) | primes_of(n + 1) | (primes_of(n) if n % 2 else set()) if p > 2})
    for p in ps:
        cand = []
        if (n + 1) % p == 0:
            cand.append(('G1', 0))
        if (n - 1) % p == 0:
            cand += [('G2', a) for a in range(2, n + 2, 2 * p)]
        if n % 2 and n % p == 0:
            cand += [('G3', a) for a in range(0, n + 1, 2) if (n - a) % p == 0]
        for typ, a in cand:
            num = n * n + n - a - p * S
            if num < 0 or num % (2 * p):
                continue
            out.append((p, typ, a, a // 2, num // (2 * p), S))
    return out


def odd_exponent_primes(n, exclude):
    return [r for r, e in factor(n).items() if e % 2 and r not in exclude]


def unified(n, p, A, include_two=True):
    if A % 2 == 0:
        return True
    excl = (p,) if include_two else (2, p)
    return all(mult_order(r, p) % 2 == 1 for r in odd_exponent_primes(n, excl))


def main():
    fails = 0
    def report(name, cases, dis, extra=''):
        nonlocal fails
        fails += dis
        print("%s: %d cases%s, disagreements %d" % (name, cases, extra, dis))

    # ---------------- Theorem A
    ca = da = 0          # (a) exact closed form, all non-square n != 2 mod 4
    cb = db = 0          # (a) simplified, BR
    ck = dk = 0          # K+ part (Lemma D) against N(K/K+) / N(L/K+)
    cu = du = 0          # Theorem A as stated (unified), BR
    impl = 0             # unified prime condition => (n, p*)_q = 1
    two_matters = []     # even n where dropping r = 2 changes the answer
    nA1 = dA1 = 0
    sub = {'G1': 0, 'G2': 0, 'G3': 0}
    excluded_cases = 0
    for n in range(3, NMAX + 1):
        if is_square(n) or n % 4 == 2:
            continue
        for p, typ, a, A, R, S in generic_cases(n):
            sub[typ] += 1
            N = (n + 1) * (n - p) // 2 if n % 2 else n * (n + 1 - p) // 2
            assert N % 2 == 0 and p * R == N - A and (R - A) % 2 == 0, (n, p, a)
            if typ == 'G1':
                assert A == 0
            if typ == 'G2':
                assert (a - 2) % (2 * p) == 0
            rat = sign_ok(n, {2: A, 2 * p: R})
            t = (-1) ** ((N // 2) % 2) * (pstar(p) if A % 2 else 1)
            ca += 1
            da += rat != hilbert_ok(n, t)
            kp = K(p).lemma_d_ok(n, lemma_d_form(p, S, R))
            if n % 4 == 1:
                closed_k = A % 2 == 0 or norm_from_L_unramified(n, p)
            else:
                closed_k = A % 2 == 0 or norm_from_K(n, p)
            if br_ok(n):
                ck += 1
                dk += kp != closed_k
                cb += 1
                db += rat != (A % 2 == 0 or hilbert_ok(n, pstar(p)))
                u = unified(n, p, A)
                cu += 1
                du += (rat and kp) != u
                if u and not hilbert_ok(n, pstar(p)) and A % 2:
                    impl += 1
                if n % 2 == 0 and u != unified(n, p, A, include_two=False):
                    two_matters.append((n, p, a))
                excluded_cases += not u
                if n % 4 == 1 and a == n + 1:
                    nA1 += 1
                    dA1 += (rat and kp) != (norm_from_K(n, p))
    print("Generic D_p, n <= %d (non-square, n != 2 mod 4): subtypes G1 %d, G2 %d, G3 %d; R = A (mod 2) and pR = N - A in every case"
          % (NMAX, sub['G1'], sub['G2'], sub['G3']))
    report("Theorem A (a), sign component = (n, (-1)^{N/2} (p*)^A)_q = 1 for all q", ca, da, " (all n)")
    report("Theorem A (a), sign component = [A even or (n, p*)_q = 1], n passing Bruck-Ryser", cb, db)
    report("Theorem A (b)(c), Lemma D over K+ = [A even or n in N(K/K+) (n = 0,3 mod 4) / N(L/K+) sharp (n = 1 mod 4)], BR", ck, dk)
    report("Theorem A as stated: sign component and Lemma D both hold = [A even or ord_p(r) odd for every r != p with v_r(n) odd], BR",
           cu, du, " (%d excluded)" % excluded_cases)
    print("  prime condition holds but (n, p*)_q = -1 for some q (A odd): %d cases (so (a) follows from the prime condition)" % impl)
    pairs = sorted({(n, p) for n, p, a in two_matters})
    print("  even n where the prime r = 2 matters in the prime condition: %d cases, (n, p) = %s" % (len(two_matters), pairs))
    report("Corollary A1 (n = 1 mod 4, a' = n+1, A = (n+1)/2 odd): sign + Lemma D = ord_p(r) odd for r | n to an odd power", nA1, dA1)
    fails_a = fails

    # ---------------- Theorem A'' (Dic_p, n = 3 mod 4)
    cnt = dis_r = dis_k = dis_u = nfail = 0
    for n in range(3, NMAX + 1, 4):
        if is_square(n):
            continue
        for p in [q for q in range(3, n + 2) if is_prime(q)]:
            cases = []
            if (n * n - 1) % (4 * p) == 0:
                for c in range(0, n + 2, 2):
                    if (n + 1 - c) % (2 * p) == 0:
                        u, w = (n + 1 - c) // (2 * p), (n * n - 1) // (4 * p)
                        cases.append(('alpha', c, u, w, 0))
            k = 3
            while k * k + k <= n:
                c = k + 1
                if (n - k) % (2 * p) == 0 and (n * n - k * k) % (4 * p) == 0:
                    cases.append(('gamma', c, (n - k) // (2 * p), (n * n - k * k) // (4 * p), (k * k - 1) // 4))
                k += 2
            for typ, c, u, w, z in cases:
                assert (u + w - c // 2) % 2 == 0
                cnt += 1
                rat = sign_ok(n, {2: c // 2, 2 * p: u, 4 * p: w, 4: z})
                q = {(2 * p, 0): u, (2 * p, 1): u, (4 * p, 0): w, (4 * p, 1): w}
                kp = K(p).lemma_d_ok(n, q)
                dis_r += rat != (c % 4 == 0 or hilbert_ok(n, pstar(p)))
                dis_k += kp != (c % 4 == 0 or norm_from_K(n, p))
                dis_u += (rat and kp) != (c % 4 == 0 or norm_from_K(n, p))
                nfail += not (rat and kp)
    report("Theorem A'' (Dic_p, n = 3 mod 4, types (alpha), (gamma)), sign component = [c = 0 mod 4 or (n, p*)_q = 1]", cnt, dis_r)
    report("Theorem A'' Lemma D over K+ = [c = 0 mod 4 or n in N(K/K+)]", cnt, dis_k)
    report("Theorem A'' as stated (both)", cnt, dis_u, " (%d excluded)" % nfail)
    fails += 0
    print("OK" if fails == 0 and dis_r == dis_k == dis_u == 0 else "FAIL")
    if fails or dis_r or dis_k or dis_u:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
