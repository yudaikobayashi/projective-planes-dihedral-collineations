# Theorem B (odd): two involutory homologies with the same centre and different axes; D_p = <sigma, rho^{d/p}>.
# The even case is FORMAL ONLY: two involutory elations with the same centre and different axes commute
# (paper, (P3) and Remark 6.3), so the configuration does not exist; it is kept as a test of the programs.
# Also the type with the same centre and the same axis (no condition).
#
# n odd (homologies), D_p:  points: 2 fixed; (n-1)/2 of length 2 (stabiliser <rho>); n of length p (stabiliser <sigma>);
#                                   R = n(n-p)/(2p) regular.
#                           lines:  n+1 fixed; 1 of length p; R' = (n^2-p)/(2p) regular.
# n = 4 mod 8 / 0 mod 8 (elations): points: 1 fixed; n/2 of length 2; n of length p; R = n(n-p)/(2p) regular.
#                           lines:  n+1 fixed; R' = n^2/(2p) regular.
# Sign component (Lemma F, kernel <rho>):  phi_P = <2>^{#length 2} + <2p>^R,  phi_L = <2p>^{R'}.
# Lemma D:  q_P = <p>^{S_P} + <2p, 2p theta>^R,  q_L = <p>^{S_L} + <2p, 2p theta>^{R'}.
# Claims.  Theorem B (odd): both hold iff n = p s^2; for n = 3 mod 4 already the sign component is equivalent to n = p s^2.
#          Theorem B (even): n = 4 mod 8: sign component iff p = 1 mod 4; Lemma D iff 4 | ord_p(2).  n = 0 mod 8: no condition.
from forms import fadd, is_square, br_ok, sign_ok, sqfree, mult_order, primes_of
from kplus import KPlus

NMAX = 1000


def beta(p, R):
    return {(2 * p, 0): R, (2 * p, 1): R}


def main():
    bad = 0
    # ---------------- odd n
    c3 = d3 = 0
    c1 = d1 = 0
    rat_only = []
    for n in range(3, NMAX + 1, 2):
        if is_square(n):
            continue
        for p in sorted(primes_of(n)):
            R, R2 = n * (n - p) // (2 * p), (n * n - p) // (2 * p)
            assert n * (n - p) % (2 * p) == 0 and (n * n - p) % (2 * p) == 0 and (n - 1) // 2 + R == R2
            rat = sign_ok(n, {2: (n - 1) // 2, 2 * p: R}, {2 * p: R2})
            K = KPlus(p)
            kp = K.lemma_d_ok(n, fadd(beta(p, R), {(p, 0): n}), fadd(beta(p, R2), {(p, 0): 1}))
            claim = sqfree(n) == p
            if n % 4 == 3:
                c3 += 1
                d3 += (rat != claim) + ((rat and kp) != claim)
            elif br_ok(n):
                c1 += 1
                d1 += (rat and kp) != claim
                if rat and not claim:
                    rat_only.append((n, p))
    print("Theorem B (odd), n = 3 mod 4: sign component = [n = p s^2] and (sign + Lemma D) = [n = p s^2]: %d cases (n, p), disagreements %d" % (c3, d3))
    print("Theorem B (odd), n = 1 mod 4 (BR): sign component + Lemma D = [n = p s^2]: %d cases, disagreements %d" % (c1, d1))
    print("  n = 1 mod 4: (n, p) with n != p s^2 passing the rational sign component (excluded only by Lemma D): %d, first %s"
          % (len(rat_only), rat_only[:12]))
    bad += d3 + d1
    # ---------------- even n
    c4 = d4r = d4k = 0
    c8 = d8 = 0
    konly = []
    for n in range(4, NMAX + 1, 4):
        if is_square(n):
            continue
        for p in sorted(q for q in primes_of(n) if q > 2):
            R, R2 = n * (n - p) // (2 * p), n * n // (2 * p)
            assert n // 2 + R == R2
            rat = sign_ok(n, {2: n // 2, 2 * p: R}, {2 * p: R2})
            kp = KPlus(p).lemma_d_ok(n, fadd(beta(p, R), {(p, 0): n}), beta(p, R2))
            if n % 8 == 4:
                c4 += 1
                d4r += rat != (p % 4 == 1)
                d4k += kp != (mult_order(2, p) % 4 == 0)
                if rat and not kp:
                    konly.append((n, p))
            else:
                c8 += 1
                d8 += not (rat and kp)
    print("Theorem B (even, formal only), n = 4 mod 8: sign component = [p = 1 mod 4]: %d cases, disagreements %d" % (c4, d4r))
    print("Theorem B (even, formal only), n = 4 mod 8: Lemma D = [4 | ord_p(2)]: %d cases, disagreements %d" % (c4, d4k))
    print("  (n, p) passing the sign component but excluded by Lemma D: %s" % konly)
    print("Theorem B (even, formal only), n = 0 mod 8: sign component and Lemma D always hold: %d cases, failures %d" % (c8, d8))
    bad += d4r + d4k + d8
    # ---------------- same centre and same axis (type (iv)): only fixed and regular orbits off the axis
    civ = div = 0
    for n in range(3, NMAX + 1):
        if is_square(n) or n % 4 == 2 or not br_ok(n):
            continue
        for p in sorted(q for q in primes_of(n - 1 if n % 2 else n) if q > 2):
            if n % 2:
                if (n - 1) % (2 * p):
                    continue
                R = (n * n - 1) // (2 * p)                    # fixed: C and the n+1 points of the axis
            else:
                R = n * n // (2 * p)                          # elations: fixed n+1 points of the axis
            civ += 1
            ok = sign_ok(n, {2 * p: R}) and KPlus(p).lemma_d_ok(n, beta(p, R))
            div += not ok
    print("Type (iv) (same centre and axis): sign component and Lemma D always hold: %d cases (n, p), failures %d" % (civ, div))
    bad += div
    print("OK" if bad == 0 else "FAIL")
    if bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
