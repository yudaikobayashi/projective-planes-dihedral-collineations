# Lists of orders n <= 1000 affected by the theorems (n not a square, passing Bruck-Ryser).
from forms import (factor, primes_of, is_square, is_prime_power, br_ok, hilbert_ok, sum_two_squares, mult_order, sqfree)
from thm_a import generic_cases, unified
from two_groups import z4_ok

NMAX = 1000
NS = [n for n in range(2, NMAX + 1) if not is_square(n) and br_ok(n)]


def odd_primes(x):
    return sorted(p for p in primes_of(x) if p > 2)


def show(lst, per_line=16):
    for i in range(0, len(lst), per_line):
        print("   " + ", ".join(str(x) for x in lst[i:i + per_line]))


def main():
    print("Non-square n <= %d passing Bruck-Ryser: %d, of which not prime powers: %d"
          % (NMAX, len(NS), sum(1 for n in NS if not is_prime_power(n))))

    B = [n for n in NS if n % 2 and sqfree(n) not in primes_of(n)]
    print("\nTheorem B (odd): odd n not of the form p s^2 (no two involutory homologies with only the centre, or only the axis,")
    print("in common; no elation of odd prime order inverted by an involution): %d orders" % len(B))
    show(B)

    Be = [(n, p) for n in NS if n % 8 == 4 for p in odd_primes(n) if mult_order(2, p) % 4]
    print("\nTheorem B (even), FORMAL ONLY (the configuration does not exist, Remark 6.3 of the paper):\n n = 4 mod 8, odd p | n with 4 not dividing ord_p(2): %d pairs, n <= 300:" % len(Be))
    show([x for x in Be if x[0] <= 300], 10)
    free = [n for n in NS if n % 8 == 4 and all(mult_order(2, p) % 4 for p in odd_primes(n))]
    print(" n = 4 mod 8 where every odd prime divisor is excluded (formal; vacuous, see Remark 6.3): %d" % len(free))
    show(free)

    print("\nCorollary A3 / Theorem A, triangle type (p | n-1, a' = 2, A = 1), n not a prime power, n != 2 mod 4.")
    print(" n: excluded p / allowed p   (n <= 200)")
    rows = []
    for n in NS:
        if is_prime_power(n) or n % 4 == 2:
            continue
        ex = [p for p in odd_primes(n - 1) if not unified(n, p, 1)]
        al = [p for p in odd_primes(n - 1) if unified(n, p, 1)]
        rows.append((n, ex, al))
    show(["%d: %s / %s" % (n, ",".join(map(str, ex)) or "-", ",".join(map(str, al)) or "-") for n, ex, al in rows if n <= 200], 8)
    print(" n <= %d: %d such n; at least one odd p | n-1 excluded: %d; n-1 has an odd prime factor and all are excluded: %d"
          % (NMAX, len(rows), sum(1 for n, ex, al in rows if ex), sum(1 for n, ex, al in rows if ex and not al)))
    print(" n with no odd prime factor of n-1: %s" % [n for n, ex, al in rows if not ex and not al])

    print("\nTheorem A, generic D_p in small orders: subtype and a' for each odd prime p (X = excluded by Theorem A)")
    for n in (12, 15, 20, 24, 28, 35, 39, 40, 44, 45, 48, 51, 52, 55, 56, 60, 63, 65):
        if not br_ok(n):
            continue
        by_p = {}
        for p, typ, a, A, R, S in generic_cases(n):
            mark = " X" if not unified(n, p, A) else ""
            by_p.setdefault(p, []).append("%s %d%s" % (typ, a, mark))
        print(" n = %d: " % n + "; ".join("p = %d: %s" % (p, ", ".join(v)) for p, v in sorted(by_p.items())))

    print("\nTheorem A'' (Dic_p, n = 3 mod 4, c = 2 mod 4), excluded (n, p), p | n-1, n not a prime power:")
    d = [(n, p) for n in NS if n % 4 == 3 and not is_prime_power(n) for p in odd_primes(n - 1) if not unified(n, p, 1)]
    print(" %d pairs for n <= %d; n <= 300:" % (len(d), NMAX))
    show([x for x in d if x[0] <= 300], 10)

    print("\nCorollary A1 (n = 1 mod 4, homology of order p inverted by an involutory homology with another (centre, axis)),")
    a1 = [(n, p) for n in NS if n % 4 == 1 and not is_prime_power(n) for p in odd_primes(n - 1) if not unified(n, p, 1)]
    print(" excluded (n, p), n not a prime power: %d pairs for n <= %d; n <= 300:" % (len(a1), NMAX))
    show([x for x in a1 if x[0] <= 300], 10)

    bad = [n for n in NS if n % 8 == 1 and not hilbert_ok(n, 2)]
    print("\nTheorems C4, C5, C6: n = 1 mod 8, n != x^2 - 2y^2: %d orders" % len(bad))
    show(bad)

    c7 = [n for n in range(8, NMAX + 1, 16) if not sum_two_squares(n)]
    print("\nTheorem C7 (2): n = 8 mod 16, not a sum of two squares, n <= %d: %d orders" % (NMAX, len(c7)))
    show(c7)

    print("\nTheorem C3: allowed k (fixed points of g on the axis of g^2) for Z4")
    for n in (12, 20, 24, 28):
        print(" n = %d: k in %s" % (n, [k for k in range(0, n + 1, 2) if z4_ok(n, k)]))


if __name__ == "__main__":
    main()
