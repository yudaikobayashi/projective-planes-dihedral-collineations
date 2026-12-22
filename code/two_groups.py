# Theorems C3 (Z4), C4 (Q8), C5 (D4, n = 1 mod 4), C7 (D4, n = 0 mod 4): orbit tables -> every sign component
# (Lemma F) and the trivial component (Lenz-Block), against the closed forms.  n non-square, passing Bruck-Ryser.
# Orbit data: list of (count, length, stabiliser label); a kernel is a set of labels (the stabilisers inside it).
from forms import is_square, br_ok, sign_ok, lenz_block_ok, hilbert_ok, sum_two_squares

NMAX = 1000


def component(orbs, K):
    f = {}
    for cnt, L, st in orbs:
        assert cnt >= 0 and cnt == int(cnt), (cnt, L, st)
        if cnt and st in K:
            f[L] = f.get(L, 0) + cnt
    return f


def all_components(n, P, L, kernels):
    v = n * n + n + 1
    assert sum(c * l for c, l, s in P) == v == sum(c * l for c, l, s in L)
    res = {}
    for name, K in kernels.items():
        res[name] = sign_ok(n, component(P, K), component(L, K))
    tP, tL = {}, {}
    for c, l, s in P:
        tP[l] = tP.get(l, 0) + c
    for c, l, s in L:
        tL[l] = tL.get(l, 0) + c
    res['trivial'] = lenz_block_ok(n, tP, tL)
    return res


def admissible(n):
    return not is_square(n) and br_ok(n)


def z4_ok(n, k):
    """Z4 = <g>, g^2 = (C, a); k = fixed points of g on a (minus C when n is even)"""
    if n % 2:
        P = [(1 + k, 1, 'G'), ((n + 1 - k) // 2, 2, 'Z'), ((n * n - 1) // 4, 4, '1')]
    else:
        P = [(1 + k, 1, 'G'), ((n - k) // 2, 2, 'Z'), (n * n // 4, 4, '1')]
    return all(all_components(n, P, P, {'<g^2>': {'Z', '1'}}).values())


def main():
    bad = 0
    # ---------------- C3
    cnt = dis = 0
    for n in range(4, NMAX + 1):
        if not admissible(n) or n % 4 not in (0, 1):
            continue
        ks = range(0, n + 2, 2) if n % 2 else range(0, n + 1, 2)
        for k in ks:
            ok = z4_ok(n, k)
            if n % 4 == 1:
                claim = k % 4 == 2
            else:
                claim = k % 4 == 0 and (sum_two_squares(n) or (k - n) % 8 == 0)
            cnt += 1
            dis += ok != claim
    print("Theorem C3 (Z4), n = 1 mod 4 and n = 0 mod 4, all k, n <= %d: %d cases, disagreements %d" % (NMAX, cnt, dis))
    bad += dis
    for n in (12, 20, 24, 28):
        print("  n = %d: allowed k = %s" % (n, [k for k in range(0, n + 1, 2) if z4_ok(n, k)]))
    # ---------------- C4
    cnt = dis = npass = 0
    for n in range(5, 258, 4):
        if not admissible(n):
            continue
        for t in range(16):
            for xi in range(0, 16, 2):
                for xj in range(0, 16, 2):
                    for xk in range(0, 16, 2):
                        T = t + xi + xj + xk
                        if T > n + 1 or (n + 1 - T) % 4:
                            continue
                        P = [(1 + t, 1, 'Q'), (xi // 2, 2, 'i'), (xj // 2, 2, 'j'), (xk // 2, 2, 'k'),
                             ((n + 1 - T) // 4, 4, 's'), ((n * n - 1) // 8, 8, '1')]
                        r = all_components(n, P, P, {'<i>': {'i', 's', '1'}, '<j>': {'j', 's', '1'}, '<k>': {'k', 's', '1'}})
                        ok = all(r.values()) and all(z4_ok(n, t + x) for x in (xi, xj, xk))
                        if n % 8 == 5:
                            claim = t % 4 == 0 and all(x % 4 == 2 for x in (xi, xj, xk)) and T % 8 == 6
                        else:
                            claim = (t % 4 == 2 and all(x % 4 == 0 for x in (xi, xj, xk)) and T % 8 == 2) or \
                                    (t % 4 == 0 and all(x % 4 == 2 for x in (xi, xj, xk)) and T % 8 == 6 and hilbert_ok(n, 2))
                        cnt += 1
                        npass += ok
                        dis += ok != claim
    print("Theorem C4 (Q8), n = 1 mod 4, n <= 257, (t, x_i, x_j, x_k) mod 16: %d cases (%d pass), disagreements %d" % (cnt, npass, dis))
    bad += dis
    # ---------------- C5
    cnt = dis = 0
    hom = homfail = 0
    for n in range(5, NMAX + 1, 4):
        if not admissible(n):
            continue
        R = (n - 1) * (n - 3) // 8
        h = (n - 1) // 2
        for k in range(2, n - 2, 4):
            P = [(1, 1, 'D'), (1, 2, 'Vs'), (1, 2, 'Vt'), (k // 2, 2, 'R'), ((n - 3 - k) // 4, 4, 'Z'),
                 (h, 4, 's'), (h, 4, 't'), (R, 8, '1')]
            r = all_components(n, P, P, {'<sigma,z>': {'Vs', 's', 'Z', '1'}, '<tau,z>': {'Vt', 't', 'Z', '1'},
                                         '<rho>': {'R', 'Z', '1'}})
            ok = all(r.values())
            claim = k % 8 == 2 and (n % 8 == 5 or hilbert_ok(n, 2))
            cnt += 1
            dis += ok != claim
        if n % 8 == 1:
            P = [(n + 2, 1, 'D'), ((n * n - 1) // 8, 8, '1')]
            r = all_components(n, P, P, {'a': {'1'}})
            hom += 1
            homfail += not all(r.values())
    print("Theorem C5 (D4, n = 1 mod 4, triangle-triangle type), all k, three sign components + trivial, n <= %d: %d cases, disagreements %d"
          % (NMAX, cnt, dis))
    print("  (C, a)-homology type D4 (n = 1 mod 8): %d orders, failures %d" % (hom, homfail))
    bad += dis + homfail
    # ---------------- C7
    cnt = dis = 0
    nI = failI = 0
    for n in range(4, NMAX + 1, 4):
        if is_square(n):
            continue
        R = n * (n - 2) // 8
        P = [(1, 1, 'D'), (n // 2, 2, 'Vs'), (n // 2, 4, 't'), (R, 8, '1')]
        L = [(1, 1, 'D'), (n // 2, 2, 'Vt'), (n // 2, 4, 's'), (R, 8, '1')]
        r = all_components(n, P, L, {'<sigma,z>': {'Vs', 's', 'Z', '1'}, '<tau,z>': {'Vt', 't', 'Z', '1'},
                                     '<rho>': {'R', 'Z', '1'}})
        ok = all(r.values())
        claim = not (n % 8 == 4 or (n % 16 == 8 and not sum_two_squares(n)))
        cnt += 1
        dis += ok != claim
        if n % 8 == 0:
            P = [(n + 1, 1, 'D'), (n * n // 8, 8, '1')]
            nI += 1
            failI += not all(all_components(n, P, P, {'a': {'1'}}).values())
    print("Theorem C7 (D4, n = 0 mod 4, type (II, II*)): %d orders n <= %d, disagreements %d" % (cnt, NMAX, dis))
    print("  type (I, I) (inside one (C, a)-elation group, n = 0 mod 8): %d orders, failures %d" % (nI, failI))
    bad += dis + failI
    print("OK" if bad == 0 else "FAIL")
    if bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
