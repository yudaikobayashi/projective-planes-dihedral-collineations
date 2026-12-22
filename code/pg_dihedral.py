# Positive controls in PG(2, q) for Lemma D, Theorem A and Theorem B, and negative controls (false orders).
# For q = 3, 4, 5, 7, 8, 9, 11, 13, random pairs (fixed seed) of involutory perspectivities sigma, tau
# (unrestricted / same centre / same axis) give D_p = <sigma, r>, r = (sigma tau)^{d/p}, p <= 13 an odd prime.
# For every type found: classification (generic / same centre / same axis), orbit counts against the formulas,
# R = A (mod 2), subtype G1/G2/G3, the conditions of Theorem A for the true order, the sign component (Lemma F)
# with the actual point and line orbits, Lemma D by kplus.py, and Lemma D exactly: a basis of E+ in Z[zeta_p]^v
# with Gram matrix diag(<p>, <2p>, <2p theta>) by orbit, and B (incidence matrix) an n-isometry E_P+ -> E_L+.
import random
from forms import sign_ok, hilbert_ok, pstar, primes_of
from kplus import KPlus, lemma_d_form
from thm_a import unified
from pg import Plane, compose, power, perm_order

SEED = 20261222
QS = [(3, 600), (4, 600), (5, 900), (7, 900), (8, 900), (9, 900), (11, 900), (13, 900)]


# ---------------------------------------------------------------- Z[zeta_p], vectors as {index: coefficient list}
def zmul_conj(a, b, p):
    """a * conj(b)"""
    c = [0] * p
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[(i - j) % p] += x * y
    return c


def zred(a):
    return tuple(x - a[-1] for x in a)


def zconj(a, p):
    return [a[(-i) % p] for i in range(len(a))]


def zroll(a, k, p):
    return [a[(i - k) % p] for i in range(p)]


def vadd(X, Y, s=1):
    Z = {i: list(c) for i, c in X.items()}
    for i, c in Y.items():
        if i in Z:
            Z[i] = [a + s * b for a, b in zip(Z[i], c)]
        else:
            Z[i] = [s * b for b in c]
    return {i: c for i, c in Z.items() if any(c)}


def vact(g, X):
    return {g[i]: c for i, c in X.items()}


def vconj(X, p):
    return {i: zconj(c, p) for i, c in X.items()}


def vroll(X, k, p):
    return {i: zroll(c, k, p) for i, c in X.items()}


def veq(X, Y, p):
    zero = [0] * p
    return all(zred(X.get(i, zero)) == zred(Y.get(i, zero)) for i in set(X) | set(Y))


def herm(X, Y, p):
    s = [0] * p
    for i in set(X) & set(Y):
        c = zmul_conj(X[i], Y[i], p)
        s = [a + b for a, b in zip(s, c)]
    return zred(s)


def incidence(P, X):
    """B x: (Bx)_l = sum of x_i over the points i of l"""
    out = {}
    for i, c in X.items():
        for l in P.point_lines[i]:
            if l in out:
                out[l] = [a + b for a, b in zip(out[l], c)]
            else:
                out[l] = list(c)
    return {l: c for l, c in out.items() if any(c)}


def orbit_data(r, s, p):
    """D_p = <r, s> on a set: (fixed, length-2 reps, length-p reps with s x = x, regular reps)"""
    N = len(r)
    seen = [False] * N
    fixed, two, S, R = [], [], [], []
    for x in range(N):
        if seen[x]:
            continue
        orb, y = set(), x
        for _ in range(p):
            orb.add(y)
            orb.add(s[y])
            y = r[y]
        for y in orb:
            seen[y] = True
        L = len(orb)
        if L == 1:
            fixed.append(x)
        elif L == 2:
            two.append(x)
        elif L == p:
            S.append(next(y for y in orb if s[y] == y))
        else:
            assert L == 2 * p
            R.append(x)
    return fixed, two, S, R


def eplus_basis(r, s, p, S, R):
    """basis of E+ = {x : r x = zeta x, tau x = x}, tau = s o conj, with the claimed diagonal Gram entries"""
    one = [1] + [0] * (p - 1)
    th = [0] * p
    th[0] += 2
    th[2 % p] -= 1
    th[(-2) % p] -= 1
    basis, gram = [], []
    for x in S + R:
        U, y = {}, x
        for j in range(p):
            c = [0] * p
            c[(-j) % p] = 1
            U[y] = c
            y = r[y]
        if x in S:
            basis.append(U)
            gram.append(zred([p * a for a in one]))
        else:
            W = vact(s, vconj(U, p))
            assert not set(U) & set(W)
            basis.append(vadd(U, W))
            gram.append(zred([2 * p * a for a in one]))
            D = vadd(U, W, -1)
            basis.append(vadd(vroll(D, 1, p), vroll(D, -1, p), -1))     # delta (U - W), delta = zeta - zeta^-1
            gram.append(zred([2 * p * a for a in th]))
    return basis, gram


def lemma_d_exact(P, r, s, rL, sL, p, n):
    fP, tP, SP, RP = orbit_data(r, s, p)
    fL, tL, SL, RL = orbit_data(rL, sL, p)
    eP, gP = eplus_basis(r, s, p, SP, RP)
    eL, gL = eplus_basis(rL, sL, p, SL, RL)
    zero = zred([0] * p)
    ok = len(eP) == len(eL)
    for E, G, rr, ss in ((eP, gP, r, s), (eL, gL, rL, sL)):
        for i, x in enumerate(E):
            ok &= veq(vact(rr, x), vroll(x, 1, p), p)                     # zeta-eigenvector
            ok &= veq(vact(ss, vconj(x, p)), x, p)                          # tau-fixed
            for j, y in enumerate(E):
                h = herm(x, y, p)
                ok &= h == zred(zconj(list(h), p))                       # K+-valued
                ok &= h == (G[i] if i == j else zero)                    # claimed diagonal
    img = [incidence(P, x) for x in eP]
    for i, x in enumerate(img):
        ok &= veq(vact(rL, x), vroll(x, 1, p), p)
        ok &= veq(vact(sL, vconj(x, p)), x, p)
        for j, y in enumerate(img):
            ok &= herm(x, y, p) == (zred([n * a for a in gP[i]]) if i == j else zero)
        for f in eL:
            h = herm(x, f, p)
            ok &= h == zred(zconj(list(h), p))
    return ok, len(eP)


def main():
    rnd = random.Random(SEED)
    fails = 0
    total_types = 0
    for q, trials in QS:
        P = Plane(q)
        P.point_lines = [[l for l, L in enumerate(P.lines) if i in L] for i in range(P.v)]
        coords = P.pts
        seen = {}
        def rand_inv(c=None, a=None):
            while True:
                cc = c if c is not None else rnd.choice(coords)
                aa = a if a is not None else rnd.choice(coords)
                g = P.perspectivity(cc, aa)
                if g is not None:
                    return g
                if c is not None and a is not None:
                    return None
        for it in range(trials):
            mode = it % 3
            if mode == 0:
                s, t = rand_inv(), rand_inv()
            elif mode == 1:
                c = rnd.choice(coords)
                s, t = rand_inv(c=c), rand_inv(c=c)
            else:
                a = rnd.choice(coords)
                s, t = rand_inv(a=a), rand_inv(a=a)
            if s == t:
                continue
            rho = compose(s, t)
            d = perm_order(rho)
            for p in sorted(primes_of(d)):
                if p == 2 or p > 13:
                    continue
                r = power(rho, d // p)
                invs = [compose(power(r, j), s) for j in range(p)]
                ca = [P.centre_axis(g) for g in invs]
                nc, na = len({c for c, a in ca}), len({a for c, a in ca})
                typ = {(p, p): 'generic', (1, p): 'same centre', (p, 1): 'same axis', (1, 1): 'same both'}[(nc, na)]
                rL, sL = P.line_perm(r), P.line_perm(s)
                fP, tP, SP, RP = orbit_data(r, s, p)
                fL, tL, SL, RL = orbit_data(rL, sL, p)
                dP = (len(fP), len(tP), len(SP), len(RP))
                dL = (len(fL), len(tL), len(SL), len(RL))
                extra = ''
                ok = True
                n = q
                if typ == 'generic':
                    A, R, S = dP[1], dP[3], dP[2]
                    Pt, l = fP[0], fL[0]
                    on = Pt in P.lines[l]
                    fixr = [i for i in range(P.v) if r[i] == i]
                    ap = len([i for i in fixr if i in P.lines[l] and i != Pt])
                    ok &= dP[0] == 1 and dL[0] == 1 and dP == dL and ap == 2 * A
                    ok &= S == (n + 1 if n % 2 else n) and 2 * p * R == n * n + n - ap - p * S and (R - A) % 2 == 0
                    if on:
                        sub = 'G3'
                        ok &= n % 2 == 1 and n % p == 0 and (n - ap) % p == 0
                    elif ap == 0:
                        sub = 'G1'
                        ok &= (n + 1) % p == 0
                    else:
                        sub = 'G2'
                        ok &= (n - 1) % p == 0 and (ap - 2) % (2 * p) == 0
                    ok &= unified(n, p, A) and (A % 2 == 0 or hilbert_ok(n, pstar(p)))      # Theorem A holds
                    ok &= sign_ok(n, {2: A, 2 * p: R})
                    ok &= KPlus(p).lemma_d_ok(n, lemma_d_form(p, S, R))
                    extra = "%s a'=%d A=%d" % (sub, ap, A)
                elif typ in ('same centre', 'same axis'):
                    ok &= n % p == 0
                    pts = (2, (n - 1) // 2, n, n * (n - p) // (2 * p)) if n % 2 else (1, n // 2, n, n * (n - p) // (2 * p))
                    lns = (n + 1, 0, 1, (n * n - p) // (2 * p)) if n % 2 else (n + 1, 0, 0, n * n // (2 * p))
                    if typ == 'same axis':
                        pts, lns = lns, pts
                    ok &= dP == pts and dL == lns
                    ok &= sign_ok(n, {2: dP[1], 2 * p: dP[3]}, {2: dL[1], 2 * p: dL[3]})
                    ok &= KPlus(p).lemma_d_ok(n, lemma_d_form(p, dP[2], dP[3]), lemma_d_form(p, dL[2], dL[3]))
                key = (q, p, typ, dP, dL, extra)
                if key in seen:
                    seen[key][1] += 1
                    continue
                exact, mu = lemma_d_exact(P, r, s, rL, sL, p, n)
                ok &= exact
                seen[key] = [ok, 1, mu]
        print("q = %d (v = %d)" % (q, P.v))
        for key in sorted(seen):
            ok, cnt, mu = seen[key]
            _, p, typ, dP, dL, extra = key
            total_types += 1
            fails += not ok
            print("  p = %2d %-11s points (fix, len 2, len p, regular) = %s, lines = %s %s; dim E+ = %d; %s"
                  % (p, typ, dP, dL, extra, mu, "ok" if ok else "FAIL"))
    print("Desarguesian controls: %d types, failures %d" % (total_types, fails))

    # ---------------------------------------------------------------- negative controls: same orbit tables, false n
    print("Negative controls (orbit tables of the theorems evaluated at false orders):")
    neg = 0
    def ctl(label, rat, kp):
        nonlocal neg
        print("  %-56s sign component %-5s Lemma D %-5s %s" % (label, rat, kp, "PASSES" if rat and kp else "fails (as stated)"))
        neg += rat and kp
    for n, p in ((15, 7), (35, 17), (39, 19), (40, 3), (40, 13), (55, 3), (56, 5), (51, 5)):
        S = n + 1 if n % 2 else n
        R = (n * n + n - 2 - p * S) // (2 * p)
        ctl("Theorem A, triangle type a' = 2: n = %d, p = %d" % (n, p),
            sign_ok(n, {2: 1, 2 * p: R}), KPlus(p).lemma_d_ok(n, lemma_d_form(p, S, R)))
    for n, p in ((15, 3), (15, 5), (35, 5), (35, 7), (55, 5), (55, 11), (65, 5), (65, 13), (85, 17)):
        R, R2 = n * (n - p) // (2 * p), (n * n - p) // (2 * p)
        ctl("Theorem B (odd), same centre: n = %d, p = %d" % (n, p), sign_ok(n, {2: (n - 1) // 2, 2 * p: R}, {2 * p: R2}),
            KPlus(p).lemma_d_ok(n, lemma_d_form(p, n, R), lemma_d_form(p, 1, R2)))
    for n, p in ((12, 3), (28, 7), (44, 11), (292, 73)):
        R, R2 = n * (n - p) // (2 * p), n * n // (2 * p)
        ctl("B (even, formal), same centre: n = %d, p = %d" % (n, p), sign_ok(n, {2: n // 2, 2 * p: R}, {2 * p: R2}),
            KPlus(p).lemma_d_ok(n, lemma_d_form(p, n, R), lemma_d_form(p, 0, R2)))
    for n, p in ((85, 3), (85, 7), (117, 29)):
        S, a = n + 1, n + 1
        R = (n * n + n - a - p * S) // (2 * p)
        ctl("Corollary A1, a' = n+1: n = %d, p = %d" % (n, p),
            sign_ok(n, {2: a // 2, 2 * p: R}), KPlus(p).lemma_d_ok(n, lemma_d_form(p, S, R)))
    print("Negative controls passing (should be 0): %d" % neg)
    bad = fails + neg
    print("OK" if bad == 0 else "FAIL")
    if bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
