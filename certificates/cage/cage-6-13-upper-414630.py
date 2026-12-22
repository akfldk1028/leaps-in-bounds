#!/usr/bin/env python3
"""A 6-regular graph of girth 13 on 414630 vertices: an arc-transitive coset graph in PGL(2,271).

Matrices are 2x2 over F_271 up to scalars.  X = [0,1;181,0] and Y = [1,71;53,5] satisfy X^2 = Y^3 = (XY)^4 = 1 and generate A = S4, of
order 24; T = [1,82;79,270] is an involution, and A meets T A T in a subgroup of order 4.  G = <X, Y, T> is PSL(2,271), of order 9951120.
Vertices: the 414630 cosets g A.  Edges: g A is joined to g a T A for a in A (6 neighbours).
Automorphisms: left multiplication by X, Y and T; they generate G, which is transitive on the vertices.
A coset is identified by the least image of the points (0, 1, infinity) of the projective line under its elements.
Output: the sparse6 line, then the three automorphisms as vertex permutations.  Standard library only."""
import sys

def build(q, poly, x, y, t):
    p = next(d for d in range(2, q + 1) if q % d == 0)
    r = 0
    while p ** r < q:
        r += 1
    assert p ** r == q
    dig = lambda a: [a // p ** i % p for i in range(r)]
    num = lambda v: sum(c * p ** i for i, c in enumerate(v))
    if r == 1:
        add = lambda a, b: (a + b) % p
        mu = lambda a, b: a * b % p
    else:
        m = dig(poly)
        D = [dig(a) for a in range(q)]
        AT = [[num([(i + j) % p for i, j in zip(D[a], D[b])]) for b in range(q)] for a in range(q)]
        shift = [num([((D[a][i - 1] if i else 0) + D[a][r - 1] * m[i]) % p for i in range(r)]) for a in range(q)]
        smul = [[num([c * s % p for c in D[a]]) for s in range(p)] for a in range(q)]
        MT = []
        for a in range(q):
            pw = [a]
            for i in range(r - 1):
                pw.append(shift[pw[-1]])
            row = [0] * q
            for b in range(q):
                acc = 0
                for i in range(r):
                    acc = AT[acc][smul[pw[i]][D[b][i]]]
                row[b] = acc
            MT.append(row)
        add = lambda a, b: AT[a][b]
        mu = lambda a, b: MT[a][b]
    neg = [0] * q
    for a in range(q):
        neg[a] = next(b for b in range(q) if add(a, b) == 0) if r > 1 else (p - a) % p
    inv = [0] * q
    for a in range(1, q):
        if not inv[a]:
            b = pow(a, -1, p) if r == 1 else next(b for b in range(1, q) if mu(a, b) == 1)
            inv[a], inv[b] = b, a
    assert all(inv[a] for a in range(1, q)), 'poly does not give a field'

    def power(a, n):
        out = 1
        while n:
            if n & 1:
                out = mu(out, a)
            a = mu(a, a)
            n >>= 1
        return out

    frob = [[power(a, p ** e) if a else 0 for a in range(q)] for e in range(r)]

    def norm(a, b, c, d, e):
        v = inv[a or b or c or d]
        return (mu(a, v), mu(b, v), mu(c, v), mu(d, v), e)

    def mul(M, N):                        # first N, then M
        a, b, c, d, e = M
        f = frob[e]
        u, v, w, z = (f[N[0]], f[N[1]], f[N[2]], f[N[3]]) if e else N[:4]
        return norm(add(mu(a, u), mu(b, w)), add(mu(a, v), mu(b, z)), add(mu(c, u), mu(d, w)), add(mu(c, v), mu(d, z)), (e + N[4]) % r)

    def act(M, z):                        # q stands for infinity
        a, b, c, d, e = M
        if z == q:
            n, den = a, c
        else:
            z = frob[e][z]
            n, den = add(mu(a, z), b), add(mu(c, z), d)
        return mu(n, inv[den]) if den else q

    def mk(s):
        parts = s.split(',')
        e = int(parts[4][1:]) if len(parts) > 4 else 0
        a, b, c, d = map(int, parts[:4])
        assert add(mu(a, d), neg[mu(b, c)]), 'singular'
        return norm(a, b, c, d, e)

    x, y, t = mk(x), mk(y), mk(t)
    one = (1, 0, 0, 1, 0)
    A = [one]
    seen = {one}
    for g in A:
        for s in (x, y):
            h = mul(g, s)
            if h not in seen:
                seen.add(h)
                A.append(h)
        assert len(A) <= 1000, 'A too large'
    assert all(a[4] == 0 for a in A)

    pts = [(act(a, 0), act(a, 1), act(a, q)) for a in A]
    q1 = q + 1

    def key(g):                           # the coset gA: Frobenius power and the smallest image of (0, 1, inf) under g*a
        best, cand = q1, []
        for i, (z, _, _) in enumerate(pts):
            w = act(g, z)
            if w < best:
                best, cand = w, [i]
            elif w == best:
                cand.append(i)
        low = min(act(g, pts[i][1]) * q1 + act(g, pts[i][2]) for i in cand)
        return ((best * q1 * q1 + low) << 3) | g[4]

    steps, got = [], set()
    for a in A:
        s = mul(a, t)
        k = key(s)
        if k not in got:
            got.add(k)
            steps.append(s)
    assert key(one) not in got, 'loop'

    ids = {key(one): 0}
    reps = [one]
    adj = []
    v = 0
    while v < len(reps):
        g = reps[v]
        row = []
        for s in steps:
            h = mul(g, s)
            k = key(h)
            j = ids.get(k)
            if j is None:
                j = ids[k] = len(reps)
                reps.append(h)
            row.append(j)
        adj.append(row)
        v += 1
    autos = [[ids[key(mul(s, g))] for g in reps] for s in (x, y, t)]
    return adj, autos, len(A)

def sparse6(adj):
    n = len(adj)
    k = 1
    while (1 << k) < n:
        k += 1
    bits = []

    def num(x):
        bits.extend((x >> (k - 1 - i)) & 1 for i in range(k))

    cur = 0
    for v, row in enumerate(adj):
        for u in sorted(row):
            if u > v:
                continue
            if v == cur:
                bits.append(0)
                num(u)
            elif v == cur + 1:
                cur = v
                bits.append(1)
                num(u)
            else:
                cur = v
                bits.append(1)
                num(v)
                bits.append(0)
                num(u)
    pad = (-len(bits)) % 6
    # standard padding rule
    if k < 6 and n == (1 << k) and pad >= k and cur < n - 1:
        bits.append(0)
        pad = (-len(bits)) % 6
    bits.extend([1] * pad)
    body = ''.join(chr(63 + int(''.join(map(str, bits[i:i + 6])), 2)) for i in range(0, len(bits), 6))
    if n <= 62:
        head = chr(n + 63)
    elif n <= 258047:
        head = chr(126) + ''.join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0))
    else:
        head = chr(126) * 2 + ''.join(chr(63 + ((n >> s) & 63)) for s in (30, 24, 18, 12, 6, 0))
    return ':' + head + body

P = 271
X, Y, T = '0,1,181,0', '1,71,53,5', '1,82,79,270'

if __name__ == '__main__':
    adj, autos, a = build(P, 0, X, Y, T)
    assert a == 24 and len(adj) == 414630 and all(len(set(r)) == 6 for r in adj)
    print(sparse6(adj))
    for perm in autos:
        print(' '.join(map(str, perm)))
