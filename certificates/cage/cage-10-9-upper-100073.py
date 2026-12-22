#!/usr/bin/env python3
"""A 10-regular graph of girth 9 on 100073 vertices: a coset graph of PSL(2,229).

G = PSL(2,229), of order 6004380, as 2x2 matrices modulo 229 up to scalars.
X = [1,0;0,228] and Y = [1,1;103,28] satisfy X^2 = Y^3 = (XY)^5 = 1 and generate A = A5, of order 60; T = [1,195;162,228] is an
involution, and A meets T A T in a subgroup of order 6 (S3).
Vertices: the 6004380 / 60 = 100073 cosets g A.  Edges: g A is joined to g a T A for a in A, which gives 60 / 6 = 10 neighbours.
Automorphisms: left multiplication by X, Y and T; they generate G, which is transitive on the vertices (and on the arcs).
A coset is identified by the least image of the points (0, 1, infinity) of the projective line under its elements.
Output: the sparse6 line, then the three automorphisms as vertex permutations.  Standard library only."""
import sys

def build(p, x, y, t):
    inv = [0] * p
    inv[1] = 1
    for i in range(2, p):
        inv[i] = (p - p // i) * inv[p % i] % p

    def norm(a, b, c, d):
        v = inv[a or b or c or d]
        return (a * v % p, b * v % p, c * v % p, d * v % p)

    def mul(m, n):
        a, b, c, d = m
        e, f, g, h = n
        return norm((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)

    x, y, t = norm(*x), norm(*y), norm(*t)
    one = (1, 0, 0, 1)
    A = [one]
    seen = {one}
    for g in A:
        for s in (x, y):
            h = mul(g, s)
            if h not in seen:
                seen.add(h)
                A.append(h)
        assert len(A) <= 1000, 'A too large'

    def act(m, z):                       # p stands for infinity
        a, b, c, d = m
        num, den = (a, c) if z == p else ((a * z + b) % p, (c * z + d) % p)
        return num * inv[den] % p if den else p

    pts = [(act(a, 0), act(a, 1), act(a, p)) for a in A]
    first = [q[0] for q in pts]
    q1 = p + 1

    def key(g):                          # the coset gA: smallest image of (0, 1, inf) under g*a
        a, b, c, d = g
        best, cand = q1, []
        for i, z in enumerate(first):
            if z == p:
                num, den = a, c
            else:
                num, den = a * z + b, (c * z + d) % p
            w = num * inv[den] % p if den else p
            if w < best:
                best, cand = w, [i]
            elif w == best:
                cand.append(i)
        low = min(act(g, pts[i][1]) * q1 + act(g, pts[i][2]) for i in cand)
        return (best * q1 + (low // q1)) * q1 + low % q1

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

P = 229
X, Y, T = (1, 0, 0, 228), (1, 1, 103, 28), (1, 195, 162, 228)

if __name__ == '__main__':
    adj, autos, a = build(P, X, Y, T)
    assert a == 60 and len(adj) == 100073 and all(len(set(r)) == 10 for r in adj)
    print(sparse6(adj))
    for perm in autos:
        print(' '.join(map(str, perm)))
