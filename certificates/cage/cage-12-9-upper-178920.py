#!/usr/bin/env python3
"""A 12-regular graph of girth 9 on 178920 vertices: a Cayley graph of PSL(2,71).

Matrices are 2x2 over F_71 up to scalars.  X = [0, 1, 61, 0] and Y = [1, 6, 59, 0] satisfy X^2 = Y^3 = (XY)^5 = 1 and generate a subgroup A
isomorphic to A5.  S0 = [1, 0, 30, 3]; its 12 conjugates under A form the connection set S, which is closed under inverses
(S0 has order 35, and an involution of A conjugates S0 to its inverse).
Vertices: the 178920 elements h of PSL(2,71).  Edges: h is joined to h s for s in S.
Automorphisms: left multiplication by X, Y and S0; they generate PSL(2,71), so they are transitive on the vertices.
Output: the sparse6 line, then the three automorphisms as vertex permutations.  Standard library only."""
import sys

P = 71
X, Y, S0 = (0, 1, 61, 0), (1, 6, 59, 0), (1, 0, 30, 3)


def norm(m):
    lead = next(v for v in m if v % P)
    i = pow(lead, -1, P)
    return tuple(v * i % P for v in m)


def mul(a, b):
    return norm((a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3], a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3]))


def sparse6(n, adj):
    width = max(1, (n - 1).bit_length())
    bits = []
    last = 0
    for v in range(n):
        for u in sorted(w for w in adj[v] if w < v):
            if v == last:
                bits.append('0')
            elif v == last + 1:
                bits.append('1')
                last = v
            else:
                bits.append('1' + format(v, '0%db' % width))
                bits.append('0')
                last = v
            bits.append(format(u, '0%db' % width))
    s = ''.join(bits)
    s += '1' * (-len(s) % 6)
    head = '~' + ''.join(chr(63 + (n >> k & 63)) for k in (12, 6, 0))
    return ':' + head + ''.join(chr(63 + int(s[i:i + 6], 2)) for i in range(0, len(s), 6))


def main():
    one = (1, 0, 0, 1)
    A = [one]
    seen = {one}
    for a in A:
        for g in (X, Y):
            b = mul(a, g)
            if b not in seen:
                seen.add(b)
                A.append(b)
    assert len(A) == 60
    inv = {a: next(b for b in A if mul(a, b) == one) for a in A}
    S = sorted({mul(mul(g, S0), inv[g]) for g in A})
    assert len(S) == 12
    elements = [one]
    index = {one: 0}
    adj = []
    for h in elements:                      # the list grows while it is read: closure under right multiplication by S
        row = []
        for s in S:
            g = mul(h, s)
            j = index.get(g)
            if j is None:
                j = index[g] = len(elements)
                elements.append(g)
            row.append(j)
        adj.append(row)
    n = len(elements)
    assert n == 178920 and all(len(set(r)) == 12 and i not in r for i, r in enumerate(adj))
    print(sparse6(n, adj))
    for g in (X, Y, S0):
        print(' '.join(str(index[mul(g, h)]) for h in elements))


if __name__ == '__main__':
    main()
