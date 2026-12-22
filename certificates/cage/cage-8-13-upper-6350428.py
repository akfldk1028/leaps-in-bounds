#!/usr/bin/env python3
"""An 8-regular graph of girth 13 on 6350428 vertices: an arc-transitive coset graph of PSL(2,673).

Matrices are 2x2 over F_673 up to scalars; [a,b,c,d] acts on the projective line (the points 0..672 and infinity, written
673) by z -> (az+b)/(cz+d), and the product M N means N first, then M.  X = [1,0,0,672] and Y = [1,1,507,498] generate a
subgroup A isomorphic to S4, of order 24.  T = [1,378,656,672] is an involution, and A meets T A T in a subgroup of order 3.
G = <X, Y, T> is PSL(2,673), of order 152410272.

Vertices: the 6350428 = |G| / 24 cosets g A.  Edges: g A is joined to g a T A for a in A, which gives 24 / 3 = 8 neighbours.
Automorphisms: left multiplication by X, Y and T.  They generate G, which is transitive on the vertices.

A coset g A is named by the set g(O), where O is the smallest orbit of A on the projective line (6 points: the fixed
points of the elements of order 4).  Its stabiliser in G contains A, and the generator checks that it is A by counting
6350428 distinct sets.  The vertices are numbered in the order in which a breadth-first search from the coset A meets
them (layer by layer, and by the sorted set within a layer).  Output: the sparse6 line, then the three automorphisms as
vertex permutations.  Uses numpy; about 40 seconds and 0.6 GB, and prints 251 MB."""
import sys

import numpy as np

P = 673
INF = P
X = (1, 0, 0, 672)
Y = (1, 1, 507, 498)
T = (1, 378, 656, 672)
N_EXPECTED = 6350428
CHUNK = 1 << 16
S6CHUNK = 1 << 14
INV = np.zeros(P, dtype=np.int64)
INV[1:] = [pow(i, P - 2, P) for i in range(1, P)]
BASE = np.array([(P + 1) ** e for e in range(5, -1, -1)], dtype=np.int64)


def norm(m):
    """The representative of a matrix (a tuple) whose first nonzero entry is 1."""
    v = pow(next(e for e in m if e % P), P - 2, P)
    return tuple(e * v % P for e in m)


def mul1(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return norm(((a * e + b * g) % P, (a * f + b * h) % P, (c * e + d * g) % P, (c * f + d * h) % P))


def act1(m, z):
    a, b, c, d = m
    num, den = (a, c) if z == INF else ((a * z + b) % P, (c * z + d) % P)
    return INF if den == 0 else num * pow(den, P - 2, P) % P


def mul(m, n):
    """Products of matrices, as arrays (..., 4) of int64 (or tuples), broadcast."""
    m, n = np.asarray(m, dtype=np.int64), np.asarray(n, dtype=np.int64)
    a, b, c, d = m[..., 0], m[..., 1], m[..., 2], m[..., 3]
    e, f, g, h = n[..., 0], n[..., 1], n[..., 2], n[..., 3]
    return np.stack([(a * e + b * g) % P, (a * f + b * h) % P, (c * e + d * g) % P, (c * f + d * h) % P], axis=-1)


def keys(m, orbit):
    """The key of each coset m A: the sorted images of the orbit O, read as a number in base 674."""
    a, b, c, d = m[:, 0], m[:, 1], m[:, 2], m[:, 3]
    img = np.empty((len(m), len(orbit)), dtype=np.int64)
    for j, z in enumerate(orbit):
        num, den = (a, c) if z == INF else ((a * z + b) % P, (c * z + d) % P)
        img[:, j] = np.where(den == 0, INF, num * INV[den] % P)
    img.sort(axis=1)
    return img @ BASE


def setup():
    one = (1, 0, 0, 1)
    group = [one]
    for g in group:
        for s in (X, Y):
            h = mul1(g, norm(s))
            if h not in group:
                group.append(h)
    assert len(group) == 24, "A is not of order 24"
    orbits, done = [], set()
    for z in range(P + 1):
        if z not in done:
            orb = sorted({act1(g, z) for g in group})
            done.update(orb)
            orbits.append(orb)
    orbit = min(orbits, key=len)
    assert len(orbit) == 6
    steps, seen = [], set()
    for g in group:
        s = mul1(g, norm(T))
        k = int(keys(np.array([s]), orbit)[0])
        if k not in seen:
            seen.add(k)
            steps.append(s)
    assert len(steps) == 8 and int(keys(np.array([one]), orbit)[0]) not in seen, "not 8 neighbours"
    return orbit, np.array(steps, dtype=np.int64)


def search(orbit, steps):
    """Breadth-first search over the cosets: keys and representative matrices (int16) in the order met."""
    one = np.array([[1, 0, 0, 1]], dtype=np.int16)
    seen = keys(one.astype(np.int64), orbit)
    found_k, found_m = [seen.copy()], [one]
    front = one
    while len(front):
        ck, cm = [], []
        for c in range(0, len(front), CHUNK):
            m = mul(front[c:c + CHUNK, None, :], steps[None, :, :]).reshape(-1, 4)
            u, i = np.unique(keys(m, orbit), return_index=True)
            pos = np.minimum(np.searchsorted(seen, u), len(seen) - 1)
            new = seen[pos] != u
            ck.append(u[new])
            cm.append(m[i[new]].astype(np.int16))
            del m, u, i, pos, new
        u, i = np.unique(np.concatenate(ck), return_index=True)
        del ck
        front = np.concatenate(cm)[i]
        del cm, i
        found_k.append(u)
        found_m.append(front)
        seen = np.concatenate([seen, u])
        seen.sort()
    del seen
    return np.concatenate(found_k), np.concatenate(found_m)


def encode_header(n):
    head = bytearray(b":")
    if n < 63:
        head.append(63 + n)
    elif n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    return bytes(head)


def write_sparse6(n, k, rows, out):
    """sparse6 of the graph on n vertices whose neighbour table comes from rows(v0, v1) (rows v0..v1-1, k columns),
    written vertex by vertex."""
    width = max(1, (n - 1).bit_length())
    out.write(encode_header(n))
    top = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    carry = np.zeros(0, dtype=np.uint8)
    last = edges = 0
    for v0 in range(0, n, S6CHUNK):
        v = np.arange(v0, min(n, v0 + S6CHUNK), dtype=np.int64)
        nb = np.sort(rows(v0, min(n, v0 + S6CHUNK)).astype(np.int64), axis=1)
        assert nb.shape == (len(v), k)
        assert np.all(nb[:, 1:] != nb[:, :-1]) and np.all(nb != v[:, None]), "not a simple graph"
        lower = nb < v[:, None]
        has = lower.any(axis=1)
        vs, nb, lower = v[has], nb[has], lower[has]
        edges += int(lower.sum())
        if not len(vs):
            continue
        prev = np.concatenate([[last], vs[:-1]])
        jump = vs > prev + 1
        rec = np.full((len(vs), k + 1), -1, dtype=np.int64)
        rec[jump, 0] = top | vs[jump]
        rec[:, 1:] = np.where(lower, nb, -1)
        rec[~jump, 1] |= top
        last = int(vs[-1])
        rec = rec.ravel()
        rec = rec[rec >= 0]
        bits = np.concatenate([carry, ((rec[:, None] >> shifts) & 1).astype(np.uint8).ravel()])
        whole = len(bits) // 6 * 6
        out.write(((bits[:whole].reshape(-1, 6) * weights).sum(axis=1) + 63).astype(np.uint8).tobytes())
        carry = bits[whole:]
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([63 + int((bits * weights).sum())]))
    out.write(b"\n")
    return edges


def main():
    orbit, steps = setup()
    key, mats = search(orbit, steps)
    n = len(key)
    assert n == N_EXPECTED, f"{n} cosets"
    order = np.argsort(key).astype(np.int32)
    skey = key[order]
    del key

    def index(m):
        k = keys(m, orbit)
        pos = np.searchsorted(skey, k)
        assert np.all(pos < n) and np.array_equal(skey[pos], k), "unknown coset"
        return order[pos]

    def rows(v0, v1):
        m = mats[v0:v1]
        return np.stack([index(mul(m, s)) for s in steps], axis=1)

    out = sys.stdout.buffer
    edges = write_sparse6(n, len(steps), rows, out)
    assert 2 * edges == 8 * n
    for s in (X, Y, T):
        image = np.concatenate([index(mul(s, mats[c:c + CHUNK])) for c in range(0, n, CHUNK)])
        assert np.array_equal(np.sort(image), np.arange(n)), "not a permutation"
        for a in range(0, n, 1 << 18):
            out.write((b"" if a == 0 else b" ") + " ".join(map(str, image[a:a + (1 << 18)].tolist())).encode())
        out.write(b"\n")
        del image
    out.flush()


if __name__ == "__main__":
    main()
