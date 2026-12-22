"""A 13-regular graph of girth 11 on 729040 vertices: the graph printed by the generator of the certificate cage-13-12-upper-729066, after 13 further excisions.

The base generator is run unchanged (its source is the string BASE), its sparse6 output is decoded,
the vertices in DELETED are removed, the edges in ADDED (base labels, flattened pairs) are added, the
remaining vertices are renumbered in increasing order, and the graph is printed as sparse6."""
import contextlib
import io

import numpy as np


def decode_sparse6(s):
    s = s.strip()
    assert s[0] == ":"
    raw = np.frombuffer(s[1:].encode("ascii"), dtype=np.uint8) - np.uint8(63)
    if raw[0] < 63:
        n, p = int(raw[0]), 1
    elif raw[1] < 63:
        n, p = (int(raw[1]) << 12) | (int(raw[2]) << 6) | int(raw[3]), 4
    else:
        n, p = 0, 8
        for i in range(2, 8):
            n = (n << 6) | int(raw[i])
    k = max(1, (n - 1).bit_length())
    body = raw[p:]
    bits = ((body[:, None] >> np.arange(5, -1, -1).astype(np.uint8)) & np.uint8(1)).ravel()
    t = len(bits) // (k + 1)
    bits = bits[: t * (k + 1)].reshape(t, k + 1)
    b = bits[:, 0].tolist()
    weights = np.int64(1) << np.arange(k - 1, -1, -1)
    x = []
    for i in range(0, t, 500000):
        x += (bits[i:i + 500000, 1:].astype(np.int64) @ weights).tolist()
    us, vs = [], []
    v = 0
    for i in range(t):
        if b[i]:
            v += 1
        if v >= n:
            break
        if x[i] > v:
            v = x[i]
        else:
            us.append(x[i])
            vs.append(v)
    return n, np.array(us, dtype=np.int64), np.array(vs, dtype=np.int64)


def encode_sparse6(n, u, v):
    assert n & (n - 1) != 0
    lo, hi = np.minimum(u, v), np.maximum(u, v)
    order = np.lexsort((lo, hi))
    lo, hi = lo[order], hi[order]
    k = (n - 1).bit_length()
    prev = np.concatenate(([0], hi[:-1]))
    same, nxt = hi == prev, hi == prev + 1
    jump = ~(same | nxt)
    m = len(hi)
    pos = np.arange(m) + np.concatenate(([0], np.cumsum(jump)[:-1])) + jump   # index of the edge token
    tok = np.zeros(m + int(jump.sum()), dtype=np.int64)
    tok[pos] = lo | (nxt.astype(np.int64) << k)
    tok[pos[jump] - 1] = hi[jump] | (1 << k)
    bits = np.concatenate([((tok[i:i + 500000, None] >> np.arange(k, -1, -1)) & 1).astype(np.uint8).ravel()
                           for i in range(0, len(tok), 500000)])
    pad = (-len(bits)) % 6
    bits = np.concatenate((bits, np.ones(pad, dtype=np.uint8))).reshape(-1, 6)
    body = (bits @ np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8) + 63).astype(np.uint8).tobytes().decode("ascii")
    if n <= 62:
        head = chr(n + 63)
    elif n <= 258047:
        head = chr(126) + "".join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0))
    else:
        head = chr(126) * 2 + "".join(chr(63 + ((n >> s) & 63)) for s in (30, 24, 18, 12, 6, 0))
    return ":" + head + body


def excise(n, u, v, deleted, added):
    """Delete the vertices in `deleted` (with their edges), add the edges in `added`
    (old labels), and relabel the remaining vertices in increasing order."""
    dead = np.zeros(n, dtype=bool)
    dead[np.array(deleted, dtype=np.int64)] = True
    assert int(dead.sum()) == len(deleted)
    keep = ~(dead[u] | dead[v])
    a = np.array(added, dtype=np.int64).reshape(-1, 2)
    assert not dead[a].any()
    u2 = np.concatenate((u[keep], a[:, 0]))
    v2 = np.concatenate((v[keep], a[:, 1]))
    new = np.cumsum(~dead) - 1
    return n - len(deleted), new[u2], new[v2]


BASE = '"""H_1(13) (13-regular, girth 12, 729066 vertices).\n\nHashimoto 2026 (doi:10.5281/zenodo.24858352). The code is that of the generators\ncage-7-11-upper-31456 and cage-10-10-upper-132858 (by ramuza0113-sketch), with\nmore field orders and the base graphs and splices as functions.\n"""\nimport itertools\nimport sys\nfrom collections import deque\n\ndef field_tables(order):\n    prime, degree, low_terms = {\n        5: (5, 1, 0), 7: (7, 1, 0), 8: (2, 3, 3), 9: (3, 2, 1),\n        11: (11, 1, 0), 13: (13, 1, 0), 16: (2, 4, 3), 17: (17, 1, 0), 19: (19, 1, 0)\n    }[order]\n    digits = [[(x // prime**i) % prime for i in range(degree)] for x in range(order)]\n    def encode(coefficients):\n        return sum((c % prime) * prime**i for i, c in enumerate(coefficients))\n    def multiply(left, right):\n        coefficients = [0] * (2 * degree - 1)\n        for i, x in enumerate(digits[left]):\n            for j, y in enumerate(digits[right]):\n                coefficients[i+j] += x*y\n        for i in range(len(coefficients)-1, degree-1, -1):\n            for j, c in enumerate(digits[low_terms]):\n                coefficients[i-degree+j] -= coefficients[i]*c\n        return encode(coefficients[:degree])\n    add = [[encode([u+v for u,v in zip(x,y)]) for y in digits] for x in digits]\n    mul = [[multiply(x,y) for y in range(order)] for x in range(order)]\n    negative = [row.index(0) for row in add]\n    inverse = [0] + [row.index(1) for row in mul[1:]]\n    return add, mul, negative, inverse\n\ndef build_hexagon(order):\n    add, mul, negative, inverse = field_tables(order)\n    def normalize(vector):\n        scale = mul[inverse[next(x for x in vector if x)]]\n        return tuple(scale[x] for x in vector)\n    def add_multiple(left, scalar, right):\n        scale = mul[scalar]\n        return tuple(add[x][scale[y]] for x,y in zip(left,right))\n    def dot(u, v):\n        s = 0\n        for x, y in zip(u, v):\n            s = add[s][mul[x][y]]\n        return s\n    def is_null(point):\n        a,b,c,d,e,f,g = point\n        return add[add[mul[a][a]][mul[b][e]]][add[mul[c][f]][mul[d][g]]] == 0\n    points = [\n        (0,)*pv + (1,) + tl\n        for pv in range(7)\n        for tl in itertools.product(range(order), repeat=6-pv)\n        if is_null((0,)*pv + (1,) + tl)\n    ]\n    point_id = {p: i for i, p in enumerate(points)}\n    def directions(point):\n        a,b,c,d,e,f,g = point\n        A,B,C,D,E,F,G = [negative[x] for x in point]\n        rows = [\n            [a,0,0,0,b,c,d], [B,a,0,0,0,g,F], [C,0,a,0,G,0,e],\n            [D,0,0,a,f,E,0], [e,0,D,c,A,0,0], [f,d,0,B,0,A,0],\n            [g,C,b,0,0,0,A], [a,e,f,g,0,0,0],\n            [int(j == point.index(1)) for j in range(7)]\n        ]\n        pivots = []\n        for j in range(7):\n            h = len(pivots)\n            source = next((k for k in range(h,len(rows)) if rows[k][j]), None)\n            if source is None: continue\n            rows[h], rows[source] = rows[source], rows[h]\n            scale = mul[inverse[rows[h][j]]]\n            rows[h] = tuple(scale[x] for x in rows[h])\n            for k, row in enumerate(rows):\n                if k != h and row[j]:\n                    rows[k] = add_multiple(row, negative[row[j]], rows[h])\n            pivots.append(j)\n        basis = []\n        for free in range(7):\n            if free in pivots: continue\n            vector = [0]*7\n            vector[free] = 1\n            for k, col in enumerate(pivots):\n                vector[col] = negative[rows[k][free]]\n            basis.append(vector)\n        first, second = basis\n        yield second\n        for t in range(order):\n            yield add_multiple(first, t, second)\n    lines = []\n    for i, point in enumerate(points):\n        for direction in directions(point):\n            j = point_id[normalize(direction)]\n            if j < i: continue\n            line = [j]\n            for t in range(order):\n                j = point_id[normalize(add_multiple(point, t, direction))]\n                if j < i: break\n                line.append(j)\n            else:\n                lines.append(tuple(sorted(line)))\n    lines.sort()\n    pt_lines = [[] for _ in range(len(points))]\n    for lid, lpts in enumerate(lines):\n        for p in lpts:\n            pt_lines[p].append(lid)\n    return points, lines, pt_lines, dot\n\ndef find_12_cycle(adj):\n    dist = [-1] * len(adj)\n    parent = [-1] * len(adj)\n    dist[0] = 0\n    q = deque([0])\n    while q:\n        u = q.popleft()\n        du = dist[u]\n        for v in adj[u]:\n            if v == parent[u]: continue\n            if dist[v] == -1:\n                dist[v] = du + 1\n                parent[v] = u\n                q.append(v)\n            elif du + dist[v] + 1 == 12:\n                pu, pv = [], []\n                c = u\n                while c != -1: pu.append(c); c = parent[c]\n                c = v\n                while c != -1: pv.append(c); c = parent[c]\n                spv = set(pv)\n                lca = next(x for x in pu if x in spv)\n                if lca == 0:\n                    return list(reversed(pu)) + pv[:-1]\n    raise RuntimeError("No 12-cycle through 0")\n\ndef encode_sparse6_general(n, edges_by_v):\n    """Canonical sparse6 encoder supporting all n >= 2 (both < 258048 and >= 258048)."""\n    width = max(1, (n - 1).bit_length())\n    output = bytearray(b":")\n    if n < 63:\n        output.append(63 + n)\n    elif n < 258048:\n        output.append(126)\n        output.extend(63 + ((n >> shift) & 63) for shift in (12, 6, 0))\n    else:\n        output.extend((126, 126))\n        output.extend(63 + ((n >> shift) & 63) for shift in (30, 24, 18, 12, 6, 0))\n    buffer = 0\n    size = 0\n    def write(value):\n        nonlocal buffer, size\n        buffer = (buffer << (width + 1)) | value\n        size += width + 1\n        while size >= 6:\n            size -= 6\n            output.append(63 + (buffer >> size))\n            buffer &= (1 << size) - 1\n    last = 0\n    for v in range(n):\n        nbrs_lt = [u for u in edges_by_v[v] if u < v]\n        if not nbrs_lt:\n            continue\n        if v > last + 1:\n            write((1 << width) | v)\n            last = v\n        for u in nbrs_lt:\n            write(((v > last) << width) | u)\n            last = v\n    if size:\n        padding = 6 - size\n        output.append(63 + (buffer << padding) + (1 << padding) - 1)\n    output.append(10)\n    return bytes(output)\n\n\ndef incidence_graph(order):\n    """Point-line incidence graph of H(order): points 0..m-1, then lines."""\n    points, lines, pt_lines, _ = build_hexagon(order)\n    m = len(points)\n    adj = [[] for _ in range(m + len(lines))]\n    for x in range(m):\n        for l in pt_lines[x]:\n            adj[x].append(m + l)\n            adj[m + l].append(x)\n    return [sorted(r) for r in adj]\n\ndef h1_graph(order, lam):\n    """Hashimoto\'s H_1(q): remove the points and lines of the conic-cone 4-space\n    S = {e = 0, f = a} (lines meeting S, points on no other line) and of the\n    hyperplane a + c + lam f = 0 (its points, lines inside it)."""\n    points, lines, pt_lines, dot = build_hexagon(order)\n    S = {i for i, p in enumerate(points) if p[4] == 0 and p[5] == p[0]}\n    L1 = {lid for lid, lp in enumerate(lines) if any(p in S for p in lp)}\n    P1 = {x for x in range(len(points)) if all(lid in L1 for lid in pt_lines[x])}\n    u = (1, 0, 1, 0, 0, lam, 0)\n    PH = {i for i, p in enumerate(points) if dot(u, p) == 0}\n    LH = {lid for lid, lp in enumerate(lines) if all(p in PH for p in lp)}\n    sP = sorted(set(range(len(points))) - (P1 | PH))\n    sL = sorted(set(range(len(lines))) - (L1 | LH))\n    pm = {x: i for i, x in enumerate(sP)}\n    lm = {l: len(sP) + i for i, l in enumerate(sL)}\n    adj = [[] for _ in range(len(sP) + len(sL))]\n    for x in sP:\n        for l in pt_lines[x]:\n            if l in lm:\n                adj[pm[x]].append(lm[l])\n                adj[lm[l]].append(pm[x])\n    return [sorted(r) for r in adj]\n\ndef _rebuild(adj, removed, pairs):\n    keep = [w for w in range(len(adj)) if w not in removed]\n    wm = {w: i for i, w in enumerate(keep)}\n    adj2 = [set() for _ in range(len(keep))]\n    for w in keep:\n        for z in adj[w]:\n            if z in wm:\n                adj2[wm[w]].add(wm[z])\n    for a, b in pairs:\n        assert b not in adj[a]\n        adj2[wm[a]].add(wm[b])\n        adj2[wm[b]].add(wm[a])\n    return [sorted(s) for s in adj2]\n\ndef edge_bijection(adj):\n    """Girth 12 to 10, N - 2: remove adjacent v0, u0 and join the other\n    neighbours of v0 to those of u0 one to one, closing a 12-cycle into a 10-cycle."""\n    cyc = find_12_cycle(adj)\n    v0, u0, u1, v1 = cyc[0], cyc[1], cyc[2], cyc[-1]\n    A_rest = [x for x in adj[v0] if x not in (u0, v1)]\n    B_rest = [y for y in adj[u0] if y not in (v0, u1)]\n    return _rebuild(adj, (u0, v0), [(v1, u1)] + list(zip(A_rest, B_rest)))\n\ndef vertex_matching(adj):\n    """Girth 12 to 11, N - 1, even degree: remove v0 and pair its neighbours,\n    pairing its two neighbours on a 12-cycle to leave an 11-cycle."""\n    cyc = find_12_cycle(adj)\n    v0, u1, u2 = cyc[0], cyc[1], cyc[-1]\n    rest = [z for z in adj[v0] if z not in (u1, u2)]\n    assert len(rest) % 2 == 0\n    pairs = [(u1, u2)] + [(rest[2*i], rest[2*i+1]) for i in range(len(rest) // 2)]\n    return _rebuild(adj, (v0,), pairs)\n\ndef double_matching(adj):\n    """Girth 12 to 11, N - 2, odd degree: remove adjacent v0, u0 (u0 off a\n    12-cycle through v0) and pair the other neighbours of each."""\n    cyc = find_12_cycle(adj)\n    v0, u1, u2 = cyc[0], cyc[1], cyc[-1]\n    others = [z for z in adj[v0] if z not in (u1, u2)]\n    u0 = others[0]\n    A_rest = others[1:]\n    B_all = [z for z in adj[u0] if z != v0]\n    assert len(A_rest) % 2 == 0 and len(B_all) % 2 == 0\n    pairs = ([(u1, u2)] + [(A_rest[2*i], A_rest[2*i+1]) for i in range(len(A_rest) // 2)]\n             + [(B_all[2*i], B_all[2*i+1]) for i in range(len(B_all) // 2)])\n    return _rebuild(adj, (u0, v0), pairs)\n\nif __name__ == "__main__":\n    adj = h1_graph(13, 2)\n    assert len(adj) == 729066\n    assert all(len(r) == 13 for r in adj)\n    sys.stdout.buffer.write(encode_sparse6_general(len(adj), adj))\n'

DELETED = [
    592722, 222688, 328876, 434275, 340289, 663997, 216356, 389622, 601343, 138007, 277070, 601118, 47306, 418337,
    28109, 419110, 679367, 106099, 632972, 20462, 600482, 71850, 712991, 139091, 31743, 668272,
]

ADDED = [
    17340, 239276, 31795, 148718, 74604, 107925, 91180, 207958, 165306, 296658, 282082, 313246, 369532, 718210,
    439318, 669337, 447500, 481722, 516099, 701502, 524120, 600907, 558501, 635126, 366179, 541230, 414120, 581532,
    454425, 561381, 474720, 648197, 521079, 601752, 686275, 727004, 44060, 235822, 59062, 207858, 98083, 275005,
    112933, 352311, 154143, 220976, 166949, 289838, 662705, 662994, 663139, 663429, 663284, 663852, 663562, 664432,
    663700, 664142, 664287, 664577, 22713, 164928, 50581, 52686, 80711, 221121, 108735, 136904, 193097, 333357,
    249146, 277314, 401369, 590926, 439448, 690431, 451146, 541007, 491235, 718605, 503090, 552860, 602785, 640692,
    1790, 310786, 40458, 162675, 55284, 94159, 108985, 257254, 149863, 272068, 203560, 352172, 18010, 247356,
    26641, 61460, 94420, 212381, 129095, 205797, 170810, 288928, 282186, 346572, 372599, 713241, 400656, 656801,
    429468, 487256, 458281, 514036, 543010, 630179, 598606, 683720, 368948, 670238, 404929, 517109, 439522, 635806,
    447920, 724416, 482515, 592823, 525495, 702783, 17991, 355521, 54817, 295547, 99510, 197602, 117978, 215924,
    134440, 258449, 179137, 314024, 392997, 613501, 467816, 636795, 493138, 565044, 516432, 541751, 588336, 683197,
    661943, 704073, 3858, 62722, 121636, 137061, 178549, 211400, 195975, 327215, 252876, 270314, 311646, 354556,
    374955, 468949, 397516, 671543, 490391, 578825, 511993, 557224, 535623, 703750, 600306, 691092, 3920, 247911,
    52348, 175348, 102652, 360837, 126880, 318617, 199587, 296391, 223672, 272152, 23894, 214510, 38079, 254603,
    51964, 351416, 92213, 200469, 146347, 322778, 160221, 308749, 383599, 531740, 399230, 516593, 442612, 475085,
    457915, 590418, 549081, 607751, 649108, 710549, 30612, 158442, 67129, 322775, 103333, 288273, 113786, 231319,
    194946, 241616, 277976, 347993, 382142, 632974, 632970, 632980, 632971, 632975, 632973, 632978, 632976, 632981,
    632977, 632979, 17938, 96853, 44832, 304781, 123871, 279778, 148874, 227757, 175736, 200739, 252760, 331799,
    406657, 504559, 431684, 706575, 456701, 479531, 529575, 697452, 552575, 676526, 577588, 651813, 131256, 150619,
    132244, 142925, 135090, 363455, 136069, 149773, 141938, 146770, 145939, 154461, 374015, 626877, 414101, 424923,
    476992, 665851, 514031, 702860, 527033, 564071, 576917, 615984, 654178, 665955, 656407, 661331, 656696, 659014,
    663638, 677991, 670748, 673355, 675673, 705044, 23042, 64638, 99412, 250421, 106090, 175921, 141012, 285200,
    182619, 294058, 326953, 346519,
]



def main():
    raw = io.BytesIO()
    out = io.TextIOWrapper(raw, encoding="ascii", write_through=True)
    with contextlib.redirect_stdout(out):
        exec(compile(BASE, "base", "exec"), {"__name__": "__main__"})
    out.flush()
    n, u, v = decode_sparse6(raw.getvalue().decode("ascii").split("\n")[0])
    n, u, v = excise(n, u, v, DELETED, ADDED)
    print(encode_sparse6(n, u, v))


main()
