"""An 11-regular graph of girth 11 on 313848 vertices: the 11-regular bipartite graph H_1(11) of girth 12 on 313874 vertices (the output of the generator of the certificate cage-11-12-upper-313874), after 13 excisions, each deleting the two ends of an edge and joining the 20 neighbours left with one edge missing in pairs.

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


BASE = '"""H_1(11) (11-regular, girth 12, 313874 vertices).\n\nHashimoto 2026 (doi:10.5281/zenodo.24858352). The code is that of the generators\ncage-7-11-upper-31456 and cage-10-10-upper-132858 (by ramuza0113-sketch), with\nmore field orders and the base graphs and splices as functions.\n"""\nimport itertools\nimport sys\nfrom collections import deque\n\ndef field_tables(order):\n    prime, degree, low_terms = {\n        5: (5, 1, 0), 7: (7, 1, 0), 8: (2, 3, 3), 9: (3, 2, 1),\n        11: (11, 1, 0), 13: (13, 1, 0), 16: (2, 4, 3), 17: (17, 1, 0), 19: (19, 1, 0)\n    }[order]\n    digits = [[(x // prime**i) % prime for i in range(degree)] for x in range(order)]\n    def encode(coefficients):\n        return sum((c % prime) * prime**i for i, c in enumerate(coefficients))\n    def multiply(left, right):\n        coefficients = [0] * (2 * degree - 1)\n        for i, x in enumerate(digits[left]):\n            for j, y in enumerate(digits[right]):\n                coefficients[i+j] += x*y\n        for i in range(len(coefficients)-1, degree-1, -1):\n            for j, c in enumerate(digits[low_terms]):\n                coefficients[i-degree+j] -= coefficients[i]*c\n        return encode(coefficients[:degree])\n    add = [[encode([u+v for u,v in zip(x,y)]) for y in digits] for x in digits]\n    mul = [[multiply(x,y) for y in range(order)] for x in range(order)]\n    negative = [row.index(0) for row in add]\n    inverse = [0] + [row.index(1) for row in mul[1:]]\n    return add, mul, negative, inverse\n\ndef build_hexagon(order):\n    add, mul, negative, inverse = field_tables(order)\n    def normalize(vector):\n        scale = mul[inverse[next(x for x in vector if x)]]\n        return tuple(scale[x] for x in vector)\n    def add_multiple(left, scalar, right):\n        scale = mul[scalar]\n        return tuple(add[x][scale[y]] for x,y in zip(left,right))\n    def dot(u, v):\n        s = 0\n        for x, y in zip(u, v):\n            s = add[s][mul[x][y]]\n        return s\n    def is_null(point):\n        a,b,c,d,e,f,g = point\n        return add[add[mul[a][a]][mul[b][e]]][add[mul[c][f]][mul[d][g]]] == 0\n    points = [\n        (0,)*pv + (1,) + tl\n        for pv in range(7)\n        for tl in itertools.product(range(order), repeat=6-pv)\n        if is_null((0,)*pv + (1,) + tl)\n    ]\n    point_id = {p: i for i, p in enumerate(points)}\n    def directions(point):\n        a,b,c,d,e,f,g = point\n        A,B,C,D,E,F,G = [negative[x] for x in point]\n        rows = [\n            [a,0,0,0,b,c,d], [B,a,0,0,0,g,F], [C,0,a,0,G,0,e],\n            [D,0,0,a,f,E,0], [e,0,D,c,A,0,0], [f,d,0,B,0,A,0],\n            [g,C,b,0,0,0,A], [a,e,f,g,0,0,0],\n            [int(j == point.index(1)) for j in range(7)]\n        ]\n        pivots = []\n        for j in range(7):\n            h = len(pivots)\n            source = next((k for k in range(h,len(rows)) if rows[k][j]), None)\n            if source is None: continue\n            rows[h], rows[source] = rows[source], rows[h]\n            scale = mul[inverse[rows[h][j]]]\n            rows[h] = tuple(scale[x] for x in rows[h])\n            for k, row in enumerate(rows):\n                if k != h and row[j]:\n                    rows[k] = add_multiple(row, negative[row[j]], rows[h])\n            pivots.append(j)\n        basis = []\n        for free in range(7):\n            if free in pivots: continue\n            vector = [0]*7\n            vector[free] = 1\n            for k, col in enumerate(pivots):\n                vector[col] = negative[rows[k][free]]\n            basis.append(vector)\n        first, second = basis\n        yield second\n        for t in range(order):\n            yield add_multiple(first, t, second)\n    lines = []\n    for i, point in enumerate(points):\n        for direction in directions(point):\n            j = point_id[normalize(direction)]\n            if j < i: continue\n            line = [j]\n            for t in range(order):\n                j = point_id[normalize(add_multiple(point, t, direction))]\n                if j < i: break\n                line.append(j)\n            else:\n                lines.append(tuple(sorted(line)))\n    lines.sort()\n    pt_lines = [[] for _ in range(len(points))]\n    for lid, lpts in enumerate(lines):\n        for p in lpts:\n            pt_lines[p].append(lid)\n    return points, lines, pt_lines, dot\n\ndef find_12_cycle(adj):\n    dist = [-1] * len(adj)\n    parent = [-1] * len(adj)\n    dist[0] = 0\n    q = deque([0])\n    while q:\n        u = q.popleft()\n        du = dist[u]\n        for v in adj[u]:\n            if v == parent[u]: continue\n            if dist[v] == -1:\n                dist[v] = du + 1\n                parent[v] = u\n                q.append(v)\n            elif du + dist[v] + 1 == 12:\n                pu, pv = [], []\n                c = u\n                while c != -1: pu.append(c); c = parent[c]\n                c = v\n                while c != -1: pv.append(c); c = parent[c]\n                spv = set(pv)\n                lca = next(x for x in pu if x in spv)\n                if lca == 0:\n                    return list(reversed(pu)) + pv[:-1]\n    raise RuntimeError("No 12-cycle through 0")\n\ndef encode_sparse6_general(n, edges_by_v):\n    """Canonical sparse6 encoder supporting all n >= 2 (both < 258048 and >= 258048)."""\n    width = max(1, (n - 1).bit_length())\n    output = bytearray(b":")\n    if n < 63:\n        output.append(63 + n)\n    elif n < 258048:\n        output.append(126)\n        output.extend(63 + ((n >> shift) & 63) for shift in (12, 6, 0))\n    else:\n        output.extend((126, 126))\n        output.extend(63 + ((n >> shift) & 63) for shift in (30, 24, 18, 12, 6, 0))\n    buffer = 0\n    size = 0\n    def write(value):\n        nonlocal buffer, size\n        buffer = (buffer << (width + 1)) | value\n        size += width + 1\n        while size >= 6:\n            size -= 6\n            output.append(63 + (buffer >> size))\n            buffer &= (1 << size) - 1\n    last = 0\n    for v in range(n):\n        nbrs_lt = [u for u in edges_by_v[v] if u < v]\n        if not nbrs_lt:\n            continue\n        if v > last + 1:\n            write((1 << width) | v)\n            last = v\n        for u in nbrs_lt:\n            write(((v > last) << width) | u)\n            last = v\n    if size:\n        padding = 6 - size\n        output.append(63 + (buffer << padding) + (1 << padding) - 1)\n    output.append(10)\n    return bytes(output)\n\n\ndef incidence_graph(order):\n    """Point-line incidence graph of H(order): points 0..m-1, then lines."""\n    points, lines, pt_lines, _ = build_hexagon(order)\n    m = len(points)\n    adj = [[] for _ in range(m + len(lines))]\n    for x in range(m):\n        for l in pt_lines[x]:\n            adj[x].append(m + l)\n            adj[m + l].append(x)\n    return [sorted(r) for r in adj]\n\ndef h1_graph(order, lam):\n    """Hashimoto\'s H_1(q): remove the points and lines of the conic-cone 4-space\n    S = {e = 0, f = a} (lines meeting S, points on no other line) and of the\n    hyperplane a + c + lam f = 0 (its points, lines inside it)."""\n    points, lines, pt_lines, dot = build_hexagon(order)\n    S = {i for i, p in enumerate(points) if p[4] == 0 and p[5] == p[0]}\n    L1 = {lid for lid, lp in enumerate(lines) if any(p in S for p in lp)}\n    P1 = {x for x in range(len(points)) if all(lid in L1 for lid in pt_lines[x])}\n    u = (1, 0, 1, 0, 0, lam, 0)\n    PH = {i for i, p in enumerate(points) if dot(u, p) == 0}\n    LH = {lid for lid, lp in enumerate(lines) if all(p in PH for p in lp)}\n    sP = sorted(set(range(len(points))) - (P1 | PH))\n    sL = sorted(set(range(len(lines))) - (L1 | LH))\n    pm = {x: i for i, x in enumerate(sP)}\n    lm = {l: len(sP) + i for i, l in enumerate(sL)}\n    adj = [[] for _ in range(len(sP) + len(sL))]\n    for x in sP:\n        for l in pt_lines[x]:\n            if l in lm:\n                adj[pm[x]].append(lm[l])\n                adj[lm[l]].append(pm[x])\n    return [sorted(r) for r in adj]\n\ndef _rebuild(adj, removed, pairs):\n    keep = [w for w in range(len(adj)) if w not in removed]\n    wm = {w: i for i, w in enumerate(keep)}\n    adj2 = [set() for _ in range(len(keep))]\n    for w in keep:\n        for z in adj[w]:\n            if z in wm:\n                adj2[wm[w]].add(wm[z])\n    for a, b in pairs:\n        assert b not in adj[a]\n        adj2[wm[a]].add(wm[b])\n        adj2[wm[b]].add(wm[a])\n    return [sorted(s) for s in adj2]\n\ndef edge_bijection(adj):\n    """Girth 12 to 10, N - 2: remove adjacent v0, u0 and join the other\n    neighbours of v0 to those of u0 one to one, closing a 12-cycle into a 10-cycle."""\n    cyc = find_12_cycle(adj)\n    v0, u0, u1, v1 = cyc[0], cyc[1], cyc[2], cyc[-1]\n    A_rest = [x for x in adj[v0] if x not in (u0, v1)]\n    B_rest = [y for y in adj[u0] if y not in (v0, u1)]\n    return _rebuild(adj, (u0, v0), [(v1, u1)] + list(zip(A_rest, B_rest)))\n\ndef vertex_matching(adj):\n    """Girth 12 to 11, N - 1, even degree: remove v0 and pair its neighbours,\n    pairing its two neighbours on a 12-cycle to leave an 11-cycle."""\n    cyc = find_12_cycle(adj)\n    v0, u1, u2 = cyc[0], cyc[1], cyc[-1]\n    rest = [z for z in adj[v0] if z not in (u1, u2)]\n    assert len(rest) % 2 == 0\n    pairs = [(u1, u2)] + [(rest[2*i], rest[2*i+1]) for i in range(len(rest) // 2)]\n    return _rebuild(adj, (v0,), pairs)\n\ndef double_matching(adj):\n    """Girth 12 to 11, N - 2, odd degree: remove adjacent v0, u0 (u0 off a\n    12-cycle through v0) and pair the other neighbours of each."""\n    cyc = find_12_cycle(adj)\n    v0, u1, u2 = cyc[0], cyc[1], cyc[-1]\n    others = [z for z in adj[v0] if z not in (u1, u2)]\n    u0 = others[0]\n    A_rest = others[1:]\n    B_all = [z for z in adj[u0] if z != v0]\n    assert len(A_rest) % 2 == 0 and len(B_all) % 2 == 0\n    pairs = ([(u1, u2)] + [(A_rest[2*i], A_rest[2*i+1]) for i in range(len(A_rest) // 2)]\n             + [(B_all[2*i], B_all[2*i+1]) for i in range(len(B_all) // 2)])\n    return _rebuild(adj, (u0, v0), pairs)\n\nif __name__ == "__main__":\n    adj = h1_graph(11, 1)\n    assert len(adj) == 313874\n    assert all(len(r) == 11 for r in adj)\n    sys.stdout.buffer.write(encode_sparse6_general(len(adj), adj))\n'

DELETED = [
    132892, 249872, 146290, 259547, 77361, 158019, 29877, 265292, 277065, 147600, 66739, 252245, 273621, 61839,
    36351, 215317, 43980, 240580, 172710, 15337, 231884, 139895, 67728, 307052, 39859, 236712,
]

ADDED = [
    157940, 298604, 175248, 283639, 192762, 313138, 208838, 229448, 213148, 245642, 15627, 70496, 36243, 104858,
    43661, 63079, 91012, 125475, 98640, 150678, 258800, 259779, 258861, 259254, 259022, 259840, 259083, 259718,
    259307, 259486, 9070, 26343, 42107, 106869, 57981, 121554, 72656, 137318, 88430, 104204, 178713, 240919,
    186408, 269267, 207169, 261576, 213542, 306826, 234437, 275683, 90, 95223, 15428, 30909, 61870, 146013,
    79743, 110704, 126185, 141657, 166443, 247901, 182650, 302992, 185367, 281212, 215969, 231875, 249410, 295889,
    9603, 13740, 47322, 117204, 63463, 83722, 99855, 137577, 120242, 147700, 10683, 30841, 14709, 101476,
    48071, 121530, 68114, 138755, 85340, 105503, 276855, 277855, 276905, 277905, 277115, 277485, 277280, 277644,
    277325, 277695, 162306, 220047, 174529, 306465, 185012, 262655, 208465, 296543, 241996, 287397, 8407, 109584,
    22711, 52457, 36995, 81021, 95302, 144928, 123966, 138248, 22963, 140677, 36655, 114402, 49248, 88117,
    75523, 128194, 101919, 144395, 167006, 213234, 175728, 205975, 235013, 251954, 243484, 305824, 282200, 289451,
    160337, 269480, 177366, 252058, 194896, 285797, 197891, 302644, 231631, 249058, 5133, 115929, 20113, 146712,
    51298, 134119, 69593, 117773, 84640, 100887, 157662, 177150, 194507, 304255, 199632, 262911, 216876, 257698,
    281394, 297414, 7447, 60989, 24375, 28169, 78009, 114729, 81909, 147404, 118529, 134447, 1343, 86860,
    30585, 116265, 44629, 72817, 58773, 131245, 102213, 145799, 163140, 196112, 204982, 297588, 215073, 257433,
    224063, 301541, 247462, 266424, 6648, 72579, 17356, 153743, 28132, 129015, 61800, 94250, 83474, 105025,
    169004, 258870, 176700, 203588, 184254, 266481, 239496, 293562, 287174, 313552, 166343, 195941, 181358, 225400,
    211919, 296021, 239994, 254572, 283865, 269167, 66274, 72941, 67598, 74265, 69058, 71607, 70282, 75600,
    76821, 155872, 167931, 293622, 173365, 304216, 208925, 231537, 214189, 190604, 255113, 277607, 7092, 130645,
    18399, 154182, 28474, 140930, 63245, 74627, 84702, 96086,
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
