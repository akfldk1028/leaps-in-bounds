"""A 8-regular graph of girth 9 on 16023 vertices: the graph printed by the generator of the certificate cage-8-10-upper-16128, after 105 further excisions.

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


BASE = '#!/usr/bin/env python3\n"""An 8-regular graph of girth 10 on 16128 vertices: a Cayley graph of H = (C2^6 : C9) x (C7 : C4).\n\nH = (F64 : <x>) x (C7 : C4) with F64 = F2[x]/(x^6 + x^3 + 1); x has order 9 and acts on F64 by multiplication, and the\ngenerator of C4 inverts C7.  S consists of the four elements in CONNECT and their inverses.\nVertices: the elements of H.  Edges: {h, s h} for s in S.\nAutomorphisms: the maps h -> h s for s in S (right multiplication), which act transitively on the vertices.\nOutput: the sparse6 line, then these eight automorphisms as vertex permutations."""\nimport sys\n\nimport numpy as np\n\ndef encode_sparse6_edges(n, hi, lo):\n    width = max(1, (n - 1).bit_length())\n    out = bytearray(b":")\n    if n < 63:\n        out.append(63 + n)\n    elif n < 258048:\n        out.append(126)\n        out.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))\n    else:\n        out.extend((126, 126))\n        out.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))\n    buf = size = last = 0\n    top = 1 << width\n    for v, u in zip(hi.tolist(), lo.tolist()):\n        if v > last + 1:\n            buf = (buf << (width + 1)) | top | v\n            size += width + 1\n            last = v\n        buf = (buf << (width + 1)) | ((top if v > last else 0) | u)\n        size += width + 1\n        last = v\n        while size >= 6:\n            size -= 6\n            out.append(63 + (buf >> size))\n            buf &= (1 << size) - 1\n    if size:\n        pad = 6 - size\n        out.append(63 + (buf << pad) + (1 << pad) - 1)\n    out.append(10)\n    return bytes(out)\n\n\n# H = (F64 : C9) x (C7 : C4).  F64 = F2[x]/(x^6 + x^3 + 1), where x has order 9.  An element (v, m, i, e), with v in F64\n# (six bits), m mod 9, i mod 7 and e mod 4, is number v + 64 (m + 9 (i + 7 e)).  The product is\n# (v, m, i, e) (w, n, j, f) = (v + x^m w, m + n, i + (-1)^e j, e + f).\nN = 64 * 9 * 7 * 4\nCONNECT = ((15, 6, 0, 1), (14, 5, 1, 1), (43, 1, 2, 1), (58, 7, 4, 1))      # the connection set is these and their inverses\n\nXPOW = np.zeros((9, 64), dtype=np.int64)          # XPOW[m, v] = x^m v\nXPOW[0] = np.arange(64)\nfor m in range(1, 9):\n    XPOW[m] = XPOW[m - 1] << 1\n    XPOW[m] ^= (XPOW[m] >> 6) * 0b1001001\n\n\ndef times(g, h):\n    """Product in H; g and h are (v, m, i, e), integers or arrays."""\n    return (g[0] ^ XPOW[g[1], h[0]], (g[1] + h[1]) % 9, (g[2] + (1 - 2 * (g[3] % 2)) * h[2]) % 7, (g[3] + h[3]) % 4)\n\n\ndef number(h):\n    return h[0] + 64 * (h[1] + 9 * (h[2] + 7 * h[3]))\n\n\ndef inverse(g):\n    v, m, i, e = g\n    return (int(XPOW[-m % 9, v]), -m % 9, (2 * (e % 2) - 1) * i % 7, -e % 4)\n\n\ndef cayley_graph():\n    """elements (arrays v, m, i, e in the order of their numbers), the connection set, and table[k, h] = number of s_k h."""\n    index = np.arange(N)\n    elements = (index % 64, index // 64 % 9, index // 576 % 7, index // 4032)\n    connect = list(CONNECT) + [inverse(s) for s in CONNECT]\n    assert all(number(times(s, inverse(s))) == 0 for s in connect) and len(set(connect)) == 8\n    table = np.array([number(times(s, elements)) for s in connect])\n    return elements, connect, table\n\n\ndef main():\n    elements, connect, table = cayley_graph()\n    u = np.tile(np.arange(N, dtype=np.int64), 8)\n    v = table.ravel()\n    assert np.all(u != v), "loop"\n    code = np.unique(np.minimum(u, v) * N + np.maximum(u, v))\n    assert len(code) == 4 * N, "not 8-regular"\n    lo, hi = code // N, code % N\n    order = np.lexsort((lo, hi))\n    out = sys.stdout.buffer\n    out.write(encode_sparse6_edges(N, hi[order], lo[order]))\n    for s in connect:                              # right multiplication h -> h s\n        image = number(times(elements, s))\n        assert len(np.unique(image)) == N\n        out.write(" ".join(map(str, image.tolist())).encode() + b"\\n")\n    out.flush()\n\n\nif __name__ == "__main__":\n    main()\n'

DELETED = [
    1626, 14786, 4217, 12320, 5621, 3396, 13114, 8476, 73, 4666, 8738, 6769, 11371, 14209,
    9051, 7049, 3540, 13893, 5286, 2460, 9402, 10568, 10154, 9298, 1167, 13947, 13073, 826,
    11892, 10370, 63, 11372, 5735, 6475, 4099, 3970, 1369, 2023, 6785, 12580, 12800, 10291,
    10894, 3424, 2124, 12157, 11593, 6091, 9505, 13190, 6657, 10314, 727, 5968, 1903, 8539,
    11280, 11050, 14742, 3429, 9070, 11852, 7893, 9813, 6216, 2991, 16091, 15048, 5033, 176,
    11717, 10122, 659, 2064, 10986, 3312, 2507, 9450, 3061, 6359, 8919, 6775, 4294, 4670,
    5076, 13510, 15483, 9795, 8168, 13089, 14035, 2343, 8969, 12803, 4319, 6874, 11083, 2813,
    11776, 936, 12735, 1310, 1325, 11047, 6914,
]

ADDED = [
    4575, 13266, 5528, 7198, 7714, 15725, 12540, 15098, 286, 10459, 1949, 11312, 2439, 3375,
    8635, 9825, 326, 988, 1225, 9097, 2572, 10406, 8577, 9424, 11, 10721, 1100, 9146,
    1442, 9377, 2418, 8469, 335, 11711, 1724, 9509, 2927, 3527, 8520, 11172, 5547, 13393,
    6044, 15651, 6371, 14066, 7931, 14899, 160, 9004, 1046, 10304, 2000, 8172, 3674, 11550,
    4042, 12857, 4676, 12328, 5567, 14717, 6858, 13715, 4487, 14615, 5002, 13265, 5369, 13049,
    6890, 12400, 300, 1856, 1132, 8416, 3678, 8726, 10256, 11930, 4378, 4640, 5993, 16025,
    7749, 14358, 12485, 12838, 556, 10541, 1743, 9984, 2382, 11392, 3213, 8356, 5188, 15814,
    5848, 14900, 6656, 13953, 8013, 13457, 872, 10425, 2502, 11051, 3054, 9207, 3945, 11861,
    4157, 4952, 6294, 15767, 7538, 14090, 12226, 13149, 1520, 11562, 2169, 3735, 2385, 10617,
    9735, 10250, 5097, 15210, 5597, 13590, 5891, 13883, 7487, 12931, 1129, 11543, 2786, 11298,
    3324, 8871, 3617, 10649, 34, 8238, 1401, 3173, 3795, 11453, 9751, 11927, 4093, 15103,
    6312, 6841, 7123, 12362, 14154, 14788, 4140, 13264, 5440, 7262, 7916, 12310, 15514, 16032,
    4371, 12216, 6200, 13838, 6825, 14954, 7093, 15291, 5065, 12884, 6860, 15990, 6920, 7780,
    14552, 15073, 4088, 15455, 5426, 7871, 7219, 13786, 12239, 15942, 4149, 15824, 5647, 12626,
    7345, 15168, 7825, 13391, 1090, 10646, 2771, 3264, 3604, 11324, 8836, 11528, 175, 2028,
    1033, 8989, 3652, 8143, 10366, 11563, 4576, 5840, 4886, 14144, 7514, 15966, 12588, 12844,
    5159, 14218, 5207, 12845, 6059, 13343, 7416, 15223, 4219, 7472, 5985, 14237, 6619, 12574,
    14727, 15087, 4471, 12981, 4946, 5276, 6787, 12342, 13770, 14548, 5244, 15857, 5857, 8017,
    6695, 13486, 14010, 14906, 454, 11831, 1277, 11316, 3053, 9605, 3651, 8108, 287, 11197,
    2080, 8078, 2713, 10325, 2960, 10819, 297, 8532, 907, 9063, 1172, 10892, 2559, 9389,
    4957, 14320, 5447, 13467, 5807, 12833, 7326, 15099, 4313, 12249, 5294, 15394, 6917, 16029,
    8011, 13598, 4741, 6967, 6452, 14893, 7852, 15750, 13117, 15491, 55, 3285, 1849, 10054,
    2475, 8424, 10606, 11497, 303, 8181, 798, 2675, 1706, 10417, 8819, 9635, 462, 8507,
    811, 8753, 1786, 11889, 3983, 10099, 4644, 7086, 6431, 7884, 12992, 16068, 14674, 15204,
    4107, 6528, 5896, 14200, 7414, 14705, 12509, 15031, 5515, 15649, 6028, 14881, 6370, 14074,
    7922, 13397, 4921, 6570, 7096, 15072, 7987, 14424, 13187, 15927, 421, 9739, 923, 1240,
    2791, 8917, 8294, 10524, 4912, 13127, 5561, 13642, 5777, 7127, 14009, 15530, 1055, 2905,
    2848, 11965, 3728, 8846, 10517, 11011, 4229, 15042, 5605, 13408, 7389, 15596, 8042, 12448,
    277, 8274, 615, 2143, 3833, 9138, 9899, 11649, 503, 2347, 2297, 8296, 3157, 10478,
    9926, 11369, 4699, 14748, 6504, 13084, 7113, 15615, 7988, 15267, 4532, 14118, 4805, 12518,
    5769, 12766, 8050, 15899, 954, 8766, 2723, 11787, 3359, 3641, 10381, 11471, 4615, 15377,
    6901, 7740, 7379, 15618, 12957, 14756, 4146, 12375, 4797, 13789, 5592, 6358, 12866, 14730,
    5731, 14795, 5791, 6649, 7994, 13903, 13389, 15806, 5452, 16084, 6088, 14582, 6372, 14241,
    7689, 13720, 219, 11258, 1915, 10323, 2388, 3271, 8546, 10422, 5542, 6376, 6078, 13437,
    7905, 14855, 14051, 15669, 4097, 14101, 4966, 15804, 6297, 7532, 12275, 13182, 5144, 6071,
    5216, 15225, 7363, 14259, 12842, 13368, 587, 3438, 1222, 2079, 8864, 9405, 10241, 11245,
    4782, 13165, 6539, 14816, 7174, 8031, 15357, 15617, 595, 3893, 2424, 12091, 3049, 11178,
    9016, 10638, 5685, 8007, 6524, 14161, 13540, 15773, 14402, 6163, 919, 1410, 1757, 11030,
    3274, 9469, 8818, 10264, 1614, 9528, 2154, 11731, 2491, 4024, 10153, 10421, 120, 10082,
    897, 8200, 2245, 3476, 9136, 11715, 4553, 5069, 5378, 14696, 6390, 13353, 12423, 13086,
    5017, 15081, 5666, 14113, 5911, 12706, 7271, 13820, 5083, 7796, 6888, 15075, 6921, 15999,
    12892, 14556, 4454, 7958, 6280, 4749, 12463, 14070, 12700, 15867, 4862, 7883, 6477, 15007,
    6991, 15865, 13178, 14947, 5388, 14177, 6024, 14518, 6884, 7625, 13656, 16020, 5385, 6786,
    5901, 13255, 7798, 13918, 14761, 16104, 4110, 15120, 5781, 14873, 6851, 7229, 12447, 14240,
    4196, 12406, 5513, 15000, 7944, 13332, 16097, 7308, 5732, 6271, 6536, 14215, 7525, 14479,
    13615, 15868, 166, 8521, 10226, 3422, 10740, 11013, 1947, 2598, 4582, 12148, 4830, 6182,
    7963, 15666, 12997, 13961, 564, 2407, 1791, 11404, 3214, 8321, 10550, 10038, 449, 2731,
    1106, 8661, 1394, 9575, 8185, 10527, 293, 8734, 1134, 1872, 3710, 10257, 8434, 11966,
    1019, 10175, 1770, 8285, 3523, 9155, 11817, 150, 359, 8306, 1311, 9643, 3001, 3477,
    11393, 12050, 1427, 1920, 2836, 9302, 3778, 11524, 9980, 10760, 4799, 14804, 6569, 7179,
    8020, 15335, 13132, 15661, 4316, 13426, 4968, 13096, 5221, 14960, 6529, 12554, 172, 8965,
    1056, 3650, 11549, 8170, 2016, 10341, 3430, 11439, 9014, 10811, 11676, 648, 2326, 3725,
    4485, 6196, 6711, 7020, 12285, 15494, 14061, 14659, 4089, 12170, 4881, 6231, 8048, 13113,
    14058, 15687, 487, 813, 1740, 8459, 8724, 11881, 10111, 3988, 466, 1370, 2694, 8179,
    8656, 1140, 9557, 10507, 1914, 10658, 2541, 10975, 8472, 82, 10142, 3388, 5536, 6416,
    14653, 6169, 7775, 13781, 14275, 15566, 6053, 7448, 13926, 12124, 14549, 6555, 15371, 4391,
    5105, 5755, 13262, 12751, 7347, 14187, 6001, 15162, 5042, 6000, 7626, 16092, 12965, 14273,
    4136, 12136, 338, 3895, 8373, 9162, 9940, 2179, 11766, 668, 7984, 5209, 15972, 13506,
    7482, 12222, 15322, 4247, 4280, 7962, 7463, 13525, 15985, 5219, 15348, 12163, 7741, 14572,
    16069, 5485, 6342, 14263, 6083, 13748, 2011, 10119, 2864, 1377, 10479, 9629, 3643, 11998,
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
