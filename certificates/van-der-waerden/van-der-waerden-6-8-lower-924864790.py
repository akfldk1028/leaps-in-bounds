"""Print a 6-coloring of 924864789 consecutive integers with no monochromatic
arithmetic progression of length 8, so W(6, 8) >= 924864790.

Four colors (Xu's product with a zipped block): x in 0 .. 1642 L - 1 gets
a + 2 b, where a is (x mod 2) xor (1 if x mod 821 is a nonzero square mod 821,
else 0), a 2-coloring of the residues mod 1642 = 2 * 821 with no 8-term
progression of one color, and b is the color of floor(x / 1642) in BASE, the
2-coloring of L = 11495 integers of van-der-waerden-2-8-lower-11496.
Five colors (Blankenship, Cummings and Taranchuk's product with the prime 7):
7 x + j gets PAL5[j][c], where c is the color of x and PAL5[j] lists four of
the five colors; every color is left out of some class j mod 7. LEFT5 and
RIGHT5 are spare integers before and after these.
Six colors (the same product again): 7 y + i gets PAL6[i][c], where c is the
color of y in the 5-coloring with its spare integers and PAL6[i] lists five of
the six colors. LEFT6 and RIGHT6 are spare integers before and after these.
Each spare integer takes a color that its column mod 80458 doesn't have, and
no 8-term progression mod 80458 through its residue lies in the residues where
that color occurs. The palettes and their orders were chosen by a random
search for the most spare integers.
"""
import sys

K, P, L = 8, 821, 11495
PAL5 = [[1, 0, 3, 4], [0, 1, 3, 2], [0, 3, 4, 2], [1, 2, 4, 0], [2, 4, 3, 1], [0, 3, 2, 1], [4, 1, 3, 0]]
LEFT5, RIGHT5 = [4, 2], [2, 4, 1, 3, 0, 4, 2, 2, 4]
PAL6 = [[5, 4, 2, 1, 0], [0, 5, 1, 4, 2], [2, 5, 4, 3, 0], [0, 5, 3, 4, 1], [5, 3, 1, 4, 2], [4, 3, 0, 1, 2], [0, 1, 3, 2, 5]]
LEFT6, RIGHT6 = [], [3, 3]
BASE = """
65ea3144d7def8a93be36a652708504e96476487f451e1fad5b7990def88ec715fa5eca3f4ec08b263adef9f34cf66053abe
16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b8213d98495281e1d7407b64765a37d7bc6d66a4e08dab82105375
cea160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89c7502d09ae0589fba6ce29083065984cf
d62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef
7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787eb56de6437be23b1c57e97b28fd3b022c98eb7be7cd
33d9814eaf85b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee084f661254a07875d01ed91d968df5ef1b59a93823
6ae08414dd73a858342b9d7650420ead88392b35b1ef5f62d37136f0175c3c0a5490cde420ee271d40b426b81627ee9b38a4
20c1966133f58a83d23b43eae503379967cfbdae326881b97e29bd2fd471b88fbd84cf6d5afc3c517f0937134b9050872532
b63ee4a8fbdf591462bd365ea3144d7def8a93be36a652708504e96476487f451e1fad5b7990def88ec715fa5eca3f4ec08b
263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b8213d98495281e1d7407b64765a37d7b
c6d66a4e08dab82105375cea160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89c7502d09ae05
89fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2
e41421c94cad8fb92a3ef7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787eb56de6437be23b1c57e97
b28fd3b022c98eb7be7cd33d9814eaf85b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee084f661254a07875d01ed
91d968df5ef1b59a938236ae08414dd73a859342b9d7650420ead88392b35b1ef5f62d37136f0175c3c0a5490cde420ee271
d40b426b81627ee9b38a420c1966133f58a83d23b43eae503379967cfbdae326881b97e29bd2fd471b88fbd84cf6d5afc3c5
17f0937134b9050872532b63ee4a8fbdf591462bd365ea3144d7def8a93be36a652708504e96476487f451e1fad5b7990def
88ec715fa5eca3f4ec08b263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b8213d984952
81e1d7407b64765a37d7bc6d66a4e08dab82105375cea160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243
379083b89c7502d09ae0589fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23ef613
3db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787e
b56de6437be23b1c57e97b28fd3b022c98eb7be7cd33d9814eaf85b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee
084f661254a07875d01ed91d968df5ef1b59a938236ae08414dd73a858342b9d7650420ead88392b35b1ef5f62d37136f017
5c3c0a5490cde420ee271d40b426b81627ee9b38a420c1966133f58a83d23b43eae503379967cfbdae326881b97e29bd2fd4
71b88fbd84cf6d5afc3c517f0937134b9050872532b63ee4a8fbdf591462bd365ea3144d7def8a93be36a652708504e96476
487f451e1fad5b7990def88ec715fa5eca3f4ec08b263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb2
16815c723b8213d98495281e1d7407b64765a37d7bc6d66a4e08dab82105375cea160d0ae75d941083ab620e4acd6c7bd7d8
b4dc4dbc05d70f0295243379083b89c7502d09ae0589fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e
5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef7d64518af4e
"""
digits = "".join(BASE.split())
base = format(int(digits, 16), "b").zfill(4 * len(digits))[:L]
assert len(base) == L
sq = {x * x % P for x in range(1, P)}
a = [(v & 1) ^ (1 if v % P in sq else 0) for v in range(2 * P)]


def five(four):
    return [PAL5[j][c] for c in four for j in range(7)]


def six(fives):
    return "".join(str(PAL6[i][c]) for c in fives for i in range(7))


out = sys.stdout.write
out("".join(map(str, LEFT6)) + six(LEFT5))
rows = [six(five([a[v] + 2 * b for v in range(2 * P)])) + "\n" for b in (0, 1)]
for ch in base:
    out(rows[int(ch)])
out(six(RIGHT5) + "".join(map(str, RIGHT6)) + "\n")
