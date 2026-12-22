"""Generate a graph of maximum degree 15 and diameter 6 on 1429458 vertices.

4 copies of the incidence graph of the split Cayley hexagon H(11) are joined by
perfect matchings (a compound graph H11(T4) of Gomez and Fiol: 1417248 vertices,
degree 15, diameter 6). Some edges of the matchings between points and points, and
between lines and lines, are removed, and 12210 new vertices are put on the freed
points and lines and joined to each other (the surgery of R. Rajiv,
doi:10.5281/zenodo.23052995, with other cut sets). Everything is invariant under a
cyclic group of order 37 that acts semiregularly.

Vertices: block i holds the points 2iP..(2i+1)P-1 and the lines (2i+1)P..(2i+2)P-1,
P = 177156; new vertex number 37 b + e is the image of number 37 b under the e-th
power of the group's generator.

Prints the graph in sparse6, and on a second line the generator of the group (the
images of 0, 1, ..., n-1).
"""
import sys

import numpy as np

Q, M, ORDER = 11, 4, 37
P = (Q**6 - 1) // (Q - 1)

# The generator of the group: row i is the image of the i-th unit vector.
GENERATOR = [
    [5, 5, 2, 5, 2, 5, 6],
    [10, 9, 6, 6, 3, 4, 6],
    [0, 3, 4, 6, 4, 3, 4],
    [1, 0, 6, 2, 5, 4, 7],
    [4, 9, 3, 0, 1, 10, 9],
    [6, 10, 6, 2, 5, 5, 2],
    [4, 10, 0, 5, 9, 0, 1],
]

# The tournament (point x of i -- line x' of j) and the matchings that join points of
# i to points of j and lines of i to lines of j; True: the cut set is left out.
ARCS = [(0, 3), (1, 0), (1, 2), (2, 0), (2, 3), (3, 1)]
POINT_PAIRS = {(0, 1): True, (0, 3): False, (2, 3): True}
LINE_PAIRS = {(0, 2): True, (1, 2): False, (1, 3): True}

# One row per orbit of new vertices, for its first vertex: its points in the blocks,
# its lines in the blocks, then its later neighbours among the new vertices.
ORBITS = """
2t5c 6ag 3rjw 6ag 2lct 6ag 19lm 6ag c2 mt 5l6 5y8 66i 6ez 8lk
3f5t mi 12su mi 2638 mi 35zi mi 1b0 1z3 3c9 3sm 5yx 8r9 918
16ne kn 1hyb kn k0 kn g75 kn at 2bb 3yv 5lx 5tr 76j 9d7
14qw 2u9 2jmj 2u9 33cc 2u9 6i9 2u9 2s8 3yj 4aq 6ls 77f 8y1 9b7
3pqw 87s vcr 87s 105t 87s nbb 87s mh 2xy 6yo 7oo 7yj 8ny 9bc
1c8e 4ca 2mah 4ca 2v5d 4ca pl4 4ca 2cw 2ju 491 4kt 4ws 65k 873
2jbd 3r 31e2 3r pzl 3r 3gn6 3r a4 130 1jh 20i 3di 3qg 5wb
37xq 6nr 2wan 6nr 33mt 6nr phq 6nr 1wt 2qv 5cc 5la 5m6 933 9ac
lh3 4ss 34zi 4ss 305v 4ss 3qyd 4ss cv 1hf 3ow 6qx 6tu 74p 8lo
261f 9d7 151w 9d7 hen 9d7 3ab3 9d7 1bf 1o7 4h8 6bm 6l0 8u0
tb4 14z 2puj 14z 101n 14z 3rhk 14z 1dc 3ou 3ty 51x 6r3 81e
xfd 1gn 1c6z 1gn 30g4 1gn 1gqa 1gn 5l9 69e 8un 8uy 95k 978
2qja 206 10uv 206 a2d 206 37j0 206 mf 298 46s 6ix 7hj 8yi
jo5 lf 3cjn lf 12cl lf 31y1 lf h6 om 2hh 3d4 5og 6mv 8ro
39yb 13y 2rnq 13y 37qp 13y 379p 13y 1mh 1tt 4a6 62s 7d2 84y 89d
191s nc 2ifm nc 2ob9 nc 1a9r nc 1n8 2xm 5c2 5n0 7u5 8jt 975
136j 1ff 2s1i 1ff zdl 1ff fb8 1ff 6bl 6tx 6z4 8e6 8k7 9e6
20er 1x 38sa 1x 12qo 1x 3c8d 1x 17l 1ya 290 3t1 4hc 62x 66o
24yk 18z 3cra 18z g5r 18z 195f 18z 1c1 1vb 40m 54p 55l 605 8ag
13ob qj 3cx0 qj 1fev qj 1jyg qj 2db 2gy 44d 7aw 7kx 8v2 910
2638 uh 8bu uh 1t39 uh 233h uh 28w 2fw 2lx 2r4 32r 55t 6he
2l7t 1f5 171m 1f5 22xj 1f5 akz 1f5 2vx 4lt 5vu 8fm 8p3
2cpg 26p 19yh 26p vdp 26p 2ku9 26p 10h 4e7 6dk 7qv 8ts 8we
2hz5 5 38td 5 34z4 5 dbe 5 5bq 5cj 6ns 85o 8mg 97v
1evl 1dl 15hg 1dl 1305 1dl 15zn 1dl yl 17g 1y0 250 3mk 52s 71i
wms 9v7 32ok 9v7 17sw 9v7 2d07 9v7 13h 26i 2bj 511 732 8ad 8km
2c8p 63b 1321 63b 2b25 63b o30 63b 5al 73x 7ec 7w3 7wu 8ys 93v
1dg9 2ot cke 2ot s3d 2ot 1xs 2ot 1y1 2v0 2x4 3tj 5uu 7x0 95o
1a92 aj 2brk aj 2g0r aj 12su aj t8 20s 2ng 2wy 6ce 71v
1qyg in 2cko in 2k5k in 1jw5 in xd 1ih 1k8 352 44e 535 8te
1m9d 34q 3lp0 34q 3k46 34q h8a 34q 2pr 30x 4cu 4ok 5ab 783 7n8
3c2u mt 2hng mt ik6 mt 1y2m mt 3pu 3qt 427 48n 4e0 6r3 8hv
uf1 89 2bbb 89 2pgc 89 1kjf 89 3yw 4r2 5a2 6gp 7zg 994
1uk1 5ns 2yy6 5ns 1812 5ns 2gu 5ns 2u9 3ee 4jr 4wp 53v 5yl
3lmq 8ih 1ory 8ih 1k9q 8ih 1w82 8ih 16w 4ve 5li 5sf 78v 98z 9cl
1l6l 7n2 3p2a 7n2 3giz 7n2 3rgn 7n2 11f 4tg 4ti 6tg 80f 8rn
2mmo 30m 1vt3 30m 2x1o 30m 2eih 30m 39s 3nd 4ea 5p8 667 76z
3kts 1pm uoo 1pm 2zf8 1pm wi6 1pm 36e 3rd 5g4 8zf 98g 9cj
2z8a 39c 36ay 39c 2xck 39c 1std 39c 2ux 3h5 3zh 4gq 8ij 8iv
3663 x5 2xl1 x5 5y6 x5 267l x5 1ch 1wu 311 3io 4iz 5wm 6c1
127o bxu 2v9n bxu 1l1g bxu 24kz bxu 2r3 5ko 630 7ak 7if 82t 8gb
1tbl 71d 3fqb 71d mdr 71d 2g9c 71d 25w 3a1 4k1 52y 5hx 5pz
2d9c 23k 2xdh 23k 1rtk 23k see 23k 2ef 3fk 3sd 83j 8lc
adj 7ii 21qb 7ii 13af 7ii 11e4 7ii 2ej 2n6 4wo 5a7 5rg 802 867
xvx 2us 23tf 2us 39s 2us 1878 2us 2gy 2t7 4bh 4c8 5oq 6fy 8tn
1f2g s3 16xp s3 36nx s3 149i s3 1fh 2by 2q1 5jp 6mg 9d1
198k 24 ytb 24 2y31 24 1dqr 24 1gf 1ko 5xt 67y 7jw
1lul 22d 2wkp 22d gy8 22d 1vom 22d 2l8 4om 4yr 5z0 6u4 8lr
3ivg 14x 2vmz 14x 3e4g 14x puf 14x 4fl 6n9 6nr 7rn 7y9 8hi
mv8 2rw 1mzn 2rw 2yl9 2rw 236i 2rw 28t 461 575 57l 5zf 6or 7ra
11d7 1od 2z8v 1od ca3 1od 2rx4 1od 3tk 5tz 62l 7ab 7c3 7z8
33vg 2a 10jt 2a 1o4y 2a 1bxf 2a 4dw 6b0 6su 6zv 8hg
1uu 3fq 1k1y 3fq 2d9c 3fq 3ewx 3fq 1mz 1sg 3fy 3iv 3st 4cy 73x
3jv0 13n 1zq 13n lu1 13n 36n9 13n 1wm 5ne 5x5 7rc 7sd
3mcn 30 1tol 30 2iq3 30 1et0 30 22q 2zc 4vd 59q 5dm 8aj
a0b 4h3 1exg 4h3 2xby 4h3 17ip 4h3 5sd 81q 899 89v 8bp 8i7
248v 1x3 1fc8 1x3 2lx3 1x3 3rmq 1x3 2kx 470 4bg 5at 5nz 7ib
1l1i 5n0 210y 5n0 2a2i 5n0 2xy3 5n0 2ne 2t8 323 5j7 8j4
1ksc 2vb xfr 2vb 30m0 2vb z1j 2vb 2ue 3ou 42g 43p 4ri 8sv
32wo 4nx 31rd 4nx 2bp9 4nx 9y7 4nx 3c8 3lx 4ls 4yg 5qr 6pi 807
2akf 3bw b6x 3bw 3n9f 3bw 3dse 3bw 2ea 2rs 4jg 4ui 5zl 7pw 8cy
3kl8 xh 2b5z xh 2wcs xh 3pnw xh 23a 2wb 3kh 4f6 4mz 6nw 83z
2onr 5ii m3o 5ii 2row 5ii 195l 5ii 4yp 50d 6gl 8a5 8b2 8wc
2hnh 2e9 sng 2e9 3336 2e9 2rf 2e9 32i 3ji 5fc 6ft 742 7u4 8j5
344 53a 19g7 53a 23tf 53a 3ct2 53a 4o5 56l 6mr 6zu 8ea 8ng
1322 y2 cbc y2 2v3m y2 37hy y2 28q 524 57o 75j 796 8mw
gy7 16j 3f2y 16j 3s45 16j 32d6 16j 306 351 3qz 40o
wl7 5wy xsj 5wy 3qq2 5wy jsq 5wy 31p 35t 4t7 63l 6k5 78w 98v
39s 2mj 291c 2mj 2hvz 2mj 2il3 2mj 42n 6fz 6pj 88u
3mb2 7jq 3cd2 7jq g41 7jq 2s5g 7jq 35m 3am 4y2 67u 7e3 7hv
dov d6x 2buj d6x zht d6x 32fs d6x 2eu 4cc 4x1 65d 6x9
1ed3 gm 1m06 gm zwg gm 39uk gm 3s2 3w6 5hk 5vc 6cg 77v 7qq
2ug2 h7y 39kl h7y lsk h7y 2kcq h7y 2gg 2ia 2qa 79a 8ok 916
2wzt 72m xfy 72m 1ubr 72m 1hrf 72m 2sl 44q 4qu 6oa 6oc 8pm
2s6y hv 293n hv 24d9 hv 2vu4 hv 3gd 69a 7bl 81t 8m9 98t
akq 1s9 3fsw 1s9 3ogb 1s9 189a 1s9 32k 3ny 5da 62w 6cz 7ew
qad 19v 2wyl 19v 1mj0 19v 3l7m 19v 4n2 5mt 61c 6lu 6p7 7se
3gnw 4w 1si3 4w 1e6a 4w 27my 4w 2cx 3yv 4n4 5c5 7vl 8g0 8r9
n6o 4vs m0x 4vs 2i67 4vs 2m73 4vs 5fn 6xx 8ba
3rko 3xl tc7 3xl 15dq 3xl 2ons 3xl 3je 3os 4kv 55l 5cb 7il
18p0 1w3 1wxp 1w3 1tdu 1w3 1u19 1w3 2j9 2xh 3ar 5n9 5tp 86a 8g6
nj9 4fi 23zc 4fi tqk 4fi 1hrb 4fi 37y 3d7 430 7ts
2xt5 cw 7r9 cw qec cw 2aoa cw 2ur 3fz 7bd 837 8di
3dij qk 1l6n qk 235p qk 3l0t qk 2t9 4jz 5pt 82f 8eh
3dma 297 rv5 297 2ci0 297 1byt 297 39j 3y0 7br 94a
1vy5 29w 1mzg 29w 3f18 29w 2qe3 29w 3hh 513 6ey 7f7 7mv 9cc
2y6d 1b9 3axe 1b9 ltm 1b9 3or5 1b9 2o9 3fs 51z 7t8
alh 35e urz 35e 2da3 35e z6l 35e 34d 3e5 3wx 4c8 8xr
2rv0 bzf 2h63 bzf 228i bzf 2n6z bzf 2ym 3h0 3tc 46x 5iq 7kz
2iom 4g4 3rab 4g4 2e3d 4g4 20cb 4g4 4ff 66w 6sh 75h 845 90j
2psw 629 vvj 629 21hm 629 17k0 629 4oc 6hn 6uh 7gi 8d8
rb9 2j6 1nnq 2j6 3bz3 2j6 ifn 2j6 60r 7mi 7yr 85v 8fj 8zz
31jn 39b 12io 39b 10bc 39b f6f 39b 6ol 8qd 8w0 9eh
3hr6 4zt hwf 4zt 20zv 4zt 1dcp 4zt 2wr 376 42r 7ci 8wx 993
ggj 5uh ls5 5uh 1ezk 5uh 2d1x 5uh 2p1 3m0 5xb 5zx 6aj 98h
2uqt 23t 2aq4 23t 32h 23t 5wi 23t 3nt 55f 8yc 93x
3n71 1p6 1v4p 1p6 13zk 1p6 1c7u 1p6 480 6ub 7xx 86d
2pih 8u 38xz 8u 3dla 8u 4iw 8u 3uw 5gy 72t 85w
2kx9 4hl 3fa 4hl tts 4hl 22id 4hl 33x 3zy 50y 8s4
25nc 2h7 2m73 2h7 2v6g 2h7 3dla 2h7 5c5 6wf 6xh 80x
2kiw 1kf 2ga5 1kf 1xf8 1kf 2u2b 1kf 4pb 6s0 810 8k9 8ke
cks 6r ixr 6r ofa 6r ply 6r 38h 4wr 8rn 93n
2abm bc 1e0c bc 37y6 bc 30l2 bc 7dg 8tm 91u
yyu 4c 2tri 4c 1rpd 4c 2w39 4c 42z 4io 7f7 7jl 7ul
1ryg 10w 1uck 10w 2h9b 10w p66 10w 3bi 64a 6or 6v2 6xg 713
2mi2 40f 24dm 40f b76 40f 10wu 40f 3pp 3xy 4ua 7tb 7zx
3r20 z6 1f4c z6 22ir z6 36vq z6 37n 42y 49l 4ak 5yo
32e8 2ws 2o9o 2ws 8ry 2ws 7cc 2ws 4jl 8cv 9e8
2d70 8z5 30r9 8z5 2zcv 8z5 2e32 8z5 3p8 5h0 5wx 7yn 89r 932
1brn 2wg rz0 2wg 1a3i 2wg gc6 2wg 34i 4dl 8xl 95h
348s ig 2df9 ig rmc ig i1a ig 36a 6m4 75b 77p
23sa 4cq u3i 4cq 26ek 4cq 14yz 4cq 4c6 6do 74i 7ud 82m
2ezb 2u 3bbe 2u cbc 2u 2qdn 2u 411 45q 5ef 9aa
2dui 22v 2e2j 22v 38kt 22v 3f9d 22v 4bo 6fg 72c 73y 7th 92p
3b7a 235 1jp6 235 1u19 235 1krp 235 4ur 6il 71p 99t
1hv0 3a8 iwg 3a8 19em 3a8 3d6y 3a8 3tx 44l 682 6vp 8oa
u8q ps 3lzf ps 38hh ps 29vh ps 3x7 6dm 6xs 6zs 9b7
1ksg rf s8i rf 39ff rf 103u rf 3i6 73g 7h4 9cl
100u 3zy 3gfc 3zy 2d59 3zy 238d 3zy 64w 69u 7l8 7p5 92s
167n 5i8 3mko 5i8 k5q 5i8 3mgz 5i8 5fx 5wu 6em 6fh 6v2 89v
36qy 1y3 3coi 1y3 3pqw 1y3 su2 1y3 5wu 7wt 8xx
2lu4 c7 hv0 c7 mn8 c7 pfb c7 3vm 6ad 6dy 7js
m6b 1n2 2mzv 1n2 3ljj 1n2 mzw 1n2 4pe 56d 8cg 8pc 8xy
2bvf 2l4 jfp 2l4 2fvy 2l4 3kjj 2l4 4km 4q3 7cc 7vn
jkr 524 119h 524 6un 524 den 524 4z5 56c 5pa 5re 5yk 9dz
2fga 5qt 1c20 5qt 28on 5qt 2jkr 5qt 451 7br 7d4 87m 8cg 8dq
3hnp a2x 6un a2x 2rib a2x 2nod a2x 50d 603 7df 7dy 9f3
2zcf 8mh ilh 8mh 281o 8mh 1dz8 8mh 3ul 464 4sq 5gh 5jv
1ibt 52d 2zzq 52d 1zv 52d 1duh 52d 47q 6do 6wt 71g 73q
1dn3 3s5 7kc 3s5 1tit 3s5 2wcj 3s5 5rm 6hc
1eng tl 2x0f tl 1n9f tl 1ryk tl 5sv 6hj 6jo 930
hl3 cud 1hh0 cud dii cud 3gsz cud 6j2 6yb 7dw 873
gep 4pf gqg 4pf 1elh 4pf 186q 4pf 3xm 45w 610 6bf
3g4r 32z 255p 32z 3fsw 32z 299v 32z 58y 9a4
2o6x 1rl 358e 1rl 1gnr 1rl 35p3 1rl 4m8 4wt 7gv 8q8
t7m 55s pb9 55s 1em7 55s c8u 55s 429 6m5 6z0 6zj 8g8
2ugf 1xk f6q 1xk cwy 1xk 1cig 1xk 3x8 52v 5ss 7hx 7tj 92e
2is8 5py 3at8 5py 55t 5py 32q4 5py 54e 78e 8zr
2s5z sf 36sv sf dcq sf 2ggj sf 4wa 7pv 7so 8ui
1g9x 4z 2luy 4z eo1 4z 2kz6 4z 6t0 7wt 8mv
1bjg 2fh 2np2 2fh 3dzk 2fh 130a 2fh 4d9 4mu 5ey 7gt
2mgq 6cf 17hu 6cf 29dg 6cf 1jgo 6cf 4qs 4tp 5w4 6g7 7nn 8es
bat 1il 7su 1il 2lv9 1il 37c9 1il 918
tjs 5o csn 5o 2bx7 5o 3nqi 5o 4ai 6l6 6lm 85x
wgi 1tl 1k35 1tl 16vr 1tl 1teo 1tl 4n2 72e 81y
2y3d 1x2 1o8b 1x2 16ju 1x2 zue 1x2 493 57h 7t9
2mol odp 37ns odp bud odp 3a1d odp 4dy 4i3 5gv
h3j 1eu 1hnn 1eu 2z2e 1eu 24w3 1eu 4f6 5fo 64j 65g 6r8
df4 7sy 1ros 7sy 2iaz 7sy 2c4w 7sy 4kr 4xm 53z 9cs
l42 54 1es 54 1exu 54 2pz2 54 5hl 5k8 5tp 6d5 6dg 726
1w22 13t 15wc 13t ynn 13t nzj 13t 4qe 6ji 871
opc 3pz 2jte 3pz dgy 3pz 2jhj 3pz 5dz 7j3 8yw
vn3 35g 2lfd 35g 1cuy 35g 2t0y 35g 7ej 845
mv2 3gl ben 3gl 2ptk 3gl 5dy 3gl 634
2gml 2dm 20zi 2dm 2ozg 2dm 1bxp 2dm 4ny 6m8 962 98v
2jxb 4xx 1v20 4xx 373t 4xx 17ch 4xx 5s9 6r2 8p4 8qc 9a3
103u u1 4a0 u1 1xe0 u1 1d4y u1 52y 5j2 6kj 952
1mj0 j6 1lem j6 2mzl j6 2ekq j6 4rr 5vy 7l2 7mc 8p9 8x7
2sq7 47r l9w 47r 3b66 47r 11jo 47r 67l 6es 6s3 7qm 8uq
oa7 5b7 19w9 5b7 15ek 5b7 eex 5b7 7hg 99f
b90 8uc 3kt1 8uc 3cx0 8uc 1oxh 8uc 51j 5b6 63g
hil drx 43k drx zba drx 3ng7 drx 7yq 8gr 8y5 995
2p7j 84l q75 84l 36sv 84l 3lp7 84l 4np 7rz
jom 21d 344 21d 3fv3 21d 160i 21d 552 55h 8mv
gip 2y2 1eif 2y2 30vl 2y2 6to 2y2 4y7 6aq 6rk
1ypg 7fv 1a5f 7fv 3295 7fv 2djv 7fv 7f6 7i1 7k1 7l7 7xz
3463 1hs 24u5 1hs 3ao 1hs 3gvs 1hs 7ma 7mh 95h
nra 8uu 2nv9 8uu e71 8uu 3qnv 8uu 516 7fc 8d9 8lr 8ry 947
276b 3y1 9f1 3y1 363i 3y1 1p0a 3y1 6gy 8ki 8uw
lho jr ojg jr 2fce jr 29tr jr 536 6i8 7jo 8id
1hw0 ag4 1hsl ag4 352b ag4 mt5 ag4 5gu 5jf 6v1 97p
zhc 6qn l4y 6qn hxs 6qn 1g0e 6qn 6bb 721 8ch
2ybi 3na 11yj 3na 1fdj 3na h5k 3na 50h 8dt 9bo
3ogu va 2qos va 2h4e va 2ozf va 8s0 90j
2nfd 5z0 c0q 5z0 uie 5z0 c1w 5z0 6ey 6je 6mk 6wa 8ql 8z7
2l0o 2ye 2ftl 2ye 213y 2ye tgj 2ye 5ew 6mz 7je 9b2
2ayz m3 1bxz m3 s60 m3 2t5c m3 5g3 770
tyq 4kq 2z2e 4kq b9i 4kq 2eob 4kq 7y5 89k
2bi2 n 7d7 n 3ceu n 3g1q n 6js 8ny
1rbk 1z7 vdw 1z7 3qv 1z7 mb5 1z7 542 5gt 8ha
20d1 41i 2a7m 41i o8c 41i 1si2 41i 8ww
2nt6 3eg a0b 3eg 3bqa 3eg 20w6 3eg 5me 73o 90l 97w
373h 4ni 15tk 4ni xkw 4ni 2300 4ni 5px 5rt 61o
rfx 10d ulu 10d 3ime 10d hl3 10d 589 5nv 5t5 795 8oo
1w82 33o 1viy 33o 10w6 33o bz0 33o 62b 6pd 70u 7gu 8we
2470 ahs vmv ahs tjc ahs 2tky ahs 5kr 7je 9es
12ss 3mz 15l5 3mz 3se8 3mz 3bbn 3mz 5vr 6mt
2eoo 225 lti 225 3rqs 225 1fs4 225 5lz 74c 753 868
1sbk 4f4 2t65 4f4 1p3l 4f4 2ql0 4f4 5vo 6ob 8jx 8mk
2gbf 1al 18ae 1al 2sz5 1al 2g7a 1al 5ox 7cc 7j6 8o9
1pqc p9 u2d p9 365e p9 23ov p9 7uz
2hlb lod 246i lod 1tnr lod 3as4 lod 7lm
1tlq 92 27c3 92 3e5e 92 2lsw 92 612 62l 6kw 8rj
2h19 2tc 21a8 2tc 33lm 2tc 3158 2tc 5io 6sk 830
uqn ly 1h2p ly 2cko ly 28c1 ly 5x7 7d9 7j6
v06 1jw lfb 1jw 3h2u 1jw 96t 1jw 75k 8cd
eoc 1h3 2sqm 1h3 2pg4 1h3 2xxr 1h3 6cb 92z
1352 261 29n0 261 5kt 261 k5q 261 5qq 6v7 8b9
2g3u 1ch 1urc 1ch 1rau 1ch 14fm 1ch 6op 6x1 73a 8t1
26pt wd 24g0 wd wrb wd 2g1e wd 6t2 7ly 7q3
2x94 bih 350m bih 20vr bih 34ev bih 5rx 5yt 7ff 96s
216n 6cw 35ez 6cw 70j 6cw tqc 6cw 7ax 85m 8el
13jx 3s4 1mut 3s4 70a 3s4 2ele 3s4 6zx
1xf8 1j 3pdh 1j 2i9z 1j 3cob 1j 5wz 60u 6bj 7hf
394y 1it 2lof 1it uq9 1it 3kka 1it 7h7 7wl 86w
6z 6en 3nzk 6en 1u75 6en 3q21 6en 65i 75x 7ul 822
1jwo 25e 3dvr 25e 1u8o 25e 24h4 25e 96i
1n19 7d 2p2g 7d 3o62 7d 2kn4 7d
2pm8 167 1hfp 167 3qlm 167 28fk 167 6jg 883
2w67 8d 261s 8d p3s 8d 28xn 8d 8of 8t3
29du 453 7v 453 s7v 453 1p2q 453 7xm 8wi
34el is 1mjp is d41 is 35j1 is 6hx 6rl 8bq
3kih 2nt 3jp9 2nt 2ctn 2nt 13sy 2nt 74z 7np
1457 1o 7e7 1o bkt 1o 276n 1o 7v5 8gp
1mj7 2x6 23ea 2x6 d9r 2x6 4tk 2x6 72y 760 789 84q
2le3 26c 1rju 26c 2ecb 26c rkl 26c 687 8a5 9e2
1778 ci 2857 ci 3nv6 ci 3gzw ci 7wk 7ze 90k
316g 1db 1rts 1db 2d16 1db 194m 1db 6iw 6m2 7d2 8um
2p2d 34k 333p 34k lz5 34k 35s9 34k 6ki 6vp 7zs 8j6 8r0
3ocx 6tc 14eu 6tc 12iw 6tc 1ynq 6tc 6vw 7vv 8pm 8v6
1k9q 63x 4eq 63x mee 63x hym 63x 8du 8m3 91r
3lyq 735 2oc5 735 v1e 735 116r 735 7h9
2tiw bno ak2 bno 31g4 bno 1bih bno 6ji 7yu
1866 7u1 29um 7u1 3pqi 7u1 ksd 7u1 98t
2wcp 3yn xqy 3yn 1xj7 3yn 359v 3yn 85u 89m
zaq 27l 109b 27l 1s7x 27l 8ap 27l 87l
2etz 1ib 1akz 1ib 2iom 1ib icd 1ib 6gh 91f 957
11fy d2 18c0 d2 3hse d2 2iuk d2 7g1
36r7 z 2abx z 2q61 z 2bi9 z 6ih 97e
1sn7 278 7o6 278 3sha 278 24i7 278
rtv 3tu 2xx3 3tu 2uoe 3tu 1cl0 3tu 8pf 9f4
13fc dae 1xvr dae 2bi2 dae 2h8h dae
dun 11r pqb 11r 8yd 11r 1cxe 11r
3158 9j5 3c9y 9j5 13ob 9j5 b5m 9j5 7rc
1aow 131 b5d 131 2b45 131 1rf5 131
uaz 2mh oam 2mh 3bcb 2mh 3fny 2mh 6tw 6x9 7s2 81p 88e 99c
1sy8 6o3 38cs 6o3 26p1 6o3 2geb 6o3 837
2w6d 6bx goc 6bx jh0 6bx 34jk 6bx 7l0 8wd
bdi 41y 3bl7 41y 2rta 41y 1ynd 41y 765 7n5 92u
fi4 1ye 1o73 1ye 1g79 1ye 1a4p 1ye 9dn
2vf5 1la 1trd 1la wwe 1la 1u6c 1la 796 8n4 8zo
1p86 2f8 3ewu 2f8 3eat 2f8 2ifm 2f8 71h 9f2
1122 6mt 2l7t 6mt 2bu1 6mt 1dre 6mt 6y5
1wbb 24z 17ug 24z 1hrb 24z 21fv 24z 7q5 83a
1w4k 78 1rtl 78 2g6n 78 1c 78 76c 7zc 8jo
1x3c 3p3 1aag 3p3 2ykk 3p3 g1f 3p3 76g 7m8 7wb 83s
3r5n 48 2fal 48 3lze 48 2ip7 48 8wi
24op ai oa7 ai h4v ai 2xpi ai 9bi
1v1o 246 20er 246 3lp4 246 36o9 246 8u5
36kw 637 3l0t 637 21gn 637 t7m 637
27l3 i2 3ot1 i2 27ds i2 p4t i2
1hu2 a6 rxq a6 37yr a6 z6c a6 8em
2ds1 m5 3pfv m5 slj m5 hqz m5 7hd 7lg 8r4
18vf 3rn 2wy6 3rn 1xcr 3rn d8l 3rn 92o 9az
rjj 2nf h7a 2nf 1v9w 2nf wzz 2nf 8r9 953 9ah
293n 51m w1g 51m ga0 51m 3gxq 51m 8h2 91j 96b
8ll 5g 1qwv 5g tof 5g 2svp 5g 7qn 7sb
2l8g 4kf yqp 4kf 1tug 4kf 790 4kf 7nd
2abb 325 3pek 325 2t6e 325 i57 325 8ky
jw0 1zy we2 1zy 6c3 1zy 2lpn 1zy 8jd
3l7m hda 324f hda 87b hda 3s73 hda 7nq 7ux 805 94j
pbo 1tb 1k1a 1tb 369k 1tb qh8 1tb
3d4o 84p 189a 84p 1pct 84p 3qu1 84p
33aj 1x8 dc9 1x8 bw4 1x8 vzo 1x8 88i
1lr3 1bw 1oa5 1bw k7r 1bw 1c4q 1bw
1dtu 19s 1f6h 19s 3hb2 19s 1v20 19s 7q4
z84 7ai s0g 7ai 1car 7ai zov 7ai 97w
8h8 tr 5t4 tr bnw tr 1man tr 8pr
bmk 5qb 1ttb 5qb d2t 5qb 2a4g 5qb 7ni 86v 8am
foz 96o 1p9f 96o 14xq 96o 2lf7 96o 7on 872 87g 9d9
1dce gu 3qvx gu cay gu pfq gu 8dv 92l
3dcz 4sm 3cmt 4sm 1l6o 4sm 3iah 4sm
2ode aoz 3nl7 aoz 3kfp aoz 3cra aoz 942
31cm 38g 3heb 38g 1ul2 38g 33aj 38g 8xk
3jdu wo 3ipb wo g66 wo js9 wo 8o8
yz3 6f0 238d 6f0 2aln 6f0 2279 6f0 8zh 920
31s 2bv 3myp 2bv 2hvw 2bv 1lq7 2bv 84j 8l1
252c agc 22pv agc 26ex agc 3gzd agc 96p 96u
3btw 1q6 3ase 1q6 2vd8 1q6 4wz 1q6
263l 2ai 29ku 2ai 1h89 2ai 3mcj 2ai 96h
19fp 34i 3m8x 34i 2g8k 34i 1car 34i 86u
35jm or 1yvc or sp5 or 9bf or 8xo
3g89 1nt rqf 1nt t02 1nt 169d 1nt 8n1 8q0
2yzc 61w 1c5u 61w 3qv7 61w 3hr6 61w 8sy
1yyq kt 2bu1 kt 1hyb kt 1dka kt 8hf 8m9
3ipb 2qr l5u 2qr 2po8 2qr 211q 2qr
2vq0 2io 2kd7 2io 92j 2io 1si4 2io
2rdf t0 12x0 t0 1eqx t0 5h t0
31nc zy 3o46 zy ahp zy 1i0 zy 8b3 8c8 8sw
3er6 3qe 16py 3qe t4g 3qe 1j0i 3qe
3bfk 30b 3dfv 30b 15l 30b 3jxk 30b
s43 zp knk zp 2nto zp 242z zp 8x6 9cw
1utk fvf 1r74 fvf 1r20 fvf l2i fvf
3mnu b8 lq7 b8 3hnx b8 376w b8
13jt 1fi 92n 1fi 1qw5 1fi 1ch8 1fi 997
2m8y 7wo 2jwu 7wo 1inr 7wo 337p 7wo 8ug 942 9ar
wbd 4v4 2dj0 4v4 34k4 4v4 23l5 4v4 8if 8k2
rhh 2b9 u89 2b9 vzn 2b9 30ee 2b9 8lc
18mf hk hx9 hk 1v0j hk 2756 hk
2z79 bag 677 bag 24cw bag 7fm bag
1htn 1cm 3re0 1cm 1jcr 1cm 4bz 1cm
3dog 2i1 cel 2i1 1gkf 2i1 2og2 2i1
3gac r8 1w5x r8 12ss r8 2s3e r8
2mnt 4mf 2ghe 4mf 3l7d 4mf 1qwq 4mf
2f99 4lr 2e8v 4lr 1nhg 4lr y9w 4lr
189a 18e 2lk3 18e 3pv7 18e 2olv 18e
izu 3f3 8us 3f3 33bw 3f3 19bh 3f3 8zg
kgk 12 11i8 12 rkg 12 246v 12
2i2j 2do qad 2do 1clb 2do l0a 2do 93n
1op2 5yl 2iw1 5yl 2wao 5yl 248v 5yl
2vy1 1dc 232r 1dc 2gu 1dc 2741 1dc
3rb7 33a 2tct 33a 2jd6 33a 1x2f 33a
k2m 15p 1the 15p 21ty 15p 23k0 15p
3jvb 8u1 2kfp 8u1 u2q 8u1 3a5q 8u1
wkv 9dz 3e72 9dz 1mqe 9dz 3moy 9dz
1mz9 8jr 2b99 8jr 1vml 8jr 3pz9 8jr 9do
149z 5mh c0n 5mh 2b1u 5mh 2adh 5mh
3okr 4y0 1llv 4y0 17bl 4y0 1wwq 4y0
1umi 41p 11wr 41p 9eg 41p 2iaw 41p
2h23 2gj 3ct2 2gj zlf 2gj 280 2gj
1hav 568 fo0 568 1xs 568 2kex 568
kt2 2ka 2qwp 2ka 2c4w 2ka 1glg 2ka
3gyx 2vk 1514 2vk 3062 2vk 1bnn 2vk
199u 1eo 2i9x 1eo q0t 1eo 2wan 1eo
tn8 18v 3e84 18v 12sy 18v 26ds 18v
164i 3jd 2e08 3jd vvk 3jd 20zg 3jd
35ux 2yl 2a1n 2yl 1axv 2yl q8d 2yl 9dl
3b4p 4jd 1b0v 4jd 1pxy 4jd 3pcz 4jd
h5w d2m 3lyy d2m yd0 d2m 20jp d2m
2ft4 ex rr8 ex 2yah ex 2eyb ex
"""

# --- arithmetic of GF(Q) ---

if Q == 16:
    def product(x, y):  # GF(2)[z]/(z^4 + z + 1)
        r = 0
        for bit in range(4):
            r ^= (y >> bit & 1) * x << bit
        for bit in (6, 5, 4):
            r ^= (r >> bit & 1) * 19 << bit - 4
        return r

    ADD = np.arange(Q)[:, None] ^ np.arange(Q)
    MUL = np.array([[product(x, y) for y in range(Q)] for x in range(Q)])
    BASIS = [1, 2, 4, 8]
else:
    ADD = np.add.outer(np.arange(Q), np.arange(Q)) % Q
    MUL = np.multiply.outer(np.arange(Q), np.arange(Q)) % Q
    BASIS = [1]
NEG = (ADD == 0).argmax(1)
INV = (MUL == 1).argmax(1)

# --- the hexagon, on the quadric X0X4 + X1X5 + X2X6 = X3^2 of PG(6, Q) ---


def root_matrices():
    """Root elements that generate G2(Q), as matrices acting on row vectors."""
    out = []
    for t in BASIS:
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            for a in j, k:  # X_i += t X_a, X_(a+4) -= t X_(i+4)
                m = np.eye(7, dtype=int)
                m[a, i], m[i + 4, a + 4] = t, NEG[t]
                out.append(m)
            for up, down, s in (0, 4, t), (4, 0, NEG[t]):
                m = np.eye(7, dtype=int)
                m[i + down, 3] = t
                m[3, i + up], m[i + down, i + up] = ADD[t, t], MUL[t, t]
                m[j + up, k + down], m[k + up, j + down] = s, NEG[s]
                out.append(m)
    return out


def apply(v, matrix):
    """Rows of v times the matrix."""
    out = np.zeros(v.shape, np.int64)
    for i in range(7):
        for j in np.flatnonzero(matrix[i]):
            out[..., j] = ADD[out[..., j], MUL[matrix[i][j], v[..., i]]]
    return out


def code(v):
    """The vectors scaled to first nonzero coordinate 1, as numbers in base Q."""
    lead = np.take_along_axis(v, (v != 0).argmax(-1)[..., None], -1)
    return MUL[INV[lead], v] @ (Q ** np.arange(6, -1, -1))


def points_of(lines):
    a, b = lines[:, 0], lines[:, 1]
    return np.sort(np.stack([code(b)] + [code(ADD[a, MUL[t, b]]) for t in range(Q)], 1), 1)


def hexagon():
    """The lines, as sorted rows of point numbers in lexicographic order, and the point codes."""
    new = np.zeros((1, 2, 7), np.int64)
    new[0, 0, 1] = new[0, 1, 4] = 1
    moves = root_matrices()
    key = lambda rows: rows[:, 0] * Q**7 + rows[:, 1]  # two points determine a line
    all_rows = [points_of(new)]
    seen = key(all_rows[0])
    while len(new):
        found = []
        for move in moves:
            images = apply(new, move)
            rows = points_of(images)
            keys, first = np.unique(key(rows), return_index=True)
            at = np.minimum(np.searchsorted(seen, keys), len(seen) - 1)
            fresh = seen[at] != keys
            seen = np.sort(np.concatenate([seen, keys[fresh]]), kind="stable")
            all_rows.append(rows[first[fresh]])
            found.append(images[first[fresh]])
        new = np.concatenate(found)
    rows = np.concatenate(all_rows)
    codes = np.unique(rows)
    assert len(rows) == len(codes) == P
    rows = np.searchsorted(codes, rows)
    return rows[np.lexsort(rows.T[::-1])], codes


def orbits(perm):
    """The orbits of a semiregular permutation: row k is x, perm[x], ..., from the
    orbit's least element x, in increasing order of x."""
    table = [np.arange(P)]
    for _ in range(ORDER - 1):
        table.append(perm[table[-1]])
    table = np.stack(table, 1)
    assert (perm[table[:, -1]] == table[:, 0]).all()
    table = table[(table.argmin(1) == 0)]
    assert table.size == P and len(np.unique(table)) == P
    return table


# --- the graph ---


def build():
    lines, codes = hexagon()
    vectors = codes[:, None] // Q ** np.arange(6, -1, -1) % Q
    on_points = np.searchsorted(codes, code(apply(vectors, np.array(GENERATOR))))
    images = np.sort(on_points[lines], 1)
    on_lines = np.searchsorted(lines[:, 0] * P + lines[:, 1], images[:, 0] * P + images[:, 1])
    assert (lines[on_lines] == images).all()

    every = np.arange(P)
    line_of = np.empty(P, np.int64)  # the bijection x -> x' from points to lines
    line_of[orbits(on_points)] = orbits(on_lines)
    data = [[int(x, 36) for x in row.split()] for row in ORBITS.split("\n") if row]
    first = 2 * M * P
    order = first + ORDER * len(data)
    aut = np.concatenate([on + 2 * P * i + shift for i in range(M) for on, shift in ((on_points, 0), (on_lines, P))]
                         + [first + np.arange(ORDER * len(data)).reshape(-1, ORDER)[:, list(range(1, ORDER)) + [0]].ravel()])

    def images_of(pairs):
        out = [np.array(pairs)]
        for _ in range(ORDER - 1):
            out.append(aut[out[-1]])
        return np.concatenate(out)

    attached = images_of([(row[i] + i * P, first + ORDER * b) for b, row in enumerate(data) for i in range(2 * M)])
    half = attached[:, 0] // P
    flags = np.stack([lines.ravel(), P + np.repeat(every, Q + 1)], 1)
    edges = [flags + 2 * P * i for i in range(M)]
    edges += [np.stack([every + 2 * P * i, line_of + P + 2 * P * j], 1) for i, j in ARCS]
    for pairs, shift in (POINT_PAIRS, 0), (LINE_PAIRS, 1):
        cut = np.unique(attached[half % 2 == shift, 0] % P)
        for (i, j), is_cut in pairs.items():
            x = (np.setdiff1d(every, cut) if is_cut else every) + shift * P
            edges.append(np.stack([x + 2 * P * i, x + 2 * P * j], 1))
    edges.append(attached)
    edges.append(images_of([(first + ORDER * b, first + y) for b, row in enumerate(data) for y in row[2 * M:]]))
    return order, edges, aut


def write_sparse6(order, parts, out):
    """parts is emptied, to save memory."""
    bits = (order - 1).bit_length()
    assert 18 <= bits < 31
    keys = np.empty(sum(map(len, parts)), np.int64)
    end = 0
    while parts:
        a, b = parts.pop().T
        end += len(a)
        keys[end - len(a):end] = np.maximum(a, b) << bits | np.minimum(a, b)
    keys.sort()
    assert (keys[1:] > keys[:-1]).all()
    high = (keys >> bits).astype(np.uint32)
    keys &= (1 << bits) - 1
    low = keys.astype(np.uint32)
    del keys
    assert (low < high).all()
    # one group of a bit and a number per edge, and one more before a vertex that skips some
    step = np.diff(high, prepend=np.uint32(0))
    jump = step > 1
    where = np.arange(len(high)) + np.cumsum(jump)
    groups = np.empty(len(high) + int(jump.sum()), np.uint32)
    groups[where] = (step == 1).astype(np.uint32) << bits | low
    groups[where[jump] - 1] = 1 << bits | high[jump]
    del low, high, step, jump, where
    out.write(b":~~" + bytes(63 + (order >> s & 63) for s in (30, 24, 18, 12, 6, 0)))
    size = bits + 1
    chunk = 6 * 2**17
    for start in range(0, len(groups), chunk):
        block = groups[start:start + chunk]
        digits = np.empty((len(block), size), np.uint8)
        for i in range(size):
            digits[:, i] = block >> size - 1 - i & 1
        digits = digits.ravel()
        if len(digits) % 6:  # only at the end
            digits = np.concatenate([digits, np.ones(-len(digits) % 6, np.uint8)])
        digits = digits.reshape(-1, 6)
        text = np.full(len(digits), 63, np.uint8)
        for i in range(6):
            text += digits[:, i] << 5 - i
        out.write(text.tobytes())
    out.write(b"\n")


if __name__ == "__main__":
    n, edges, automorphism = build()
    assert n == 1429458 and sum(np.bincount(e.ravel(), minlength=n) for e in edges).max() == 15
    write_sparse6(n, edges, sys.stdout.buffer)
    sys.stdout.buffer.write(" ".join(map(str, automorphism.tolist())).encode() + b"\n")
