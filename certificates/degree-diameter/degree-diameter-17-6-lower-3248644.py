"""Generate a graph of maximum degree 17 and diameter 6 on 3248644 vertices.

Four copies of the incidence graph of the split Cayley hexagon H(13) are joined by
perfect matchings (a compound graph H13(T4) of Gomez and Fiol: 3217872 vertices,
degree 17, diameter 6). Some edges of the matchings between points and points, and
between lines and lines, are removed, and 30772 new vertices are put on the freed
points and lines and joined to each other (the surgery of R. Rajiv,
doi:10.5281/zenodo.23052995, with other cut sets). Everything is invariant under a
cyclic group of order 157 that acts semiregularly.

Vertices: block i holds the points 2iP..(2i+1)P-1 and the lines (2i+1)P..(2i+2)P-1,
P = 402234; new vertex number 157 b + e is the image of number 157 b under the e-th
power of the group's generator.

Prints the graph in sparse6, and on a second line the generator of the group (the
images of 0, 1, ..., n-1).
"""
import sys

import numpy as np

Q, M, ORDER = 13, 4, 157
P = (Q**6 - 1) // (Q - 1)

# The generator of the group: row i is the image of the i-th unit vector.
GENERATOR = [
    [8, 11, 5, 6, 5, 1, 10],
    [2, 12, 12, 9, 2, 6, 8],
    [11, 7, 3, 0, 6, 6, 3],
    [9, 5, 11, 6, 11, 7, 4],
    [4, 1, 3, 10, 2, 7, 11],
    [4, 4, 10, 12, 12, 5, 5],
    [5, 5, 3, 10, 1, 4, 12],
]

# The tournament (point x of i -- line x' of j) and the matchings that join points of
# i to points of j and lines of i to lines of j; True: the cut set is left out.
ARCS = [(0, 3), (1, 0), (1, 2), (2, 0), (2, 3), (3, 1)]
POINT_PAIRS = {(0, 1): True, (0, 3): False, (2, 3): True}
LINE_PAIRS = {(0, 2): True, (1, 2): False, (1, 3): True}

# One row per orbit of new vertices, for its first vertex: its point and its line in
# each block, then its later neighbours among the new vertices, all in base 36.
ORBITS = """
764p 79 sgo 79 345w 79 3q5i 79 3fv 3wj 6ku drp dyj flp ikl iq6 m1q
7bjn tt 4kqg tt 7ban tt 1w6u tt 5hb 6kn bk0 ckx dit gtx iiv jx1 n5d
6jc2 ae 1nrd ae 42s4 ae 76ba ae yd 2eb 91j b50 dvy go1 hz5 izl n0m
83u1 6of d8k 6of 2gr6 6of 1nzs 6of 46l 4m1 5l7 8oz 94e cy4 dz4 i7h kmq
32cz 1ps 5x8r 1ps 51lr 1ps 11g0 1ps 46n 8oc 8uz 8w2 es1 kgs l2u lgw mv7
2q1w 3zy 84ys 3zy 4a7k 3zy 1xvo 3zy 3uc 4su 59h 5u5 7b1 7qd 7ql dea dnr
43m5 8c 2pgk 8c 70z3 8c 6ios 8c 10m 3c0 59g 6ho 757 dis h32 iun k5b
18sx 1b 1lpb 1b 48xt 1b 6v7a 1b 2vq 3ap 8mg a3g bhm c5q e4s m2s
3mn8 4ng 2kd4 4ng 6q6c 4ng 1ziw 4ng 1c6 2da 3wp 5id 5p3 fu7 iin n5l
4uo2 ap 48ek ap ixg ap 88gu ap 34e 41l 87w eg8 hzw ihd lm9 m63 mpw
7na5 x9 ema x9 3i28 x9 282u x9 1en 6s8 b6u bun fyo ipv khh kwy lqu
501b 3dj 1sib 3dj 6z8c 3dj 3xev 3dj aj8 av9 gum hi1 jlv law nis
1yr6 28s 2rgz 28s 59l6 28s 1wx7 28s 5qy 7c2 8ia 974 99k bup ckg dvc lm6
7hvw 1vy 555 1vy 5tc 1vy 1io1 1vy 38p 4xg a6x bo7 ewo iqz jpr kt1 ms4
4z15 kv 10mv kv 2e2p kv wy3 kv 48t 5id cqu cw8 g4y h49 lwx naz npw
3ffq 3hj 7ne5 3hj 3g6c 3hj 8gkl 3hj 5g9 5jz 8g1 aic bfv bn5 fgh iex j2x
1cvs 1lq 3z5g 1lq 3vxo 1lq 5t6z 1lq 3e4 47u amv dje efo ek8 kas lrn ngp
72i0 2e8 f76 2e8 2l9m 2e8 82i6 2e8 2a3 448 a9x adk aoe bkt icr jdd m72
1en9 a3 5pyi a3 1kro a3 4ntx a3 53m 5tc 6gq 8qx 97b dj9 eco kc3
1czu 5u1 6897 5u1 zeq 5u1 t8z 5u1 2fx 5p5 5s0 8bj 9u5 g0m jkg
62ke rd 1jzq rd 78hx rd 381i rd 4q4 5hm 7oe 9t9 iew juh l9z min
6kth uf 3shd uf zb3 uf 7dsu uf 4u9 6ib 9mb ap6 bfu fef he0 he6 iqp
7o27 9ru 2iye 9ru 57b8 9ru 8181 9ru b0j bqa j2y jsq ksh l0v lc6 naz njg
7s6y 2cq 1e8u 2cq 4ru6 2cq 575r 2cq 4ft 5cc 60j 65v dev fil gfu h1c
7ydr 2c9 6om2 2c9 ai2 2c9 678p 2c9 46f 798 9lz b5e c87 g3l gr9 km6 la8
3izm mb 79gb mb 8egw mb 8kjg mb 7dq agb au5 dzi fnr gjs h4z ipr
6p3k 170 8d8s 170 16g5 170 6h95 170 3am 848 bwv g71 hw6 k7c l6c mes
3ryu 2lh 7v9g 2lh 1guo 2lh p2d 2lh 5y6 6qc cz8 cz9 gxv lnt
3z6f v1 21wh v1 4vq0 v1 45i3 v1 3o7 6mz aqf ijo j6d kwv mr1
v3o 5b 2apm 5b 3eg4 5b 7hbl 5b 444 67w 7h0 g8n ibj k51 lje llt mao
2gu9 3g 2xpu 3g 6bxy 3g 61h0 3g 3uw 3z6 9n2 ad9 fl9 hvb ien kwv
1mof 4zx 5z5v 4zx e8i 4zx 3o1b 4zx 94n afd bhq ef4 gv6 iik jzt
8ezc 7p7 5ucx 7p7 1i53 7p7 3lzu 7p7 6iz l25 m78 mhm n4g n6l
2ii3 13h 2jhh 13h 3rt8 13h ses 13h 5vg bf6 chb eeb gzg hvy
7fbf 1e7 16rk 1e7 3a7p 1e7 4oz1 1e7 6le 74t dpb fcv is6
4p9s 10d 52x8 10d btf 10d 2o8s 10d anj b7b c92 ccu euy evm jkm n9w
64u s0 7fri s0 3s90 s0 3yzf s0 69b 82y b0b bdv l7p li7 lxx mrc
34vx 7cu 7wb8 7cu 1yw0 7cu 80g1 7cu 6dk 6ow 6y8 7dr 8wb 9fg dyk fzb keu
2buf xh a9h xh 1zvn xh 7bjf xh 6y6 7jc au4 c46 cri g5n k51 npl
6bin 287 7v1z 287 7hag 287 zjs 287 83f a95 cp6 fmg ky1 mqt
6vk3 92 5k5z 92 625q 92 2dif 92 ctm d1s dm8 f71 h9f hlz imr mo0
37nr k0 3aaq k0 2odl k0 1r5o k0 5al 5en 9xm afk bv6 fb1 itw jhp km7
7fko 18u 30y8 18u 8ex3 18u 19x1 18u 9u2 b7t c3b hq8 kni kqi lja mmx
245p 1m 3di5 1m 63mj 1m 16bk 1m 5hu 6nv 7sc 7u0 bdp fuk
4so6 vf 1e76 vf 2chl vf 7u8d vf 6j2 dvy ef7 f0s g92 glo in6
5gn9 3hk 8hez 3hk 62u2 3hk 5acx 3hk f32 gjg
6x1j 3l2 6v2h 3l2 72xz 3l2 4rro 3l2 7nb 9yv ch8 fmu ibn jpn loo m7z
7lt1 1qn atg 1qn 48v4 1qn 4r2f 1qn b26 c6c dar fqy hi2
35e a0 1u93 a0 1jag a0 1utt a0 cp4 dbq eml f5f gxv htj
6jzl l3 4mcp l3 fka l3 39y0 l3 807 8a8 8i6 9fv bam ead j8x
6wqa 4pc 33v 4pc 2z56 4pc 40xk 4pc 67l c0g clz f34 j6t k1g mh3 n58
6h5q 1yg 39ql 1yg 3an 1yg pc8 1yg f93 fah h59 jjp lq4 mse
c9f 78u 3xwb 78u 7ltz 78u 5v18 78u 6ou 80h f6m fx1 fxg h0n j7c jvp
744z 25o 4tm 25o 2uy9 25o 4nm 25o exb l87 li2 ma0
3j1b 1n9 35no 1n9 3kkk 1n9 78r0 1n9 ahb bhh ebv g6e kjt
7iej 1o 6898 1o 16bf 1o 6p5c 1o 744 7m7 g3f l23 mse
6fm 1ld 47y 1ld 77g4 1ld 4dj0 1ld 8iu aty ddl e1x eko hwp jfi l0x
3jq5 1bu 59pf 1bu 13ll 1bu 1cqx 1bu 7v6 ajf c6b f5k ge5 jc0 nem
3cwy 112 4zvf 112 3qtm 112 7ooi 112 b6m fcf g1j ind j6m k9y
5gtk 1wn 7oel 1wn 7m2b 1wn 13kr 1wn 7b3 8i2 9z6 beq dvm eqp gj3 m2n
3o36 599 pvm 599 57j0 599 30cy 599 gu9 hsn i50 ia6
2n2l 5ka zq9 5ka 2yvi 5ka 5mau 5ka 7wg bz2 cio dp2 fq2 inv ldn ml4
49aw 2vf 77k1 2vf 5r7a 2vf 6osd 2vf 7t9 8xz a84 bdm hnl kr6 nd7
2gtq 2q 4v4u 2q soc 2q 1ku7 2q 9r5 e9u i8p j1z nkx
739y 2k1 770g 2k1 5r10 2k1 6t63 2k1 7xb fyb g4u lbr lzg
6u5q 13 69o6 13 6xwm 13 6yl0 13 b6e b99 gh4 jag kf4 ks4 ltd
7txw bd 3rnr bd 55oq bd se0 bd 86r dhk h01 h61 jzp
8f4i 3ko 10sh 3ko 1sfe 3ko cg 3ko c92 dkt duo i8a kso mwa
47o4 6mn 7olm 6mn 6g0a 6mn 55jc 6mn anu bm6 cna jv3 ktq l5t lc7
en8 5cd 7qsf 5cd 6kcp 5cd 31ot 5cd 90i 9i4 cen fs4 hrm jbq jj5 nhd
4evd 5a5 5qup 5a5 7m2s 5a5 2y9n 5a5 b50 cz2 g5i h2p lml
1vkg 8s baq 8s 575r 8s 2ohb 8s 9c2 9ss fob j26 jhu ly6
6dxh 372 80yv 372 6p5c 372 3vjr 372 b3u b4q fap fuc gsd h0o lun m9l
sx6 2v0 o9y 2v0 854u 2v0 3p7a 2v0 9u9 d1e du7 lax lbu
49wm h2 4abc h2 6tqg h2 7121 h2 atn cs2 gml hqt i1x iyt mzu
5zpd 220 52q9 220 6y4n 220 sku 220 bga ekr ewj ij1 n95
5hke rx 67gp rx 6hsm rx 8kwp rx a06 awr b74 d3b erp k12 kjf mag
3sqq 1ih 6yhy 1ih 8k95 1ih 7gbb 1ih 9c5 am5 c1o gut hf0
2bv7 296 7buw 296 3sb8 296 3575 296 9oo i75 itb jgx jxp kpr mk6 msu
7omp 214 3c4o 214 649c 214 j4a 214 dfx gg5 k51 ktj lwd
2qls se 7xil se 5oq7 se 66e9 se boc cdf fp5 fqn hxr i1t ibr
5kj rl 6zp5 rl 20b rl 588n rl e2v ibk j3b kbt mev
2m16 k4 28ei k4 tr4 k4 3z48 k4 gln l4m m1q n5o nhz
2vo2 3jn 2r3x 3jn 658d 3jn 5n9s 3jn bdf eop ff4 gla hx8 i4e i9b m8l
6oob b2 3qlv b2 5qvd b2 1or1 b2 f43 i9j ikj k8f ml7
6l0 1ts snk 1ts 3vhf 1ts 1qxl 1ts bw3 co4 dhk di3 efv fc2 lfw
22pi ya 7hu5 ya 6ro0 ya 4ymc ya dzt eh4 iu8
5zuw 1bv 5b3d 1bv 14gu 1bv 4ju2 1bv eoe f0e i11 l45 mag
55r2 2gm 2ctq 2gm 8el5 2gm 3bdr 2gm c0q ccf fhb in6 jtn
7kqx ua 5no9 ua 19vw ua 5tc ua dtz hl5 jyt ml3
5mok vk 7jz7 vk 2m7j vk 42jw vk djn dre fek hbl jot juj
sny 45 55nu 45 445u 45 43yp 45 dsm e69 h7z lk3
6gha kk 3mqa kk 808m kk 6lyx kk e6h
32kr 5e6 8ex3 5e6 125f 5e6 6958 5e6 gn8 gv6 k20 mxf
1hqh 7q 5sbu 7q 7g8b 7q 2b5r 7q khc
lpn 5b5 8kdd 5b5 obh 5b5 8jnx 5b5 gvp hd6 j8l jpk lk5 n3z
2k6l 168 54m6 168 3bum 168 4wl8 168 bwf cg4 d5m hkd jjf
3z80 ed 3anm ed 2e4m ed 6vx ed hiw iwc jak mak mwi nob
7pbx ek 3fuw ek 3svy ek 53ky ek fs7 i64 j8e jvc kzf
21cr 1l2 1zzn 1l2 4z07 1l2 5ba1 1l2 dkp e9f edf hzw k8z
8e2f c 4d37 c 32y0 c 796c c dzc g3k j0f n1i
3mfj zp 3a8 zp 4nr1 zp 80c1 zp cuj cyk gkt j7w lur nh2
5hel 4h 2zn9 4h 1ngl 4h 4dbc 4h cqh eyf gia hxm k37
5oub 2ii 1r12 2ii 4lcp 2ii 21oi 2ii dwg f2d mk8 mqo
84o2 2xp 50ji 2xp 6rp1 2xp 1mxe 2xp dlq h8a lyg ncz
47wf 2vo 68pd 2vo 5qqp 2vo 466l 2vo d5v gg1 kw9 lgd
21ki 12m alh 12m 5x1 12m 5sml 12m fkc g72 hx6 idh lxg
4kwn 1gm ygd 1gm 6j3e 1gm 7txa 1gm hyq i6e k06 m1r
772u 23j 61o2 23j tfc 23j 691c 23j dbi ebh h39 hx5 j0p nc5
7wbg 23c 2lwi 23c 1gdk 23c 6w93 23c ewh h1j hap hc5 hiv idt ime
6a30 3s sms 3s 25h3 3s 7ezi 3s ddv fwh hdd
vh2 p4 46r p4 6u1u p4 14xt p4 kip
34r0 8kq 3pmk 8kq 81h8 8kq 704q 8kq ds4 ebb mk2 n54
ta4 136 382l 136 5qjo 136 3jse 136 dpq fx3
8k1 64 48l4 64 1sw7 64 dkc 64 kn9
7he 18h 59te 18h 8gxg 18h vko 18h f04 kor m5p
7p56 1nv 8lop 1nv 5iec 1nv 3w25 1nv fx8 hjn j0d jca kco m5e
39wp 3z 14jt 3z 3vvh 3z 52wr 3z f2p lo2 lrz mxg
75c og 654d og 14wj og 3di5 og gld jjp k48
19s6 r6 8te r6 7tot r6 44y3 r6 etz fk9 nfz
4h4y 2z7 7k8u 2z7 7zxz 2z7 3kes 2z7 hba ixo l9p mjz nm4
7xwg ff 5xgm ff 4vqi ff 6tps ff ewd g0t loq mrw
484k 2pu 4trm 2pu 3bdz 2pu 95o 2pu h25 h4m jhq m8i ncv
34x4 2y7 8dg9 2y7 7w3t 2y7 61ri 2y7 gr6 i4z
3rw9 v9 4233 v9 6hli v9 228b v9 jmi jpg kkw
7u67 1hb 2bkd 1hb 58oc 1hb 11uq 1hb gp8 h5a hoq mtl
7spw 24x 5xwb 24x 4rnu 24x 56z9 24x jjw l5s m9z
5x1 4u 4w4 4u 2d2j 4u 2ty9 4u gds ln2 lq2 nh8
8cl7 1jg 74si 1jg wlg 1jg 59mj 1jg kbs lay mdk
239d 39p 4dgz 39p 6k2w 39p 6qy 39p iui l6t n8k
7hph 1qu 1v0x 1qu 2te5 1qu 7syf 1qu jfy kkt ky9
4umb 2o9 4rc9 2o9 3lej 2o9 uay 2o9 iwf
4eul 2ix 7qnk 2ix 1v4u 2ix 7qiw 2ix g8l hl5 khr
4bb4 lz 6m6d lz 7hqb lz 92c lz hql jne
5iud 1n3 4df8 1n3 5upi 1n3 5h2j 1n3 jxy kgv lf3 mla no6 nqq
3um 6wl 67dp 6wl wr5 6wl 7vh8 6wl gqw l5w mxu myb
hwn 11 2ypi 11 28nm 11 4k97 11 gte
67qs w2 7c61 w2 2bcn w2 7m1q w2 hl7 kzo mh8
8l6z 6q llz 6q 16wb 6q m2m 6q jxy kbr lka
1u49 4rs 38b3 4rs 1ts 4rs 7v6r 4rs nem
wv 14r 45qf 14r 5v3r 14r 59j0 14r iro
1mwd 1re 5vv2 1re 7e1j 1re 755 1re mg0
8d0u fy 2ufe fy mj3 fy 5ul9 fy hsq kco n13
44b3 4b5 2o7g 4b5 96w 4b5 5vjr 4b5 hig izt k7f
5zcb 2dy 47p0 2dy 32og 2dy 7yjx 2dy hwq jc2 njh
4fip 163 15zn 163 4rb7 163 xj6 163 m0f n0u ni7
3hmf 1c9 2mcn 1c9 4nd6 1c9 77c7 1c9 ko6 n4i
8kw7 t1 80c1 t1 5foc t1 48ra t1
2ckp 1oe 1x1x 1oe 6ftf 1oe 7pov 1oe ibg mio
5ujt 1q8 5tf6 1q8 2dja 1q8 3bum 1q8 jao ly9 nna
8ipg 34l 3f1j 34l 2hmx 34l 72hn 34l l2f
3tvy eu 2afm eu 32zj eu 3mtk eu
3b93 23 3lir 23 3tdv 23 5z3e 23 j4l jr0
5y3i 105 6c8f 105 60gr 105 52du 105 lfh
710q j9 8lv6 j9 82zm j9 3q8k j9 mhr no4
2vaj 1dy 1mwl 1dy 76lb 1dy t7g 1dy kia lio mop
7ktt e0 72id e0 52q9 e0 5u5g e0 knx
2yma 23k 5din 23k 2e5b 23k 2mlw 23k l21 my7
1bkz 1em 2xx 1em 2awl 1em 1pxx 1em ju3
62i 15s 3ax3 15s 3bft 15s 6q5d 15s kxu
62j6 2wj 1izs 2wj 32r2 2wj aij 2wj k1b k4s m41
2j1f 7ok vzo 7ok 39y0 7ok 89ho 7ok k5b
1crc i1 2d3e i1 7gq3 i1 2zn i1 lt0 njh
3vcf 3dq 81f5 3dq 8kao 3dq 6ayb 3dq k8e kdq
3a8l 209 5whw 209 4byq 209 5vza 209 mgi nil
73em bp 64uk bp 3uqg bp 73ct bp loe
n2q 3np 545d 3np 8igp 3np 5npw 3np
3xdk 1zu 5xqs 1zu 15ez 1zu 8lqu 1zu
7vel gb 2jpl gb 5g7c gb 82m6 gb lzx m3v
fz9 jh 2g jh 44ti jh 1gsc jh
3fzk f 84uc f 65wt f 1vci f moe
7jmq 297 2o61 297 3g5r 297 l7c 297
vb7 1dh 5m9a 1dh 3gst 1dh 5iiw 1dh lqa ms7
6faq tb 3vrn tb 3kwz tb 4xcw tb lr8
4pme 1i0 33at 1i0 6y1d 1i0 cgc 1i0 ltj
nrx 2l6 4i3v 2l6 3m08 2l6 dby 2l6 nch
rn1 3yl 5mae 3yl 2ra0 3yl 5ps2 3yl mvo
1yak d1 370r d1 12z d1 4b6 d1
58zl 6u 25f1 6u 5qzh 6u 74wz 6u
7o4h 15a 3ajf 15a 11qn 15a 55tw 15a
6orm hw 851 hw 4z9 hw 7tnj hw mz8 nn0
39ih 2ms 308d 2ms 1vsm 2ms 8jdg 2ms ne9
3mk3 7a 5odx 7a 4f0w 7a 36v7 7a
7e9z 6dt 2f6g 6dt 70sl 6dt 1tjk 6dt
6jdm rn 2yca rn 35te rn 846u rn n2r nm2 nmw
1it6 1vm oru 1vm 6s7r 1vm 4gcr 1vm
6wjd 4lg 6ar3 4lg 7zkk 4lg 50wu 4lg
46f7 24f 53du 24f dcz 24f 4k0v 24f n2h
36w6 fg 5yzg fg 18po fg 2n9o fg
54cj 1kf 6b1m 1kf 7gpl 1kf 7ubp 1kf
67m1 a5 7nxy a5 4hwe a5 2494 a5
3ydv blz 156j blz o4y blz 7mcv blz nbi
5wy5 1r3 11n1 1r3 8isg 1r3 71g8 1r3
5d74 2h 8ld2 2h 2iar 2h 2uxz 2h
77no 43i 5jd 43i 3sye 43i 61m5 43i
3swj 3tn 105a 3tn 36sp 3tn 7f9s 3tn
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
    assert n == 3248644 and sum(np.bincount(e.ravel(), minlength=n) for e in edges).max() == 17
    write_sparse6(n, edges, sys.stdout.buffer)
    sys.stdout.buffer.write(" ".join(map(str, automorphism.tolist())).encode() + b"\n")
