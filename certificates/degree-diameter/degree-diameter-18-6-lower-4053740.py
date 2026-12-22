"""Generate a graph of maximum degree 18 and diameter 6 on 4053740 vertices.

Five copies of the incidence graph of the split Cayley hexagon H(13) are joined by
perfect matchings (a compound graph H13(T5) of Gomez and Fiol: 4022340 vertices,
degree 18, diameter 6). Some edges of the matchings between points and points, and
between lines and lines, are removed, and 31400 new vertices are put on the freed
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

Q, M, ORDER = 13, 5, 157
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
ARCS = [(0, 2), (0, 4), (1, 0), (1, 4), (2, 1), (2, 3), (3, 0), (3, 1), (4, 2), (4, 3)]
POINT_PAIRS = {(0, 1): True, (0, 2): True, (1, 3): True, (2, 4): True, (3, 4): True}
LINE_PAIRS = {(0, 3): True, (0, 4): True, (1, 2): True, (1, 4): True, (2, 3): True}

# One row per orbit of new vertices, for its first vertex: its point and its line in
# each block, then its later neighbours among the new vertices, all in base 36.
ORBITS = """
6m51 37r4 2w1n na 87du 10v7 78xp 3ech 6804 6m6v 1lh 3uc 5sx 8pw bt7 h9g jsd l18
49o7 5lyp 7bej 1r9f 51ou 7c4s 76ss 47og 3523 6m2r e2 1j3 5x3 68j cha ed6 g8m mkx
109 4jm8 6a7a 3nce 1myr 8g3w 4gcr 8ib6 1v1o 1kzi sg 40b bsk cav h85 hip ict kbr
2jzk 41x1 3u6j 44t3 4tfm 1mlf 6amr 7ku2 41ci 7uma w5 172 ah7 cv7 j0s nfo nwk
4hqx hc7 x8w 3r7x 1t3w 7pof st7 80xm 45ek 8f5i 113 2kr 5qt 6y5 a6b hso kfz kq1
82aa 14kd 3z0 700s 4s5d 812 5bqx 2lih blb 4lap 56r 7l8 8y6 ac9 ctf cy8 jjm jmk
5k0h ffi 48bh 1ttc 641u k22 1m97 41bt 51rf 724f 9n9 amd jc8 k2j k7s lbv nls
20p6 gtk 3nmr 8hqf 72d0 1tcf 30ov 2kg3 46xf 2wy9 727 9ha 9xh fni ji3 k5i kij
6unl 87ou 5h9x 7d29 3wfk lcx 4ei5 81pq 6nh3 3cun as6 cd8 ch1 i75 kum llt mcl
6kwa 4lfj 8kh7 1wqy 2a9z 3sa4 6egj 4b0k 5plz qio 3b1 4kl b9t bo3 gjq ic2 lmh
1mzk 529q 88xr 83uo 1y8h 2457 1l8l 5csq 2n66 5j4p 3va 4rb 5v1 8qu b4s c73 cm2 hhb
7pb7 1ej8 2sn4 1kjw 49f8 ou9 1w7k 68va 6fl4 8lng 3c1 bpx ch8 dog elj f77 fte i7l
4gyp 5lwl 4mip 4wmo 262x hi9 zbt 1cob 639f 52g5 1hi bvr j7g lh9 lol mvj
5pre 6a4o 7vd4 4piy 5j8k 4f4 6a90 bhs 5t4p 8b58 2jg 3fh 4i0 6ne che jnq m2g
88d 16y7 4pkj 5bw6 5bwp 2kq8 5r5e 5cb0 vnw 8hys 223 6lb 6rg hn2 hwc ije iks lz2
4q5f 8c5x 35x0 19oo 5kcp 6347 7jvt 3gxz 823y 336s 4t0 7my 9qf f62 g90 gi1 imd mu0
12y7 5fi8 7pqb 6xkp 1nn9 2tmf 2ep5 3xx4 3frn 8h2l 7dr bsm cgr gam hsb khx kqy
7yb9 21e6 7o3y 2g4i 5zru 34bp 1j5r 6sys 7umr 1tgt 3bd 4eg 5qx 91x 9q6 d4v iw1 kft
59ck 7asg 82ku 835b 506i 6iu1 4f0w 2wx4 5sxd 7wmb 6jb 7ti 8ch 8ly 9k0 b4v mjp nq1
6v3b had 7gwr 3lta 4b6t 1r2e 17ws 3sbe 7itw 4458 726 bmz fkv fs6 hp9 lnz nom npf
jqf 60zp 2zw7 5vw1 4s7k 6i93 662n 7si9 7670 326k 6rx 8b5 8ux bqe eng h9b i7e
164z 2pe8 6jgx 7y4e 18hg 2d77 2yvj 606 b3z 16y7 45h 4sx aln iie j13 lla mva
4zdc 1xuz 471i 1gxx 3n1l 84n 4am9 2p01 7ute 17cy 7kd 8mu a1k d01 do2 dqd ele feh
xja 5c3m 1ne6 88wi 2ecv 88jx 6qvw 4gp9 119s 4sgz 7jy 8sl cqq dnh gay h4q k81 khr
14t9 2ito 1e ee8 3exp 4pom 6ovq 3dlh 1p3r vmw 62f 6zf 7iy 7vq a91 eal jrx kvs
5adh 6zuo 2xec 62bf 4g5w f8x 7uim 29sf 4s7k 4ifp 5pa 9rs ab7 aqp fkj fr4 jg9 jya
8fxi 2em0 358r 8byo 2dpc 53u7 xbp 2mfo 8flx 3hut 35f a29 dqj ko5 kxv n1w nx8
vmp 5uaz 3hb7 27bd 7a83 70kh 5sn7 794h 84m8 3uvh 82f 8u7 bfw m10 o50
6jw0 1tra 3jt0 1dnd 2001 3paw 8lhn 6g1 7pmo 4x0q 4bt 7sn a0d fb7 fsh huz mui
2vd7 20xw 2622 wke 24z7 4vmm 60gv 6xy6 1wx7 49ce 7gy 8e0 90e a48 ajm dyp e87 gh2
1o24 700 4rep 5znt 5q58 7myx 2pbg 6wz 80j 60j7 55z 5mr dfz fqr hkg ksq n2z nc9
ucg 379t 10ig 6dyi 56w8 8eem 71ts 4xck 6276 3cbt 6ws 7zb cap d1j j1x k8g
508t 2ao5 3do4 a85 54ev i6g 3wrj 28pf 6pnw 40r7 6ju 7qo 8mn c9d cdk dpa fxt nxx
2krj 25l1 3408 5849 5111 68xq 1uvx 3yku 6an6 5ofv 8xm eif g3n h35 hvb i22 mue
6c4e 4ecy 5bhc 40pw 6gsq 6giz 7en 1sx 3oa8 64zl 83n 9zz cr4 hhz i1d mbh nrr
1fns 6r3r 7ikk 1117 3zt0 691p 8ly3 66in 59ck 2giy 4nj 527 81s c4b ibf lig noy
7t71 83yx 3hbo 67fd 2sz4 xad 1gdh 1x37 2jps 5853 4x0 5un 6b1 6ba 9vf g4s gom
6896 2c0x 1wx7 qay 6hpq 7ifw 575r 5st 7euo 79qy bui ewj gfw imu mj8 ny0
15un 7sep 28ip 44qv 2big 3thg 58m6 2ktn 6t2t 3zdg 4xj 6ai ecg hlv jmz ktl lvk
5s4u 33hp 5zb7 tcj 4jw3 4409 63rw 2t88 2uxp 67xw 7y7 gbo jhd k3l ki9
588n 64vx 618j 4jfn 3m3n mdx 6bel 385k 3m9v 2b3p 68q 7z8 8eh 8ju du7 gpi
2bbb 3eji 8eh3 7pnx 4nwn 4s0b 57f3 cnn 7j0u 6znz 7e7 ahd cmz dv3 iiv m13 nnh
66u9 1neh 5w5j 7avz 343m 60xy 31ic 5gdc 32zv 3l6b 61q 6p3 dve gmz j6s n9h
ix1 upf 3xqo 638c 6shq 63c0 7rkx 3wzd 3omd kpt 625 76u 83a 9be f1u fju kel lpt
74k4 29tz 6vk3 h4g 4drn 4apf 6fs5 4kou 2jou 17hp 8cz 8la 8r1 a6u eg1 iwy mff nnh
1qnq 26je 375y 28js 60o0 4tbv 6tlv 56p3 855a 68iy 8gs 9ai bpy gf0 gla hm6 ipi o0k
8m4g 1109 4sbu 27ii 7wwa 4ydi 3eqa 4lqf 190j 80ii 5tw 7z6 80d a42 al0 hp0 kkk
18nt co4 6nxv 5s6b 3qq1 5tmi 12bl dvx 68g0 2ucf 6sm a43 eiw jbc
1o4e c43 670t 5ju4 6rac 59mt 6dc0 67yc 84bj 54rm 8cf bwt e50 k2d
2d20 6qeo 2ac8 850f 1fsw 1wsy 5vcc 5opi 7sar 2ovp 8l7 b58 d1j dhq eqg ibe kzr
4fe9 4f9a 3d0b 22z7 7xiz 59gr 6bpx 7j2z 54xe 3tro 783 b8y dep dgf eev lxd
13ev 39t0 sbn 5nag 4gvt 8l0g 1doq 40gx 5zru 7gd2 8it 909 frg gsa h3p
2ja9 4fn7 1hbz upf 38b3 7tee 2gbp 5kxp 15dz 518v brg d7r eyy gz4 hvk la8
4cfe 1r3k 7kiw 2361 33y8 4yg0 4wmx 17xz 2j3u 5wvl 709 8uv 9hk bll dss g5u gfg
7a83 6ko 1efd 1h89 1n27 2u5h qcz 6kn3 10e1 3rrx c2i d9u i4x jq0 n34
1pfk 8ci4 7boo 701r 1g7k 8fsk 1bwm 5o51 8sq 7jvt c5a chi cyq djj epq
6dwc 6nmp 54w5 74b4 6bo5 5p1m 5nco 7e8f xy6 5t46 ge0 gjv jln jlt jnb k3m nhu
6ggk 2e4s 53im 30bk 8fzp 67ac 32lr 8juj 8h9p 4iof dy6 fju gyx n18
7vw3 4lja 7blc 5qkw 37je qay 1bdj 683m 6b7 kwj bm3 fdn ffg lfz lib nfc
5q58 87p4 6jsw 3767 5se1 2vwv 7bpp 28ll 6bh4 5mgu a6e aql f0t jk2 mxu n8m
3nhc 3eeg 5df3 20et 469q 7wmw 5ba8 5drr 8ibu 4flx 7b8 7g1 aln brm fh2 nm4
1vnm 73j6 4utk 1fr6 eyx 814w 6gsq 51nc 8fab 7yat 9se dqh hcn l63 mat
7mca jhz 2qpg 40ty 1hzi 82dv 57ko 1w9a 74m9 6zjx 81a hnh lts n3h
7wz9 2eq2 4hq2 1rsc 5uos ad2 2mev 8bng 6wv1 8lg3 89c b5s bqn e0q g8z n2r
42qe 1lfg 6ek4 7vsk 38pv 5igg bgi 71d2 ut1 41pd d8w gz3 gzj i46 lno o4b
3qr5 774p 5wol 5ker 8do6 9t3 23ar 5mgu uy 5bgh fxa n0b nik
4ftf 4eum 7tfo 7fjo 6pyf 3ih7 1nqq 336s 4b29 2b8t ewg iy2
87vm 8ev6 6dj9 7p3f 88n4 3hih nla 4gwe 7zq1 cye anc atl e9z fdo ggc j6p l96 mch
621i 3vjv 2fgm kq2 6zv8 1c73 2x2h 2vu 4int 4h78 ael k5o kgk nkf
86or 3ago 5xkn 3ikr 3dns gb5 6gxd 101c 7ekt 2g8h b57 ie8 l1m o5b
20on 1b1m 4kgg 8d82 58x pe6 149p 835b 1rt5 59gr cfk cmn dd5 nk7
3bax 7kpu 1mkz 4d2d 33w2 36i6 3gts 4ixb 6c6m 2p33 9b7 bep c0k mnk
mh1 5hni 6qiq 7enb 4xhy 7t93 15x8 dw8 6pw5 4706 9c0 asx ax7 ch3
8k46 3t4g 6w2d 74q3 76yw 35kd 5aql 1jbp 5j02 60sk cmn dtx hwr ncc
7voh pkf 1317 wai 42mu 23d1 52wr 6l25 6mja 39ol cbw gim i8u nbv o36
7vy5 54zc 4xv 1h2e tig 1qka 8bfc 4wd4 2x1p 7vpg fq4 gxm hjs ir3 kjf l25 m8v n6a
35is 4487 6t2t 4hsw 7cef 72h0 5cl4 2cc4 85yf 4c6n 9ms 9ns et1 hig ncg
7lkk 5jra 36ff 6wr2 6y6k 4ckl 6zl5 65bi 2mz0 3i2e ci7 d79 g67 hix i03 iqi n7s
6ycf 6ayg 5wg4 41mt 8ljf 3p6w 3p0y 6iyb 53mu 77cl c3u dqn gso h4b lyv
7tdx 3qdf 5ko3 rc7 1dm8 1akq 8mbg 7zgq 2an3 5bpa hq0 i3l kc8 nc6 nfa
51cc 2el1 852z 4z9u 7v0v 3txi 4qlc 55sk 7zck 31ek abd d43 iem n8l
7b1j 4dki 5mh4 7w4y 8d08 7mkx 7rvk 4si7 5har 72c2 ddh fiq imh jfn k81 laz
7hrs 5zne 22g 6365 3dzj 24q7 vu9 6nz9 51f7 v0n c3v c9c crz dvr e1d
5w0d 11jd 5h8q 144b 29ow 5loj 7lmh 63zs 3i 5hmc d8g dlc eyk
4uxd 548d 7qt4 zm 5mxq swi 75s4 4qnu 3nmr grn eai hbf is9 kfe m7n
1ik7 12af 563s 6dd5 6ppu ta4 7au2 2he2 13fp neb bik di7 gup lvj
8740 75v4 54ay 2y4a 4w4t 6nx6 nvi 5evh 6cjw 31ah bfw bk8 jdk jsr jxz mrl
1b1n 5z7y 2cu9 8mq 6t8s 73dw 2an3 30n 23iy 1iuk czz ls5
7955 6l1n 4bap 7sw7 4t2f 3aeb 6t6 267s 10r0 36wn b04 cua gxr gxw gz5 knc
4uoz 7f6m 73tx 7151 3uzs 7tr1 1bcv 2c0x 3g4 5ryl az3 djc enj isg l11
486f 5esf 7oq9 3w1l 1ra2 4a93 4bgg 2fx4 1j1w w61 f8u hu7 kj6 lg6 m1z
8l5d 3yu4 7epm 73l4 18o9 2yii 4m6l 715o 6uxx 2g5g ejb g17 gv3 hkz iey
76g8 2mvr 6r1p 3pgl 7gs7 6tbt 6o70 3ccs 2ay9 72j9 bnn by0 cie ct5 gbx
5bwm 8073 3z8z 1rgi 7nj7 8b6x 6s3r 2ywq 8le2 1xur dau epk ewr h17 hek jn3 nr4
1b8g kuu g7p 510y a3w 3l9a 7ap3 3atz 6nmn 190t deu k2u kdq lkr nmo
33q5 3ipd 3awa 3e1v xf3 3uvh 6vnr 6cwh 4vmv 4nk9 cvv h64 jwn mln
5573 3zyp 2sp9 5mi4 52bq 3u9m 16k3 10cl 32z0 dl5 grx
oe2 32wf 88vp 5ley 4ai0 15d0 539r 5157 73o2 3l1w ik4 new
1pjt 3es2 78d6 3czw 4sbu 1rdg 35v4 48c4 8jfk 2mfo fwh hrn ixq mzw ntc
11j3 4321 45v8 11jd 3nzl 23o5 4gpr 2lt 223g 6i2a ey3 i8v jvj m28
6k1o wxi 6ual 73n4 81rx 61u6 7n3 7l58 202t 3vt9 dzo g5s g6h i0m jep
65iw 6u91 jd5 3a27 2irf 4ac6 6nps 1d0k 78dk 3a8g dex h31 hiu
5iqj 4cbx 7kwm 2fpy 2kjr nrc 7ee5 7oe4 4izc 2jig hes jog
3825 6zxn 89pp 49wx 5eq9 2waz 7mj2 3tzl b5a 5ium fxr ljt
4f6a 5ef2 2klm jux 2log 3ge1 7xwg 86fz 6pi0 pxz g1v gkn izr mqp
7rbr 59hs 4gjb 7yes 6gly 4mhp p52 460o 7eai 6o5r cza f3b m3p
5b2m 1el3 3bci 8fu5 85rr 1qef 244u 15aj 5w3r 8dz1 gp1 hhs kmm mxy
4v2k 5z4w 3agv 1woz 3b6l 7cwz 1env 34w2 2o1d 4d78 i9e nh3
298f 244u 2wqm 4ibs 3xbk 1955 3jf5 4ktb 8dw3 2uuw eat ej9 fnx mf0 mv2
3523 3hb5 808m 6ewf 88s6 61r5 4m48 4cal 527 3apd hyy kbx kyz
2vey 8jjc 45cj 2vl5 3dd4 y5g 2i71 8zq 8ibu 6r8r ed0 iw7
7z1o 1ivd 5747 8hm 4w2e 5lck 6nzz bu6 4j6v 2m2v fnf je8 l3b
8kfo 2wer 48zu 4ss8 2mb1 3zvr 2qvf 72nr 6ipy zdb gop hxl j4o m7w
6kmx 56yq 501w 7teu vfm 4bh2 1qaq 6xy6 4goq 5y93 fg5 hxp
7uq2 bcc 5ftp 8f3l 6x4r 3gfc 1fny 6l0u 80ig 8j11 l45 l60 lwl
3j5g 6ycm 69ph 3lrs 1umh 19am 2y0b 4r7a 7rl6 56t4 fcd ick m7z
1h53 4s48 b3z 4ocx 3uq7 7tib 8kg5 2k43 6mur 3oa2 ezs i3q jkd krd lqx ma3 o38
1upz 5a06 r00 5b6l nnz 4drb 8j5q 8hys 759m 499h gpp hnj lcg nkd
sj1 d28 53c4 2c8m 893w 1luv 1v5f 8ub 54le 2onb j7b kwj nqx
5lge w6m 3577 4xu9 29fy 3u2d 6r4y 8g0c 202a 2xxh h71 lc9 mrw
1xc2 72r3 6cme 82fr 2zmc 5vfy 4wko 4nkz 1f8t 44ve fcs ket lde lnn
5mc9 5eqh 46xf 1i0d 7t5o 3yl0 6363 60xy 3oy9 2gc2 fhf g1i geq ix7 kqc
4cvx 12l4 2p80 7psj 5eaf 3eji 7vsn 685t 1a8j 9e5 esm kt4 l9z lab lwt n51
4mmd 17vx 8e6z 36xx 1kpj 2o2j bhx 5nfq 4dh9 2qbi gql
4pmh 649w 5r2w 7air 2ga1 3gi7 6w31 4v2s 6bhl 4zf7 g2a her j5v jca nuk
4e98 5vcf 729q 32sv 6yjq 4qtt 7dyc 5mb5 3icp 3xw2 f6a iul jqz mnq
1ufb 7x32 42yr 6fdq 6bhl 59da 3rc4 11jd 63vi 34c2 h4k l5m n2d
2r86 702x 2o6x 3w6y 52ps 6iwp 4tnu 4ks3 6q93 4vwh fpd kiw m14
1dkn 3wu0 262x 6m6v 5al6 80yf 6ykv 232x 4fkj 6rl0 ifo k72 l10
1izi 68ww 3kwf 73d1 p80 169e 54gf 2yv3 6en7 3ld4 ilt mh8
4e6w 844r 4j77 69l6 32qq 4g4k 4pv7 skn ggs 2hm9 h7m mm2 ns8
56zo 10fv 16o5 4ay9 42t8 4omd 5ulm 21jd 621i 38de gto isa ly7 myo
1v9k 4z6j 2y0j 1sz1 4j77 8huw 6e8z 45uq 7ved 4s9a iy4 kp0 nvh
4au5 2k88 2f2r 5qf5 69b7 39fa 17ia 2sya 20tg 2zf3 hyw ivp o11
3vjr 1g66 390g 78zh 1ss3 6sg1 724e 7pph 1utt 5owe hui
41qj 57ee 3rv8 674m 8ff9 26fp 21ot 3t2s 2hhx 3fn1 nk5
1uzv 2zo8 683t 88xo 4fb4 8cxu 78uk 3438 5eee 4xyj jw2 k7w
6thh 333 5ydv 3t5n 5wai 8b08 4lwi 19zt 4y15 vb9 gu6 lsi
49zb 4x1g ur0 4n10 1k4v 46tr 6hno 5tx6 7goy 61sq h07 mo3
5ev2 5soy 3dun 7neo 3r1r 685l 91q 4jgt 67fa 3rkx iaa l9f mjg
5e8 27m4 22lo 2lps 6apd 2n4o 31e3 3uu2 5xud 256b i33
28n3 7mfe 68g5 2eb0 dgb 4ra8 15qc 46o7 7rr9 qjt
29ul 3m9d 66zv 7q8d 6u5g 1ok3 77a9 tp3 54is 8klh i3a l3e no2
6ip6 3z2k 2e9a 456u 63rq 1jny 46mx 6n2t 4qo 44of i7c iya kod m9y
821x 8gij 7jya 18gg 4n0p 44ub 4rmx 8e0h 6zf6 9cm
2jgu 3o8f 883n 7dmj 1rv4 6zcg 3is6 2ied 4d1q 2hjh mat
4u8o c8l 7o6s 6uu 61i9 2s3p 5jfa 3atz 649m 4x1g kx6 ndc
70vc 2m02 236c 47zt 1y50 443o 8jk6 2j8 2xkt 8aax kw7
6ar3 q1t 6zp5 555 7m8k 3rp9 6fr5 1iv0 47sd 2i55 iwh
4yjw 3ech 20gq 3qmt 5ik0 2hom 324k 1mmm 5pqq 6led lc0
5k73 4tvf 5r6z 273v 2wz7 86sm 86fz 7ckp 508t 2drn
2hou vv0 2khi 740f 8ish sam 7j2b 6uae 48ug 5cxo kxq
577f 19hy 46s7 5zys 5fge 5x44 3tsd 18sv 1cwv zqn mgx mhf nh7 nuv
669o 1zbu 4mo2 6k6x 5g7c 46b3 6rde 6ti5 5rw4 5jgk m0y
82uw 7js3 3ypp 8gev 8bwf 4tc7 7et 8hbd 2lms 73v8 j9v mfg n3l o3t o7c
15wl 5116 4j1c 54t3 1fzl 66bl 32fc 5iec 6qnu 2zk6 mj7
7y7q 7a10 3rc4 4i2d 6nqq 4oh5 z5m 8byt 3057 7l9
7tu7 71yu 5aez a2k 53ci 5a1e 3uqc 5bu6 6irg 4g73 lgd lt6 mke o3b
7885 2jvk 5bhc 7wk2 6nc 3dkc 7hbg 1yej 11rg b55 jcf kti o7p
75jf vl0 18wf 78eu 2mwn 3gvx 2yc7 6rn6 2zmc 4gkq ky1 le2
5ekc 3xl3 3gy 303q 3huw 4xb0 3cwa 49pm 33td 75kp luy mop
5vnd 4q14 5pr2 24lw 8c6e 4ibs 5din 4h0j 3kcj 8cyl ke0 mdq mgw
6k0k po3 55hh 2am8 3evw 70rc 25hs 3bky 3m93 8m95 o6o
854r rl9 2fu2 4eyj 1mvc 4p5y 24yc 6b1b 6o8 yqn k60 l9w l9z m7z
7g4w 11fy 14wj 6ocu 4d4o 59g7 4or1 8g1m 1v2q 6pbw kav n75 nbt
6689 4f00 5xy6 5td7 1cz0 7ms2 5zs 2i99 4t5x 5s4 m3t nyc o3l
2v54 2sfd 24ev 6ab4 6e6i 717z 1xvi 2eve vi9 165g
4b9j 3tq3 71j8 136v 2dbf 504v 4emy a35 4zvv 8faz koz l6y o5o
882t 3oqk 3aab 67oi 1zkt 3rud 3gqt 4sjw 3tbr p3d
8ghy 2wwe sbn 59a0 1sbt 483s 8e8h 1pif 4it9 5ezo
8cmh 7y3b 1wx7 7ydh 1xq5 21dg 5cs5 5er5 1tuz 4h46 lsm m4c
3h1t 5k7n 1ylp 6ycm 8vq 18i9 7orc 6xum 4jmo 4hf0
2dbf 7onv 55t0 4x70 4i4d 5gtz 2re4 6sj0 7hwg 69g8
7a51 8948 27vx 3enq 61cg 82j9 xz8 mw5 1z7t 1r30 lgq
6rqi 6nht 374y 75o7 4ysd 2ugs ugn 8a1j 3lhz 2m3m m8a
199i 7yol 2tme 7fhb 40m1 2dvi 38qo 49au 6mxn 6u59
5kgq 5mve 82tk 1j5c 4r8 5z11 3nip h8s 7jp4 78oi n70 n7w
7qeh 267z 5i7f 3ox4 6yb5 1d6y 7ved 84a1 5cnf yeu
8ba4 1ems 5otd 65yr 7d9o 8hia roa 5jcr 55nb k48
2hl 55o5 88od 5csq 8a73 6a4o 8gy9 1feu 39mp 3aes lpq mrf
6spw 4w6 dlz 1jxa 7jjx 5f5m 3rv8 1dtq 41un 2iw9 o4m
2zmc 5myn 7wz9 3bag 8elw 2r44 1wq9 7dt7 6g7v 1mop
80n3 4iht 7d0s 2xin 4g0x 717n 1zk4 2yoa 5k8p 24q7 mb9 nx3
4wof 5iec 2y0h 103f 3mem 5ov7 1m5 2ody 10th 4exx
3qmh 3d0x dnb 4vhu nxz 2bjs 3pq1 5hoq 4o0z 89og mzv
7nfe 5icd 8xm 7iq 43jf 67dh 8iag 6ff4 2xaz 89mk nj7
1pwi 4706 6ksi 7i5q 3ny8 2j93 5u5u 2r2s 5o58 6ll9
hw5 740f 4zx9 4i8f 122d kk1 4kht 32t4 2ty9 6z79 n0l
52ew 63v5 1ue9 5atc 5g47 x3t 1i3d 1k8v 3n4u 7593 o3t
4uv7 7xz2 6c3g 24iz 33q5 7pnj 22i1 3rdg oe2 7l6z nvn
m8b 84g4 1wiz 28js 3oh1 7afx m39 57vp 7bya 5uwp
386s 3bmr 3r3v ctu 661g hrn 122d 30bx 2u2s 71d2
15un 3gcg 8m4g 2evz age 57rc of2 3xzo 3ugh 1kl5
37zq 2n86 8b5s 7gz8 3nn0 457l 8k9q 6958 6yr5 4zvz nta
7lpj 3xc1 3qh6 3yae 4s5d 2ytj 6irg 1xj 40gs 6id4
6hs9 5xht 5yow 554l 3atf 6bq5 a01 8hkj 6irv 7mqy
6tym 5zzs 58nz 5ihb y0r 3bfo 4k0j 6jpg 6lxx 1db9
4712 1im0 1xg1 7f51 6v48 6hu4 7m98 2zyw 4jav 52d5
8jri 3mjh 3ljj dw8 8a09 2ztp 8egc 6625 6vh5 3lhq
3qkr 4rew 2elo 4cpk 8ax4 4cui 2xed 29w4 15ac 5nf2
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
    assert n == 4053740 and sum(np.bincount(e.ravel(), minlength=n) for e in edges).max() == 18
    write_sparse6(n, edges, sys.stdout.buffer)
    sys.stdout.buffer.write(" ".join(map(str, automorphism.tolist())).encode() + b"\n")
