"""Deterministic sparse6 generator for N(17, 4) >= 19324.

Base graph: 72 fibres, each a copy of the Hamming graph H(4,4) on vertices
256 f + x0 + 4 x1 + 16 x2 + 64 x3. Line 256 f + 64 a + i of fibre f varies coordinate a and
fixes the other three to the base-4 digits of i (least significant first). Every line has a
partner: a line is joined completely to a different partner (K_{4,4}), and a line that is its
own partner is a clique (K_4). This is D. Yugeswardeenoo's graph of maximum degree 16 and
diameter 4 on 18432 vertices (doi:10.5281/zenodo.25454559) with its vertices renumbered.
Then 892 false twins are added as vertices 18432 onwards, each joined to the neighbours of its
source vertex in the base graph.

DATA is a stream of numbers of W bits each, least significant bit first: the partner of each
line that is not the partner of an earlier line (9312 numbers), then the twin sources.
"""
import base64
import sys

import numpy as np

F, C, P = 72, 892, 9312
DATA = """
6#x|g4`2X50N4Sv03-l5fCRt?00eLXzyLS^VgN3H2mlV?2Ven60muMI02=@fzzCoQKm!l~lmKP`C;%To4&Vg<1GoX`0D1r-kCF$=W93ovka_Gp
cpe;&jfcde;<4~xcoaMY9srMnhr=V`aq)n7WIQ|`K98IS%;V;f@^E>aJU|{Z51L2ML+3&A7<s5XS{@A#g~z~y;Gyy8cu+hh9uW_V$HxQXVekle
AUqx(FAtPQ$iw7;^Z0q#JYpVBC$7`qsqJ)jsykVoh)!@Pu~X1#>Xda_I-#BPPHZQ?Q`hO~RCKyJ(VfgrQYWC(*eUL`cS<`cov=<{r>2wJiSJ~0
B0C+Os!n02xf9e$=!A6AI^~_#PJO4h6Vu7-M0GMcm7VTRL#L>d+zITYcEUStosv#P1|WlzVaYILFft$+nhZ*YCqs~d$iQSsG8`F%3~Yup!<j+M
pk{b8gc-;TV+Jz=nxV~5W&ks|8P*J1hA%^ufy%&T$TD0RqzqLCD1(<_%P?iIGGH0H408rM1D>JJP-lQM_!;&Le1<&3ok7l^XZSP38R!f`Ewz?a
%ddskf@-m~h+1c@r`B9+tJT%2YbCY9T6?Xj)?4eS71T;=RkiwBUM;(pQcJ8w)?#YGwXj-TExHy`3#?_<a%#!7v|4$ss8(C6s5R7DYhAVeT4k-K
R$MEq_0_s-Ew#p4KrOTuRg15s*OF?vwTxQlrft)+Y2H+CN;Y+y!cEjBbQ8Y`*ko+dH@TanP5Y)})3oW`ly0gv1)KU!$R>IdxQW}OZ8A5>o19I<
rhn7A>Dm-+YB%MZicRn)W)rrF+$3)DHYuCzP2Z+*)4gfg)NG13m7B6n>?UXvu?gSgZxS|Ho77Fu9rBKJC%+Tl(eAK!jyvd`;ZA+WyJOwy?<{w~
JMf+DPJ73=<J>9lOn2}**B$<jawoi#-VyH5cfLE-9sdq;XS}oC0q)p$x;yfn?9O|KxWn8z??iX>JL;X_&V7fwL*4oBBzMF+%^mX&bZ5Ua-@)#<
cZxgqie$yR0$L%g=vQnj$Q9~}YQ?;QS>de+R~#$w721k&#jt{3;jV~Q+$)e3#)^E!w*p)tuV_}RE2tIDig?Af0$ri6C{~OsxE0chcEz%SUSY1t
R{Se~72=9+#lC`AVXa74JS*T8{)%A5xdL0Etf*H^E7%p7j8R4{!;uloP-Jj2P8o)bUdAc|lJUx*WC${H8K8_!MkB+Pk;sr`kTO0QzKlY~Bm<Rk
$zWyZG6ETlj9W%1Lz7X;@MIt|W*L%<RK_oZkg>}EWLPp<8MKT?MkYg)(aA7nz%mvYs*Fg+A%mAO$iQW|GAbEnDlXNWDoN#~B2z7?;#6`fB-NR!
OQocOQ+=t*R7a{lm6Qri^`|OQsi~k;Q>rwTk%~{XrixPesfbi`DkoK#YD>kWvQuTL##CS`EmfWBNrj~nQ#GmXR8^`s6_83#)uy^q;i-gFL8?6!
mC8+(ry5eRsjO5grVP`L3Bkl+dNDPad`vMW0TYO6!gOGwF<F>OOc5p#6M$*PbYh|~*_aAU3Z@*>h6%;QV|p;Pm^@4jrXN#>$;G5&N-(XMFiaOF
5|e?c#uQ?bFu|AxOgAP1lZmOq6kw7uL6}BNET#`rkIBKLVM;MAm~c!wuniajECt2^>w&qz9$*D964(vQ0yY8@fJMMyU@<TV*Z@ofb^)`2mB0vK
4zL#(53B=*0!x5tz;<9iFb`M*j0Khf!-1{96kq_b5SR>X0%ig`fKk9|U^K7_m;vkrCIOp)fxrS_3osQ}4h#d<0%L%Ez<gkAhrff<q3iH;;5xJ&
{0@Bwx5L+g>ELx}I`AFd4oL^C!`cDwpmxYRARV?2Scj#9-XZO<cR)L29h44J2cSdTLF@o`7&}NEf(}B5r~}wx?htm6I}9D54t9sK1J&W^P<1dm
+#SdcX9v1N(ZT9KbhtX09qJBd1HXaLKx@!7C>rDq!UjkKr~%u6ZZJ1k8(a;Z22q2yLES)Zpf<1?oDKd4TLZ2E-T-W{Hy9g`4fqCegS3I$z-|CH
xEtsV`UZHrvfb3qY1g*{+ga_Fc6U3q9oH^sC%1dsW$lP|e!H<<)edR5w=>&8?V5IRJGPzH?r2B1OWS?zgm!g1w4K*(Xa~1z+imTPc6z(BUDS?g
_qP+<QSFj;b33;k)~;x0w_DqF?SOWCyRhBWPHC67Bil*so_41WTt}e8(}C)^bvQaA9ia|i$Dsq$;p&KWAUZA`wvJQ>q~p<%>o9eEIshH8j#r1J
Bhm5e0Ci+K3>}pYMaQgz)uHJqbnrSx9g_}5N3BEE!RZ)u=sHRrgpN&zsH4}h=%948I%FM!j!p-uW7pB>kaVm%XdM`%g3-%JX0$T08F7pPMhPQ|
k<Vykq%%4hHH;ueAtRoV#b{w9F?tx4jBrLUqn6RZNMkfG@)*&KQbso;l@Y+GV?;2@7|o1aMkb@3QN)O0R53yriHv?m4x@=t&WL2xGXfbYj4nnW
BY_dhsAj}6iWzN;3`R|&KarP+O*AJ85`l@NL}Vf>(VeJBq$NTVC5iS#SRysik|<APCZZD6iH<~Zq9Ku(2uk!M>JxE^+(c)hDiNK?NR%a76Df)C
L{1_;QJ3gV1Sb*_jftW}av~s6m}pAGB=Qq|iP}V4qBIebNKaHIx)Rxmh(w7e%G2vf_C$M1JxQJ(PoF2jQ|^iMBzpQi5uP$nl_$j0?8)_nda6A+
o+eL&C(l#q3HRiC8a-j23Qw&k*wf<4@&tKmJlURBPrE16Q|AfrWO&*<fu4F#u_xBk<w^0xc#1r!o^DU4C*4!viSwj+Iy~{7LQkR`LyjiLmy^lq
<%DtyIlLT94j~7WbI2Lx{Bkxqft*rKE~k^D%kkt0a!fg&oL$Z-XOKh60pxIUa5=M_OU@$am4nD(<-l?%Ijx*TP9-OnW66=_xN;OZkQ`bLDu<D?
%6a5Wa&9?}9951jN0L*^iR3hLQaP-N(L`xNH8GfAOeiJ_6Pk(2#AJdqQJc_B@Fr#xp9#o>Wg;^HoA^!SCTtU_3DX2<;x%EINK8B?02986*u-rD
HxZfeOkgH16Nrh!L}0=(ahgC)xF$jqjS0a7VPY{MnrKa|CP)*z3EG5gqBlXA*i3XLBompH$BJx)w8C3atz1?DD~1)wN^51eGFqvvAXYppp_SW;
VuiCpSdpx}R&p!871T;)Ww5eYX{^9jOe?*W)rw^Wu!31}tjtzQE20(JN@C@+a#)G1uvT;{g_X&QYX!FgTCuGxRyr%16~;<z<+So!Nv%*;1S>?p
uHW8I>{s_=`zigVerG?wAJ#AEXZ3sfrTyT3eLu3F&~NL<^sD;K{nUP5zoTE+5AXN(v-?5)l73RZrC-~R?l<<+`*Hn>esMpvpVRN^2lUJO{r${-
Yd^Uk)vxKN^&9$?{rG-Jzo_5c&+V7@1N#~MzJ6_~rxaJpFC~|PN)4sLQb(z>lwFD{g_Y7vrKOfqL@BdWUFs^emC8%0rI1o?DW=p{sxK9nno0qs
#8PvqsFY9&EX9^`N_D0FQdz0J6k19tWt1XI-KDBhS}DBLS}G}3lsZe%rL0nLDXCOYYAp4ZYD#&f_);7}kRU-2C+HIt2$}>nf(^l#U_~$`_!685
-UJtd0l}VNMzAC}68s461P_7`L6#swkR~V-bO@>hErK>dg`i7NB1jQL2{Hs>f+xX^;7@QMSP;w!b_7F$E5VE4Oz<I?5UdGC1Y3eSL4%-3&?ATu
Bnbipd4d$GA60@%MAf0PQ30q{R2r%n)q#pdHKD>$IjBlhIVuSiiRwWGquNlls0>s$Dh`#3DnR9<s!)xn5L5!H6xD}{Mzx><QCX;ZR1B&URfI}M
RiJWFVW?(QFDe3+j4DHAqH0j>s324!Dg_mf>OzI08c@}!JXGFBeWS3^+&FGLHvSv8jr2xnBf62<m~3n}RvY7u^TuoAyK&j*Y*aT&8|{tR#(rb5
G2BRQ1UBLuxsB<@W@EiE+DL7LHzFI^jl;%s<F|3&=x@|EiW`lM#71x<wvpeMZ|pXf8-tDRMrEVC(b_m|yf;1@*Nq+rm4m>+<`8ozIJ6ux4hRRH
1H}R4aB`S9>>M5rC5MPZ&cWwkaS%Do99|9^2aW^Ef#&dY7&(v}a1JSlnuE;2<p6WIIp`dE4xPqSW1z9tsA}{y+8PCox5h!^s`1kZXrwiA8c~go
MqQ(%(bSl0Y&4b{BaNg+NF%P1(Ku;5H9i`5jjzT{<E-(}h-qXs5*lHRg~nK8rm@v1Ycw>v8a0i)Mnog1k<z$m{54)0M~#+7QKO>K*BEN7H1--3
jcAp;%2q|G5>$bz$W_KFUX`axTZON3S23#)RjMj`6}1XdC95J;8LEU;;3`cOu8LpftwL6*t6Wu#Dq5ALN?HZ4GFK6+09B$YY?Z#sSH-DPRH3Ta
Rn96&6|9P0Wvv2MiK|Rigerd(w+d6Gt726-s+3jeDgX!$1PX!%;ewDs7$7td6^H~x4<ZDygE&D<ARZ7p2or<^f&#&V071MUW)K^Q4nzu~2JwR!
LF6Dx5Gn{81PcNN5reov;2?YuD<lyT38{s|Kq?>&kQ7J}Bn*-V>4IcK`XS|zU`Q^c6H*8Xg_J-7AQ_MzNED<F(gsO_G(*xM@sMgrB_tM-3TcES
Kw2O*kO)X0BnuJ*DT9PViXq*Qd`KXq6w(XHgmgf1AR&+fNE)OGQU!^F)I*{n$&hwP8jKxA3Il;bz$jtdFf14$3;>1%V}|j=@L(`7S{NM+9)=6!
fib`kVZbmV7$%GZMg@b0fy2mPEHG3U7YrK)38R3Kz(8T>Fg6%0j0VOB!-pZmm|z4jKo}5=7{&-gfZ@P+Ve~LK7%L0~1_mRCQNy5M7%)y4PouTb
)o5-6HKH3Kjo3zIqo7gWC~KrQ@*0Vaj7Ddpq0!%HYlJuA8i9?7Mopu%QPn7JBsH=dDUIAlQ=_}l(&%l(G(sCujo?OkqpnfdsAyz15*qo9v_^ZQ
uhH1(Xhb#w8u5*=Mp2`>QPQYw<TO$nS&igI_!ejjyM@>iZOOM3TiPw}mSfAlW!hqFakofY^ex+#dCRlq+#+w$wwPO-EzA~j3$_K`Qf_Is#9Oj0
>K0*(zs1@zY+1KlTmCKmmTF77CD=l3;kN)=&@IW9a7(wP-U4nxw$NL+E#4M;i?T)Ba&P&zj9Zp1h@eW4FK86h2!aIdf=oe&AWcv#h!rFV`UKH}
QbD4iUl1iI5p)XD1x11wL9HNI&?d+bgbJz!d4dK(y&zD~BFGYi3n~RUf+j(-pjQwfC=+xGQUwKqI6;>nMNlY+7bFRK1d)PrL71RIkSk~w)CmFv
t%7VpzqQgDWKFTQSqrSu)?90&wcHwG&9Zh_>#U*HWNVGJ%bI8nx0YI)tr^xhYmv3Zns1G?R$F_mY1RO1o;AW+Y;CosTLZ0C)*fquHOyLT?Y3rG
<E<suCTpxU+uC3)vxZoctew_+Yp^xd+Gnk>Mp<*L?bbqTl@dmYs$^C|D(RJMN(3c`5>E-PBvfK6d6gteASHm3Ov$grR1zyel{iW+C6bawNvnib
GAhxPa7qd#yAn|ep`=ryD4CShN?0YS5?G0)<WYht36z{ld?l`uTS=q@QSvD<lz>WdCA^YS$)H42(kP*n$Vyfvr<cTw?1l59d!f9%UIH(W7vD?a
W%bf{8NFa$Y%hQp*GuJP_tJTpy&zspFSnP>i|B>%qIw~`{9Yn2y_d-g>c#K^dU3qeUN$d^7t+h;CH8W8$-M|(STC9v+RNi5^m2Gfy+~eoFRhos
3+~180(<eilwKAuwyIv$t_oHqsmfG+swh>8szBADic#gNDpifDP*t%iT@|nDR#mC;RAH(nRgEe`6`*QSm8ud|k*Z!*zbaaltSVQvse)8lsybDJ
Dnyl|s!(;RVpXZCLRGk`SyipdSH-EiR7I*ZRfMWXRia8z1*%$AwW>^27Bh#L%1mZPFyolv%s^%}vzA%HEMj&t`<ZRb24*v}mD$7WViq#XnRUzx
W)L%k8Ow}jCNR^O`OHjaC^MKD#f)L5GZUE^%sgfbvx(Ww>}8fQ3z(J6dS(r?idoDoW%e;Un2pSKW-c?EnZ!(C#xo<C0n9LF7_<`F49$UNLffD<
&|qjWGzOXm?S%F~lcAB&GH4dG6<QAsfQCY=pbgM`Xg@Ro8U-zd7C_^nsn9NH5i}N>4()*ULX)5o&~j)vv;x`$&4p$_+o844AZQ;n5gH9GffhpJ
pefL9Xg0J3S_ch;hCr*KjnF)3jHS_1ZAr5vSZXcpmMBY!CDRgY>9cfLLM{20B1@em*%E1Ku{2rYEvc3YOPHnGQfSGsWLe5By_Nt=uBE`zWeK+g
T6!#HmTXI_CBl+qskc;GQY>+nW=p>%$dX|xwG><OEFqRoOS+}X(qM_TL|fV{HI_t6YQd=>QLryq7i0=<1;v6u!Mvbb@GAHfGz-QBk%DbOs^Cyi
FDMsW3UUR@f=5BWU|J9=h!qSA+6AA2V?nK8Q;;sm7c2@&1=oT}LAc;q&?{&ad<)_QgMwtiuAowIF1QyI3RVT#f=<D^AXqRf7!^bd{soPKC_k7V
#gE}P@Z0$P{7!xyzk*-LFXw0TbNMO!Bz_J*i=WI-<yZ3S`DOe9emlRB-@)(W2k}GrvHWO$7r%$!%5Ub!^CS5I{4jnZKb@b)&)}Evi}=<2T7EIV
lwZTI;-~Qw_?i5Cegr>`AI=Zt_wu{>P5c&q6P1JtO~s|MP>HCpRBS3Ym6i%bMWOOisi`1TBq{_IkIG0Tr@~P&sO(fiDj*e|%0Z>0f>RNxd{hc5
DV3RuLxrLeQ(384R2V7^m5Yi>1*TF_d8o)#P%1tZl1fHppkh+tsRUFuDjF4lN>AmaB2dAolvI8yy(U-Fr-{)tX#zCGnnX>ArcINoDc59bsx=Xs
E={*4Qd6bL(3ELXH0_#DO@gLK6R2s{#A^CAIhs06x~5bUrfJbcX*x97no3QNCQehU$=4KWk~IyQAWg8QQIn)8(Bx@qH1V2VO@$^))2WHpv}(dN
C7Lu%^s04Lw8~j!uF6*ptGHFgDs2_G>R)xOLRQJE+Eu|SZxy*}Up1{_R@tl4Rq(2JRkcc4C9djM9jmZa?y7jzvWi;8uNqfntBh6ODqxkqs$A8q
l2)Os?p50=VwJxtT$QY{R<Wz*RqCpG)w2p(g|9kSb*qF`2R<2JhL6P;<0J6B_%wVjz6~FYufT`lYw;QQW_%339G`^m#HZtX@R9f;d?h{z-;U40
H{mn!HTZCR0=^p`hcCrP;|uVq_&$6qJ`Z1w55U*qL-7sxY<vkm9^Zve#P{P<@P+s&d?3CGpO0_BXW<+1A^3WH!mfK4w=3Oc?wWStyP93vu6Gx)
E8gYrT6TfEs$I`6eOI)L+_moVcGbIpUDqygSF(%WHSaQZwY#ug#V&Z)w#(fW?xJ@6yOdqsE_Bzh%ifjmVs@Roq+Q6aewVdt+{Nz7cFDVrUC^#_
m$Pf%MehoBsk^>i0F#S}&ZK2>FoBr#OjITcla2|@<Ydw?(U{y!Kqe-Wm<h*ZVG=U2nQTlLCM=VkiNz#fvNGYBL`)1O854)e$b@F%F-e$^OlBq%
6M{*~#AiY=8JM_Cawb0$lu5xvVuCYynFvfOCN&e0$-@L=A~PwOAWS|ch&SEa>Mir;dt<zH-d=B&x6_;Ljqo;li@X8eWN)Fj$(!H}_I7zIz0uwb
Z@f3h+vlzIrg+1>rQSAgzqiI4=gsw&c-y_H-Y{>XH^^JyZT3caGris33U8J-(p&BA@CJI5yba!BZ;Q9w8|qE-)_Z%rdEQuWd732+nnp|GrD4-N
Y5Fu^8YxYjW=M0Ssnb|#$TV}BAdQ#?N<*bF(-dj$G-?_w&7LMn)1>*+aB18$b{ZnhnWjn;r5V!zY2-9-nl6o>hDn2@(bHsU)--$?Crz8?OS7d(
(<o{1G-aAA4V}hFBcy@TOliV2UB|d%(y{D_bR;`+9pR2=$ED-k@#`pe^g5aym5yLXrX$@E>sWWpI))vaj#@{%qtj9B_;egQZXNHAd&jHe+i~dV
b`(159j%T*$F^hDG4Duq#5)2V*^Wj>wWHM0?>Ke*J02a^j(kU`BifPZn072W_8p^+8yk}iz@}%TvbosAY#25Oo0`qU#$}VUA=rp)J~l9$hRw>x
ViU08*=TG|HX|F44bG-uBe8keBy4ClEgOi9&1PZ4u?g86Y;-n0n}JQq24nNEk=ameQZ@#golVCEWOK7o*syFOHWeF`jl*VUL$b-({A>g^LYJpY
(FN%;c5%CqUD7U57p{xdW$OZW>AT!r^e$@`vkTiL?4oozx-?yYE_j!^%il%rl69fFcwMG0T^Fc}*5&HLcZs{~UF<GSm!V72h3N8j5xbyW$}V)5
yvy9h?^1Qax=3BVE@v0D3)rRYVsu%$1YMXe<Dh@gHs~1C4GIR8gYrT2AaoEj2pXgevIfb6+(FTxW>7k)9`p{H2VH}fLB=3$kUvNqgbyMI0fV?f
!XR&uKFA!z4*~}fgRnu>pkz=xC?2#9x(7{zo<Z;+b`Ua%8srR;2HAtuLFb@-&^Krplnp8dg@gJ*rbWQwZ!xo2TbwMi78Q$>McHCwakY3@3@v&V
af^;c)Z%3^w%A$REfN+*i@Zh6Vrg-(_*zUX+7=;;l119$VzIRtSUfFa7JZALMZ;ol@v}HvtSqV)8H>6_&f;jXu$WqWEW#Eoi-<+nVr22QxLNEi
3KmI=yu3)>DNm92$`j<#@-lgyJXoF~Z<XiB8|78<aCw0|R-PvBmM6*k<t6e+d7!*T-Y(CQH_P+nq4ElOs=Py9ERU0y%cJCp@*a7MJX0Pdua}3(
tK|*yTzQu~T^=JZlt;)*<$dyGdA7VwUMmlfSIR@=`SK=tww6rGsD;r2XnD0%T68U|7D9`!CDPJqk+mRNPA$C_Neimw(6VSDwRl=$EufZ1ORYuI
Vrj{>3|d$%yB11|t0mCVXc4twT5c_-mPE^}h0_9Q`Lz^UR4uTUPfMvq(PC&xwM<%gEv*(o3$EqTvT32UI9ft2Igx-!N2DYo648hlM0_F_k(bC!
WFf*3p^2bGAR;%BmB>VdBEk}ZiG)NlB0UkEh)2XE0uteg>_ko?HW8IbOC%;D6RC;dM1CUkDd|*j3Op5^f=`X7gj2w&@RWRNIwhVOPC=*QQ_iXP
6o0Ba#hz+Td8htU{VDF$bILvSo$^n$r<haeDdg04N<X!nQcvZluv6Np{S<mCIfb9fPAR9>Q`D*YlzHknWuLlE5vR&i=PBb<b&5V!oFY%%r>s+s
B0y21=um_yvJ`!aB1N;JUJ<QGS5zum6^V*iMT4S75ur#?R4LjNNs2f{z9LvruIN^TDl!$lib6$*B16%mC{W}nf)r(nE=9GXU6HJaS2QYW6_JWm
MTMe8k)ViCG%4y7QHnH0xFTE8uP9dJDgqUyicUq^K4YJ|Pu|z=i}z*wihaaBY#+Rj-8b)h_Z|DTebK&VU%4;eXYSMYN&B3A&%SBjzVF<J?<4my
`=EW-zGdII@81XR<M&bfkbTL%YG1!E+~@BT_bL0VecV1^AG(j;x9+?5efx%e!ai@Gy-(d&?@RXu`?`J6E%?@WOSnbcDsS1hu3P^t?^bh*y`|n-
Zeh3bTk@^x7H})Pb>1>=Rk!F{+^znWd+WKC+(K{dx3pWsE%8=-3%X_9x^I!Uid*e1=GJ%1zlGn*ZYj6cTi~tWmUL^rRo|j+9k<L|&aL+rf2+H-
-O_KRw~$*3pcD`eXalqYLI7oebU+xO9gqqr0h9yM04;z}Kr)~R5CCWdGy#GEg@6P=AfN$|1Skd+01^SsfFM8~pdJtl=mGQt;s7;(TtEz<7myFA
1JnX?0DXXXKqjC95C!N4bO0g&)qpHOG@uKR0jLC20kQ#|fCxag!`ETt5OIh(3>^LrO^2aF+@ay{bND#49HI_mhmAwZq3UpUI6BlF5)M0un!~|i
?~rszJ8T_J4i$%+L%|{Muyj~EWF1Nl7l(|)%Hirzb|^aB9TpBbhoHmU;o;D8=s3I_rVe3;w?o$<<S=oVIRqT~4o`>5A@PuR$Ud|mnhw2(jzj1n
;1GX^I+PuX4>gC%L))SG&~xZKq#hCu`G>4S`Jw1gd#E^s90Ct<hv-A;q2N$|s5*olf)6o=$V1Da@z8hZKBOO#4!MVnL---+5POI?lpG2Vb%*Lh
+9COnbI3fj9vTk)hpt0@rZ5wh>ByvHsxq;e=1fwiCKH`$&17cEGXa^tOhl$FlbET`1ZR3PS(%bdXr?=plPSu?Wg0T+naWIACL`0I3Cz@Hk~1xt
s7!SxHPe)d$rNPrGM$<5Ok*ZKQ;|u_bY(&^#hKhpPbMf+n#s<zXCgConS@MoE3{SD>S*=1DqBIVlva7Gv6a<|X+^hkTWzg^R#B^^mEVeN#kDe8
&8^Z_S}UMc-Rf<1wQ5@7t;AMCtE?5<%5LSfqFRNm_EtzMsnyx4Z&kGVTB)tzR$wc=)zhkK)wa4@39YbJYpb{w(aLLOw&GhQt)^BfN08&m(dGDa
v^mBcagGwljU&gg;z)38I4T?mjvmL0Bg8S|h;R%z8XO;vB}bOy%2DJvbJRKZ9BGaK$AqK9@!)82{5WD9BaS;qnPbh7=h$*2IgT7vjyFf2W6lxg
7;;28z8p=C499|_z;WTIahy0(96OFno2m`pMr`A?0otT(?lxo_z0K67X%n}3+Zb)IHh-J24bsMHqqd>jbZv$<P#dSs*(PsOwAtFoZP+$fo1_ic
#&09E;o8(~);4$>v(3{cYSXrv+h}cwHe;K<4b?_zW4A%u1Z}=HOdF}q-llAmwK>|jZQwRgox6@&r>WD`(d(RbfI3>8z7AODsB_hU>$G*0Iz*kZ
j$bFMlhkqR%yp<bPMx$4U1zE@)FJESb-X%kou!UdC$1CLG3sn}_&R2tpbl4Oud~)+>O^(yI(VJ0j!>tpQ`eE|Jay1Ia-FIUQs=Gn*TL!(b;LTe
A<Ix}2r=XuS`5L4Dnpc^*pOoAHIx`)4PAz0L%yNS5NN0{G#WAt^@cD*nIYcLVMsJY7zzz(hJHh|p~#SG=rNQUVhr7eBtw%S+fZW&HRKpt4MB!#
L%AW&&}m38L>dYV>4rW-o}t|kV5l@S7%~lYhHyj7#AxC<QJ+{$#3s5E=ZVWiYa%$YpD0ZHCZ-eViQ2?tVmy(ZI8AgW;uFh>-9%ubJ#n2#O-v^K
6UB-5M0FxJF_`F294A&2k%{occH%bCn3zu_CrT5aiQz<kqB8NCh)%304imkJ=EQwsGZC8jPLwAS6SIi`x0jpEE#roAJGgn=Vs1RQiJQW$<VJDZ
xry8wZY?)~+s2LNR&Z0f&D=O{5jUUP$qnI_bF;WT+(2#`x0)NvZQv$z>$nlzR&FM@gd4=|=jLz=x#8R{ZZ|iKTfoib_Hl!`rQ8f|3pbKm&rRYs
a$~qv+;na~t(KNYi=jo*vS}5xE?N<-ffh_lq@~cpXsxtzS`ICa)=R6WRna<V(X>ojAT60zKx?A4(@JS+v=CYyt%nv*%cW(|qG+A8YFaa`kd{OX
poP-XX(hBaS}ZM}RzvHfb<-+oS+odR0xgKvNGqn5(OPKXv{YKVAIneZhw;<<f&83)6hE||%#Z75@FV;A{GfgcKdB$W&+NzZ^ZF6|)P68Ork}+R
?<evD`f2>=el9<npW6@Mr}e}6iTxOURzH;=+|T1j^fUSK{Um-!KZu{wkL2g~<M<i<P=0bhhac5X=Lhx^_+kBQer!LoxK<n?ZWE`9tHp8R262|S
L>wsY7w3qJ#Npyjaj7_4+$RnY7mIVn9pW%?jW|i%E{+seiBrUl;&^eFI7D11&KLKHgT&?HOmVX~R$L)Y6Ss<^#dYEYag4Z0oGz{uM~Pd+iQ;;3
sJL64CoT{Ni+jZx;xchLrG=7438l1AN-5!#6iO;3j8Z~rr-V?_DXo+;N+u<WQbFmaL{PFRos=p{HKl`+MTw+zQ7S3XlnhD}rH~R#NuU%{8YoGW
KuQ25nbJrpq9js+C<T;eN(?2R(o3nM<Wk}&HI#lzAElNOPsyRwQ+g<Qlvqk+uf3PhtLr88YI@PV)?R%tvDem%=(Y5sdbPdeUTUwp7t?F%#q}C`
>AlKcb1$}6)l2DB^wN5bz4%^lFSu9I%j%W&GJ5^Jz+QH*v=`Lt=>_!qdYQfQUSTi4*U<~>b@f7e#l75Kc(1dU*DL7d^on|+z3yJ}oOTX1XPKkU
spl|rra9i6U=BX#oMX(%=74klIq4jG&NBy^6VGwyTyu~)#T;$UIESCp%@OA8bI3Wz9BfWF$Di}f0p{d$%sJ~EdQLM(nlsN~=Tvi)IozCKjy|WH
L(JLch;#Zm@SJy!H7A*a&bj9}bD}v09hr_w$D=dTIp}<JRyrshjt)Twrqj_$>BMvjIyIeuPDZDt1JI%Auyimw8=aTVO=qCv($VM$bZj~&or%su
=cgmlG3oep6gml=o=!<8qQlcc=s<KxIusp{4o-)m6Vj>ZG<0%0Ivt0OMMtFb(AnvXbS^rELD=ADFf~{k91OAsHG`Bv(O_e6H+UM14EhEUgTKMV
plJ{?$QaZORt86dt-;M8ZBQ`i8AJ^p24jPn!Pg*Q&^D+V<P6RR3xkWn-k@ZVG>98?42A|TgP=jnU~cd+I2kMrDh7FjvO&V&YOpgH7`zQ)23>=E
ASqB0Xbm(5Y65A2=s;E=JkT2`2$Tdm1Hpm3Ku#bq&>biX6b1SNp@ED*WFRF_7ibQ&2dV-If!IK8pdk<yNDm|j;sPy!%0Ne;G>{(%3WNo+1BHQ}
KwqFZkQoRG1O##e<$<n1b)YQ}6G#lC1|kAYf%-ssMlmCo@yN($JTqn)g^YJbHlvg=$tY(`GhP{)j8R4<Bc1WhNM(F7#u?R&Uq&LMo-xd*WehU@
8Oe-IMk^zlan6WjoHDi<?TkZ4ETfsR&uC=qGL9MXjAceYBam^+2xi<f78$*aYeqPuld;O^W~?(V8KI0+z%QT{Fbc>7JOT;<lYn@@IiMY|4+sWa
1G)jrfNa1spcpU>NC*4_>H*_`K)@xS6R-$~1)Ks}0lR=mz#*U!un7nS+yZ(5tAJ#{H=r6Y49Ew(1IhvOfN;P)pdYXfhz1-3ngQE@T)-=!6fg@&
1bhN20fT_jw07Dt4W9;1`=-^?lxg!cW|}!In-)y-r%}_^Y1p)LS~E?arcSG-{nLPH`7~o1J8hb_OrxiH)52-pG;ta-?Vk2dgQn@zifR0`VOl!P
n&wQ4r)|^7Y1cG#nlP=OR!-BV!PA~;_OxW$IE|Y|OxveL)7)vvsCkq-iW()1!bg>(zEQ`heiS%L8^w&WN3ElxQQ@d<lrf4QrH+C|HKXoP@2F}N
GD;prj`Btgqw-PpsArTk3LWK-B1UDS#!>sIU=%mX90iY3MqQ)YQQfF>ls*a=WsPD-#iN!{)2MV5J<1t{jS@%wql!`Iv;LX(40tv@OP;yU=x6)0
@R{+9d-go5p2^S9XZkbn+3~D<<~*aG&Ck+j<}?1;_AGcNJwu+o&+2E;Gv!(P?0!Z*^PgqUhG)z(>skD4eTF|1pB2x(XU((g8T?FrmOmSx5zoA5
(X-_l`^<h;KKq|x&xB{2q+8M>X_SOYA|&yWAW6BTN>VE+kfca5C3%u$Nw1_q(k|(e#7TlBA(BW*jigXgCaIR>OOhn1k_<_Qq*c-+>6b)H!X$x`
7)hn1L{coNlVnNKB?*#TNwcI+(kW??1V~~fQIc>;k)&QyAt{w4N^&IGk~B$$J>A}9kF^Kcd+izaa(k}5$R2L*u(#VI?6vkJd#OFk-fs`E$J-n1
srD*+g1z1zWpA~2*+cCG_I!J>J;&Z@53@(w+w95q8he_((jH@Pw)fbB?Pc~%d!0Se-eQlohuFLAdG<nkw!Oq2Xz#N(+T-li_7r=HE!5U#E4Rhi
a&2|Cep`dB(3WHiwpG|VZBe#tTdl3f7H`Y5wc1K->9#Oiq%Ff%ZR@fn+5&9Nwjx`QE!kFJYqVwAqHP_vN?Vz&-4<d?we{KRZ8^4BTeq#smT8Ny
72BF@fwlx&zAetyYpbz^+tO^Mwia8m#6%(~@sp@Xj3sgsPl=wyQX(R8mS{@sB*GFGiJL@FVk6O(I7-AM))F0ww?sx_C{dI6NTelZ5=Duu#7m+s
F_1_}d?gAJbBTb&U7{tim556mB)SqSiG@U8;v^B3*h@4dt`Z@MsYFTQFOiTKNmL~s5_yRYL<1rMae!z;>><t&afm3y5n>C`gg8OOAX*SRh%rPR
A`S6}s6Y%LJ`f3r6vPi=1W|+dLL?!o5JQL=L<u4X@q#EqOd*~SS%^Hu8)6PohIl|^APNu@h$Tc9A_#GX=s~O?ZV(}e0K^4i0nvfDLxdsv5Nn9@
G3yv}EIkGsE06uhv}4k-`&fGnITjuxj(NxSW6rVlSbU5+)*r);3CGT3?=j^VbgVwc9m|i6$BbjuG5DBz>^Wv08;)hi_+#|3=-6`1J$4)ukKxC<
W9YHw*mX=kwjJ}2k;j5#$uahreQY|WAN!6K$G~GTECAL7ON6Ds+F_xvGFT@p3swP(hQ+~ZVfnBgSP3i~)(T65CBqtEL9jwtA1oJE4~v0C!m3~y
ux?l-EDF{E%ZBB_dSUUf8dx(d0agSHgoVJ$VX3e-SRE`D)(^{pWx~2(5wL1l3oIR03JZe;!wO(Yutr!4q8U+(h(d%T3J`sWOhhXp2@!*+MwB4}
5&4J?L?t2)k$`ANbRlvP!H5z>1fm|%h)6?ZBYF@;h)_g7A_EbIC`8mCq7kWxCPW^h6H$%`K*S=d5G{ygL=d7B(T&JKBqG`n6^M95F(L$!h3G{z
Akq<$h&n`ft~{5Y3(n=`f^uECvRq&;H&>eL%$4Liasj!VTzW1#*PN@*HRbAZX}PFeZLTpFnM=(@<Wh1qxrSVEu0I!^%g%-6vT{YazFcN5G}oIe
%=P37av8ahTzoD$SDkCmRpr`pak->iYpybvn2XIN<YICyxr$uhL-3*guz1KkoFAqSt%vTz=;88^e%L=09%2vAhvP%;q46+(2tRxtRu9#O(!=)Q
{SbK=JoF!u54VT=L*k+LFnowUydE|W<%i0{`r-Q!dYC;lAMy`}hsQ(wq4=<SNIhI1#t)r`_QT}i^pJg6KGYrp5C4awyTBdnPIBkCW8HP`es`EV
-QD6YbyvH)+?nnOcfGsMo$HQq2f35o4emmBhC9+-<?eR3x=Y;Q?lgCbJJem~Zg+ROE8NlUEO)WH$(`s9aL2jx-97GFca%HZ-Qlium%H2CsqPSW
ue-(_@6K~4xC7lq?q+vFC_K~`stlEcnnO{c+)ziTK9m*;48?@9Lq(z1P*12jloSdLMTGK0WueAUN+>wg6{-ytgxW)Kq0CT7C^=LW>J2r7%0qdf
$WTqFI}{X34P}JlLv5kLP(`Re6c$Ph<%FU`O`+0IKqx&_7wQbPgo;C1q1aFWA)F9Lh$Pe#DhP#yGC~$1mykk8CbSZo2;GDpLMfq$P)&#;#1euD
{e(tB8zG&LN5~}P6A}sSgib;zA(~K2C?+%$vI*scctSrw2OtNq1qcF+01g0UfEvIRU=9!gSOBB}ngB0=48R`X3(x~N0Tcnk00V$2Kn$P)a0h4u
JOEYzNq{cE4`2h32N(kc07?KyfD1q!APO)8NC7MX-T)1N9Y7YK5AXpf0Gt7a03m=lzy#n1Pz87bv;YzSYk=A|aND!3-qvk9w;|i)ZPYe*Td-~4
Hf>9{8Qb`6;kIoXz0KKXZsWGi+mdbXwrZQc4cLZmleYESj%~~~dt0_`+_r3sw|U#hZNfHu+qJFTR&4vXLEF@A_qJx6xDDF|Z&S9F+rDl2wqYB)
&D!Q~Bet#EqHS}wG@F-=$OdN9vo+bSY(h3H+ncS<7G+zq@!8C5el{}Olr72DX1lWi*|cm=wkn&L4bR49GqT0m)@*sUF&mZ5$);w5vmM#GY)CdK
Tbb?8wq*;l+1c1^bT&6zmTky(X6v&l*`RDiwl5o+P0nUzW3uhp!fdxRNm?Tfm9|OqrG?T6X|FUzS|tsZHb^t2<<dB5jI>mmEp3tpN-Lyk(tc@_
v{;%eZIOmc>!b<NPHC#NM;aupmS#vBrSZ}-X|l9S8X~Qg=1JS7k<tQbku+M`D$SABOT(lc(nM*AG*;Ry&5~A11EhV@bZKp*AW{~ojzmO4Bf*il
NK>Rg(iv%qq(`zMIg!LjP$WJQ87YrcMG7Oik+ev5q&3nU>5H^S8YB6U%t&dZI1(F)jwDCABjJ(yNK8C2-W@NC*TtLTnemW#f4nFj5l@Zh#slJ2
@%DIVJR{x|uaB3<yW$D)*mzsKIvyC$iKoOP<Hhm5cyK%~-V(2j7sh+yY4PZIL%cQ~9?yy=#pC0p@s4;@JU!kUFNjyfTjTlhpm=AzBpw$}j%UZi
;x+Ncc%3>)9i?tlH>u;)Y3eF<n7T_{q|Q@ksms)T>L7Knx?f$c&Q|BEi`CugaCNmhT^+A(R=2C8)ye95b*DO1ovSWXm#Q<>f$Cm$qPkYys*Y60
svFgn>Qr@#x<cKcj!{RbThuk`1a*%(K%Jp3Q5UFl)FJ8)bsMM`)D3C?Rf38@C7^mx3@98F2#NwFgEByQpj1#WC;}7*3I*kW(m{!!EKnz?3Dg4W
2bF<pLDirFP$nn|lmf~Jg@Iy0(VzfOF{lDm2Py^ifZ9Qgpe|4is2o%Xssc5GIzWA(R!|x!7nBW307Zg=Kp~)bP*FFu+uhCShII?O`Q46gS2wp?
+zsjGbvwJ^-GXjhx3ZhwZRl2YW4q1Wlx|wLu^Zp5=r(mzyVc#8Zd*68Ti=c7CUsl8(cPMET{p7Z-c9I6b!)rH-Ii`vx3?SIE$Q}kGrQ&8fNoH?
w42@S>6Uc^yZzmaZr&&SQ~7E5)PLGO8K1yU@2BJw^-2E3d{RH%pQ2CcC+QRYiTxCRx;|l_{7>Vj{ZseJ{1krTKarpEPxhzv)BMT(1b?bO>7V{j
?6PT@zN}alF7uY%%aCQ}vTPZ=>{+%hqn7o{gk|Y6YuUdHSVk_}mdVSSW#ck#S-nhI<}Qnt;meL?;<9cTy=+<bE`yfk%Zz2{vTK>YELc`9)0WN4
m}TcOY+1a_S*9+lmhsDmW$iL)*}jZe1}^)S*~^k;04bf+MXDvGl7dL}qz+OYsgsmK3MO@vYDj^kG*Uk)i4;oeB~_8aNnxZ!QZ*@=R7vV1MUxsy
k)&o)DJh>+PRb<}ld?(eq<B*JN9E)CG5e@}L_a1U_mAnv?W6t?`M7+{KVl!%kL}0rqyLfl_<Za?av$A~{72{G`?34zePlm2AODZX$ND4n(fn9`
ygu3=iI3Jt@?-Jw{z!i`KAs<|kJ3l*WAJhQ2!9kljvu3s!^ij|^ilj6ew;qaAAyf3!UCa;@I&Y$oDh--6NCXm7U71_MtC9A5jF@xgaE=8p@#5A
Xd&DYG6+M2DMA9_jL<{)Ba{%92oZ!7!W^N4a6~8|d=X*@YlJ;Q2;qrPLAW9`5XJ~Oggn9sp^0!os3JTN!U#Kr6+#^0gHS{`AaoIC2x)}Yx9?l@
4g2<gv%lfr;%~^e;M?=f_!fRcznS0OZ|t}7+xkuXR(xZ=3E!4)^0)n4{f+;&eUrX%->PrJH{~1gt@);Y8^5*R$Zy>@>YMg$`bK~2zs=wDZ}~U)
oB!?p27SxEUEjQK=QsBo_$~eBd^^4+-+*smEIt+$3yEdK(qhT6+*n_%A=Vn}j+MtMV>Pj&SY|9emK4j01;pZF(Xr52S*#*f8!L|W#~NcTv94HY
tU6W~D~R>Pnquv-&RA9~C6*Y=j|InKV-c~iSZ}O3))woCmBgxI^|8WOP%I`E84HhP$5LYnvAkI9z4V@V@4T1a<L}+~<a@_G;a+l&xhLJb?s50B
d;dNCUVM+fr`~(-k@v!T)V=7QcJI3v+#~Ki_mq3xJ?!3e&$@@)Ywj8MhI{tC`5u0+zc=19@3r^Pd(OS(9&oR?x83vZRrjEK<vsA;de6NF->dKW
_x5{IvN;)$EKHUq!;>w^)MQ+;KADs3O?D--lNHIxWN5M^nVxJ*HYO92#mS&#X0jt0ovcdMCS#KQ$-HDwGB;V5j88@+E0bBt?qoqSFxiw$PNpPV
lVQp7WOXts*_q5p<|q4-vB{cbdonFqnhZ$>CySDa$%bU#Fn(Aw%pDdE6Nb&hpkc(YbC@-(9;Oe=hM~ijVfL_U7&+`1h74PWX~Xhi?J#H9Ka3kT
4TFaT!^C0fFlE?23>$V0qlXp4%wh7dXc#zb7{&~Hhk3*LVZg9)m^3UN<`3(JvBREW+c11sGE5y-4l{<`!>D0VMYQ5k(XZH6q$=(eg^G1Wrs7yp
tC&=TD}EKtie*Kv;#^Uwm{kNTJ{9eXK}EdcRne{3S0pN~6{U(zMY`fvQLGqOL@J&Yy^3i?sN!GIs905GD-IR)ig`t#;#<+GSXAUIP8HRPT}86u
Qc<oLR>Uga6`hI!JO|zZ4}pilyWn~7B6ue}6kZ6=h3CVI;o<OZcoMu09tCfMx4<LdHSh#@G`t<246ldR!V}@G@JM(dyceDcFNK%Gv*G>lV0Z?+
1RenIf%n0K;AQYEcr!d6UJXx&r@|}YvG7KC6+8{z1doHqz#HHx@CtZEzAj&$FU&XPTk^g6?tFYcG9Qo+%ctg(^I7?vd~7~CACwQtr{@#%8Tq_?
RlX))nlH{b<lFN7`ObWEzBS*I@5)!^>+@y#f_zFoDW9Fs&Bx^<@`3sAd|EyspPA3k$K<2(!THd9W4=A#m+#0|=WFvN`J#N>x$T^FE;^T;^Uh7@
sB_mj=v;SBJ13p1&SB@ibHusfoO3QY7o0QBE$5hX&pG5=aZWg=oNLYj=Z<sux&NGeu0GeF)6d=K;B)gi`dog_KWCqd&++H>bKtr2oO-T3SDq8k
z30$#>pAvZc+NcMo=eY>=f-n?v?dxG&5Jfhi=x5NglJo|G#V03k9I_>qfyb!Xj8N>8W2s6_C)KWanampceElJ8O@5eM$4k%(UfRsv?>}M&4{)~
OQNCCv}i-LI2sg9jP^xqqcPF^XiKy_8Wv5Bc10_r5z*{uZ?rBNAI*t2M+>5X(WGc$wYpkXt*KU2i>me2(rR6`q*_@mu9jD8s|D4nYD=}R+Fb3d
_Ey`gUDbwaceSzFQ*Em@RXeJ!)&6Q$HKCeYO|K?bGpi}pylQGSznWCdsOD7Ds@c`VYJ4@c8c_|ZhE-##fz{}0KsBlwUX86rR)ec?)sSi-y@MW4
PosCz3+U<eIC?5QhTcstqQ}xx=*9FddOy94o=A_Nm(%;`k@N(5G(Cx4O7Ed3)1&CU^b&doJ&@i;ucrslGwF5oc6trHl^#UTrnk^*=~?t(dKf*Q
UO{i9=h4II4fINS6TO<ALl31_(VOWZ^jvy+IzHW<E>4G~^U_u6rgTZVCmoSaNVleI)0yeObX~eF9hA;W_ovI#$?52HZaOsGn66C6q*Kxb>5g<m
x+0yE4oMfLJJYf0)O2t<J6)e{Pba0L(tYW&bYwa)U7GGqXQTttE$NzcSGp*jmX1qTr<>E^>HKswMi*m*alv?DY%t0gQH%yg4&#V1$5>+gF#;Gh
j2p%PqmPlqh+`Bnb{G$gDaIKigVDmMV1zKf7;B6n#vLPp(ZeWU#4w&1dyEst1fz|S#Ry|mF;*BKj1EQ$<BBoH*kZgfA{Zr%JVp~^hH=37VJtA}
7(t9}I53<UZVl&z8^RUgkZ^xEIUF4>566Xz!d>CCaD2Ep+#OC2_l1+fQQ@+1Zn!aA84eBCgag7E;g)b-xG7u}4hz?ZgTvY3_HazNAlwm73HOE*
!;#_Aa8EcP91$)F$A$~To#E7QT{tM56>baXhnvII;qY+EI%%D~&Rut{d)BS%=5^pYd>yxrSl6#B*9Ggcb=A6NUAit_hpdCv(d*cC|GIPCux?u?
uG80f>x^~dx_#ZZ?pWuqGuH|0v~|h4XkERoT}Q2B)}ia*b^JPV9k32t7p}|Kb?b_C);edMx=voVtee)|>)v&r$J8V3QSeB5lsrBjbC0q|!ei#~
^_Y14J&GPFkCDgIqwbOMsCwi)1|DyZyhp|3<uUYlc#J)=9yO1aN6=&Maq-xC+&mf{VUN4V#v|m>^ayygJ+2-*kC;c-<Lt5UIC`u+A|8E@wa3Au
=MnYjc*H%H9w(2~weH$<O}iFd!>(D^zH8pK>sodVy0%@Du5s6@Yr{3=8gZ?;W?Xx&1=o;k$u;1bbM3gsTq~|E*Mw{BHS(HzZM=qF3$MM`%xmX0
_ZoODy(V5;ua(!>Yx=eMT7Qkc_FuEF;n(78@U{Hfea*jCU*oUI*Y;}wMUCQ5v84D?tSLei6^c4VkYYjcqgYXVD5?};iU-AxB2H1Hh*Fd(UKAUO
J;jrvKoO%TQA8-V6mN<N#fhR#k)>!-<SAwp2Z}Srlp;gXqR3G+D2^0!iVj7JVoY(R7*gCRdK3wYG)0%<LNTJaQ4A=O6n%=NKt$j#P!ebh+yt@$
1A&J?RbVF&7Dx%q1v&ypfsa5@U?mV2$O()E8Uj~=tw2EFEl?Ba3!DU!0uzClz*?Xn@D;cSGzCTid4amXOCTt)5ts@j1kM6IfwI6)AS$pB7z$(r
?gA}=kicG`BJdPA2y_Kz0%?ISLzQ93kYp$^yclu}Glm62fZ@W>VTd#A8QKhIhCIWZq0I1R7%(IlJ`5Fx7Q=}l#;{|!GISZ13_*qsLxkbL&|nBN
tQq<YcZMfJkzvY^WvDUy7*Y%)h91L>A;hp^I5IRDwhU2*G{cyo&hTfLFk~1W3<ZXNL#<)hkZ4FXj2kKq--ba$vf<ZIZ>TnW8qy7;hD}4X;ndJ>
Xf_-g;tjiob3?0P+Yo7pHS8N24abIV!=)kIuxeN|1RHJ*{f1D(x}no>ZMZk|8kP-#hFrtEq0sPbcsG<9rVW{fV#A{$-!N;KG-MlI4dsU8zv3VM
&-;h`bN@~M>VMV0`JeL-{pbI~{+0iRf95~nU;l6W*Zf=mS^waF&_Da%@~{23|LgvN|BQd>zvrL)kNPM4BmZUp{(s-U{2%d8{73(j{=NT_f9yZy
-~BK8cl-<gasTvx+CTnZ@bCN=|GWOF|CoO}xquu;&LpRi1IhK|4sr-NncPdRBA1ez$T{R_au7L{+)XYfXOUycjpQ<NJ~^CRN$w-}lM~62<Z^O0
xs_Z?4kkB~tI6r)cyh%-`k;C6IyfB^55fn7gZ#nf;CIkHs2<!7CI|6@@j>9AbZ|U)9<&Y;2kV2#!TjKQP&?=yd=K^qnS<>??x1t<Ke!)M4q^w>
gVe$D;C;|IC>)#*h6ka8*+KN6esDSX9P|&e2fKsd!RX*{P(ElMJPuX|$%Di~b|JP9UYITn7S;>9h5kZop}0_4I4#^4J`2x<_(EtQxsX{{E$kO2
3&VxNLUp0H&|dg1JQmIiw}s$BWFfzhTG%Ws7e)*7h1x=Sp|Q|icrW}Gt_z2S+(LRGun=7sFU%IU3yX#3LT91AP+GVw92Z^-|Akz{Dxwx~is(nY
BjOR`h;2kN;u=wm_(U`!CJ}*%e?&WC9ubb%MWiBb5v7Pu#3LdSF^I@UEF-EB$B1skGa?!>jL1YRA}SGwh+jl2VipmK*hi!z?h)mPO++H%5>bfw
Ml>U)5y6Oj#5$rLagOLkydq)|qlkt+NuR4v*H`Nc^>z9ZeV4vL->+}gN9u$1G5Roly}ndmr7zIu=+pF>`ec2qK3pH657PJPTlC%fMtz_@S|6g1
(>Lim^zHgyeX+h$U#73oC+M^Esrr0<o4!Zitnbu^>f`kR`Y3&hK2M*h&(@dgYxPC?3Vq!?YTh(Yo43vr=auu=dG@@29zHLg2h2<6IrENr=R9{_
IuD!|&BNw>^Q?Kyyked(Z<(jho9EH<`g!uaeI7rro=41U<|*@rdD%Q@-Zjsg_s%oth4avP$h=^lG4Gk@&%5Wr^YVG)Jat|>kDOP{<K}Jiq<Q+q
=Hhh`yjWipE@Btoi~PmqVsz2GIA0_#dKc4+{YB*>bn(0>Uo0+u7txFRMdqS)F}z4$94=-T-HY(W<6?JFz4%{5E=m{6i}uCf;&zd}m|t`*QWwXI
_eJ2McCo#PUwkfB7sZS5MdKoOalPnYOfF6r$%|aVCgGdVPq-yi5~2z7gi^vGVVDq3SS2J9nhEcOSwbYCns86(C43UL3HgLqLL(uWuucdi3=)nB
<%Cm0At9JBPDmvz5}pa|gk3@=p_}kes3lwyrU~(cR>C7;nUGExB?J<R3Fm}Z!X)9EP*3<JbP}=&`-J<zZ{Rs_7#I#L2KEE9f!08Ipfb=M$P7dW
LIdf6>Og6rJ&+m*4`c_91OI{Bz<gjgup9^u<Ok{l&4KB_df+_p9T*S12jT<$fvLh<p`egcC@W+YW(p65m%>CLuTWITD3lbQ3Uh^~LR{gbuva)L
v=m|rXN9f8P9dt$RtPHe748a4g|)&}p{o#97%QX|>I#2_3IT?IM1Uf&5@-p`1Zo07fulfH;41(YFbm)X`~rXh!vJQ$GY}d$4de!X1IvNtz;vKG
pdMfk$Oq^H0)vbJ$>3*DH1HaX4e$no1I$6`z;{4A_#TK4@&^Eif`h_g;Sh1KI9wb=4kU+^!^;8Z&~xxP937GlPKT)j)<NsgbqG6{9oP<V2f0Jt
;qPF0Ks+=a9uJa-%me2E^iX<OJ-8lX53~o}L-1kvKzx8cR3E$#-v{)A`l0<`f4D#7ANUUfhyg?aVgqr4$U*oZeh^5AB!m+J3c-euL(n1W5RZsU
L?<E?v5J^Q5F@M++z4=lIszX7urOF`EIJk;i<5=Uf@h($U|K{it`=*Hwgue6ZXviJTx2dj7o&^P1@6LkfxK{DOfRYz>5KP;{DOXA07-yIKsq2K
kQE3F<Ofm&QG!H4ydY-~G{_u;4?+l8gg`<*A*PU4h%6)*G7Le6Ttm1a;ShI7JwzW;5K)L=L_Q)X5tc|yL?$8>X^KEat|DZSw@6+@FA^AWjBG|Y
Bcl=2NNvP6VjM}1Oh>3A;F0x6f5bn6FnO3nOe`iN6OxI}q-U};VVX!yswQBQvq|2>Zz4D;oNP`wC#e(H3GC!{5<D@UU{Ag$>XY`#{DgiIfLXv?
U^*})7#EBT1_yJ5X~INdwlHECGz=Za4?~D?#7JT=F`<}M%q^xDBaA`DP-DC?=a_a(JZ2vQ&@t#dbSOF*9gmJkr=+veiRs*Qa5_Srq7G7Ls-xB6
>V$R3I&U4j&R(alGuTn=G<G06m7UMdX$Q6A+L7(#c6d9-o#YO4C%R+Z+3tXM)I05+`3`-@zXK4u2oZ&*LWrTy5OZidG(buqHIO1m8zc@A3h9NU
L-HX3k%&lAq$*Mv$&9o{nj_tj97&cWOj0Qcmefl+CMlD?N#Z1S5<MxORA72AU6?vdLM9{=lu64pYDzW5ns!a(CU=v)iQg1(A~-3W9!?V{ixbAF
<0NuAIi;LfPB5pM)6U7~G;}gLA)T5|QKzeu)`{x`b}Boqo!m}xC%RMK>F+dnGCU=o7*CR?%M<3Q^Avg_J*}QxPq3%jlkVyF1biw!EuWlE(kJRu
_UZdHelkCypW09Hr~8xsiT@OkB1kQyCQ=<KkJL#DC6$trN!6r&QbMVu)KiKob(PXefu+V$ZYjIeUWzXTm}*QprX*99Da=%8$~48AqD|$dbW_Hu
;}mi#I<=kRPL-$BQ|~GG)O@NxHK0;ZU8p=%B&rq_j4DTUq;gVCskBsJsx%dys!tWDLR3|%I8~;qSCy=4S5>THRz<6@RpP33mA&d;H6U}4UC1zG
B(fD*jO<5dBtw!($-ZP@vNjo=EKe3FW0YCSGG(PQRoSepS9UB@mQBmLW#KY+nZ0aZc0hBWLC`X2Av6@44ef_!M0=t|(XeP>v^3fs&5u?{W28;e
G-;x=RT?d=mqtu$rb*MbY2!3?T0M=QMo@dGS=2geB{i4YO^v4(R8y)=)v#({wY8dDEw5%+YphY$K5M5n)>>`Nw>Dfuu0_|hYvQ%^8hmZP27o)j
Dc~A#61WN+2JQnlf+NAD;9PJqI2+s!jt3WnGr}$5m~c}#DqI%M3nzvv!=d5caB#RgoF1+ZCx|1&CE^}&kvL1-CXN#aiaW)r;#zUDxLO=8&KEa~
E5;$?oN>^&Yn(Q&8yAi<$F1Yoaq>8NTt4m}SCCuCS>!NsBsrDbO)e(~lyk~W<+^fVxwo8LjxR@;Q_NlFGIOQ5)tqe(Hy50H&PnIEbKp7m+<dM-
Cje{!UH~zGB|sG*4Dbg?1Y80}0lk1@KsKNqFb{YLL<C9#JAt6US70qr7Z?n522umJf#$$;;5?8Y7!WiFY6LriAi<O1PLL-!6eJ2_1;2t~!Lndp
&@ZSMYz#&QErY8;)*x)~Hi#U24o(NDgXux{pnR}CI52D&Rtz_WA;Xv9%`j&eG<+If4YP)0!?t1FaBm1WbR1d^F^8f<)*<ascPKn$9#Rjrhu}l^
q5TklI8ZbwCKMTp5XFk3M)9L4QamZ56kCchMVjJH(WfX>JSrj;n~G6Is^V7Bt2kCPE2b6Mig3lcqF(W@2v{sEE*2e&lEuqnW|6ZPS|ly17GI0A
McX27v9}mpBrYl!pNrE)>mqisy9iz^FRmBei}J<$Vt$do2m
"""


def main():
    n = 256 * F
    w = (n - 1).bit_length()
    raw = np.frombuffer(base64.b85decode("".join(DATA.split())), dtype=np.uint8)
    bits = np.unpackbits(raw, bitorder="little")[:(P + C) * w].reshape(P + C, w).astype(np.int64)
    vals = bits @ (np.int64(1) << np.arange(w))
    firsts, sources = vals[:P].tolist(), vals[P:]
    partner = [-1] * n
    it = iter(firsts)
    for i in range(n):
        if partner[i] < 0:
            p = next(it)
            assert partner[p] < 0 and p >= i
            partner[i] = p
            partner[p] = i
    partner = np.array(partner, dtype=np.int64)
    ids = np.arange(n, dtype=np.int64)
    a, i = (ids % 256) // 64, ids % 64
    dig = np.stack([i % 4, (i // 4) % 4, i // 16], axis=1)
    verts = np.empty((n, 4), dtype=np.int64)
    for t in range(4):
        coords = np.empty((n, 4), dtype=np.int64)
        for c in range(4):
            coords[:, c] = np.where(c < a, dig[:, np.minimum(c, 2)], np.where(c == a, t, dig[:, np.maximum(c - 1, 0)]))
        verts[:, t] = 256 * (ids // 256) + coords @ np.array([1, 4, 16, 64])
    # neighbours: vertex verts[l, t] is joined to the vertices of line partner[l], except itself
    owner = np.repeat(verts.ravel(), 4)
    other = np.repeat(verts[partner], 4, axis=0).ravel()
    keep = owner != other
    owner, other = owner[keep], other[keep]
    order = np.argsort(owner, kind="stable")
    nb_sorted = other[order]
    starts = np.concatenate([[0], np.cumsum(np.bincount(owner, minlength=n))])
    hi = [owner[owner > other]]
    lo = [other[owner > other]]
    for j, s in enumerate(sources.tolist()):
        nb = nb_sorted[starts[s]:starts[s + 1]]
        hi.append(np.full(len(nb), n + j, dtype=np.int64))
        lo.append(nb)
    hi, lo = np.concatenate(hi), np.concatenate(lo)
    order = np.lexsort((lo, hi))
    sys.stdout.buffer.write(sparse6(n + C, hi[order], lo[order]))


def sparse6(n, hi, lo):
    """sparse6 of the edges (hi > lo), sorted by hi then lo, for 62 < n < 258048."""
    assert 62 < n < 258048
    k = (n - 1).bit_length()
    prev = np.concatenate([[0], hi[:-1]])
    jump = hi - prev > 1
    m = len(hi)
    total = m + int(jump.sum())
    pos = np.arange(m) + np.cumsum(jump)
    flag = np.zeros(total, dtype=np.uint8)
    x = np.zeros(total, dtype=np.int64)
    flag[pos[jump] - 1] = 1
    x[pos[jump] - 1] = hi[jump]
    flag[pos] = ((hi - prev == 1) & ~jump).astype(np.uint8)
    x[pos] = lo
    xb = ((x[:, None] >> np.arange(k - 1, -1, -1)) & 1).astype(np.uint8)
    bits = np.hstack([flag[:, None], xb]).ravel()
    pad = (-len(bits)) % 6
    bits = np.concatenate([bits, np.ones(pad, dtype=np.uint8)])
    six = bits.reshape(-1, 6) @ np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    head = bytes([126, 63 + (n >> 12), 63 + ((n >> 6) & 63), 63 + (n & 63)])
    return b":" + head + (six + 63).astype(np.uint8).tobytes() + b"\n"


if __name__ == "__main__":
    main()
