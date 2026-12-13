#!/usr/bin/env python3
"""Standalone exact finite verification suite for the transitive reduction,
local-degree boundary, quantitative Chollet square inequality (3/50 gain),
solvable-coupling transfer, all-degree squared reciprocal packet inequality,
Goursat quotient classification, order-four rational SOS certificates, and
alternating-group operator boundary. Pure Python standard library (>= 3.8),
zero floating-point literals, zero ordinary divisions, zero assertions.
Stabilizer, catalogue, interval, and order-four polynomial certificate components
incorporate exact data from Peng and Wu (2026).
The original licence follows.

MIT License

Copyright (c) 2026 Qian Peng and Peiwei Wu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"""
import ast
import json
import base64
from base64 import b64decode, b85decode
from collections import Counter
from fractions import Fraction, Fraction as F, Fraction as Q
from functools import lru_cache
import hashlib
from hashlib import sha256
import itertools
from itertools import combinations, permutations, product
import math
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import zlib
from zlib import decompress


def check(a, msg):
    if not a:
        raise RuntimeError(msg)


def digest(x):
    return sha256(x).hexdigest()


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'), ensure_ascii=True)


def ast_audit():
    tree = ast.parse(Path(__file__).read_bytes())
    allowed = set("ast json base64 collections fractions functools hashlib itertools math pathlib zlib".split())
    banned = set("eval exec compile __import__ float complex from_float".split())
    counts = Counter(dict.fromkeys(("assert", "div", "inexact", "dynamic", "bare", "pass", "imports"), 0))
    for x in ast.walk(tree):
        counts["assert"] += isinstance(x, ast.Assert)
        counts["div"] += isinstance(x, ast.Div)
        counts["inexact"] += isinstance(x, ast.Constant) and type(x.value).__name__ in banned
        counts["dynamic"] += ((isinstance(x, ast.Name) and x.id in banned) or
                              (isinstance(x, ast.Attribute) and x.attr in banned))
        counts["bare"] += isinstance(x, ast.ExceptHandler) and x.type is None
        counts["pass"] += isinstance(x, ast.Pass)
        if isinstance(x, ast.ImportFrom):
            counts["imports"] += x.module not in allowed or x.level != 0
        if isinstance(x, ast.Import):
            counts["imports"] += sum(q.name not in allowed for q in x.names)
    check(not any(counts.values()), ("AST", counts))
    return dict(counts)


def negative(name, test, *arguments):
    """A mutated claim must trip the specified exact predicate."""
    check(name not in controls, ("duplicate negative", name))
    try:
        check(test(*arguments), name)
    except RuntimeError as error:
        check(error.args == (name,), ("wrong guard", name))
        controls[name] = "rejected"
        return
    raise RuntimeError(("mutation survived", name))


controls = {}
# PrimGrp 5.0.0, degree 2..32. Last field of the original rows (lower
# witnesses for base minimality) is omitted. Only upper bounds are used.
DATA_HASH = "f41f5a553cce00e6a30cd639f14cb3cadd4c1e1250c3e1445f7f31b7123b4f9b"
DATA = (
    'c-p-@Yj5K?l7FR<FPpgw26|8u)xdlpB}!IoIiV7D;vVcA(w<rRU@UxqKgd7-sz~Z(JMm-EJGjB@IZ{=z-Y@F+-@QBc?&j&{'
    '4*&c6KjHu2Umt&CH+TN%H%~to4t^u{IoBKgXdd*);Ku-;Om2f;Ztn1Z{_enUH%t~OXY98d^8~z>-g^Iq&$y0$=+4!Tu~NXJ'
    'zuny78v_2{_6;9?$!E9j-4}ex8^46G#gUhYCOLHOoB?%#CfW6dzv4-69-n5n-W`HBZy*lOAP|DX0W<=ca><e#^A?=rF>l|p'
    'AcwDIOqJsBHQ%s29FssaVbO@N$S^Yk@X;PK>m2xLP8zig#phfy;*HF>5(#U5GyExmB$o63O`s+E>H|yNJvnf>;7q;u8tLSL'
    'IEi;44<Jvz_cDlJcI)4L@sQk*j=9zVwM^#RzO5MNs>}v&hnjm{u*axKvoCPS@Mo&k)(}cjBf}A)3(gzRn5H&_vXrS>@Md99'
    'QDiI2-~RpYw+;Z3>yCsxhQUf;nw$Xh-T{fSf9g-~6Ve_3jvR$paMmC{mhV6$t?EX{*vUi=&`==e^*ZH^WLy>P>p`o-_`2_h'
    '`>#(>hr9C}yl$o8xZ#-ZMjXWPM`DUm9{wNRSAzOKmPN|sQZS`5W5^6h24pI~F)w=NMO1Tw=FqC#oqz0o%{5??Qj_E0d;?D2'
    '(qDcnZ{s1vqwtnl0<z_-$dAJ#1|I#*XxkBh@QwtlP~|%m1tVpPwJDRmL)H`4C@_dZdzF(QLqpW9_YZbUenH3Sh99#HU^L4F'
    'T*f<6h>SUTcVB$8dw*XFV~S3Kqpj|0<8;V@@+H=pw6CiY1Y1w+>oMxCVVMEp1`wb+d$Kf%!m99O9}1EvfV^@7R-0L%5Rr7G'
    'qrm<>-8J#k4?RkUf6+1QhTV>02jVtfdI>yPcP<zXge>B04TrN%4FF&yy*(C2j>2fY`m#u555sS{skO)74`T!NC)T^N5@b~a'
    'Y&o$%B@!7@gZohvHlUBRZsLnk?K5E4a6kdlTO=o7qYHZaUuDF20N;x7Eb5Iofmw~rP9O!_C~sZo+`}9}r9h|9yOyWU7Y)_4'
    'wd}JFcyO8vxJn0Vyr-@4K#xa%a!tPBx=5pYkZ}NQ_ldG;oa?q}hko4KbDu!wdTL*^x!FAgu_^osN$p^O(z@=~0L(u)%s^To'
    '9|7o75lgmnBpET3i;v*wti-cW!f@XT%X^5uS%TtF3oD%|cw!_Gk~`VKF^YviqWD0K6GYrBAfExR#LT&x4ag6Is$6n_)xn93'
    '{NgyEWM4|u2r!Nz-jDyLll=GbgP)r)xyTq0&D3UQR0`rG#>?e>!t_sxTIh@yLIXG$HaqY++v$zP=4ou0%fxN&WzpGmW~9~@'
    ';n0}uPeWreG>p{RJ_SDk94<?dsP*i?M0&D1S9nyKD7vKSHA8E~66h;ukbEZaa|fvNdq%nZ!z6#!Mi<o84<H35Q}TgN&VkTE'
    'lP*QEgPGLmkG{1@U*mtrCbwm8`hI7Z_=-19vru}QS;|n7C{dfE7ogeeG-Yg(G>d`{V4;2bSRwfF2+#ntrsO0bq5(nT7kCF1'
    '%8;s)fC3FD1pTJ(c#NcJ`r74vKw<AWG;{Z=gFXJrlkg&=bigxRYPel4P41{w7HdCv)&cjy4ix6~i~E$-vt$6$IC0-~{lIm|'
    'zG4_Z9(rEnc>6j<`kL09&WXK!)h*Mp5*ca~WJBAMt2J2VCQW5+sUdy6Yc$KH2MODJXbd2RQxHulO#FbxE(yZ@Bbb_)Ms7sC'
    '7&4>Lp97P1VcpVJgMB92EN2{40?3#{y7d4aEkUQk>IbeI#+$83WC5Y2NpCDLEcR~0BZ(6p2MEXb0b(oWtRW`-#xPuD+Ow(c'
    'eX5#y3(LoBE<BpZ80Ii!H&2<9q_#z1q`;AXMn9Z~7MiW_h^ZO7T1y}HF4AG;*tu-=+-%TcKLEfK!c5izHSQ=3eCkIoMwmU`'
    '8js}qP83GO$1pQ`K(|c1KL|!{I*z!MrwX|Qm3&h}h_s3BsCb1)vz?~0c}!KS?7E$T5WCh;=<L<n>Je&Lc&!#G+rnwceQT9W'
    'J|>OGQni7owM-M~<edZf7-`>Ga#3I&86Rd1F}avQj23_vRG3cE^WcKeZn5h6viqWoudf~er(O5J*812kfcGQ;ICTziKrh-v'
    'Z<;m&SV%DD0Xxw-4E`j6%i97Bc#^Vp-nq?>i2|YDYN7q|D^}obAI(24I?doBPvzP$Sdpyrh#%t&hYUt85V|i{3h0VCpeuOO'
    '0POmqlj|mjs4(M=BY?7kOPVI<p^daM{rYt4qX_Un;FF`S{G~sK|LAcvAx@Drn|scdT_@`Vz0}Zan<E2Cy}v_gS*A_F4LKNP'
    '*5{HFkGc`sG~xq$eBU@2y@#A~4oE?y0^Dz%rsp{UEWdA`jNv@BhU2<j($M$GK3#UE&1<reW)2SeAwAEmT;mIW9e8Qq^MXMf'
    '=~Dm)yngWrF$9!(4QVXIsg~*`;B01)o<q{Ren=S2&h%mKpiv1G3^A(i9CQ{xke8SN?l~ZUvzM5+KA!34T-(vqc(tqsRfj$E'
    'I)gKV5fi{G3c#Col9JO@i7aU-xRnC(W(ZPe@|<+7C_Hc5k{NbpAEAbT6Dq;fb`C|ubfg5w_2U%QU~pPv5@V#>dnje52_&Ow'
    '<AAY|vON!Lrg(CYdV(|oCm?}54{6x?vhWvU3q6B-;WhxSc+g74%15p?JpJ3j(Y0RGBt}PdY6I}F27(i*C2*PM9haRc)N>Ds'
    'lu6ns2p3JK>Zi~eXZY22#5#q-+@GF|R5VGYoSA5{0nIBP&Wu!UY|xrcUME|?dRBD2io<X;%V9l8afSuv8IDfQz`vu}0NxV('
    'JK<;gchAoA91^;IOkzR~5<JgN_n>g_A{tY=p99+Il&c31(Yuu?5dJ9I;h)<LtMqIBcv_`vhIy)}8~`!Lp>yEERIv2}Lk>3!'
    'aE?s}6RXq+17}FzsZtFUy6im%AkhFRX29Y5Rc1@-IS_+B57H$|<b6<WT58XM8+K)0s5R)o4+_Ydw-S^ARHp>!4fq~nYgup`'
    '5~5BmL7PE^m!L+ZgB;n880e?=?9?6Fe{e1IJ6i}#$Vmv;C(V-zifQF^i0QCls*mM{Bg1HMO8}GT`m8~DNR-DJxH&6lTsFXM'
    'up3411>1DEV`CRlL<tl|#34tt-ZAaBAP8whJnDd}7(YV?#kUqVAqR6gDUR5QrhQX_D@}#mf+N$^W_X4h3%M`Cwa1|G!N{)K'
    'E5fywo&nj;rJ=xdX-ET)hUDN}rXq(wcz)zZP7rzf{E4ks(0%UsW3Rx)Q{T6WJI|oU7h^*<6>+*_l~8T(%1%GDxF3XE&mi|M'
    'g<?})F-Rj8kE!foqlbvGj}=5m8)Eyw&jw61;1B~ddAG4Ognl;UKtqmE8{HE=NL0n3<8>19peED2CMSInO6q)OM|SgqLKYl2'
    'o<oQm9;gYmn;33L0@rcCb5YQ}(NnrWZ4Jp%df?ukM01p2L+lnDr;`fsHbOOwsU;*Nb)N2oA=YyS289?xN)9kQA2TRm`MDT;'
    'yF0Ug(!HY+yG`SJG4RZxZWL+@96hE-G<FnsbYw4C1{$1jMSu}oNJZBZv6G;C+6Rc0d=QOO3a$9G;*gysYB9qs1O99^mYG8e'
    'WMd*$WeVAw=^S~kX_W1E-LQeC+gl$2XuWTZMHYxk%|KMZS@D?h;<<&dn`hB4{W6Dz?}ld~7)_pf(_58wi-5F!TC(3x3p$bO'
    ')?Na@(ux59Q3C)d63iSz*7s>8a!9wpec`Ic@=-L~0{PzJ7|b*co>6KChjITdqArwWxa9yWDU+Re%6K_XSM0H+BQ(llXb3Ty'
    '4QO!suC&xNh)RMrtxK??xnMRNoj&Yfz-bV<o)d>7Ox-a4YFy`?m)h;1fCMCR9U4&huXkufrgaY17&|fXz`;h2$$>}D*=d@G'
    '6+Iz-FiOsCKlcND%-RCX$uqWrbVtCEXen0W9x6ldDobe}$>bWCfDwa$>Z%#Iv`N~O6`Z_}ke(g40XaGyqtR&MMocgGa|nW5'
    'yi8UC34#Q-oUv621SuhuQ(s84@qR&wQt(5cVj<zvBfK{L&viZgTjWLXPv}It^*nmgPQ*Mtgz!&h7~uWBW$o13>!xG+buv!w'
    'JJ0@{@%n`wn~s#vLT;df-_8?W3x@ir7FklsNxCaK9B^jO|LVG^ivH=?-J-h$ML+k}CkdSJj2LcsAuhoaXq7V~BoN`S<$*(9'
    'n~R^~y)MjWxElv$O_r?c5{^B`*?GpuGhZz_e4!1Nu?Hyw^+PaAj~ok_zFji&z{b&wN2ppPJ{B~IwPRv)anIkMRRh}Kr1eyb'
    '*HhMG9{JETxP>B~(yF|NM+#oyWC;vxC#S$7nXT&AQ#M#FUvBK#yf#JBQUa4X81%hl&HM7vy5P)2RYEXYq#5LLiDESa!XS~6'
    'd{;lUnEW>NF#6!R<X{5$`cAH-Rr~@}#7;gP&m))&g<<H%ksBYn17df2L(DV5ueg!#dwxv(*bn!g)icB34-X50XtZ#`iv?E='
    'Pj|~nstTFm;BZ&IaJdzts*9vcu5rT{__&5327FYTIq>lr4CY(5Qgzm}eoqe+5tA7`xPfh+N0(qTk7e+uS*A7x=XC|IJTSSe'
    'Q@NJxa-w`gR5+mMqVt;#?ME;P5UPC5L8x3R(BkD3bZXYMQO~D{7>aNc6SJ|sSz^uQh6`TjNmEprT9#~Aye7;MVyEuA?)By|'
    'V|9{p@xq&OE>=sZhRAb{4euTM#xG}6V2EnBO*^upi^$Tv0$gjrxdB4}oV(%~aMsyQfnU6stk94}4;aNEr&5$>axoLE04_8Y'
    '+bxT<Dg<x=GX9HEMLh@fP`txu9scL)%jYXPZPiLIC;84b%5J!7IVeDnwvw$NQ|AI)mzs;qsfrC%u6Hd-OyY__jeN|S`d)`C'
    'g?w}#h3+t1OcHjpv{LEWY)e!)xQ}sCgFj#UTz6=IBg$F@#39a3auiC2lRPkfhC*2_MIzDoFEYZPz*p=4eKgnbI{mAmDlDs1'
    'm3hXO862ccs$vQW9OMG(F}d8?y4L@bFS{?uTaz$cXWD1l>`&nAAoUG?xt6(X4SC3No++AhUh;&?GOG$mhwDkQQmMFtxi)It'
    'Vl4aWUr(9yoXKU9G<1=$@&Wv2j(0$SdpubcFMZSVe9CO#c=&H@8zIkVXXuwj5OdiIm!3e9n^ODm9p;g&&Q{Asb_H$GXw|^8'
    'OYlEeCqG~IHs0K}!vBZ&cg}I93K(fjvB?FGVv`GMjs-?pE1}EJ5$~VF)J#A59Qv_)aBNRdoq%I27D6s+aD1=ucy@(6aIR_x'
    '^?`~1eLL!+1E>c9l}aL;#|-y0cSX%)Jr|WqK>we!%R`%<ytb5KWDBpQ?ObJFK#8heM1w;wHHBkT>1z4N8v&23>-2Jy^}KHP'
    'qP5m5Pp~M`70ZNl7EErEY**$fZh%#F&3A=p_alD734Fbt7nt?Dz-$>sUV99^Qsdfn%>tM9lg4>S8C0?>sN#7ICbnQW0O>PR'
    'yx^+qYhLMg^CR{GaxQfXdbpW%Drsp+BnKq^;hC!=Ln{5j{n}IL&pk}nXEiqhQby)jz2|(1O@n7~#bJW|!;t^bQR->NDAM>1'
    '!Wz)HsF21CwM&wP80ti*H_rmIc@}gln`0Uw%KvBdf@9R(sT8Wpr`F9}!f`W$i=rS1oxt(jFbqiS#j)<A?RP~yJB$kg*Y$8j'
    '<@>%9(;zl|+VSIq>(V+}N7OkOnJqLuvcQv1S%V!XDzM`Og*sTHz07K^MT19}2o7~KTYS&dcAf&0AS6$-t_wN1YHjj^c2#_c'
    '@;l@&HB-9tl$y?y)SV|@LF&0vm!kBC*V2xlZEK{@JL_FPAW`HgQwzwDmk@L00)Nc0saVw=eci=h%$a`m{>OiZFP}@Ese;w!'
    'L97;Ox`P1Sm>ZwGTI2AhBQF>(acK7Wu6K-mpC-4<*w^1&CPCyoK?oY}Q8$W?Sx7jz&>XuY1S<(cd?yHwSx98=Is3oj>Nl=b'
    '*v$YN95-`TsRy=Nmx)v_iCVlS&GMUA2_YJqWt{2deRvH2j6bs-oSzlnGr67c)pD9PH5fbLd$(%!H3U0R6+8I^!u^(4o5hVK'
    'O5dUOzq)vvCm5|1pd*p=m95w}(2(!od)~O*Kny3(PzluNgD%9SFIfBS3OpvmA+akRL5uWL`M?S;R`MBdf#HBK=bP_PnMk|_'
    'j?HomViz8P7#Vt2iXHvrF1G7xPmr}dGqtT*(|qI1fdq%Vazz(>$G#_AyjjAKAS48dL!yuvBo>L(o&5cqY!GyzHpU2ngX^5H'
    '-`e5B1@s4o{--hZfu;U@?zfL2_c<>rUX_o?eZH$_318e_NLIgm;^_}tINlYSIAH3KkwXSwNLFOH<@&#(BXzp5olQ&5rArBL'
    'XAc=)e@iMchXDS{aOG;XdBJ;^$&Qs5(nXCSJ@tm<dU3d?iHkI^7SE~LR*9q~xMZH~<QpW-ko7oIE{nnx4EK4(AS16|*{&`{'
    'v*ALjH@;GjnR4(FMs2F&CrGceTrMT*cgpKDSE@oiPpgH<+2ZlSGmLK&Xt6_<5njh(iW5u-5X(fUMVVG51P)Rsm4Zxb^F3Gf'
    '>_X~Xr~4>}8P(vnVSmHwGIRNKN9x*7m{{t3h(IAZpzb`hpKr{r9zOmbUVG5v_@LkZcXbivAGyvw14v~iod<vh6@{t*BGQ*M'
    ';)(4RZ%MVD@JeBK2@DF7YbkMjm_sr0+9CD_h%r+S+<tS*qCR?;{BI%eQw*-wQ(%xTjs(Nr3p}PX`_1=`Ml-|=2>j!d2=}F8'
    'Hwv9@|KT8OuwN%~a7iMJN#GEd`T->G?H<JV4cae*jd#J?FUgo;Y-5J8JMj&u`(b9kIFJQu?KcFJD)FK>-<5Bfk`OrSC$^Gv'
    'F!diomapJ3xaf)t+E1Ln9RF|!=*Uh^g(7ckrSQTB7u8~(vhsUUEhU$7*3Sg&w~X4k^s=2xqkI-1n;)6%5&NT0DI9$A<7Z*l'
    '0S9zNq>z)o=G7Kz;mtkNenq01NrvKYh!m<PR43<kYqYp{)m;WQ_freTD*2S|)(=^wz{hSxvRZ=oUKSjP#Uwj7L_$&kBHYYC'
    'g!n;~RLJHf-!Uj*!8Nbyg@EiiAF!y)yF2W98|$Z|$LppgJhGVJt@otCB;9#TS5Wls3Si~-4eR4<z@yMuaA?1UM1tYX7F;}u'
    'y321T4cJn9juGeGeXo;-Y#+^=!OF2(zvY#B%~o{{2dm(fhg3E*HZTt?z3n)=UoQ0f-ho-dV0Jf=>+J}JO{!%Ish)rk_JgYd'
    'k@&e7{n>>wQIHX$D_+TOP~0rC)fOUNj~UB&jd{3kXfWRmaf6`DUL-S{840R8+d<Ue+pNEkw)e4sewETN2sqL7xZ|!VfW9cE'
    '-oeWITe{jN<24kTc56ataNRe<62M-ka6<52Z>ikm>1r*-uD%y)EApLqNe2AJ0B*Yj`YuWw1_w*=Khmby+e<0Cy%eZ24I8h('
    '?T*?6I<<)jJ^ZZK=bye+kEVvw;~SJ7FW~E5`A)$>*Y~2@OvP$D69W<HXx$g(ddZf?gKvg)#C|%vt{~Q~O$Q!?PdD<QMyEj-'
    'LzNylQQ#eohGvD(2X{-UPq0ppT%TeC%*AcugIDZj1uxcOJ8zZH28Ky{rOE3qE@&{p_~HT`b8WR<9szEHQJyv17uGn>qFOH!'
    'C6~Bql0#%kAcW_uqR84$CwTfogBR;Isyp8N`-tSuk6nY2Xp9lMHUFbqR>!ekgE7z;U4s5BJadh5z~*aE4ysd>CUw1Y*DCwt'
    'UW3=PYYFin_j6*f$uOpY6GxF3xzwS@RM+%uDFx#Q-8l9mKaLzX#?@y()E6$sulR%86#8(k=N{e`TTaeUemr2s9+TYy4oO75'
    'YU)fb=R&e1uZnacRhF#EA5fH)Hx_l@!PUk_{KJp({Q1%DU@O-vP+La=g%gxcUK~5269<78`!00@;#t42$0~apBMcyI$3{3X'
    'D|W#Jg?{Kel+YtD+0SSBu5NZ-=1sWsSC>Ng-KVuQsBqjM*^9ut=FiFKN|e2CWV4)V{haQ^JyZfeCMyOkD`$}JPA9xBbG3Yd'
    'yyH)B#`7+B_4Ne|-^C5dcx>h$P(C{0)rg5k9Oya3N0+qTJ^t001C1HCB58Q!J7(|c;-n(B#JU=Ds4=^a-gP~7f9&YNuSOji'
    ')B&!+2N!x*bMmWE)6UCk4Uc{2QZK8u?rQvTdj&|(C8FT~8^?V8-JBZ7{K$!Kxv2^MLdGWzMXEqTc>ByILW`N;^_w2HaHp8)'
    'vE8Q5EAj}k#LL(d$kt0Cdn$C^3S<O#`U7h4k3agfkF6K_N~KqafgA>l_T3kEd9$8DdI_bME?56F<*S-Pkt3mY!18rD8Suk3'
    '*TISFy2OorFM=o(hc4b!3%$sEL-3fpGgri^=Xn&;tbpk8iJqc(L14Zwc<`Dx_$aS$4nB5pl4r7bVY{UetgiT~n21I#lggP+'
    ')b?K~SMywww{*9C_oDksKmrN{6<@wUt@a~dIm^k;UTpTgz3=*J8py%dP53s=A!%o;wU{)^C9g;hvE@10F-UATRmzu-8FOBs'
    '2DW>Kz<)IZc_ge_)=(z?3ku<9u%kuZU>jddIF2ORZ(?0ewf)dWU_USd5kHFeZX{8AN$w{TukT#S3~aGTz!pIt|C(SeslYvf'
    '-vIYCO~6XJ%h;EnwVQ2f_u!JluX~8UCe2xH!ng?WI+5kSz&NLR(TlGiq4Z!0mp}MwF@q#RipCMZr;dc~!^oNhFOClLm4BU+'
    'uS_a(EeZB2jPC|$T9kw#{2PS<UW;*J#|fR|_GRzIgud(R8#F%t8~Auf1~Wdqh`RsYKmQ+?U>^w'
)

def inverse(p):
    result = bytearray(len(p))
    for i, image in enumerate(p):
        result[image] = i
    return bytes(result)


def chain_for(n, base, generators):
    """Construct a strong generating set, with right-acting permutations."""
    identity = bytes(range(256))
    levels = [[] for point in base]

    def insert(g):
        for level, point in enumerate(base):
            if g[point] != point:
                levels[level].append(g)
                return
        check(g == identity, "proposed base has a nontrivial stabilizer")

    for g in generators:
        insert(g)
    while True:
        tables = []
        for j, point in enumerate(base):
            active = [g for gs in levels[j:] for g in gs]
            reps = {point: identity}
            orbit = [point]
            for v in orbit:
                for g in active:
                    w = g[v]
                    if w not in reps:
                        reps[w] = reps[v].translate(g)
                        orbit.append(w)
            tables.append((reps, {v: inverse(p) for v, p in reps.items()}, active))
        added = False
        for j in reversed(range(len(base))):
            reps, backwards, active = tables[j]
            for v, u in reps.items():
                for g in active:
                    residue = u.translate(g).translate(backwards[g[v]])
                    for i in range(j + 1, len(base)):
                        w = residue[base[i]]
                        if w == base[i]:
                            continue
                        pull = tables[i][1].get(w)
                        if pull is None:
                            break
                        residue = residue.translate(pull)
                    if residue != identity:
                        insert(residue)
                        added = True
                        break
                if added:
                    break
            if added:
                break
        if not added:
            return [level[1] for level in tables]


def in_chain(p, base, tables):
    for point, backwards in zip(base, tables):
        v = p[point]
        if v != point:
            if v not in backwards:
                return False
            p = p.translate(backwards[v])
    return p == bytes(range(len(p)))


def derived(n, base, gens):
    ident = bytes(range(256))
    inv = [inverse(g) for g in gens]
    candidates = [
        inv[i].translate(inv[j]).translate(g).translate(h)
        for i, g in enumerate(gens)
        for j, h in enumerate(gens[:i])
    ]
    normal = []
    tables = [{} for point in base]
    for w in candidates:
        if w != ident and not in_chain(w, base, tables):
            normal.append(w)
            tables = chain_for(n, base, normal)
            candidates.extend(h.translate(w).translate(g) for h, g in zip(inv, gens))
    return normal, prod(len(t) for t in tables) if normal else 1


def primitive_action(n, gens):
    # In a transitive action the orbitals of (0,x) generate all test relations.
    orbit = {0}
    queue = [0]
    for x in queue:
        for g in gens:
            if g[x] not in orbit:
                orbit.add(g[x])
                queue.append(g[x])
    if len(orbit) != n:
        return False
    for target in range(1, n):
        parent = list(range(n))

        def root(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        pending = [(0, target)]
        count = n
        for x, y in pending:
            a, b = root(x), root(y)
            if a != b:
                parent[b] = a
                count -= 1
                if count == 1:
                    break
                pending.extend((g[x], g[y]) for g in gens)
        if count != 1:
            return False
    return True

# Fixed-colour interval engine. All rounding is outward.
# Fixed point arithmetic. I is the unit of both ordinary and logarithmic amounts.
I = 1 << 36
N = 64


def up(x,d=I):
    return -((-x)//d)


def fixed(q):
    return up(q.numerator*I, q.denominator)


def rootup(x):
    return isqrt(x*I-1)+1 if x else 0


@lru_cache(4096)
def lograw(a,b):
    check(b <= a <= 2*b, "log mantissa")
    t = ((a-b)*I)//(a+b)
    z = t*t//I
    s = 0
    for k in range(1,32,2):
        s += t//k
        t = t*z//I
    return 2*s


TWO = lograw(2,1)


@lru_cache(4096)
def ln(a,b=I):
    check(min(a,b)>0,"log argument")
    k = a.bit_length()-b.bit_length()
    a <<= max(0,-k)
    b <<= max(0,k)
    if a<b:
        a <<= 1
        k -= 1
    return k*TWO+min(0,k)*128+lograw(a,b)


def lhi(a,b=I):
    return -ln(b,a)


@lru_cache(4096)
def ex(v):
    check(v<=0,"nonpositive exponent")
    u = up(I*I,I+((-v)>>18))
    for _ in range(18):
        u = up(u*u)
    return u


@lru_cache(None)
def sph(n,m):
    return ln(prod(range(n,n+n*m)),1)-n*m*sum(up(I,i) for i in range(1,n))


# H_t(x)+b*x has at most one interior minimum beyond x=1.
@lru_cache(None)
def tangent(t,b):
    # On x >= 1/(t-1) the derivative has sign x+b*x*x-log(t*x).
    # The numerator is convex and negative at x=1/2.
    a = I//2
    c = 16*I
    def deriv(x):
        return x + (b*x*x)//(I*I) - lhi(t*x,I*I)
    check(t>=3*I and 0<=b<=4*I,"tangent parameters")
    check(I//2+up(b,4)<ln(t,2*I),"lower tangent bracket")
    check(deriv(c)>0,"upper tangent bracket")
    for _ in range(23):
        m=(a+c)//2
        if deriv(m)<0:
            a=m
        else:
            c=m
    # The exact root may lie a little left of a. Use a certified bracket.
    a -= I//4096
    if a+up(b*a*a,I*I)-ln(t*a,I*I)>0:
        return 0
    return min(t, ((I+c)*ln(t*a,I*I)+I*I)//c+b*a//I)


def variance_gain(n,k,u,v):
    d=k+2
    z=rootup((n-1)*(v-I))
    l=min(z, 3*up(min(I,v-I),d)+up(2*z,n+2))
    return n*(d-1)**2*(u-I)*3*I//(2*d*(n+1)*(3*I+2*l))


@lru_cache(None)
def stars(n,k):
    # Spherical coefficient for a center and k leaves, before the frame.
    m=k+1
    common=sph(n,m)+n*(m*I-(m+1)*lhi(m+1,1))
    u=I
    best=10**30
    mesh = 48 if k<8 else 8
    points=[I+I*j//mesh for j in range(1,2*mesh+1)]+[4*I,6*I,n*I]
    for v in points:
        if v<=u:
            continue
        lp=ln(3*I+n*(u-I),3*I)//2
        a=-10**30
        for t in ((k+2)*I, (k+1)*I+I*I//v):
            x=min(v,5*I)
            b=min(4*I,max(0, (ln(t*x,I*I)-x)*I*I//(x*x)))
            # Omit uncertain support candidates.
            for z in (b,0, I//4) if k==2 else (b,0):
                if (I//2+(z+3)//4 >= ln(t,2*I)):
                    continue
                cand=common+n*(k*ln(t)-t+tangent(t,z)-up(z*v))+(k-1)*lp
                if t==(k+2)*I and n==18:
                    cand += variance_gain(n,k,u,v)
                a=max(a,cand)
        best=min(best,a)
        u=v
        if v>=n*I:
            break
    return best


@lru_cache(None)
def profile(n, frame):
    lf=lhi(frame.numerator,frame.denominator)
    return [stars(n,k)-k*lf for k in range(2,N+1)]


def hull(vals):
    poly=[]
    for j,w in enumerate(vals):
        while len(poly)>1:
            a,b=poly[-2]
            c,d=poly[-1]
            if (d-b)*(j-c)>=(w-d)*(c-a):
                break
            poly.pop()
        poly.append((j,w))
    return [(j-i,ex(up(v-u,j-i))) for (i,u),(j,v) in zip(poly,poly[1:])]


def pack(x,z):
    k,r=divmod(x,z)
    return [(k,z),(1,r)]


def energy(v):
    return up(sum(k*x*x for k,x in v))


def spin(v):
    s=sum(k*x for k,x in v)
    return up(sum(k*x*(x+isqrt(x*x+(s-x)**2)+1) for k,x in v),2*I)


def price(x,h,z,e):
    if x<=0:
        return I
    v=pack(x,z)
    e=min(e,energy(v))
    p=min(up(x*x+I*e,2*I),spin(v))
    if h<I:
        d=I-h+z
        p=min(p,up(x*z,d),e+up(max(0,x*x-I*e)*z,I*d),
              up(I*h*e,h*(I-h)+I*e))
    return I+p


def cap(h,z,e,k,j):
    d=price(h,h,z,e)
    a,b=0,z
    while b-a>4096:
        t=(a+b)//2
        v=max(I*I+k*t*t//I,j*t*t//I)
        if t*t>=e*I or v>=d*price(h-t,h,z,e-(t*t//I)):
            b=t
        else:
            a=t
    return b


@lru_cache(8192)
def series(h):
    p=I
    total=0
    for k in range(2,30):
        total+=up(2*p,k)
        p=up(h*p)
    return total+up(2*p*I,30*(I-h))


def locality(k,h,e,getk,pieces,steps):
    # Endpoint energies normalized by e, monotone integrands in s.
    d=up(2*k*e)
    for l in range(pieces):
        y=up((l+1)*d,pieces)
        a=e*l//pieces
        a1=up(e*(l+1),pieces)
        extra=max(0,getk(rootup(a1))-k)*I*I//(I+up(2*getk(0)*e))**2
        lhs=rhs=0
        for i in range(1,steps+1):
            base=steps*I
            lhs+=k*base*(base+i*(3*d-y))//((base+i*(d+y))*(base+2*i*d))
            rhs+=up(2*i*I*I*steps,
                    steps*(base-i*h+i*a*I//h)+i*i*a)
        if lhs+steps*extra < rhs:
            return False
    return True


def below_exp(t):
    if t<=-18*I:
        return 0
    u=I+(t>>18)
    for _ in range(18):
        u=(u*u)//I
    return u


def sparse(h,z,e,n,q):
    if h>=I or e==0:
        return False
    def getk(z):
        y=up(z*I,isqrt(q*I))
        if (n*n+1)*y<=n*I:
            a=(n*n+1)*I//(2*n)
        else:
            a=(2*(n*n+1)*y-n*I)*I*I//(2*(n*n+1)*y*y)
        return a*(4*n-5)*I//(4*n*q)
    k=getk(z)
    if ln(I*I+4*k*e,I*I)*I >= 4*e*series(h):
        return True
    if h*10>9*I:
        return False
    if locality(k,h,e,getk,24,128):
        return True
    return False


def cell(par,lo,h):
    n,f,damp,joint=par
    q=fixed(damp)
    j=joint.numerator*I//joint.denominator
    k=n*I*I//q
    z=min(h,rootup(q))
    e=up(h*z)
    for _ in range(9):
        e=min(e,energy(pack(h,z)))
        last=z
        z=cap(h,z,e,k,j)
        if z==last:
            break
    tab=profile(n,f)
    for _ in range(4):
        e=min(e,energy(pack(h,z)))
        if sparse(h,z,e,n,q):
            return True
        if lo<=0:
            return False
        tariff=price(h,h,z,e)
        lp=lhi(tariff)
        vals=[0,lhi(z)]
        for m,a in enumerate(tab,2):
            x=up(m*vals[-1],m-1)
            x=min(x,up((m+1)*lp-a,2),up(m*lhi(e,m*I),2))
            # Geometric-mean lower trials for the mass already removed.
            if m<=9:
                u=x
                lower=x-lp-1
                for __ in range(6):
                    g=(lower+u)//2
                    w=below_exp(g//m)
                    t=m*lp+lhi(price(h-m*w,h,z,e))
                    if up(t-a,2)<=g:
                        u=g
                    else:
                        lower=g
                x=u
            vals.append(x)
        v=hull(vals)
        tail2=up(tariff*f.numerator*97**n,f.denominator*(20*N)**n)
        tail=up(2*N*rootup(tail2),n-2)
        if sum(nv*t for nv,t in v)+tail<lo:
            return True
        e1=min(e,energy(v)+up(N*tail2,n-1))
        z1=cap(h,z,e1,k,j)
        if (z,e)==(z1,e1):
            break
        e,z=e1,z1
    return False


def cover(par):
    n,f,q,j=par
    check(n>=4 and f>0 and 0<q<=1 and j>0,("parameters",par))
    top=32*n
    check((20*top*(n-2))**n>f*(1+top*top)*(97*n)**n,"large radius")
    def split(l,h):
        if cell(par,l,h):
            return 1
        check(h-l>I//32768,("radius",par,Q(l,I),Q(h,I)))
        m=(l+h)//2
        return split(l,m)+split(m,h)
    leaves=split(0,top*I)
    return leaves



def partitions(n,m):
    if not n:
        yield ()
    for k in range(min(n,m),0,-1):
        for tail in partitions(n-k,k):
            yield (k,)+tail


def transpose(p):
    return tuple(sum(x>i for x in p) for i in range(max(p,default=0)))


def dimension(p):
    t=transpose(p)
    hooks=prod(r-j+t[j]-i-1 for i,r in enumerate(p) for j in range(r))
    f,r=divmod(factorial(sum(p)),hooks)
    check(f>0 and r==0,"hook length")
    return f


def polar(k):
    return Q(factorial(k)**2,k**k)


@lru_cache(None)
def strips(p):
    if not p:
        return Q(1)
    cost=Q(1)
    for vertical in (False,True):
        t=transpose(p) if vertical else p
        for u in product(*(range(b,a+1) for a,b in zip(t,t[1:]+(0,)))):
            k=sum(t)-sum(u)
            if k:
                v=tuple(i for i in u if i)
                c=Q(1,factorial(k)) if vertical else Q(factorial(k),k**k)
                cost=min(cost,c*strips(transpose(v) if vertical else v))
    return cost


@lru_cache(None)
def frame(p):
    n=sum(p)
    t=transpose(p)
    cost=prod(Q(polar(t.count(h)),factorial(t.count(h))) for h in set(t))
    cost*=Q(1,prod(factorial(x) for x in t))
    a=min(cost,strips(p))*Q(factorial(n),dimension(p)**2)
    return a


def parameters(n,f,q=Q(1),j=0):
    return n,Q(f),Q(q),max(Q(n+1,q),Q(j))


def shape_curve(p,alt=False):
    n=sum(p)
    t=transpose(p)
    f=max(frame(p),frame(t))
    q=Q(1)
    if alt and p==t:
        f=4*frame(p)
    if (n-1,1) in (p,t):
        q=max(Q(n*n-4,4*(n-1)**2),Q(n,(n-1)**2))
    return parameters(n,f,q)



def colour_range():
    check(I+sum(up(I,k) for k in range(1,65))-ln(129,2)<ln(97,20),
          "Euler constant")
    tab=[]
    for n in range(5,20):
        shapes=list(partitions(n,n))
        check(len(set(shapes))==len(shapes) and
              sum(dimension(p)**2 for p in shapes)==factorial(n),"partition ledger")
        pairs=[p for p in shapes if p>transpose(p) and len(p)>1]
        same=[p for p in shapes if p==transpose(p)]
        check(len(shapes)==2*len(pairs)+2+len(same),"transpose orbits")
        row={"degree":n, "distinct_nonscalar_pairs":len(pairs), "self":len(same)}
        if n>=6:
            worst=max(4*frame(p) for p in same)
            check(worst<=1,("split",n,worst))
            row["split_frame_max"]=str(worst)
        if n>=13:
            joint=(37,47,60,76,96,120,152)[n-13]
            for label,p in (("point",(n-1,1)),("other",(n-2,2))):
                _,f,q,_=shape_curve(p)
                group=[s for s in pairs if (s==(n-1,1))==(label=="point")]
                check(all(shape_curve(s)[1]<=f and shape_curve(s)[2]<=q for s in group),
                      ("frame",n,p))
                par=parameters(n,f,q,Q(joint,q))
                leaves=cover(par)
                row[label]=dict(frame=str(f),q=str(q),J=str(par[3]),leaves=leaves)
            for func in (sph,stars,profile,tangent,ex,lograw,ln,series):
                func.cache_clear()
        tab.append(row)
    check(sum(r["distinct_nonscalar_pairs"] for r in tab[:8])==115,"old colour range")
    return tab


def maroti(n):
    return n*prod(n-(1<<k) for k in range(n.bit_length()-1))


def sharp_order(n):
    return maroti(n)**2 <= (1<<((n+2)//3))


def pa_order(m,r):
    return factorial(m)**r*factorial(r)


def pa_action(m,r):
    pts=list(product(range(m), repeat=r))
    index={x:i for i,x in enumerate(pts)}
    maps=[]
    for j in range(r):
        for k in range(m-1):
            t=list(range(m))
            t[k],t[k+1]=k+1,k
            maps.append(bytes(index[x[:j]+(t[x[j]],)+x[j+1:]] for x in pts))
    for j in range(r-1):
        maps.append(bytes(index[x[:j]+(x[j+1],x[j])+x[j+2:]] for x in pts))
    return maps


def closure(gens):
    z=bytes(range(len(gens[0])))
    seen={z}
    frontier=[z]
    for g in frontier:
        for h in gens:
            p=bytes(h[i] for i in g)
            if p not in seen:
                frontier.append(p)
                seen.add(p)
    return frontier


def motion(g):
    return sum(i!=x for i,x in enumerate(g))


def group_type(n,i):
    if n==25 and i>=23:
        return "PA"
    if (n in (5,7,11,13,17,19,23,29,31) and
            i<={5:3,7:4,11:4,13:6,17:5,19:6,23:4,29:6,31:8}[n]):
        return "HA"
    if i<={8:3,9:7,16:20,25:22,27:11,32:3}.get(n,0):
        return "HA"
    return "AS"


def certify_type(n,gens,base,tables,o,sol):
    # In these degrees PA forces 5^2 and a nonabelian regular socle
    # or a diagonal action would need at least 60 points.
    if sol:
        return "HA"
    pad=bytes(range(n,256))
    def member(p):
        return in_chain(p+pad,base,tables)
    def normal_translation(T):
        check(len(T)==n and len({t[0] for t in T})==n and
              all(member(t) for t in T),"translation inclusion")
        check(all(compose(s,t)==compose(t,s) for s in T for t in T),"commuting")
        check(all(compose(g,compose(t,inverse(g))) in T for t in T for g in gens),
              "translation normality")
    if n==25:
        row=lambda x,y:x//5==y//5
        col=lambda x,y:x%5==y%5
        if all((row(x,y) or col(x,y))==(row(g[x],g[y]) or col(g[x],g[y]))
               for x in range(n) for y in range(n) for g in gens):
            for axis,k in product((0,1),range(2,5)):
                p=[]
                for x in range(n):
                    a=list(divmod(x,5))
                    a[axis]={0:1,1:k,k:0}.get(a[axis],a[axis])
                    p.append(5*a[0]+a[1])
                check(member(bytes(p)),"independent alternating grid factors")
            return "PA"
        g=bytes(i-i%5+(1,2,4,0,3)[i%5] for i in range(25))
        T=closure([g]+[compose(h,compose(g,inverse(h))) for h in gens])
        normal_translation(T)
        return "HA"
    if n in (8,16,32):
        basis=[bytes(x^q for x in range(n)) for q in (1<<j for j in range(n.bit_length()-1))]
        if all(member(p) for p in basis):
            normal_translation(closure(basis))
            return "HA"
        p={8:7,32:31}.get(n)
        check(p and (o//n)%p==0 and o//n//p<p and o//n//p in (3,6,15,30),
              "nonsolvable stabilizer impossible by Sylow")
    elif n in (9,27):
        d=2 if n==9 else 3
        basis=[bytes(x+j if (x//j)%3!=2 else x-2*j for x in range(n))
               for j in (3**k for k in range(d))]
        if all(member(p) for p in basis):
            normal_translation(closure(basis))
            return "HA"
        check(prod(n-3**i for i in range(d))%(o//n)!=0,"affine stabilizer order")
    else:
        check(all(n!=m**j for m in range(2,7) for j in range(2,6)),
              "prime degree or not a prime power")
    return "AS"


def catalogue():
    raw=decompress(b85decode(DATA))
    check(digest(raw)==DATA_HASH,"snapshot")
    rows=json.loads(raw)
    counts=Counter()
    ids=Counter()
    labels=[]
    exceptions=[]
    above=[]
    details={}
    for n,i,name,o,sol,base,encoded in rows:
        ids[n]+=1
        check(i==ids[n],("ID",n,i))
        if not base:
            check(name in ("S","A") and o==factorial(n)//(1+(name=="A"))
                  and sol==(n<=4),"natural")
            counts["natural"]+=1
            continue
        gens=[b64decode(x,validate=True) for x in encoded]
        check(all(sorted(g)==list(range(n)) for g in gens),"permutation")
        check(primitive_action(n,gens),("primitive",n,i))
        check(len(set(base))==len(base) and all(0<=x<n for x in base),"base letters")
        gs=[g+bytes(range(n,256)) for g in gens]
        tables=chain_for(n,base,gs)
        order=prod(map(len,tables))
        check(order==o and n<=o<factorial(n)//2 and factorial(n)%o==0,
              ("Schreier",n,i,o))
        size=order
        while size>1:
            gs,sz=derived(n,base,gs)
            check(size%sz==0,"derived chain")
            if sz==size:
                break
            size=sz
        check(sol==(size==1),"derived length")
        tag=certify_type(n,gens,base,tables,o,sol)
        check(tag==group_type(n,i),("type",n,i,tag))
        if tag=="HA":
            check(n in (5,7,8,9,11,13,16,17,19,23,25,27,29,31,32),"affine power")
        if tag=="PA":
            check(n==25 and 3600*2<=o and 28800%o==0 and o%3600==0,"PA interval")
        check(not sol or tag=="HA","solvable type")
        check(o<4**n,"Praeger-Saxl")
        if o>maroti(n):
            above.append([n,i])
        check(2*len(base)<=n,"half base")
        if n>=29:
            check(5*len(base)<=n,"fifth base")
        special=(n,i) in ((6,2),(8,3),(9,9))
        if special:
            exceptions.append([n,i,o])
        counts[tag]+=1
        counts["solvable" if sol else "nonsolvable"]+=1
        counts["trace_only" if special else "absolute"]+=1
        labels.append([n,i,name,o,tag,len(base),"trace" if special else "absolute"])
        details[n,i]=(o,gens)
    check(sum(ids.values())==249 and len(ids)==31 and len(labels)==188,"degree table")
    check(counts["natural"]==61 and counts["solvable"]==95 and counts["PA"]==4,
          "census counts")
    check(above==[[11,6],[12,2],[23,5],[24,1]],"Maroti exceptional orders")
    check(exceptions==[[6,2,120],[8,3,1344],[9,9,1512]],"analytic exceptions")
    return dict(counts=dict(counts),degrees=sorted(ids.items()),above_M=above,
                analytic_exceptions=exceptions,rows=labels),details


def order_tests(details):
    for n in range(532,1024):
        check(sharp_order(n),("532 comparison",n))
    check(not sharp_order(531) and 6*11*12<=2**10,"tail anchor")
    check(451**81<=3**451 and 512**90<=3**512,"451 anchor")
    check(all(n**(9*n.bit_length())<=3**n for n in range(451,1024)),
          "top order tail")
    check(6*factorial(5)**3<=2**25 and 6**3<=2**11,"PA induction")
    check(all(pa_order(m,r)<=2**(m**(r-1)) for m,r in [(3,6),(4,5)]),"HA start")
    check((5*22)**6<=2**6*3**22 and 23**6<=3*22**6 and 8*22**6<=3**21,
          "grid order start")
    for v,l in ((8,3),(5,4),(4,5),(3,6),(2,9)):
        check(3**(v**(l-1))>=(4*v*l)**(3*l),"top product start")
    product_cases=[]
    small=[]
    for r in range(2,10):
        for m in range(2,24):
            n=m**r
            if n>531:
                break
            o=pa_order(m,r)
            check(o<4**n and factorial(n)%o==0,"PA order")
            if m>=3:
                check(o<=maroti(n) or m>=5,"PA alternative")
            mu=min(2,m-1)*m**(r-1)
            product_cases.append([m,r,n,o,mu,o**2<=2**mu,o<=maroti(n)])
            if n<=32:
                gens=pa_action(m,r)
                check(primitive_action(n,gens)==(m>2),"PA primitivity")
                group=closure(gens)
                check(len(group)==o and min(map(motion,group[1:]))==mu,"PA motion")
                if m>2:
                    idx={(3,2):2,(4,2):10,(5,2):26,(3,3):8}[m,r]
                    got,gs=details[n,idx]
                    check(o==got and Counter(map(motion,group))==Counter(map(motion,closure(gs))),
                          ("PA catalogue",n,idx))
                small.append([m,r,n,o,mu,m>2])
    subsets=0
    for m in range(5,34):
        for k in range(2,(m+1)//2):
            d=comb(m,k)
            if d>531:
                break
            r=1
            while d**r<=531:
                s=2*comb(m-2,k-1)
                check(s<=d-1 and factorial(d**r)%pa_order(m,r)==0,"subset model")
                if r>=2 or (m>=9 and k>=3):
                    check(pa_order(m,r)**2<=2**(s*d**(r-1)),"subset support")
                subsets+=1
                r+=1
    return dict(product_actions=product_cases,small=small,subset_models=subsets,
                generic_532_checks=492,top_451_checks=573)
def sign(g):
    return (-1)**sum(x>y for i,x in enumerate(g) for y in g[i+1:])


def compose(g,h):
    return bytes(g[i] for i in h)


def mon(A,g):
    return prod(A[i][j] for i,j in enumerate(g))


def permanent(A):
    return sum(mon(A,g) for g in permutations(range(len(A))))


def minor(A,idx):
    return [[A[i][j] for j in idx] for i in idx]


def psd_real(A):
    n=len(A)
    if A!=[list(row) for row in zip(*A)]:
        return False
    for k in range(1,n+1):
        terms=[(s,sign(s)) for s in permutations(range(k))]
        for subset in combinations(range(n),k):
            m=minor(A,subset)
            if sum(e*mon(m,s) for s,e in terms)<0:
                return False
    return True


def ep(x,y):
    # Z[omega], omega^2+omega+1=0
    a,b=x
    c,d=y
    return (a*c-b*d,a*d+b*c-b*d)


def ec(x):
    a,b=x
    return a-b,-b


def esum(values):
    a,b=0,0
    for u,v in values:
        a+=u
        b+=v
    return a,b


def emon(A,g):
    val=(1,0)
    for i,j in enumerate(g):
        val=ep(val,A[i][j])
    return val


def orientation_test():
    # Strictly diagonally dominant Gram. C3 has two different dual sums.
    w=[(1,0),(0,1),(-1,-1)]
    x=(3,0)
    A=[[x,w[0],w[2]],[w[0],x,w[0]],[w[1],w[0],x]]
    G=[bytes([0,1,2]),bytes([1,2,0]),bytes([2,0,1])]
    f=[emon(A,g) for g in G]
    P=esum(emon(A,g) for g in permutations(range(3)))
    dual=[esum(ep(f[j],w[(j*i)%3]) for j in range(3)) for i in (1,2)]
    check(dual==[(26,0),(29,0)] and P==(35,0),"orientation")
    pair=[(i,j) for i in range(3) for j in range(3)]
    values=[]
    for b in (1,2):
        values.append(esum(ep(ep(f[i],ec(f[j])),w[(b*(i-j))%3]) for i,j in pair))
    check(values==[(676,0),(841,0)],"dual double")
    for m in (1,2,4):
        # Induced from C3^(2m), averaged over m copy translations and one simultaneous swap.
        avg=Q(sum(values[s][0]**m for _ in range(m) for s in (0,1)),2*m)
        check(avg==Q(676**m+841**m,2) and avg<=35**(2*m),"tensor induction")
    # A bad normalized value can be masked by a single orientation average.
    check(Q(5,4)+Q(1,4)<=2 and Q(5,4)**4>2,"amplification necessity")
    return dict(dual=[26,29],pair=[676,841],fourth= str(avg))


def parity_test():
    G=[bytes(g) for g in permutations(range(3))]
    E=[bytes([0,1,2]),bytes([1,2,0]),bytes([2,0,1])]
    H=[(g,h) for g in G for h in G if sign(g)==sign(h)]
    lookup=set(H)
    check(len(lookup)==18 and all((compose(g,a),compose(h,b)) in lookup
          for g,h in H for a,b in H),"parity subgroup")
    check({g for g,h in H}==set(G) and {g for g,h in H if h==E[0]}==set(E),
          "Goursat projection and axes")
    def chi(g,h,u,v):
        if g not in E:
            return 0
        return 2 if (u*E.index(g)+v*E.index(h))%3==0 else -1
    irr=[[1]*18,[sign(g) for g,h in H]]+[
        [chi(g,h,u,v) for g,h in H] for u,v in [(1,0),(0,1),(1,1),(1,2)]]
    check(all(sum(a*b for a,b in zip(x,y))==18*(i==j)
          for i,x in enumerate(irr) for j,y in enumerate(irr)),"orthogonality")
    check(sum(x[0]**2 for x in irr)==18,"degree squares")
    st=lambda g: sum(i==j for i,j in enumerate(g))-1
    check(all(st(g)*st(h)==irr[4][k]+irr[5][k] for k,(g,h) in enumerate(H)),
          "split restriction")
    s=bytes([1,0,2])
    check(all(chi(compose(compose(s,g),s),h,1,1)==chi(g,h,1,2) for g,h in H)
          and irr[4]!=irr[5],"ambient interchanges the two constituents")
    A=[[3,1,-1],[1,4,1],[-1,1,5]]
    B=[[4,2,0],[2,5,1],[0,1,3]]
    check(psd_real(A) and psd_real(B),"Gram positivity")
    f=[mon(A,g)*mon(B,h) for g,h in H]
    sums=[Q(sum(a*b for a,b in zip(x,f)),x[0]) for x in irr]
    check(all(0<=z<=permanent(A)*permanent(B) for z in sums),"parity PDC")
    for e in range(2):
        pair=sum(sum(mon(A,g)*(sign(g)**t) for g in G)*
                 sum(mon(B,h)*(sign(h)**(t+e)) for h in G) for t in range(2))
        check(pair==2*sums[e],"abelian filter")
    # For real data the two local nontrivial A3 coefficients coincide.
    check(sums[4]==sums[5]==(mon(A,E[0])-mon(A,E[1]))*(mon(B,E[0])-mon(B,E[1])),
          "nonextendible Clifford formula")
    p=permanent(A)
    cosets=[sum(mon(A,g) for g in G if sign(g)==z) for z in (1,-1)]
    check(sum(x*x for x in cosets)==sum(mon(A,g)*mon(A,h) for g,h in H)
          <=p*p,"trivial self fiber")
    def M(C):
        return [[mon(C,compose(inverse(g),h)) for h in G] for g in G]
    X,Y=M(A),M(B)
    Z=[[X[i][j]*Y[i][j] for j in range(6)] for i in range(6)]
    delta=Y[0][0]
    check(psd_real(X) and psd_real(Y) and psd_real(Z),"orbit Gram matrices")
    check(all(Z[i][j]==mon(A,compose(inverse(g),h))*mon(B,compose(inverse(g),h))
              for i,g in enumerate(G) for j,h in enumerate(G)),"Schur product")
    # If tI-X is PSD then t*delta I-Z is PSD. Here take the absolute row sum.
    t=sum(map(abs,X[0]))
    diff=lambda H,b:[[b*(i==j)-x for j,x in enumerate(row)] for i,row in enumerate(H)]
    check(psd_real(diff(X,t)) and psd_real(diff(Z,delta*t)),"Schur upper bound")
    check(not psd_real(diff(Z,delta*X[0][0])),"diagonal-only mutation")
    return dict(size=len(H),irreps=[x[0] for x in irr],sums=list(map(str,sums)),
                cosets=cosets,schur=[t,delta,t*delta])


def s3_cubes():
    counts=[0]*5
    for i,j,k in product(range(4),repeat=3):
        if j>k:
            continue
        bounds=[]
        for u,v,w in product((0,1),repeat=3):
            a,b,c=Q(i+u,4),Q(j+v,4),Q(k+w,4)
            h=1-Q(a+b+c,3)
            l=Q((b+c)**2+a*a,3)
            r=Q(a*a+b*b+c*c,3)+2*h*h
            bounds.append([l+Q(a*a,3),l+Q((1-a)**2,3),r+h*h,r+a*a,r+(1-a)**2])
        ok=[p for p in range(5) if max(x[p] for x in bounds)<=1]
        check(bool(ok),"S3 convex cube")
        counts[ok[0]]+=1
    check(counts==[26,4,7,3,0],"S3 allocations")
    return counts


def chollet():
    rows=[]
    for n in range(1,8):
        # Strict diagonal dominance by construction.
        a=[[2*n if i==j else ((i+1)*(j+1))%5-2 for j in range(n)] for i in range(n)]
        b=[[2*n if i==j else ((i+j)%3)-1 for j in range(n)] for i in range(n)]
        g=list(permutations(range(n)))
        p=permanent(a)
        sq=sum(mon(a,t)**2 for t in g)
        check(sq==permanent([[v*v for v in row] for row in a])<=p*p,"square")
        had=[[x*y for x,y in zip(xr,yr)] for xr,yr in zip(a,b)]
        diag=sum(mon(a,t)*mon(b,t) for t in g)
        check(diag==permanent(had)<=p*permanent(b),"diagonal identity")
        absolute=sum(abs(mon(a,t)*mon(b,t)) for t in g)
        check(absolute**2<=sq*sum(mon(b,t)**2 for t in g),"graph CS")
        check(sum(abs(mon(a,t))**3 for t in g)<=p**3,"triple")
        rows.append([n,p,sq,diag,absolute])
    return rows


def wreath(im,top):
    a,b=len(im[0]),len(top[0])
    return [bytes(a*t[i]+h[i][j] for i in range(b) for j in range(a))
            for t in top for h in product(im,repeat=b)]


def blocks(gens,subset):
    X=frozenset(subset)
    return all(not X.intersection(g[i] for i in X) or X==frozenset(g[i] for i in X)
               for g in gens)


def tower_tests():
    s2=[bytes([0,1]),bytes([1,0])]
    d8=wreath(s2,s2)
    H=wreath(s2,d8)
    check(len(set(H))==128 and set(H)==set(wreath(d8,s2)),"tower actions")
    check(all(compose(g,h) in H for g in H for h in H),"tower laws")
    left=[(0,)+t for k in range(1,7) for t in combinations(range(1,8),k)
          if blocks(H,(0,)+t)]
    check(left==[(0,1),(0,1,2,3)],"all blocks through a point")
    data=[]
    for a in (2,4):
        b=8//a
        local={g[:a] for g in H if g[0]<a}
        top={bytes(g[i*a]//a for i in range(b)) for g in H}
        D=[g for g in H if all(g[i*a]//a==i for i in range(b))]
        check(len(D)*len(top)==128,"kernel index")
        data.append([a,len(local),len(D),len(top),primitive_action(a,local),
                     primitive_action(b,top)])
        A=[[12 if i==j else ((i*j+1)%3)-1 for j in range(8)] for i in range(8)]
        G=[[sum(mon([row[j*a:(j+1)*a] for row in A[i*a:(i+1)*a]],s) for s in local)
            for j in range(b)] for i in range(b)]
        check(sum(mon(A,g) for g in H)==sum(mon(G,t) for t in top),"packet equality")
        full=[[permanent([row[j*a:(j+1)*a] for row in A[i*a:(i+1)*a]])
               for j in range(b)] for i in range(b)]
        check((G==full)==(a==2),"local sum differs at the longer block")
    check(data==[[2,2,16,8,True,False],[4,8,64,2,False,True]],"tower branches")
    for m in range(1,13):
        n=2**m
        check(sum(n//(2**i) for i in range(1,m+1))==n-1,"Sylow exponent")
    # D8 has a central sign with nontrivial extension multiplier over V4.
    z=bytes([1,0,3,2])
    centre=[g for g in d8 if all(compose(g,h)==compose(h,g) for h in d8)]
    comm={compose(compose(g,h),inverse(compose(h,g))) for g in d8 for h in d8}
    check(set(centre)==comm=={bytes(range(4)),z},"D8 central commutator")
    check(all(compose(g,g) in centre for g in d8),"elementary quotient")
    return data


def small_structure():
    # All linear subspaces of F2^b for b<=7, canonical zero-based bit masks.
    totals=[]
    for b in range(2,8):
        universe=range(1<<b)
        spaces={frozenset([0])}
        stream=list(spaces)
        for C in stream:
            if len(C)==1<<b:
                continue
            seen=set(C)
            for t in universe:
                if t not in seen:
                    translate={x^t for x in C}
                    seen.update(translate)
                    E=C.union(translate)
                    if E not in spaces:
                        spaces.add(E)
                        stream.append(E)
        if b>=5:
            gens=[(0,1,k) for k in range(2,b)]
            def move(x,ijk):
                i,j,k=ijk
                bits=[(x>>p)&1 for p in ijk]
                return x^((bits[0]^bits[2])<<i)^((bits[1]^bits[0])<<j)^((bits[2]^bits[1])<<k)
            maps=[[move(x,g) for x in universe] for g in gens]
            invariant={C for C in spaces if all(all(m[x] in C for x in C) for m in maps)}
            check(invariant=={frozenset([0]),frozenset([0,(1<<b)-1]),
                    frozenset(x for x in universe if bin(x).count("1")%2==0),
                    frozenset(universe)},"giant binary codes")
        totals.append(len(spaces))
    check(totals==[5,16,67,374,2825,29212],"Gaussian binomial counts")
    # No involutory lift of an odd fixed-point-free involution in the tied even code.
    bad=[]
    for b in (6,10,14):
        odd=[x for x in range(1<<b) if bin(x).count("1")%2]
        fixed=[x for x in odd if all(((x>>k)^(x>>(k+1)))%2==0 for k in range(0,b,2))]
        check(not fixed,"nonsplit tied kernel")
        bad.append([b,len(odd)])
    # Multipliers cancel on a diagonal, although neither factor is isotropic.
    pts=list(product(range(3),repeat=2))
    beta=lambda s,t:(s[0]*t[1]-s[1]*t[0])%3
    rad=lambda k:[s for s in pts if all((k*beta(s,t))%3==0 for t in pts)]
    check(list(map(len,[rad(1),rad(2),rad(3)]))==[1,1,9],"radical")
    return dict(binary_subspaces=totals,tied_odd=bad)


def folding():
    # Each original label carries a binary swap. Start with one parity equation.
    # Cut labels a,b from c, then label a from b, retaining the indicated side.
    H=set(product(range(2),repeat=3))
    H={x for x in H if sum(x)%2==0}
    def project(H,idx):
        return {tuple(x[i] for i in idx) for x in H}
    def double(H,idx):
        rest=sorted(set(range(len(next(iter(H)))))-set(idx))
        p=project(H,idx)
        axis=project([x for x in H if all(x[j]==0 for j in rest)],idx)
        selfpair={x+y for x in p for y in p if tuple(a^b for a,b in zip(x,y)) in axis}
        check(project(selfpair,range(len(idx)))==p,"onto after doubling")
        return selfpair
    J=double(H,[0,1])
    K=double(J,[0,2])
    check(len(J)==8 and J==K and all(sum(x)%2==0 for x in K),"folded parity")
    translations=range(4)
    check(all(tuple(x[j^t] for j in translations) in K for t in translations for x in K),
          "translation normalization")
    # Two tensor factors, global simultaneous translations. All blocks are pairs.
    L=[bytes(2*(j^t)+(i^x[j]) for j in range(8) for i in range(2))
       for u,v,t in product(K,K,range(8)) for x in (u+v,)]
    check(len(set(L))==512 and len({g[0] for g in L})==16,"amplification action")
    look=set(L)
    check(all(compose(g,h) in look for g in L for h in L),"semidirect product")
    # Nonzero pair monomials are 6 and 1. Character is the first sign on each half.
    m=sum((-1)**x[0]*6**x.count(0) for x in K)
    value=0
    for g in L:
        if all(g[2*j]//2==j for j in range(8)):
            bits=[g[2*j]%2 for j in range(8)]
            tr=sum((-1)**(bits[t]+bits[t^4]) for t in range(8))
            value+=6**bits.count(0)*tr
    check(value==8*m*m and 0<=m<=7**4,"normalized induction")
    return dict(subdirect_orders=[len(H),len(J),len(K)],degree=16,order=len(L),
                normalized=m*m)


def layer_checks():
    # Every section of S3 x C2. Elements are translation, inversion and top sign.
    group=list(product(range(3),range(2),range(2)))
    one=group[0]
    def mul(g,h):
        return ((g[0]+(-1)**g[1]*h[0])%3,g[1]^h[1],g[2]^h[2])
    iv={g:next(h for h in group if mul(g,h)==one) for g in group}
    subs=[]
    for mask in range(1<<11):
        H=[one]+[g for i,g in enumerate(group[1:]) if (mask>>i)&1]
        if all(mul(g,h) in H for g in H for h in H):
            subs.append(frozenset(H))
    kinds=Counter()
    for H in subs:
        for M in subs:
            if not M<=H or not all(mul(mul(g,h),iv[g]) in M for h in M for g in H):
                continue
            orders=set()
            for g in H:
                t=g
                k=1
                while t not in M:
                    t=mul(t,g)
                    k+=1
                    check(k<=len(H),"Lagrange bound")
                orders.add(k)
            d=len(H)//len(M)
            if d in orders:
                lab="cyclic"
            elif d==4 and orders=={1,2}:
                lab="V4"
            elif d==6 and orders=={1,2,3}:
                lab="S3"
            else:
                check(len(H)==12 and len(M)==1,"section")
                lab="full"
            kinds[lab]+=1
    check(len(subs)==16 and set(kinds)=={"full","S3","V4","cyclic"},"section list")
    # Translation characters on the augmentation module are words modulo constants.
    layers=[]
    for n in (5,6,7):
        def canon(x):
            return tuple((t-x[0])%3 for t in x)
        words=[(0,)+t for t in product(range(3),repeat=n-1)]
        def rot(x,i):
            v=list(x)
            v[0],v[1],v[i]=x[i],x[0],x[1]
            return canon(v)
        fixed=[x for x in words if all(rot(x,i)==x for i in range(2,n))]
        check(fixed==[(0,)*n],"augmentation has no fixed weights")
        layers.append([n,len(words),len(fixed)])
    # Invariant extension by averaging in characteristic 3 for every sign
    # subgroup, invariant hyperplane and invariant linear functional there.
    trials=0
    for cols in (1,2,3):
        vectors=list(product(range(3),repeat=cols))
        def dot(x,y):
            return sum(a*b for a,b in zip(x,y))%3
        def act(x,t):
            return tuple((v*(-1)**((t>>i)&1))%3 for i,v in enumerate(x))
        for j in range(1<<(2**cols-1)):
            E=[0]+[t for t in range(1,2**cols) if (j>>(t-1))&1]
            if any((s^t) not in E for s in E for t in E):
                continue
            for normal in vectors[1:]:
                if next(z for z in normal if z)!=1:
                    continue
                M=[x for x in vectors if not dot(x,normal)]
                if any(act(x,t) not in M for x in M for t in E):
                    continue
                for f in vectors:
                    if any(dot(f,act(x,t))!=dot(f,x) for x in M for t in E):
                        continue
                    avg=tuple((sum(act(f,t)[i] for t in E)*pow(len(E),-1,3))%3
                              for i in range(cols))
                    check(all(dot(f,x)==dot(avg,x) for x in M) and
                          all(act(avg,t)==avg for t in E),"averaged character")
                    trials+=1
    check(trials>500,"averaging population")
    return dict(sections=dict(kinds),augmentation=layers,averages=trials)


def four_letter_checks():
    radicals=[]
    for bits in range(8):
        def pairing(x,y):
            return sum(((bits>>k)&1)*(((x>>i)&(y>>j))^((x>>j)&(y>>i)))
                       for k,(i,j) in enumerate(((0,1),(0,2),(1,2))))%2
        radical=[x for x in range(8) if all(not pairing(x,y) for y in range(8))]
        radicals.append(len(radical))
    check(radicals==[8]+[2]*7,"three-bit alternating forms")
    counts=[]
    for b in range(5,101):
        for i in range(b):
            w=1<<i
            u=w|(1<<((i+1)%b))
            v=w|(1<<((i+2)%b))
            # In two bit planes, swap chosen pairs of (v,0), then add (v,0).
            left=(v & ~u)^v
            right=v & u
            check(left==right==w,"commutator isolates simultaneous flip")
        allowed=[k for k in range(b+2) if 99*k>100*b]
        check(allowed==([b+1] if b<99 else []),"constant pair parity range")
        if allowed:
            counts.append(b)
    check(counts==list(range(5,99)),"D8 finite range")
    for b in range(5,8):
        mask=(1<<b)-1
        pairs=list(product(range(1<<b),repeat=2))
        const=[(x,y) for x,y in pairs if x^y in (0,mask)]
        even=[(x,y) for x,y in pairs if bin(x^y).count("1")%2==0]
        check(len(const)==2**(b+1) and len(even)==2**(2*b-1),"flip preimages")
        for x,y in const:
            for u in range(1<<b):
                z=(x^y)&u
                check(((x^z)^(y^z))==x^y,"pair-sum invariance")
    return dict(radicals=radicals,first=counts[0],last=counts[-1],counts=len(counts))


def determinant_packets():
    rows=[]
    for b in range(2,6):
        n=2*b
        A=[[3*n if i==j else (i*j+i+j)%5-2 for j in range(n)] for i in range(n)]
        def weight(i,j,k):
            return A[2*i][2*j+k]*A[2*i+1][2*j+1-k]
        X=[[weight(i,j,0)+weight(i,j,1) for j in range(b)] for i in range(b)]
        Y=[[weight(i,j,0)-weight(i,j,1) for j in range(b)] for i in range(b)]
        check(psd_real(X) and psd_real(Y),"packet Grams")
        val=[]
        for tie in (0,1):
            total=0
            for g in permutations(range(b)):
                direct=0
                for bits in product(range(2),repeat=b):
                    if (-1)**sum(bits)==sign(g)**tie:
                        p=bytes(2*g[i]+(s^bits[i]) for i in range(b) for s in (0,1))
                        direct+=mon(A,p)
                check(2*direct==mon(X,g)+sign(g)**tie*mon(Y,g),"even lift signed formula")
                total+=direct
            val.append(total)
        rows.append([b,permanent(X),permanent(Y)]+val)
    return rows


def branch_checks():
    types="HA AS PA SD CD TW HS HC".split()
    cases=Counter()
    for t in types:
        for giant in (True,False):
            if giant and t not in ("HA","AS"):
                continue
            cases["P1" if giant else "companion_"+t]+=1
    # Finite truth table of the routing rules, not a classification proof.
    # "other" local means imprimitive inside a cell wreath other than (2,2).
    for a,b in product(range(2,22),range(2,10)):
        local=["giant"]
        if a>=5:
            local+=["primitive_small"]
        if a==4:
            local+=["D8","regular"]
        if a>4 and any(a%j==0 for j in range(2,a)):
            local+=["other"]
        for l in local:
            for top in (["giant","primitive_small"] if b>=5 else ["giant"]):
                if a>=20:
                    name="reciprocal"
                elif l in ("other","primitive_small"):
                    name="hybrid"
                elif top=="primitive_small":
                    name="top"
                elif l=="regular":
                    name="base"
                elif b<=4 or (a==2 and b==5):
                    name="solvable_or_matching"
                elif a>=6 or (a==5 and b<=5):
                    name="giant_analysis"
                else:
                    name="retained"
                possible=(l in ("giant","D8") and top=="giant" and
                          ((a in (2,5) and b>=6) or (a in (3,4) and b>=5)))
                check((name=="retained")==possible,"routing")
                cases[name]+=1
    return dict(cases)


def mutations(cat,orders,parity,tower,orient,fold,curves,small,cs):
    eq=lambda x,y:x==y
    for n,i,o in cat["analytic_exceptions"]:
        tag="trace_%d_%d_"%(n,i)
        negative(tag+"absolute",lambda: [n,i,o] not in cat["analytic_exceptions"])
        negative(tag+"natural_order",eq,o,factorial(n)//2)
    for n,i in cat["above_M"]:
        o=next(x[3] for x in cat["rows"] if x[:2]==[n,i])
        negative("sporadic_%d_under_generic_M"%n,lambda x:x<=maroti(n),o)
    for m,r,n,o,mu,p in orders["small"]:
        tag="PA_%d_power_%d_"%(m,r)
        negative(tag+"missing_top",eq,o,factorial(m)**r)
        negative(tag+"unordered_multiset_degree",eq,n,comb(m+r-1,r))
        negative(tag+"wrong_support",eq,mu,(2 if m==2 else 1)*m**(r-1))
        negative(tag+"wrong_primitivity",eq,p,m==2)
    negative("generic_531",sharp_order,531)
    negative("top_450",lambda x:x**(9*x.bit_length())<=3**x,450)
    negative("no_affine_exceptions",eq,cat["counts"]["HA"],0)
    negative("all_non_giant_absolute",eq,cat["counts"]["absolute"],188)
    negative("all_PA_nonsmall",eq,cat["counts"]["PA"],0)
    negative("forget_alternating_degree_three",eq,cat["counts"]["natural"],60)
    negative("parity_full",eq,parity["size"],36)
    negative("parity_no_split",eq,len(parity["irreps"]),5)
    negative("parity_both_twists_equal",eq,*parity["sums"][:2])
    negative("parity_ignore_odd_coset",eq,parity["cosets"][1],0)
    negative("schur_no_diagonal_cost",eq,parity["schur"][2],parity["schur"][0])
    negative("tower_min_top_primitive",eq,tower[0][5],True)
    negative("tower_max_local_primitive",eq,tower[1][4],True)
    negative("tower_equal_kernels",eq,tower[0][2],tower[1][2])
    negative("tower_local_S4",eq,tower[1][1],24)
    negative("dual_average_identical",eq,*orient["dual"])
    negative("induction_missing_average",eq,Q(orient["fourth"]),676**4)
    negative("second_fold_loses_projection",eq,fold["subdirect_orders"][-1],4)
    negative("independent_clone_swaps",eq,fold["order"],8**2*4**2*2)
    negative("s3_drop_box",eq,sum(cs[:2]),40)
    negative("s3_drop_psd",eq,sum(cs[2:]),40)
    negative("tied_even_splits_degree_six",eq,small["tied_odd"][0][1],0)
    negative("no_self_six",eq,curves[1]["self"],0)
    negative("degree_thirteen_omit_point",eq,curves[8]["distinct_nonscalar_pairs"],47)
    negative("split_six_no_factor_four",eq,Q(curves[1]["split_frame_max"]),Q(15,64))
    negative("lossless_rounddown",eq,up(I,3),I//3)
    negative("round_root_down",eq,rootup(2*I),isqrt(2*I*I))
    negative("one_less_radius",eq,ln(1,2),0)
    check(len(controls)>=50,"mutation coverage")



# === Part II: Quantitative Chollet, Goursat, S_4 SOS, A_9 & Spectral Suite ===

def need(ok, label):
    if not ok:
        raise RuntimeError(label)


def parity(g):
    return (-1)**sum(s > t for j, t in enumerate(g) for s in g[:j])


def words(n, r):
    def fill(k, remaining, prefix):
        if k == r-1:
            yield tuple(prefix)
            return
        for sites in combinations(remaining, (n+r-1-k)//r):
            u = prefix[:]
            for i in sites:
                u[i] = k
            yield from fill(k+1, [i for i in remaining if i not in sites], u)
    return list(fill(0, list(range(n)), [r-1]*n))


# Coefficients of Z[z]/Phi_l, z a fourth or fifth root.
def plus(u, v):
    return tuple(a+b for a, b in zip(u, v))


def neg(u):
    return tuple(-x for x in u)


def times(u, v):
    if len(u) == 2:
        a,b = u
        c,d = v
        return (a*c-b*d, a*d+b*c)
    a,b,c,d = u
    e,f,g,h = v
    t = b*h+c*g+d*f
    return (a*e+c*h+d*g-t, a*f+b*e+d*h-t, a*g+b*f+c*e-t, a*h+b*g+c*f+d*e-t)


def conj(u):
    if len(u) == 2:
        return (u[0],-u[1])
    a,b,c,d = u
    return (a-b,-b,d-b,c-b)


def real(u):
    need(not any(u[1:]), 'rational coefficient expected')
    return u[0]


def scalar(x, l):
    return (x,0) if l == 4 else (x,0,0,0)


def roots(l):
    z = (0,1) if l == 4 else (0,1,0,0)
    out = [scalar(1,l)]
    for _ in range(l-1):
        out.append(times(out[-1],z))
    need(times(out[-1],z)==out[0] and len(set(out))==l,'primitive root')
    return out


def mono(A, g):
    p = A[0][g[0]]
    for j in range(1,len(g)):
        p = times(p,A[j][g[j]])
    return p


def add_all(seq):
    it = iter(seq)
    s = next(it)
    for a in it:
        s = plus(s,a)
    return s


def four(t=0):
    # Return the order-five example, with optional integral diagonal perturbation.
    al = [(0,0)]+roots(4)
    c = 1000 if t else 1
    return [[plus((2*c+int(i==j==0)*t,0), times((3*c,0),times(conj(a),b)))
             for j,b in enumerate(al)] for i,a in enumerate(al)]


def pentagon():
    z = roots(5)
    w = scalar(0,5)
    v = [(z[0],w),(w,z[0])]+[(z[0],r) for r in z]
    return [[add_all(times(conj(a),b) for a,b in zip(x,y)) for y in v] for x in v]


def modulus_root(l, bound):
    # Use only ring homomorphism and unit pivots. No primality assumption needed.
    p = 2013265921
    for a in range(2,200):
        z = pow(a,(p-1)//l,p)
        if z != 1 and pow(z,l,p)==1 and gcd(z-1,p)==1 and (l==5 or z*z%p==p-1):
            break
    else:
        raise RuntimeError('no root')
    m = p
    while m<=2*bound:
        m = min(m*m,p**((2*bound).bit_length()//30+1))
        z = (z-(pow(z,l,m)-1)*pow(l*z**(l-1),-1,m))%m
    need((z*z+1 if l==4 else sum(z**k for k in range(5)))%m==0,'cyclotomic relation')
    return m,z


def characteristic(H, l, bound):
    # Similarity to Hessenberg form over a finite ring, then leading determinants.
    n = len(H)
    mod,z = modulus_root(l,bound)
    base = [pow(z,k,mod) for k in range(len(H[0][0]))]
    a = [[sum(x*y for x,y in zip(v,base))%mod for v in row] for row in H]
    for j in range(n-1):
        k = j+1
        i = next((s for s in range(k,n) if a[s][j]),None)
        if i is None:
            continue
        a[k],a[i] = a[i],a[k]
        for row in a:
            row[k],row[i] = row[i],row[k]
        need(gcd(a[k][j],mod)==1,'unit pivot')
        inv = pow(a[k][j],-1,mod)
        for i in range(k+1,n):
            if a[i][j]:
                c = a[i][j]*inv%mod
                a[i][j] = 0
                for h in range(k,n):
                    a[i][h] = (a[i][h]-c*a[k][h])%mod
                for row in a:
                    row[k] = (row[k]+c*row[i])%mod
    polys = [[1]]
    for i in range(n):
        row = [0]+polys[-1]
        c = 1
        for j in range(i,-1,-1):
            t = a[j][i]*c%mod
            for k,v in enumerate(polys[j]):
                row[k] -= t*v
            if not j or not a[j][j-1]:
                break
            c = c*a[j][j-1]%mod
        polys.append([v%mod for v in row])
    out = [v if 2*v<=mod else v-mod for v in polys[-1]]
    need(out[-1]==1 and all(0<=(-1)**(n-i)*x<=bound for i,x in enumerate(out)), 'PSD coefficients')
    return out


def char_blocks(data, r, l):
    n = len(data[0][0])
    W = words(n,r)
    zero = scalar(0,l)
    index = {w:j for j,w in enumerate(W)}
    reps = W
    split = l==5 or (n==5 and r==4)
    if split:
        def rot(w,k):
            return w[:n-l]+tuple(w[n-l+(i+k)%l] for i in range(l))
        orbits = [[rot(w,k) for k in range(l)] for w in W if w==min(rot(w,k) for k in range(l))]
        need(all(len(set(o))==l for o in orbits) and l*len(orbits)==len(W),'free rotation')
        reps = [o[0] for o in orbits]
        d = dict(data)
        h = (0,1,3,4,5,6,2) if l==5 else (0,2,3,4,1)
        s = (0,1,2,4,6,3,5)
        def permute(g,u):
            return tuple(u[g[u.index(i)]] for i in range(n))
        z = roots(l)
        for g,v in data:
            need(d[permute(g,h)]==v,'cyclic invariance')
            if l==5:
                need(d[permute(g,s)]==add_all(times(scalar(x,l),z[2*k%5]) for k,x in enumerate(v)),'Galois covariance')
    rows = []
    for w in reps:
        row = [zero]*len(W)
        for g,v in data:
            if v!=zero:
                i = index[tuple(w[j] for j in g)]
                row[i] = plus(row[i],v)
        rows.append(row)
    pol = []
    for k in range(l if split else 1):
        H = rows
        if split:
            H = [[add_all(times(row[index[v]],z[k*j%l]) for j,v in enumerate(o)) for o in orbits] for row in rows]
        need(all(u==conj(H[j][i]) for i,row in enumerate(H) for j,u in enumerate(row)), 'Hermitian word block')
        tr = real(add_all(row[i] for i,row in enumerate(H)))
        bound = (1+tr)**len(H)
        p = characteristic(H,l,bound)
        need(-p[-2]==tr,'trace')
        tr2 = real(add_all(times(u,conj(u)) for row in H for u in row))
        need(tr*tr-2*p[-3]==tr2,'second trace')
        pol.append(p)
    return pol


def sign_shift(poly, t):
    # lambda_max <= t iff all coefficients of p(X+t) are nonnegative.
    v = [poly[-1]]
    for a in poly[-2::-1]:
        v = [v[0]*t+a]+[v[j-1]+v[j]*t for j in range(1,len(v))]+[v[-1]]
    return min(v)>=0, v[0]==0


def top(polys):
    def bound(t):
        return all(sign_shift(p,t)[0] for p in polys)
    lo, hi = 0,max(-p[-2] for p in polys)
    while hi>lo+1:
        t = (lo+hi)//2
        if bound(t):
            hi = t
        else:
            lo = t
    need(bound(hi) and not bound(lo),'spectral interval')
    if any(sign_shift(p,hi)[1] for p in polys):
        return hi
    return [lo,hi]


def spectral(A,r,r2,even=False,scale=1):
    n = len(A)
    l = 5 if n==7 else 4
    data = [(g,mono(A,g)) for g in permutations(range(n))]
    need(all(x%scale==0 for _,v in data for x in v),'common scale')
    data = [(g,tuple(x//scale for x in v)) for g,v in data]
    P = real(add_all(v for _,v in data))
    if even:
        data = [(g,v) for g,v in data if parity(g)>0]
    diag = real(data[0][1])
    m = real(add_all(times(v,conj(v)) for _,v in data))
    s = real(add_all(times(v,v) for _,v in data))
    H = char_blocks(data,r,l)
    K = char_blocks([(g,times(v,v)) for g,v in data],r2,l)
    return P,diag,top(H),top(K),m,s,H,K

# Rational bounds with outward rounding on a fixed grid of log values.
BILL = 10**15


def logint(a,b):
    need(a>=b>0,'logint domain')
    k=0
    while a>2*b:
        k+=1
        b*=2
    u,v=a-b,a+b
    q,d=u*u,v*v
    s=0
    for i in range(10):
        s+=2*BILL*u//((2*i+1)*v)
        u*=q
        v*=d
    err=11+2*BILL*u*d//(21*v*(d-q))
    if k:
        s+=k*L2[0]
        err+=k*(L2[1]-L2[0])
    return s,s+err


L2=logint(2,1)


def logb(x):
    z=F(x)
    if z<1:
        l,h=logb(F(1,z))
        return -h,-l
    a,b=logint(z.numerator,z.denominator)
    return F(a,BILL),F(b,BILL)


def hlow(x):
    return -x*logb(x)[1]-(1-x)*logb(1-x)[1]


def Uhi(r):
    a=F(r,r+F(21,20))
    return a*a*(LAMBDA_HI+F(logb(F(1+a,1-a))[1],2))+F(logb(F(1,1-a*a))[1],2)


LAMBDA_HI=logb(F(21,20))[1]


def interval(delta=F(1,500),step=2048):
    s=1+F(7,10)*delta
    la=F(21,20)
    min_gap,where,splice,count=1,0,0,0
    integral=0
    fac=factorial(12)
    factors=[fac//factorial(i) for i in range(11,-1,-1)]
    for j in range(9*step):
        if j>=step:
            r=F(j*j,step*(step+j))
            t=F((j+1)**2,step*(step+j+1))
            g=2*(F(r,1+r)*(F(j,step)-F(logint(step+j,step)[1],BILL))-F(integral,step*BILL))
            vals=[]
            if r<=la:
                vals.append(Uhi(t))
            if t>=la:
                vals.append(F(13,140)+F(logb(1+F(9,20)*F(t,s)**2)[1],2))
                if r<s*la:
                    vals.append(Uhi(la))
            gap=(1-delta)*g-s*s*max(vals)
            count+=1
            splice+=int(r<=la<=t)
            if gap<min_gap:
                min_gap,where=gap,j
        a,b=step**2,(j+1)*(step+j+1)
        u,v=1,1
        for c in factors:
            v*=b
            u=u*a+c*v
        num=BILL*(j+1)**2*fac*v
        den=(step+j+1)**2*u
        integral+=(num+den-1)//den
    return count,splice,min_gap*10**9//1,where


def polydiv(p, q):
    need(q[-1]==1, 'monic divisor')
    rem = p[:]
    quot = [0]*(len(p)-len(q)+1)
    while len(rem)>=len(q):
        t=rem[-1]
        i=len(rem)-len(q)
        quot[i]=t
        for j,x in enumerate(q):
            rem[i+j]-=t*x
        rem.pop()
    return quot,rem


def exact_peak(ps, shape):
    if isinstance(shape,int):
        return all(sign_shift(p,shape)[0] for p in ps) and any(sign_shift(p,shape)[1] for p in ps)
    lo,b,c=shape
    if not lo*lo-b*lo+c<0<(lo+1)**2-b*(lo+1)+c:
        return False
    found=False
    for p in ps:
        while len(p)>2:
            z,r=polydiv(p,[c,-b,1])
            if any(r):
                break
            p=z
            found=True
        if not sign_shift(p,lo)[0]:
            return False
    return found


def algebraic_ratio(v,k,d):
    if isinstance(v,int):
        return str(F(k*v,d))
    lo,b,c=v
    return dict(root='larger',monic_descending=[1,-b,c],interval=[lo,lo+1],factor=str(F(k,d)))


rejected=[]


def reject(label, accepted):
    need(label not in rejected and not accepted, 'negative control '+label)
    rejected.append(label)


def padded(A):
    return [r+[(0,0)] for r in A]+[[(0,0)]*len(A)+[(1,0)]]


def adversaries(A,even):
    n=len(A)
    l=5 if n==7 else 4
    pi=list(range(n))
    pi[0],pi[-1]=pi[-1],pi[0]
    B=[[conj(A[pi[i]][pi[j]]) for j in range(n)] for i in range(n)]
    # Third partner has independent private directions on all points.
    C=[[plus(conj(A[i][j]),scalar(int(i==j),l)) for j in range(n)] for i in range(n)]
    G=list(permutations(range(n)))
    a=[mono(A,g) for g in G]
    vals=[]
    for Y in [B,C]:
        y=[mono(Y,g) for g in G]
        D=real(add_all(a))*real(add_all(y))
        active=[i for i,g in enumerate(G) if not even or parity(g)>0]
        u=real(add_all(times(a[i],y[i]) for i in active))
        aa=real(add_all(times(a[i],conj(a[i])) for i in active))
        yy=real(add_all(times(y[i],conj(y[i])) for i in active))
        need(0<=u and u*u<=aa*yy<D*D,'paired Cauchy test')
        vals.append({'trivial_ratio':str(F(u,D)),'norm_ratio_squared_at_most':str(F(aa*yy,D*D))})
    return vals


def spectra():
    A=four()
    A1=four(1)
    fourth=[r[1:] for r in A[1:]]
    third=[[(2 if i==j else -1,0) for i in range(3)] for j in range(3)]
    cases=[
        ('S3',third,2,3,False,1,12,8,12,78,78,78),
        ('S4',fourth,2,3,False,1,2328,625,2328,847896,963096,847896),
        ('A4',fourth,2,3,True,1,2328,625,1164,459648,481548,423948),
        ('S5',A,2,3,False,1,7728,1250,8064,4319328,7706208,4319328),
        ('A5',A,2,3,True,1,7728,1250,4032,(2360343,3543552,2792778891264),3853104,2159664),
        ('S5prime',A1,3,4,False,10**12,7730328,1250625,(8065563,8066304,5972963328),
         4322720431896,7710061347096,4322720431896),
        ('A5prime',A1,3,4,True,10**12,7730328,1250625,(4032781,4033152,1493240832),
         (2361911146119,3546725401152,2798425995042196035182592),3855030673548,2161360215948),
        ('S7',pentagon(),2,3,False,1,1440,32,2100,11880,49480,11880)]
    out={}
    for name,X,r,s,even,scale,P,D,L,U,V,W in cases:
        pp,dd,ll,uu,vv,ww,h,k=spectral(X,r,s,even,scale)
        need((pp,dd,vv,ww)==(P,D,V,W),'enumerated values '+name)
        need(exact_peak(h,L) and exact_peak(k,U),'spectral maximum '+name)
        lower=L if isinstance(L,int) else L[0]
        high=U if isinstance(U,int) else U[0]+1
        need(high<=V<=D*lower and V**250<=P**499*D,'strong square '+name)
        need((lower>P)==(name in ('S5','S5prime','S7')),'pointwise POT '+name)
        reject(name+'_replace_norm_by_one_less',exact_peak(h,lower-1))
        reject(name+'_drop_identity_from_square',V==vv-dd**2)
        reject(name+'_increase_same_pair_top',exact_peak(k,high+1))
        reject(name+'_permanent_is_diagonal_product',pp==dd)
        if isinstance(U,tuple):
            reject(name+'_constant_term_tamper',exact_peak(k,(U[0],U[1],U[2]+1)))
        if isinstance(L,tuple):
            reject(name+'_linear_term_tamper',exact_peak(h,(L[0],L[1]+1,L[2])))
        out[name]=dict(unit=scale,permanent=P,diagonal=D,top=algebraic_ratio(L,1,1),
                       same_top=algebraic_ratio(U,1,1),conjugate_top=V,same_trivial=W,
                       same_ratio=algebraic_ratio(U,1,P**2),conjugate_ratio=str(F(V,P**2)),
                       schur_ratio=algebraic_ratio(L,D,P**2),identity_pair=str(F(D,P)),
                       ones_pair=algebraic_ratio(L,1,factorial(len(X))*P),
                       additional=adversaries(X,even))
    Y=padded(A)
    support=0
    for g in permutations(range(6)):
        z=mono(Y,g)
        if g[5]==5:
            need(z==mono(A,g[:5]),'padding')
            support+=1
        else:
            need(z==(0,0),'vanishing padding')
    need(support==120,'padded support size')
    out['S6']=dict(out['S5'],additional=adversaries(Y,False),ones_pair=str(F(8064,720*7728)))
    reject('pad_factor_six_on_norm',out['S6']['top']==str(6*8064))
    reject('pentagon_second_moment_POT',49480<=32*1440)
    reject('pentagon_second_moment_equals_norm',49480==32*2100)
    reject('five_POT_unperturbed',8064<=7728)
    reject('even_group_same_peak',out['S5']['top']==out['A5']['top'])
    reject('same_pair_trivial_attains_A4_norm',423948==459648)
    reject('identity_with_POT_violator_bad_orientation',1250>7728 or 8064<=7728)
    return out


def scalars():
    la=F(21,20)
    d=F(1,500)
    s=1+F(7,10)*d
    need(s**500>2 and (1+4*d)**500>4,'deletion factors')
    need(F(41,36)**2>la**5 and F(F(11,5)**2,1+F(11,5))>F(7,5),'balance')
    need(1+la*la==F(29,20)**2 and 9-8*la**2>0,'arrow arithmetic')
    need(2-8*d-F(1+F(9,20)**2,2)>F(4,3),'relaxed arrow')
    need(F(1,2)+LAMBDA_HI+F(logb(3)[1],2)<F(11,10) and logb(5)[0]>F(8,5),'small row')
    c=F(logb(F(20,9))[1],2)
    need(logb(2)[0]-3*c>-F(101,200),'large row')
    hquarter=-F(1,4)*logb(F(1,4))[0]-F(3,4)*logb(F(3,4))[0]
    need(F(13,140)+F(hlow(F(1,3)),2)-F(c,3)-F(hquarter,2)+F(logb(la)[0],12)>0,'switch')
    need(LAMBDA_HI<F(1,20) and 5*logb(2)[1]-3*logb(F(3,2))[0]-1<F(5,4),'chord')
    need(s*s*F(30,31)**2*(F(11,20)+F(25,62))<(1-d)*F(9,10),'small tail')
    need(sum(F(1,factorial(i)) for i in range(5))>F(8,3),'e lower')
    need(logb(10)[1]<F(8,3) and s*s*F(9,8)**2<(1-d)*F(4,3),'large tail')
    for i in range(12):
        x=F(i,30)
        H=1+4*x+2*x*x
        f=F(2*x,3*(2-x))-F(17*x,30)+F(1,24*(1-x))
        g=F((1-3*x)*(10-21*x),120*(2-x))+F(x*x,24*(1-x))
        need(f==g,'first polynomial')
        f=F(13,140)*(1+x)**2-F(101,600)-F(x*x,6)+F(3-3*x*x-8*x**4,36*H)
        g=F((1-x)*(33+29*x)*(22*x-3)**2+x*x*(195+988*x+56*x*x),37800*H)
        need(f==g,'second polynomial')
        r=F(x*x,1+x)
        need(1-F(2*x,5)-F(F(9,10),1+r)==F((1-x)*(4*x*x-2*x+1),10*(1+x+x*x)),'tail numerator')
        need(F(x,1+x)-F(2*x**3+8*x*x+10*x,10*(1+x)**2)==F(x*x*(1-x),5*(1+x)**2),'tail integral')
    n,sp,margin,j=interval()
    need((n,sp,margin,j)==(16384,1,234832,3433),'quantitative interval cover')
    reject('discard_slack_in_relaxed_deletion',F(1)**500>=2)
    reject('smaller_arrow_constant',F(21,20)**5>=F(41,36)**2)
    reject('balance_lambda_11_over_10',9>8*F(11,10)**2)
    reject('drop_factor_three_in_entropy',logb(2)[0]-4*c>-F(101,200))
    reject('inflate_uniform_grid_margin',margin>=300000)
    reject('remove_splice_comparison',sp==0)
    reject('stop_grid_at_eight',F(8**2,9)>=8)
    return dict(intervals=n,splice=sp,margin_floor_billionths=margin,critical_left=j,mesh=2048,
                exponent='499/250',diagonal_exponent='1/250')


def comm(x,y,bits):
    mask=(1<<bits)-1
    return (bin((x>>bits)&y&mask).count('1')+bin((y>>bits)&x&mask).count('1'))%2


def pauli(i,j):
    # X^a Z^b with scalar i^<a,b>, two tensor factors, product phase mod 4.
    def dot(x,y):
        return bin((x>>2)&y&3).count('1')
    return (dot(i,i)+dot(j,j)-dot(i^j,i^j)+2*dot(i,j))%4


def quotient_tests():
    # C2^4. Count all terms in the third moment before discarding noncommuting pairs.
    lines={tuple(sorted((i,j,i^j))) for i,j in combinations(range(1,16),2) if not comm(i,j,2)}
    incidence=[sum(x in L for L in lines) for x in range(1,16)]
    need(len(lines)==15 and incidence==[3]*15,'symplectic lines')
    coeff={L:0 for L in lines}
    for i,j in permutations(range(1,16),2):
        e=pauli(i,j)
        if comm(i,j,2):
            need((pauli(j,i)-e)%4==2,'cubic cancellation')
        else:
            need(e%2==0,'commuting real phase')
            L=tuple(sorted((i,j,i^j)))
            coeff[L]+=(-1)**(e//2)
    need(all(abs(c)==6 for c in coeff.values()),'third moment multiplicities')
    for v in [F(i,3) for i in range(4,50)]:
        z=F(v-1,2)
        need(F(3*v,5)-3-z+F(v,z)==F((v-3)**2+16,10*(v-1)),'third moment inequality')
    reject('omit_one_Pauli_line',len(lines)-1==15)
    reject('every_pair_commutes',all(not comm(x,y,2) for x,y in combinations(range(1,16),2)))
    reject('third_moment_no_sign',all(c==6 for c in coeff.values()))
    # Seven pairwise anticommuting Pauli monomials on three bits.
    gamma=[(1<<j)|(((1<<j)-1)<<3)|(t<<(3+j)) for j in range(3) for t in (0,1)]+[56]
    need(len(set(gamma))==7 and all(comm(x,y,3) for x,y in combinations(gamma,2)),'Clifford family')
    e6=F(8**2+7*3**2,11**2)
    need(8**2>9*7 and 8+3==11 and e6==F(127,121),'six-bit obstruction')
    reject('extend_binary_four_to_six',e6<=1)
    reject('eighth_gamma_by_duplication',all(comm(x,y,3) for x,y in combinations(gamma+[56],2)))
    # C4 x C4. All cyclic lines, plus the even plane.
    V=list(product(range(2),repeat=2))
    phase=[0,1,1,0]
    cyc=set()
    for a,b in product(range(4),repeat=2):
        if a%2==b%2==0:
            continue
        cyc.add(tuple(sorted(((a*j)%4,(b*j)%4) for j in range(4))))
        shifts=[]
        for i,(p,t) in enumerate(V):
            u=(p+a)%2
            v=(t+b)%2
            j=V.index((u,v))
            if j>i:
                r=2*b*p+4*v*((p+a)//2)
                w=2*b*u+4*t*((u+a)//2)
                shifts.append((phase[j]-phase[i]-(r-w)//2)%8)
        need(len(shifts)==2 and all(z%2 for z in shifts),'fourth-root eigenlines')
    need(len(cyc)==6 and 2*4**2<3**2*2**2,'cyclic upper bound')
    e4=F(64,49)
    reject('fourth_root_quotient_energy',e4<=1)
    reject('commuting_square_subgroup_cyclic',any(all(a%2==b%2==0 for a,b in L) for L in cyc))
    # Odd-prime Weyl evaluation: sum of all displacement matrices equals p times parity.
    for p in (3,5,7):
        for j,row in product(range(p),repeat=2):
            x=(row-j)%p
            count=[0]*p
            for b in range(p):
                count[(b*(j+(p+1)//2*x))%p]+=1
            need(count==([p]+[0]*(p-1) if (row+j)%p==0 else [1]*p),'parity sum')
        need((p-1)**2+p*p-1==2*p*(p-1),'odd energy')
        reject('odd_plane_%d_line_extension'%p,2*(p-1)<=p)
    # D22. Correlation determines the complete spectrum of the reflection operator.
    b=[0,3,-3,3,3,3,-3,-3,-3,3,-3]
    need(sum(b)==0 and [sum(b[i]*b[(i+h)%11] for i in range(11)) for h in range(11)]==[90]+[-9]*10,'D22 autocorrelation')
    need(100>=99 and all(0<=10+t<=13 for t in b),'D22 proper traces')
    reject('dihedral_all_subgroup_traces_pay_energy',100+sum(t*t for t in b)<=169)
    # S3 middle-region convex tests.
    z=[]
    for l,h,u in [(F(1,2),F(2,3),F(1,3))]:
        for x,y in product([l,h],[0,u]):
            z.append(F(y*y+1+(3*x-y-1)**2,3)+2*(1-x)**2+y*y)
        for x,y in product([l,h],[u,F(1)]):
            z.append(F(2*y*y+(3*x-y)**2,3))
    need(max(z)<=1 and min(z)>0,'S3 rectangles')
    reject('S3_move_cutoff_to_quarter', F(2*F(1,4)**2+(2-F(1,4))**2,3)<=1)
    # S3 endpoint-only fake. Values on 1, r,r^2, s,rs,r^2s.
    b=[2,-1,-1]
    need(sum(b)==0 and [sum(b[i]*b[(i+j)%3] for i in range(3)) for j in range(3)]==[6,-3,-3]
         and 9<36,'S3 Fourier eigenvalues')
    reject('S3_ignore_subgroup_tests',36+sum(x*x for x in b)<=36)
    reject('S3_endpoint_fake_passes_reflection',6+b[0]<=6)
    # Cyclic composite example Q=C4, E=C2, two conjugate types.
    twists=[[1,1],[1,-1]]
    sums=[sum(sum(a*b for a,b in zip(u,v)) for u in twists) for v in twists]
    need(sums==[2,2] and sum(sum(x*x for x in u) for u in twists)==4,'C4 orbit average')
    reject('C4_ambient_and_axis_suffice',max(sums)<=2 and 4<=2)
    return {'binary_lines':len(lines),'binary_six':str(e6),'fourth_root_plane':str(e4),
            'odd_plane_3':'4/3','D22':'190/169','S3_max_rectangle':str(max(z)),'C4_fake_energy':2}


def cut_and_fiber():
    U=[[1,0],[0,1],[1,1],[-1,1],[1,2],[2,1]]
    G=[[(sum(a*b for a,b in zip(x,y)),0) for y in U] for x in U]
    def P(A):
        return real(add_all(mono(A,g) for g in permutations(range(len(A)))))
    def diag(A,B):
        return [r+[(0,0)]*len(B) for r in A]+[[(0,0)]*len(A)+r for r in B]
    A=[row[:3] for row in G[:3]]
    B=[row[3:] for row in G[3:]]
    D=diag(A,B)
    perms=list(permutations(range(3)))
    need(P(G)==3360 and P(D)==P(A)*P(B)==336,'cut')
    for g,h in product(perms,repeat=2):
        k=g+tuple(i+3 for i in h)
        need(mono(G,k)==mono(D,k)==times(mono(A,g),mono(B,h)),'orbit factor')
    reject('full_permanent_ignores_cross_block',P(G)==P(D))
    reject('reverse_Lieb_cut',P(G)<=P(D))
    C=[[(4,0),(1,0),(0,-1)],[(1,0),(4,0),(1,0)],[(0,1),(1,0),(4,0)]]
    Cs=[[conj(z) for z in r] for r in C]
    fiber=[(g,h) for g,h in product(perms,repeat=2) if parity(g)==parity(h)]
    # Both split traces on the 18-element subgroup.
    def inv(g):
        return tuple(g.index(i) for i in range(len(g)))
    def std(g):
        return sum(i==j for i,j in enumerate(g))-1
    def character(g,h,t):
        return (2 if (g==h if t==1 else g==inv(h)) else -1) if parity(g)==1 else 0
    def average(fun):
        u=add_all(times((fun(g,h),0),times(mono(C,g),mono(Cs,h))) for g,h in fiber)
        return real(u)
    split=[]
    for t in (1,-1):
        need(sum(character(g,h,t)**2 for g,h in fiber)==18,'split character norm')
        split.append(F(average(lambda g,h:character(g,h,t)),2))
    ext=F(average(lambda g,h:std(g)*std(h)),4)
    need(split==[4099,4093] and ext==4096,'split inequality')
    untw=average(lambda g,h:1)
    det=real(add_all(times((parity(g),0),mono(C,g)) for g in perms))
    need(2*untw==P(C)**2+det**2 and P(C)==76 and det==52,'binary twist')
    mate=[[times(x,y) for x,y in zip(c,d)] for c,d in zip(C,Cs)]
    need(P(mate)==real(add_all(times(mono(C,g),mono(Cs,g)) for g in perms))==4146,'Chollet identity')
    reject('split_equals_restriction_average',split[0]==ext)
    reject('split_induction_binds_each',max(split)<=ext)
    reject('forget_index_two_denominator',untw==P(C)**2+det**2)
    reject('full_square_equality_everywhere',P(mate)==P(C)**2)
    reject('C2_mismatch_not_detected',any(parity(g)!=parity(h) for g,h in fiber))
    cosets=[real(add_all(mono(C,g) for g in perms if parity(g)==t)) for t in (1,-1)]
    need(cosets==[64,12] and sum(x*x for x in cosets)==untw,'kernel coset energy')
    reject('kernel_E_energy_bounded_by_raw_square',sum(x*x for x in cosets)<=P(mate))
    # Nonabelian indicator for all 36 pairs.
    for g,h in product(perms,repeat=2):
        j=tuple(g[inv(h)[i]] for i in range(3))
        need(1+parity(j)+2*std(j)==6*int(g==h),'Peter-Weyl')
    reject('S3_indicator_drop_degree',1+1+2==6)
    reject('S3_linear_twists_complete',1+1==6)
    # C3 dual. Compute orthogonality using coefficients modulo 1+w+w^2.
    for i,j in product(range(3),repeat=2):
        c=[0]*3
        for k in range(3):
            c[(k*(i-j))%3]+=1
        need(c[0]-c[2]==3*int(i==j) and c[1]==c[2],'conjugate C3 pairing')
    reject('C3_dual_omit_conjugation',sum((k*2)%3==0 for k in range(3))==3)
    # X=I2, Y=J2, quadratic forms on both eigenvectors.
    X=[[1,0],[0,1]]
    Y=[[1,1],[1,1]]
    XY=[[a*b for a,b in zip(u,v)] for u,v in zip(X,Y)]
    def form(H,v):
        return sum(H[i][j]*v[i]*v[j] for i,j in product(range(2),repeat=2))
    minusvec,plusvec=(1,-1),(1,1)
    need([form(H,v) for H in (X,Y,XY) for v in (minusvec,plusvec)]==[2,2,0,4,2,2],'I,J Schur test')
    reject('false_Loewner_Schur',form(Y,minusvec)>=form(XY,minusvec))
    reject('replace_top_by_largest_diagonal',form(Y,plusvec)<=form(X,plusvec))
    reject('large_quotient_forces_strict_slack',P([[(1,0),(0,0)],[(0,0),(1,0)]])>1)
    M=[[(2 if i==j else -1,0) for i in range(3)] for j in range(3)]
    reject('absolute_dominance_on_S3',sum(abs(real(mono(M,g))) for g in perms)<=P(M))
    # V4: projective factors from the dihedral group acting on four letters.
    def coc(x,y):
        return (-1)**((x>>1)*(y&1))
    for x,y,z in product(range(4),repeat=3):
        need(coc(x,y)*coc(x^y,z)==coc(y,z)*coc(x,y^z),'Pauli cocycle')
    reject('V4_all_invariant_types_extend',coc(1,2)==coc(2,1))
    reject('product_radical_is_coordinate_radical',coc(1,2)**2!=coc(2,1)**2)
    reject('endpoint_PDC_alone_V4',F(2**2,2)<=1)
    return dict(cut=[P(G),P(D)],split=list(map(int,split)),parity=untw,diagonal=P(mate),fiber_size=len(fiber))


def central_examples():
    # H_3 over C3^2. An invariant irreducible which cannot extend.
    triples=list(product(range(3),repeat=3))
    def mul3(g,h):
        a,b,c=g
        x,y,z=h
        return (a+x)%3,(b+y)%3,(c+z+b*x)%3
    def inverse(g):
        a,b,c=g
        return (-a)%3,(-b)%3,(a*b-c)%3
    def conjugate(g,h):
        return mul3(mul3(g,h),inverse(g))
    pairs3=[(i,j) for i,j in product(triples,repeat=2) if i[:2]==j[:2]]
    def ch(g,h):
        return ((g[2]+h[2])%3,3) if g[:2]==(0,0) else (0,0)
    def rep(g,h):
        return g[0],2*g[1]%3,(g[2]+h[2])%3
    mapped={(g,h):rep(g,h) for g,h in pairs3}
    for i,j in product(pairs3,repeat=2):
        ij=(mul3(i[0],j[0]),mul3(i[1],j[1]))
        need(mapped[ij]==mul3(mapped[i],mapped[j]),'Heisenberg fiber homomorphism')
    norm=sum(ch(i,j)[1]**2 for i,j in pairs3)
    need(norm==len(pairs3)==81,'irreducible degree three')
    need(all(ch(conjugate(x,i),conjugate(y,j))==ch(i,j) for x,y in product(triples,repeat=2)
             for i,j in pairs3),'independent conjugations')
    x,y=(1,0,0),(0,1,0)
    need(mul3(conjugate(y,x),inverse(x))==(0,0,1),'central commutator')
    reject('invariant_degree_three_extends',any(a*b==3 and a%3==b%3==0
                                             for a,b in product(range(1,4),repeat=2)))
    reject('omit_cocycle_on_second_coordinate',rep(mul3(y,x),mul3(y,x))[2]==mul3(y,x)[2])
    # Exact C3 kernels with non-real entries, using pairs a+b*w and w^2=-1-w.
    def mulw(u,v):
        a,b=u
        c,d=v
        return (a*c-b*d,a*d+b*c-b*d)
    roots3=[(1,0),(0,1),(-1,-1)]
    vals=[(2,0),roots3[1],roots3[2]]  # delta_e plus a character
    def transform(k):
        return add_all(mulw(v,roots3[i*k%3]) for i,v in enumerate(vals))
    fourier=[real(transform(k)) for k in range(3)]
    direct=real(add_all(mulw(v,v) for v in vals))
    conjugated=real(add_all(mulw(v,vals[-j]) for j,v in enumerate(vals)))
    need(fourier==[1,1,4] and 3*direct==sum(v*fourier[-j] for j,v in enumerate(fourier))
         and 3*conjugated==sum(v*v for v in fourier),'Fourier conjugation')
    reject('ordinary_product_same_as_Hermitian_pairing',direct==conjugated)
    # Check the quantitative theorem at small rational PSD matrices which have
    # both cycle signs, including the all-ones endpoint.
    count=0
    for vectors in product(((1,0),(0,1),(1,1),(1,-1),(2,1)),repeat=4):
        A=[[sum(a*b for a,b in zip(v,w)) for w in vectors] for v in vectors]
        f=[A[0][g[0]]*A[1][g[1]]*A[2][g[2]]*A[3][g[3]] for g in permutations(range(4))]
        P,D,Z=sum(f),f[0],sum(a*a for a in f)
        need(Z**250<=P**499*D,'small Gram square')
        count+=1
    need(count==625,'complete grid')
    return dict(invariant_group_order=norm,invariant_degree=3,twists=fourier,
                bilinear=direct,Hermitian=conjugated,rational_four_lists=count)


def alternating_nine():
    # A rank-two Gram in the natural degree-nine action.
    vectors=[((1,0),(0,0))]+[((a,0),times((2,0),z)) for a in [3,1] for z in roots(4)]
    def sq(t):
        return sum(a*a for a in t)
    coeff=[(1,0)]
    for a,b in vectors:
        coeff=[plus(times(a,x),times(b,y)) for x,y in zip(coeff+[(0,0)],[(0,0)]+coeff)]
    need([real(x) for x in coeff]==[81,0,0,0,-1312,0,0,0,256,0],'nine Fock polynomial')
    P=sum(factorial(j)*factorial(9-j)*sq(x) for j,x in enumerate(coeff))
    # Second permanent calculation by the subset recurrence with the first
    # popcount(mask) rows assigned to the columns of mask.
    gram=[[plus(times(conj(a),c),times(conj(b),d)) for c,d in vectors] for a,b in vectors]
    dp=[(1,0)]
    for mask in range(1,512):
        i=bin(mask).count('1')-1
        dp.append(add_all(times(dp[mask^(1<<j)],gram[i][j]) for j in range(9) if mask&(1<<j)))
    need(real(dp[-1])==P==9980737920,'nine permanent')
    def match(v,k):
        if not k:
            need(len(v)<=1,'at most one unpaired')
            return 1,(sq(v[0][0]) if v else 1)
        (a,b),rest=v[0],v[1:]
        count,total=0,0
        if len(v)>2*k:
            count,x=match(rest,k)
            total=sq(a)*x
        for j,(c,d) in enumerate(rest):
            m,x=match(rest[:j]+rest[j+1:],k-1)
            count+=m
            total+=sq(plus(times(a,d),neg(times(b,c))))*x
        return count,total
    count,total=match(vectors,4)
    # Independent signed-transversal sum, without using the recursion.
    w={}
    for S in combinations(range(9),4):
        t=(1,0)
        for j,(a,b) in enumerate(vectors):
            t=times(t,b if j in S else a)
        w[frozenset(S)]=t
    cross=[0]*5
    for S,x in w.items():
        for T,y in w.items():
            j=len(S-T)
            cross[j]+=sum(a*b for a,b in zip(x,y))
    other=sum((-1)**j*factorial(j)*factorial(5-j)*x for j,x in enumerate(cross))
    need(count==945 and total==other==915898368,'matching contraction')
    tr=count*16
    need(tr==comb(9,4)*factorial(5),'matching trace')
    lower=F(factorial(9)*total,2*tr)
    need(lower==10990780416>P and F(lower,P)==F(9540608,8663835),'A9 vector failure')
    reject('alternating_nine_POT',lower<=P)
    reject('unsigned_matching_kernel',sum(factorial(j)*factorial(5-j)*x for j,x in enumerate(cross))==total)
    reject('forget_unpaired_root',sum(match(vectors[:j]+vectors[j+1:],4)[1] for j in range(9))==total)
    reject('double_A9_frame_order',lower==F(factorial(9)*total,tr))
    reject('drop_Fock_middle',P==factorial(9)*81**2+factorial(8)*256**2)
    eight=[((25,0),times(c,z)) for c in [(13,0),(34,34)] for z in roots(4)]
    P8=factorial(8)*(25**16+16*(13*34)**8)+factorial(4)**2*(4*(25*34)**4-(13*25)**4)**2
    count8,total8=match(eight,4)
    ratio8=F(12*total8,P8)
    need(count8==105 and ratio8==F(8925693750924896240234375,9089677045560116884742754),
         'eight matching diagnostic')
    reject('eight_matching_witness_already_exceeds_one',ratio8>1)
    return dict(permanent=P,matchings=count,trace=tr,contraction=total,top_at_least=int(lower),
                ratio_at_least=str(F(lower,P)),eight_matching_comparison=str(ratio8))


def small_dihedral():
    out={}
    for p in (5,7):
        values=[]
        for k in range(1,p+1):
            def e(j):
                return sum(comb(k,i)*comb(p-k,j-i)*(2-F(p,k))**i*2**(j-i) for i in range(j+1))
            s=F(p*(p-k),2*k)
            if p==5:
                vals=[F(23*(1-F(e(4),5))+5*(1-e(5)-2*s),28)]
            else:
                def residual(t):
                    w=F(5*(t+4),108)-F(1,14)
                    return (1-w)*(1-F(e(4),35)+F(5*t*s,126))+w*(1-F(e(5),21)+(F(t,42)-F(20,21))*s)
                vals=[residual(1),residual(8)]
            need(min(vals)>=0,'simplex residual')
            values.append(list(map(str,vals)))
        out[str(p)]=values
    reject('C5_crude_pair_count_suffices',2**2>=5)
    reject('D7_crude_pair_count_suffices',2**3>=14)
    return out


# Independent polynomial replay for the Peng-Wu order-four rational data below.
# Monomials are sorted tuples of directed edges, encoded as 0..11.
pairs=list(combinations(range(4),2))
arcs=pairs+[(j,i) for i,j in pairs]
W=((1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1))   # twice the isometry
one={():1}


def accum(out,key,c):
    if c:
        v=out.get(key,0)+c
        if v:
            out[key]=v
        else:
            out.pop(key,None)


def linear(items):
    out={}
    for coef,pol in items:
        for mon,v in pol.items():
            accum(out,mon,coef*v)
    return out


def mul(p,q):
    out={}
    for x,a in p.items():
        for y,b in q.items():
            accum(out,tuple(sorted(x+y)),a*b)
    return out


def minus(p,q):
    return linear([(1,p),(-1,q)])


def term(M,g):
    z=one
    for i,j in enumerate(g):
        z=mul(z,M[i][j])
    return z


def determinant(M):
    return linear((parity(g),term(M,g)) for g in permutations(range(len(M))))


def point_gap(M):
    n=len(M)
    out=[[{} for _ in range(n)] for _ in range(n)]
    for g in permutations(range(n)):
        p=term(M,g)
        for j,i in enumerate(g):
            out[j][j]=linear([(1,out[j][j]),(1,p)])
            out[i][j]=minus(out[i][j],p)
    return out


def four_forms():
    I=range(4)
    E=[[one if i==j else {(arcs.index((i,j)),):1} for j in I] for i in I]
    def complement(t):
        return [[minus({():t} if i==j else {},E[i][j]) for j in I] for i in I]
    def minors(M):
        return [[minus(mul(M[i][a],M[j][b]),mul(M[i][b],M[j][a])) for a,b in pairs] for i,j in pairs]
    def sums(S):
        return linear((1,mul(E[i][j],E[j][i])) for i,j in S)
    r=[sums([(i,j) for j in I if i!=j]) for i in I]
    N=point_gap(E)
    G=point_gap([r[1:] for r in E[1:]])
    tr=linear((1,G[i][i]) for i in range(3))
    co=determinant([r[:2] for r in G[:2]])
    rem=linear([(6,mul(r[0],tr)),(-3,co)])
    B=complement(3)
    C=complement(2)
    fifth={():F(1,5)}
    cut=minus(sums([(0,2),(0,3),(1,2),(1,3)]),fifth)
    cones={'1':[[one]],'E':E,'3I-E':B,'E3E':[[linear((1,mul(E[i][h],B[h][j])) for h in I) for j in I] for i in I],
           't2':[[linear([(2,sums(pairs)),(-2,one)])]],'d2':[[minus({},determinant(C))]],
           'd3':[[determinant(B)]],'L2E':minors(E),'L2_3E':minors(B),
           'v0':[[minus(r[0],fifth)]],'c22':[[cut]],'r0_ub':[[minus(fifth,r[0])]],
           'r1_r0':[[minus(r[1],r[0])]],'c22_lb':[[cut]],'g_rem':[[rem]]}
    target={}
    for a,b in product(range(3),repeat=2):
        poly=linear((F(W[a][i]*W[b][j],4),N[i][j]) for i,j in product(I,repeat=2))
        for m,c in poly.items():
            target[m,a,b]=c
    # Class expansion on both degrees for the dimension-two blocks.
    for n in (3,4):
        A=[row[:n] for row in E[:n]]
        D=[row[:n] for row in C[:n]]
        lhs=[]
        for g in permutations(range(n)):
            if n==3:
                fixed=sum(i==j for i,j in enumerate(g))
            else:
                fixed=sum({g[0],g[j]} in ({0,j},set(range(4))-{0,j}) for j in range(1,4))
            lhs.append((2*(2-fixed),term(A,g)))
        need(linear(lhs)==linear([(1,determinant(A)),(-3,determinant(D))]),'two-dimensional trace')
    return cones,determinant(E),target


def symmetries(small):
    for p in permutations(range(4)):
        if small and p[0]!=0:
            continue
        idx=[]
        for a in W:
            row=tuple(a[p[j]] for j in range(4))
            idx.append((W.index(row),1) if row in W else (W.index(neg(row)),-1))
        for flip in (False,True):
            trans=[arcs.index((p.index(i),p.index(j))) for i,j in arcs]
            if flip:
                trans=trans[6:]+trans[:6]
            yield idx,trans,flip


def positive_rational(M):
    # Clear all denominators with a positive common factor, then symmetric Bareiss.
    den=1
    for row in M:
        for u in row:
            den=den*u.denominator//gcd(den,u.denominator)
    T=[[v.numerator*(den//v.denominator) for v in row] for row in M]
    old=1
    for i in range(len(T)):
        pivot=T[i][i]
        if pivot<=0:
            return False
        for j in range(i+1,len(T)):
            for k in range(j,len(T)):
                q,r=divmod(pivot*T[j][k]-T[i][j]*T[i][k],old)
                need(r==0,'fraction-free pivot')
                T[j][k]=q
        old=pivot
    return True


def monomial(v):
    need(len(v)==12 and all(type(k) is int and 0<=k<=6 for k in v),'SOS exponent')
    return tuple(i for i,k in enumerate(v) for _ in range(k))


def order_four():
    cones,det,target=four_forms()
    out=[]
    for small,blob in enumerate(SOS_DATA):
        # The compressed literals contain JSON arrays of numbers and indices only.
        cert=json.loads(zlib.decompress(base64.b64decode(blob,validate=True)))
        raw={}
        pivots=0
        for block in cert['blocks']:
            name=block['cone']
            need(name in (('1','E','3I-E','E3E','t2','d2','d3','r0_ub','r1_r0','c22_lb','g_rem') if small else
                          ('1','E','3I-E','E3E','t2','d2','d3','v0','c22','L2E','L2_3E')),'domain of cone')
            cone=cones[name]
            basis=[(u,monomial(v),a) for u,v,a in block['basis']]
            n=len(basis)
            need(n==block['d'] and all(0<=u<len(cone) and a in (0,1,2) for u,_,a in basis),'cone basis')
            M=[[0]*n for _ in range(n)]
            for i,j,a,b in block['X_upper']:
                need(0<=i<=j<n,'Gram indices')
                M[i][j]=M[j][i]=F(int(a),int(b))
            need(positive_rational(M),'nonpositive SOS block')
            pivots+=n
            for i,(u,v,a) in enumerate(basis):
                vc=tuple((j+6)%12 for j in v)
                for j,(w,x,b) in enumerate(basis):
                    if M[i][j]:
                        for y,t in cone[u][w].items():
                            accum(raw,(tuple(sorted(vc+x+y)),a,b),t*M[i][j])
        need(len(cert['free_meta'])==len(cert['alpha_Q']),'free lengths')
        for (v,a,b),(c,d) in zip(cert['free_meta'],cert['alpha_Q']):
            m=monomial(v)
            need(a in (0,1,2) and b in (0,1,2),'free columns')
            for y,t in det.items():
                accum(raw,(tuple(sorted(m+y)),a,b),t*F(int(c),int(d)))
        transforms=list(symmetries(small))
        avg={}
        for (m,a,b),c in raw.items():
            for Wp,subst,flip in transforms:
                i,si=Wp[a]
                j,sj=Wp[b]
                if flip:
                    i,j=j,i
                key=(tuple(sorted(subst[l] for l in m)),i,j)
                accum(avg,key,c if si==sj else -c)
        need(avg=={key:len(transforms)*v for key,v in target.items()},'exact polynomial identity')
        record=(len(cert['blocks']),pivots,len(transforms),len(raw),len(avg))
        need(record==[(80,1065,48,1810,108),(149,1527,12,1818,108)][small],'certificate dimensions')
        out.append(record)
        reject('SOS_wrong_group_size_'+str(small),avg=={key:(len(transforms)-1)*v for key,v in target.items()})
        reject('SOS_wrong_sign_'+str(small),avg=={key:-len(transforms)*v for key,v in target.items()})
    reject('SOS_indefinite_Gram',positive_rational([[2,3],[3,2]]))
    reject('SOS_zero_last_pivot',positive_rational([[1,1],[1,1]]))
    need(F(91,50)<F(119,60) and F(14,45)*F(128,225)>F(51,125)**2,'small cut inequalities')
    return out


# Peng & Wu, Lieb's Permanental Dominance Conjecture for All Solvable
# Subgroups of Symmetric Groups, order-four certificates. Data only.
# MIT License
# 
# Copyright (c) 2026 Qian Peng and Peiwei Wu
# 
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
# 
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
# 
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.
SOS_DATA=(
    (
        b'eNrsvdmuJcmSHfYv9ZwHcDOf+50PAvQBAhoNgWwRkiCBJEjoidC/ywaPkzvClntUU317uH2q8l6gtmdE+GBusy3773/8h//7P//9//Xf/vibv/'
        b'3vf/z9f/5P//GPv/mD/vj1x9//H//+v/7v8h9/+0W/vvgX/eK/+/XH//bH37Rff/yHf//f/k/9+3+bfsmf+79k/6a/0z/HcXoZZzRO9v+8ff/H'
        b'OL2M89/Jev6X//X/+S//5T/+V19L+mULr0n++UOe1oncf2F59P5L/pUfv5Rf5fFL/VVvv/zd//trv9P2J/tW57ettu06bPUap5fxf4yteFmUfU'
        b'fXROOdftIL/aQX+kkv9EMv9EMv9HOmT/vf4f1rnF7Gwfvp9wrh+2/j9DIe3k+fMwDvf4zTy/h6P6HT+Xj/dpxexiHRNmKm1oX+KK1//rD3ZBtL'
        b'cEw42ldnHkPpluvnUP/1R0+NZnxo6EN4aMoQlTLRC0kmWXlQsefW2Bqi/RDvp0h5PxMq2/lTPc1St2Q3l74b+9P8cnNKeX8SeXsSeX8S+XASeX'
        b'8SeX8S+XAS+XASeX8S+XQS+XAS+XAS7zLo19823W2mYc+237/qS0cuz6k03Wf4u2wy5Z4S9ev130O6x180Z2MOp91smw+jSjppss5vfP6eN/PQ'
        b'LcYz1x3eTlF2YT+Hvh3sulG1Zf3Y7WclRwK/Ky22NiMFdNumMnrNYIj2Q4zX250Q0Rx0i+Dv9TA5pcDdFPpubOg+xO0Zug3wQ8OJZfMyI5XdGE'
        b'OCGLYNBKZghAIH6n5ybXMOwzYBDk1b7OhMv6+n/+5LTSkPnvEpX+x2lHfEPG3FcAHTF70bk3WPOozGa5OJrp91zdtp9O0gLTE3cp/02GRacm7k'
        b'DMd4zxJoyTq41+TCbjtW91tKl7zbzalvB+laTIdjp8XQaTF0WAydF0OnxdBpMWwTDhJBf8csV0c2PFeHtkxXB/dcV0f3bJdczEbOQnl3rynvLz'
        b'bl/c2mvL/a8in9GphGOTBTHdxyUx3cslN5p60hMhMd2d9THT1cVBd/mH5d+mFS6dfY87mtFZh+uRvhz1m2rurz1gj8HqeX8b+oZZuWtb4cI3pA'
        b'74uil0XRy6JoY3lettdp09Y4vYzf3n+3v6LnBYzTy/j3+wnZvh/v34zTyzi0PL/t043l+TFOL+P/fJ6jpbXffjFF9PaL6V63X0wTuc/QZfT9Nx'
        b'dn999cKtx/cx58/80Z4p+7NnJx8j+AEyT9u4dLY+P0Mv4X5gRJmdtiBPPPLIlflsQvSzrf08hn6IXP0IHP0PEebcfpZfxf2z06H/+3hzP/KZKm'
        b'l/Onl/OnrQdvT1/0Ql90oK/7KJJj9CLH6CjHAo280G96od90eD/y0IJxehn/eD8d78dmnF7Gj/cvvdy/9HL/dnKYAH1uxullHLyf4PluxullHM'
        b'h5AvdrO04v47f303b/t+P0Mg75XyUqBXhk9QdKvSXgwDY7k2ulPJ+2lnm+v4h6Tmar3MfUYCplsgzHtwrLlLFUOkGXOeVcEzcwqFYM9T7E9Nv4'
        b'zfuomeJ0pvlPx5wDOaxlc2bNzf0U9wfdk5ippDLBSswQZ3mWM3hWN2iOnPrTlnOXgpxHozk6dqG3VtJkim+VHcqjt8k5nqVs0Ji1VfCYO7Nz7g'
        b'V9ULW4Vup82IBCAepQmlV2fc7wUjZ/0myyCEQ8Rj1UiDiDvWPZHqGQWhs4Ey5r34uT5S1QwFUnIptHYEpqBjchyVrjibASEKsZ/DndNTbUj565'
        b'DUBbbD7WWblNMNmse8SNU7G9vZ9Jlj0SazYZsWdfyBrR/ZH/HKM9z8vUk5xGFdKaj6mS3UoZ5MFM0aD3eylXnVLYArKL2WZip+YPa19vJfeqVP'
        b'f7IR+RLR0yRJ807iPm0peFD31b+RwxZ/Xk1lIC7gG7kGNkmUa852Q3krN8sDQ4TLZx3IoRwMemLteYUHLtRB08mm3v0qA0wabL7uRaulza5+Vy'
        b'59iQlbY0ZnxS+daYJFykos/KRjHzbL2i9ehmFa5yLCXHV09lHrJTVCjExfx6ZiZnQLcjsNs5ZVbu9TH/6zVkHn7lIba/7ZMO9F6KMBAmDPxM62'
        b'LynEJeDRCf3k2ZYoOXnvx6khC8MNQeV6P0lGvmPBr69tBdTHICFI/HrmiVPRau8VySXVDikXJndDx6R0kk0pg0wHezi0EqeXIP42Y4NGqj283h'
        b'zxHZSg3oiWgBj6mbT2h81JTjoIXuhG8I233KbLZopuwDJarPTWSLHskWMnhuGJEOEdn5wVRYb+SoQ4g/U5yNh9tEPsip9fvuskeSRD427j18Uu'
        b'+j8AA58Irem5XN8RRe9rxTywUsmkfrhSfYIg9vttJymlGouStYeBDpBnf0cZMGJIwCEAXbrRQ5y/I8Gp3mKmfZMyPV+6rZGFhpwqIJfFlvZsvy'
        b'7E2PWWNqhhYSOTTRjrFx95racM3h8V3Zslbkm4N72E829zEJNZae42jzOyDrzWC9ejXlZpIQORpVDjbkJO7LXYOyVbWU5oL+Rjp6MYWZlF6ZwA'
        b'3Re/nFs49S+ekqZruWxKV14Qkg+q3Gey79U7b6gKpeQm/0cWw+oPtTqZaRNhkEourKzs/HTCyFoIg8TnFEaWhm2bQneVsKwZDbP9HH7L6JntLn'
        b'g6uvFIIxuajkm0m283f+gNx5uWc9fMoDG0XZMk4gUFWr9h61iZVEkIdI07RJIpAlCFGAr9r9SrVl+F7dmtRLLmjQ8ivEYqng5me/XnIvqT+Vo2'
        b'x3S24WO7XdZ2R3S7jFBMwo+9ViMTyMWdw2Xe9VTqIE5yfN2KWSeardAYhQb1Wboo8GTT7blZLLmPIAY8NUHD/M9q3fZLtMecq51xweyhbtp29d'
        b'bP3qJoxQzECZMXaL5OLLCYb5m79rDvlnUhyrZt7UBl5bXEQJixIVFYwqMxmp8gCflJXLtRXZNsCD05ZWan7y3LJC3/I9BtZIsXvDMtXaG1iLua'
        b'JpFgLir7hTOhdReHrIh/HrI3rBshzq/clqFocYc+NpcqyQnehZc7aoK5Xr/ihDAS9WWS46cG3gvZ6dVEVuBjFQ/PLUKceW7+y42N0RBieaInhM'
        b'+UsRsdMzODS7O0Xs4PRgWMXujuiCwgMLWCT7Bonl1OPe6u0RE0JsHXSien9E4qSENs8lkgh+J+vHWmSDRMEVuyVurF4i2TZ5FE3XJVKTzQP+km'
        b'KXSfTEImZk2CRzFWsqVonssFrK1BhJxsCD3cPyk+OVqGZpyfayXGHwqJJC7qKlBNO0upmVxKbhYIBWN7JYpNNoGXzVUxBSFkaLZuyJQnJuo1Ww'
        b'Wr00LHYWdTiqpugUFtA7+rKxVHLez7cRYys5A4KobmQJnxZru6MJK0nQSDe1YI2ZkcVqTnPwOFQ3s4T/txSMt7p8INxFMapgVOWy6KadwJjyFR'
        b'mY9HAcVLexklgGOdzT6haWUGib9ckZqhtYIunnpyNwDSlDKZpxkcCmswtk0WVmVKXrMrBEFy9oSnppmqp/+flRs6yYRYdOT0lucZQs+pHwx/sG'
        b'eCZhL4PBXCybUB1AanfNkJRn10ENdWoTJhWKBc8tASN+ZRV2seDF2COcVvgl4lyM0+jxaOtGyN77fSnPBEMR6WKMZ/Ri9QbWmkSpQe9V74zcI5'
        b'ppbvIM68hcopHZ1p0oYm7nh5bc7EIIx85KvPFJvxJy94vfb76PmspRZn5QWfP7IDrdcB379kW9DWJiCA1NsPt2H/KshWqOyZZ6JUQPFRLrgY7c'
        b'5yD6b3cPymOudiWEUYlwAxvobsE+KE9wNH4txAr8oCYfuW4ELYP6/tFsJrP6oFIOa7FLIaJ7cq8TZoeqb2xGUrEUUVE0eKbnDlmWqNjnNFvHaa'
        b'KqpciVopjCqbe3yu6EqV6ZorKKh8/QM0VZjD4Khn1fGYNTbViU+qkagZh8PCd41M5SVqgp95u0UZH5jeIGKLGLodmjm78vjUm23I2cTy2kG62L'
        b'3ChPRtyNztVJ7e7Cx1OaPCoq5XwYvX3pStW9vnQb0VxuUiczWJtpSoVFR0A5w6YqyUxs4Xwb6fb93HpI5zUlicXwyzMcu1vtYmEWCtulxC1WDe'
        b'ebcdJdO6oky07gIfUEidbEwUD1cHiWwVEnSJFV0ZzSUGraJPeKusaqJYYXm2+qycHWTnFQZ9RlCDBsT/JtZmj1TaIvdzmNeT9Ez/X9GiILCSf1'
        b'GgWLlGitP71wYxFwGdMtv8dX1TQSTi86FZqv86I+2501+CibbBPyEd4LZmVWM4mimHvIdlZKFvVSVMyoCA6n5kx1Wq2AMMqV5TuMmofwG/Wog+'
        b'fcfCRlrWhYtmkKPaMAwTCaFl1MpDyiFyPrdoU7x+fINDteFQDwTSXrnlj3HmyR29FybGU58T+u+3DNXwbq4Byyp/WrY9bPyNJHurbMRpX758Z7'
        b'unYeXTgvSgFX6pVDESlBaFSFqezBSiStIWO7CvUS0ArmVTaianS+s/W5TNYuhL/N3dawD6fy5CjTTVYx3lNm9NXpQTTRMdMMO2jkK5b9cOZ3f7'
        b'GrG12eCwml06i3Zq615DhmOplcGO4dTEkJuIiNLZTfwai76KtGaeMeK/1W1bQDrUyj3jlFgZ1gC414ZalJ2NaMr9VA7ZAn+/NkzG6Vy9SAH2c6'
        b'8crtV+UADav7Q8ybBizMldCn+nS54kgfCfeizck6Ww+J2umKxY0sOjztku6FkBoHZkdXiFy/Rk+dbuXdVw0jUdB1Vtq9WEBi5gQ1f+XdaxykTv'
        b'Ri87yJMXf3E12juv/cSxUlHy3J9GKxBUl2muKXjVLVinQaf+zXMhZVWgVHE3nAXBQK/mYU1+/FTfGhzgNUhKCUqsx9esD8sc+uHovWkRGfoStq'
        b'3sQ0DGEjWnFzmVQBuRW0IueVuNCAG2Z6stwgSmPGl1tgTmZekKlHK4QupoTI/wkrIUhjOMJB3eANw8q0xV7ree7qKLL6pmqdm0qKL2piyowRTv'
        b'MqpmhD2H5QZK9iCtlVoeCCnu4mHuccDCs1tAiKxWTkDmdudi4LGc9nZN5jxi1rlLuBeZkmIBr0TA/3IHnYWLaqp/oQDERLDxDlVO4zmrHptlNs'
        b'zRSqOz1q/FVFdvaU0VabNiBPl4ke7qbjUdRdyGPGX6KBiEkEz3gFp3gAw4g8cixmY8vU0LxcJxDxfQm8+8eVPLs5s8tE1SgWGxVpWmPOySqOEf'
        b'O60E3Lvmpj5PSHHAR8rwX6RkvPQPiKiYry0/qcm/oYYSWaBJLhlMyr2vNouLxGyU4IR2yiHouAzPEsYi8PwGZ48cY0Rd5O8LA56PuKezwqglyO'
        b'Nw1hMHy1aqI5r7j38811OStGn6DayOOisqQYUiUPi4r+palT6LtmX4kCnF2WPx+27dIrHvzQtGKjcp9ag2sy0stTiCs4zsljo8I+RD9MeVPppO'
        b'ZuKx0WQhWzC5nUAETjZuII1+Wgta66Jw2NE+fWN7VPwhgJXGYPC6rRWYIngr7DgiLLog+IPCxY9TKiFyt5iUnW3Ih8TNmUxFknDfBVpy6VEjWh'
        b'9ViAQ7MUEvqsUZcY0YnglNVsl7uG0s7IQ4S5aGSWwLNGXWpnZlCZZpqiHEIukct7qJDkRswxMhhdvn/uwNIkjxkKe+m/HbMflRpd1KqRcI1atU'
        b'tcRPag8rZmdqawAJD05eEwYSyUeoYlbms3ZEEVfnuaKSgUQOjtnkglasREOXUeGvtiTZ6YYcM8OCYcOatp09HT6g0Tlb8CrxV5iOyrNVGxRoHj'
        b'Gjli+XrMmSpLfxMqaW5PPHbV/ZtNHhpwX5SKahdVoDU47Pqb0G8IuZIHy76qHUlCT5vnX/MYakGbalxKbjsxkr4eCBIFK3UXnx8ZbB4GEitJFC'
        b'CkvNVVR+h2yW+vBH0HgkSbGNFoWYGgLj+C+B+tWJDxnz5gNaURilzKB2u9Rt1hOjXmgWoqlVDEPtCEqTg1IxOdeEIqVl16Pms6ZmAXKzCkCWXU'
        b'EnzaHeGiN4CcJfIAkYoED/E+p+YZ1pq2PdDD2b10Yjah/EgPEemOJoab6i7xohIlSuEFtZA177mB++VREFauE8XVCoKIgSBWaoeFrKoh9uZs40'
        b'MPW0EQqmKf5g5rYJ0WemLhSxmNewawXI6np4U8HEJdhHQOEWxa4RBRpSaYlprGVez1Coz5FQ4pIgdlr9GLPStuiFpR4eMqoFMl6sE8XvGQLmZH'
        b'a3AvjQzUwVORNu5xEVlRniDhhFZkhIsYNiUkv12lw2u7PnlkX8Khi60GmLu7/zUDanBCw37OQn4VOE/IwwCiAN6yg77HzAeiKWD41ZYEL8cPrl'
        b'xflr3m9nKwvD0gIDJcPVTwYQd4oRlDMNTXMas8GvBh88j3sjKs7rvp2fCZKaqtfd10ajGiSx4gEEtfuF9BX3VzvjaqQZAt77cMThD/oMv9PS2W'
        b'GST08n+LytpqSIQgd3/rvORXNKpuAvOlVvTm7MEzFdBx1qYcitap2exg1uzBrpqDRe0u8GFh3wzeqz7EMVU1RK8dnvZBKI/a3eDqcenlEZEnd4'
        b'KTrPXS0e5zcoM3aQBygJ3K5mzV1HzwXffxlpKKMKawkXNdMxJxn2pHj3tCu6y4hJgUzeU9U3U3R/JxX68IEBoxi949vVoYInz6mUbvjl7RkHq7'
        b'BzjInbxfechqSsg1IPfzfk2+PJjPUb9iGlkMO+mOXjGxLrSHx+hKaG+qrOa4VpOmSlQcYz00V+GJnnBgK+wuTE2aLtFwYPdgagJF5YJGVzJhoQ'
        b'7yntMKfRaR1TMqo+yuzKkO0HmPlLA7Mb+GJvcB84DdjVnFCKvcOphYN4dwBVnx6QqDTk1EJvDsNN1TbJry9GpwWma6cPCWC5rXChuJ+sFlojWb'
        b'7z2J4lInyHJfDjkZaj3mdLtLTnNdVTcCo9lBxQrwIbD75OYULoFHLc1ILJ785OTsHrkuJq/7Nm8b6h45FeIlcC5eVRyyWkp4ueaQk83ocFIW5k'
        b'g1jxZ0XF7+OB7CfypInneH3LTMirs9we5gEqU+lZh2wN9p95088vKZxO7upZrUkQOqQy4Hk9Am/84rvoY0x6mIjM7BOcC8EoRFPSxRKebLuyTK'
        b'/j1f/Ro1Hl+0Ou9RleKuJXUrVWBu8nItDY0085NX8kq713qwFioQ2Z0ljTQwHhaUl50rB0vxGrqrRJ2lt8SI70FjtU1dMB2MdtOyGCUxs3tKSE'
        b'1FhrMydaZyrY8kKM7LwNX4YJ9xxsZnsxYngOXklSFZql+g21fd5leH090qvwYt6Z5kh0u89G7yq8OJnmTs5v7k4niAn2S6UmI1V6UCDwqXRTEj'
        b'zfHQRbis1PJRFpt5PupMrgqnaTVUpbidL4S8HKwf0pXdaBVSY44BM15Ga9USKooOBr6M1qJltEAqrKxGIfTmGcT8GDVzRdSzHNMBeBmtI1kdRn'
        b'zYfBtptlEIzWzZKppMCCqq3AwTekyrijUMGwttXnU8biPmvxBhVEeoyGA3wUbRTOJQMeP2l9BLGzPoHNyWS7nO1igK97bqbcynGNi6GxQjLQn6'
        b'HPPabBfrvzUodlOiiEEYFUJ2U0JkbmkDHE+/YtqtuXp1W4zbEqRxDBASYNeQ1bVOJYcvu4Jc1dkX1Vgeq943qyMloXdbdp/G2itQgsbyevWkUc'
        b'3np13xYw3P9VBSw674FdnBBFzrfIX5k5BUrnDc4vyiFfodvxXzuCrTc611PtPZ8tJjhLNflYX3MhJXY8TyKrMHHptXheVI9BH2vkZ4lRb2HFhH'
        b'vqRN1SyhO7EfMVMMBUEhU0r9M5Ap6QUyJb1ApqQXyBR6gUyhF8gUeoFMSS+QKekFMiUd3o9Bp+kIaQLGj5Ap6QUyJb1ApiBIFnqBfKEXyBfa7g'
        b'8dIVM24/QyDt9PkH7oCJmyGQfvp83+0BEyZTN+hHxJL5Av6QXyJR0gX2j7foL0sxkP76cXSBx6gcQheL4YEia9QMqkF0iZ+H46QsqAcXoZh5A1'
        b'tJk/bc93Ow4ha0wOQsh1dceODOFjVglKhI7ZYMaw5w23T9QTg1yIOYwrE+7mYfjEiUkzISAUz9REs3I4ipwhtoyhnESzfoHKijETCs89tU30u4'
        b'iZYtnveA622LgHXgyIvs+2nvbILLq8OzXnjgFdSrobwMups3uiXVuK8GH6bjmuHmMIF7RM998kLgjY5TpVhAnjMSmZO3ow28G0CLeUixcZBwrK'
        b'5m3BBJQdvr5EWJ8897Mvmg5RKniqWMACzrwwOqeSN2RVin0jTwRgA6+vQdCgozMEGnwZHGgGbIADyeBtcxgZ25yOMWTgFiwImUgqng+IZ653FZ'
        b'LxQobZTaKfZj8QwXpuH56F5ygs3/t9m8wxu5mF+7bgRaMVv+D+iBMs5+DmhW13M5ZrEEO74APmCR8wQwh/wmwNXlb3bdLuasUL1Su7Owq9tPiW'
        b'kd3bzdHnvjupvDnbPLcnWNJuVXqb8R0sfDjZkvcnWMqOLxvaDbzYBmgD7o1h2aBtuHBs4gNj98A06dsAVoz56cAmODwNXufKpARkt3IoNy9s21'
        b'n0/acsugU/xZvzc580/pIlBwBq4FW0AC6GO6I3H2qHiXdEq+5gxqfkIhVR3QXpAtfk/iW0ppx3DIVdoOJV5bpfVd6sKm9pL8/tZWK7nZtllQP9'
        b'Fd4vzGQuXFcpeKMc80Y0Y2YARVIAH3XMmwg/Ys52ju/vjqNY44j6WedA+DJa/FRplB6gWrz6KbeoJ+WrtGTWiaBaFu7iQEOWURGKHa+k1quKoQ'
        b'aQGwss5k2fnLmyKDgi3FAaI9QW5ZVygqfoqQoQjsVyWFuDEETKKHrKLVQ5eQLrzB6R+ShR9XiM5rdDcJpi6dqzhEKjlbeqcFCjb1BtuMZy6hWJ'
        b'IR4ZQtpg2uG1HxXB0yzksZrmE5RnyXnHFyxPTBudfE5g903Q9zo5R7pXZiJ7j26W8k5MBaadr2ZC65cOb1W2rAwwo+mxrd7hvfUss8ajRkQjZS'
        b'5cKtX4NeMt/lbwzZL9wQIeNKE4qHAPIDvFos2p1ozxgIQ/9swRVcXhgArPCCzTVw0yRAKqMgmOAC7KU7gnUJezcIBYsyTzBgWIGwF8lgUCJBRa'
        b'0OoczVUTdOMSDDdyBpjXcoFnaekygiQy1lIrAIRZ6D9jLnf6c9Dz2SgHzrnQf0qbMU/Ts5znfIT3PLmZ5HQiiu2V2iwHPvIG9odFL+aIx6TchU'
        b'qqFKnBQX+yZs4E8CJe4IazxGl2Sx/vobikfFeyx9fNRUQdIv1ohC4XBFFluK1cyqQdzk9f+Lx3zCLTVbRqJ6DBFddVFNEQXANTViinBsjdOAzA'
        b'pTIlRl6X44Z885rHm6x+kQDiTDFG08qYoQaiOJuh1jOCWjJGw4MSAkwq+TrqHM7GrYzUB+D8DqyvqRwjYhO1655irCSNBtMGKKkvRF2OKElyTW'
        b'sCzzkYn95EBCtkETdX4H5HNi98JIUcAbhL+Zo/YWgkpeSJcZFKWrg2dAPSWTYJZYQt5WqKIvdEbB7zMihjBghQc02zIECgBFXElf/uzBmsblk0'
        b'BOC96+ImfQKolZX8rlihHFfvzoiR28wQD2lzj6/0AczyPXlg4R1xRENSWcBx1zxonWoiiIP0NRRoMVKgpwvoPUEYX8pUXIwAsjCuovRZ0GD17H'
        b'ZwUvmzUcXvX7WiDbxnWPHxYHRDTIERDSWU11XXXrZ3vCxMhVkAAlYxxDnOcNGmvyhHIjRo3QhZTz2g67QdWzFYKeoYUEr059IKGDTVVY4mlCWu'
        b'HpV2ahCZ6coL7M9g+4KSotEbyM9yJCmoFzmQlCuv39322lJCygxsYxVOtFyjXrago0Qg1Qm+My5lCIzN7ztFGDgqz5CMc2FGKSmk+E5jG5qZhB'
        b'Ca8qKwDkeNnWo9M0HQKLneBBp7uguzzIjm4ak5vYyn7+DKzOk7mKjwkZVHohiwYKc8+FBW+hCCiJI1TwRUZtxCiT+hweIaQAMXwIycQoiYTQVB'
        b'YqkZx6iw2qS5o1NBgwEG1lxSCdBxSZcQyQB8zLSRceWY3wjaeEZ1uInf4rgtNaTwHYhijRVnJaC4w9G2RvM66zt4Ej5sb8d6YXvcEKEsHAENz7'
        b'4g7cVOr4T7sap5jIZsXSBNqX/4OwDeVfUIIhFBiC2bZgVjfbs4r6q799RdwFrIC+JVNZvpeSBDrVMw5l0lcuszwHFl/6EnsB1epav+pIyxtUS9'
        b'6yl2sLUKXd2pCEbGSFT2bwSXVUzyHJ1Il/dkN/W3oKN0VjAUVCRDXK0v9cbUOPns4ExKIGAqbo7oa1tcnMU1ZgIafzdmgJ1U3X0fD1jaa2gsPw'
        b'965TRG0R6+nG6swPyHCAuv0DpUBJhW3J+c8i2Y2Z0XmGOkoafKcnxN3Hq4KWBHbAk8L/07QnqlJWMLhiczjbdt2g9D3unYZJoWWydCRLMs61Cu'
        b'eyGTaRkybXDJhEP28cD9WKBkKkMbwFAbG/vaK7KwXBgLPxJO3wFI0tLXbyBbvHJqc4awX3lpfUFmrzIsszvyBopMjyhWjo3lj+gLkA3gkMU9sa'
        b'Rj9Len69CEZu9BE2TDjJVqXGO9sieTmqxHu5zzt/KNAM2KKxilx7PLDl7To6ky3G6YA+2kXf4NOeSxM5qG6wJCmQ0RhHIAIb4B7sGyH+jZeWOs'
        b'yIpqSAm90oO944ahP/zumxFGHfbcZkXtA2rVQnKTd80IEXz13R4LC7ndGnbz5a3sGMTN3Wt9A+KmsZ4NhFvOLTFahyMQatsEYF44hlvuilcMFj'
        b'K+7TUwuBT/3EImvxf35eRl0LcNsOsusr49Svy9oK8rIjGa5dL6WwXAT/OCxLoKm27fs8Aut5RmmIpX46QcEfwsu52IESTbWFoHOghH4aDptT8c'
        b'ENtUHGbPBuIA2DabTKXGyWTL0dFqd7B0C28YKj/4osaGe17Q74+XagiskNAMWIY7IEEUZi55r94/NBkvOSltRvC97Og3CpQJztctAC1xCRiEFl'
        b'BVEybHPvXFlSHyC3ybqN/5NgKdrVt/FXI8Qewsi4pavIMXAJ6W2SIMCk/8M6kDcNM89a90eoI0pQUsVmafDWHbVb+fBQHMuUE/EjXCuHdfOa9y'
        b'Mg6wd+p1zxMB5k0XMiC+uzDvNjrmgrxTmA5QA7sQ75QGcoPgcdkvAT+Loz2fUMkVlAUtxLvSildk3zdXL7negQ7x+fqlYGAwu3FpjrTFutOrkP'
        b'oG6c7INvb4WpmGogfmO2LpBXGnbLAyfKvxQb3TFPbIBLyIcI7dR8gTDkVS1x62SG+7BRXRRPslIjGcnzvLWsfwiC7nKa8y+/ugXvkxh+ON32ek'
        b'V973AL3VFH3ZgQzQDU3ZH1pfQvDRheGXaYYZrabVSRvVx4voeYLqowCdIBZ4oLC+6gCsD8g6w0nSSD76qGnpigXfNrCBVFSrzuDRvm4/BXg+ch'
        b'w8IgCg5xHDoepefKc7+pXmC4T1o28+TQBM0Bhg4VBBfAEGFkXFRZtrnaxGSQxB+ww7WKh+lL5BC1THa8uZACKgR0NqaQDgcCiqgje24wgU+KVt'
        b'NAgB/SWv0S4RbdETnpQBVrBBhhBIMtOEBm2HtEMHfFQ5YK2hPyZ5TqKrPwWNtqWwEDrQbB0DpulAv3Vj8pxFU4EyWL+V8SVqzzxRz1s0ZYURAq'
        b'cr8EIftQHC1IutxxziuuTpi6Lieq/T+5abQ08YUHp2h1wt56H7fwEuGqYOAwBC69EAnqlXAKBH7EC6vMjPxpkX0mJVHKnH/B1l0e3EHcgiBDlM'
        b'Kw2lRlxFE95hEz3BUB2+ZQOqaI7iCbZqIdNcYCwVQCqa8cUQFrEtOdnhOvo++LEwFTXACx+dO/Nz4SmaF6MjsEVaJxVl3kpMFP3l3nKNrrxEtZ'
        b'IpEkz+jm4zWkd2AOMJECmXr72h07eQvyZ+gBPTG4odLuTpi+YoqGi0pBVOg3te6PKeJzhsLtkeGaonMZbK0cIhT2N0J3+iDUalOtsi7tzVs+5J'
        b'z57HZwr3hG9sV3w5b2ApbTYMQSstQR0NTEsMSzNjQEowS6YrxYUANONqkcI59Pa8sChNxcwbJEo3wNFk6nKPddrgUGqstfYNDKVH9ODo8JQ/tJ'
        b'bLBQhRJNPKeEG7kGmbxUUXtoIFLhF85RUbxuCVZfFDPKn67WKEH3bfF9wHd34Nl0ifYmdl/nkuBfzovFgFpFuzhU31yPEqeDAMNuNdOYDq8SU0'
        b'YdONaYnX+4T1bqrPbQBESWvexRdsUUT4VHWwhBJyuvLdSgEdhS58TwuPPYTlanYXf12C8IFJaXLQ7HsE1EnfyZSEYTw15kE7DE/Plu3go8WjN2'
        b'MH32lRGATWVb6hTXpnOGwoUjOWd3jWGwyhXcCdKGC7YDtVwXh2olqInXpEW7xOTZOOavXKe1PdmSJV2JUzjRMt0K6ciGxXkJ+PbkNNVFaeLUqk'
        b'ppUBRzwD3eht0/RWtArP49fIIyAeE4NKAQWQnV61q5XzB1CpZ8CRaBaxiyN5CpwRfcSHXn3w1OMM+kAtBFSZa8nPrO+FfuqOqY7wNO1CwVDJQk'
        b'A16ZTAnC5nD0hLXeCnXS4IyHhZ4KfmeX16ZTz1C2v69Wo5br2/nkzFc79qGo5Y8hxry3/UER5q/044AZugVwunv19op5t8yAvsVH0OoL/Vwjol'
        b'bXAKcFQdAVH9WhAQVy+ZASRNcDSeB0ZuSvJ9yHyGYqSHGCTVlb8OGVtdV0wzRhN6dOw9XistTGSPh//vB24XbZojDpFKWXuUwZRc3VS/eYh400'
        b'oMYy14gO8ty5sGQHsWkKzeuIH0q/b7VoF09QtJFptTKy0Kq3WeFWXB9r5DkTXXfJk7EFmnNoSZamacOsfCXnlylPtuEBBsXa4JAoi7nh+VGuz6'
        b'cYHIDkpwl3+7USscNjyuVEcD22jQZUNznjfwsebw7CGEc6HHKsXNAlaUr0TloA15zpS5qStB1Fr1pJZRJthiUxhN30Az6ssmY7gale51dVH8vD'
        b'2eO2WXB5KppUx0g2+N3yzmDhDz+m7MeuqUaHzcb+kStHKnbPWMVm/eFvVvRaPbE4ZchA0IvDuupF6KMLN+YzTrj3agvO6L7xtMXgUTLcuJ8kCw'
        b'NWG9IFkfQ/lymkexsDr0Cbd7qvirPZ/5qOcWjVc3kQEsrpdYqj0IAHV/xxfhey+z/g6YuYB43XkI4H8tvCgEhAIZnlKkYrxCuGO9KRZ5bWjjLb'
        b'9wsox3+HC9on5wOXpdNnr0Si0yz+3zRqzcIs+fRoSmF8Z67aA5mSxyBos+WxxUq/Oz6Rb1Vfsg1N8yoBa9OUYScKdM97O2eoRAeg3vWAHigmIz'
        b'Vmr+7IA3r9wainDCtKqNGCIGq+kDPJUrrUaLgxICP/ZWnjFj9MI2tqSoAqGP26pmuEfoF7axV2p0AHy8ksjKDtj4y3KmHiqQ59dYdQuAlva+lS'
        b'K4o0ngGTaWfIPwjlfFQoHgzhfWBzE8YLsK5nGacHjrBfzMswFn4oYPqpOilWmj5VwZUYGH4FClC13JNkoJMTB1Jdy03nvYeo+80+wRbdqEh3ov'
        b'dnDRVm0IojwLLjoD5GS6dh0w4gUTvXECzpVDpl3NEcJ08d0h+OQ+EOCZJbZzlDcw0Tvn0Px2r6En5/akF1Sg+pQG2oaVXd68e9AnL50XdGLN4J'
        b'NK8UYhaKqeUaYtWgjM57sWcsJn264ImFaSicUEGD47XDC0AbC9Pc/c/IwAhbuk/Q2ei+TNzwjowUk+rwKVx3JLXvwGHI1RvXlbIQh22vjXFvy2'
        b'Jbxm+CRfBfUZoFznFXN+wAGnq0aCKSFIbzcda2iMvDC3LTc3auMLc9s4dUeDY5edzlciBQLfXA0DTaN+iKoLa9vqvvsGaNvTnSdA+c6rUB6DeC'
        b'+zcQbQe17ITerDQYjoRtbYgcXp24FV4eDYCABeiRQgEZ89jQKm9vPKo0B57pxWvbiYdA/lilcSBUwx55VCAVEEFni5ZVCMmTF4uTmpBkQCNyhp'
        b'x976AI2l1ftEMweCartgy788Pwx9sq2kQgAnvHIDVDh0hB5uHXCERDJtcMtVgWpgSjldCQnBxbJAy9VS4YcmtPDKv5Chwp4dYDmeDJHOLbhmaW'
        b'JoQpYfWkqNPMbzA5ZlBd/cdyXE7EkCqBCQ6cr9KRUkI7PnCXypig5pwTCO1HX4BGxZIEeWQwbPZSUA3Vr/XUO2R9o2NWIle2x8iOVKj5yObzT4'
        b'qYZIQGBesXHLhgg9IS80eCVejuTJSykW2wojvvdVW04ZzNeQa+YIXegWGLzL3ui44is0bhlUOc7YKuGhO2GhwZuVOQGAvVmKNFLsDsweHzf6bR'
        b'CDXr1PReuS4WjzhOo8A45/7ps0FV7gPqoSFbS7RqBmJKJPLhiOWirQK3nFyLWVd6/gcNxnWbTJ2gSjeVmCANOSV6Bcfdw5A+j7vDwsDbRTyAt3'
        b'sVWEMu4x4SkGdckYcd/NUyC6LqAXU6sywNQfO9ScC3BfMzEGQON3XikkFTRwvqLClEriHeK+5foxWqwXQylLnGDGrrtqVnwL3RTyYphCrB3thX'
        b'vQRwptrPnCgtGgfEML+p1QH3sPeEf07PGSD28Te0jYiI3A/pYVhUHA8/mCa0jcwaEbtzSXBX72coSCMrXV08BoEbQaXF0NrEQiBNf4ioLqaELd'
        b'Ei5PKYFmCWMLkLO6GljNfbiVZXX31XAKxQdX0V1PI+CsrpYGJlZCrhivWKjL+wweLVsKX8FQD4uATVJCgwhQfAVD1Vbp6L1jj0TDHhMVzudTes'
        b'zXMviUi0+wGKe18kkt18hyIpaOaMGdypa4jObjFfwjc5TMv+EetCklbhlhMZq6axhh3pyH3uwRPxzdXZ0i1E/B+z4RWirfcZsId3iOvmsToTHK'
        b'EvJnuC5CElKJVlL9TjDjOcE2XPUcGU+5uSrLqGmGUVK+ohL3XXIcCC7BK8kr3melQx2sxXxLSmI9bq+F+5qJGjShKw90ZDiaL8ncYCcOY1qaTZ'
        b'jnpg+HRyiA/Pxuhwirw69mHGV++ss++nAs4Bv0Xm+Tt2G0K5I1PD72O0rDVxBL1ceojXkQyypZGHQG8fiwlfjAT9a91GhXBdDsTyc4t+WNbKt8'
        b'8vnVcQn7DOY7r1z32OxioQAoc0kD7b1FsjQEFpqYtWXMisx9prjwimcpPYAL2a6KAFHyGuEuJw6ANkFHkt/Y058Xoy8QqtFCSdZqcqKX7VGotv'
        b'qbQLif1d3Efeugu0m//NK9PbJf2OMzJgcK7KlS3b0Hl+c0EF1h3K/ct1EnnI61WO0juBb65Z0TBaiCDjDmy1C2i6bjwJq0ACQe2+oEsFLm7p90'
        b'fqHe2KgvrKiMMLgadn01jUFoEN9NYdSJBvrJmAmljjJAch5hEPayEmPCaF7Ig0G4eITBc+Ym+Ghd6XYNfvTgmBpX2seTfMZ3DX+HU50XaCRqm+'
        b'MW1LhaXj1mW74z8yIrGN/2UweyzgMMur0VtuOxExU+EQXPqs+E9QBXsx2UE7467RgNFdDDJ1+YeeA2zHU5rRgd9ugpKwQB+//UbfSClw8dgJ/y'
        b'/DZDUA4vXx50S7qHL/4u7Z1gn0xBHKVFCnUPuprjIbLG87JEuIUSKZ4LpcFwxNCEyxV47LiPkZdtBU34amSkzpsaWheuNkbWNzWm4uRVbWepR6'
        b'FUKqcFEy6yAzZXMrekdpV4tmbL7iX2e5zBhPu38yajOY3LKURgSnMJ9YoedZVMiyhRRydPd1S1K6G9sKo7zZQKdJrdYyybmGKLspyWci+Wdgfo'
        b'uLRSUEUkhG7dq12UafcAPHeBuJuXJezFQnFXh0ZN8Nm6XG8AKpc+9Z8J2lv1bWw9u1PU9KOIs7vcouZBeyhWeflEzWUKV+ssE2XJ5eUW1U5vz0'
        b'rovKDftU6wglZdK0Wu5ATQnN3hZylyHPXavEpiVEEaEzTzKisfIurSmZfpK6ptjh3E3OUHcXjy8vlB9IjMV3Bwxlh5dp+fGaEDfLIsfOoR3K15'
        b'+fvUxv8Eg7nGvIRj4fmW+3P529TpYLZleUVzFGV5YRcbZ/ue7TVS/F6AYvq83FcQnCLnq7tIrxHF2t1XyKGf3XdlUUyGU73K+4GoyqumwXJzg0'
        b'DP+Uq5gX7wfJU16L0ocNh2qXIKMcu8XFjQ+5LdNbMcWPHFyznjHqwJHm7LFnz6qPLlnFE1N6Mnv6umo+KUy7Krq1/zD293XvnqFgp7co9yeaR7'
        b'GiFqmcvVG6IuuIvbLrl7xgroH+pzdtcMTNXO7nRwjJQYEc4r0xgiS2f3OphzHj86Vjg9EOLyOyjb7wFzN69MY0tQDG7HfCUaz1ZDW9lcLyNiZa'
        b'48n7w8WKDrb74yjTWPMEQEs5vTZkmEjXBzmsAjA9R9ZrehPQg/wWhJF+wZodELdi7DZ3mLlP5tRS+P2Oe+uQ0Ni4ByXzmvIK0tu53IveSHLZzd'
        b'THQVKC6jX0kcvQUfWl4YYbzSaG9bvSDC2tUn/flgvmBzH1erXzHv8iw+zmNl7UIPQR6rClOU2oJGry4SCB43LxOpzdgvPruB5AjGHT3pWTttwK'
        b'8WBGGc58Jk09sMcOld7RcZlx9h67zSZjxPntCDfEWWgGhwzV95P4iz53nRFshZL+kqY1VXQ0Ttdo3W2HdEqE/LXz0y2MGSLgDJPlNgpuWCkbiQ'
        b'4T74ZaELO1u1iPhiWg23ZLUMR/OKJUcAoXK16VFn4INEi+sgfngAuJ2XeaV7ESzf4lqIJ2bESeULe7cNAhD7+fthtJHlQtts907d936u/+6zn+'
        b'tXth6B7A1d87mfK7/0c+WXfq587Ef4vVPfLc5uv1hvpI9fzksincPrkgi2GIXj9DL+l10SX51GdUmau3w6Jno5Jno5Jtq23d23TU0vbVPTS9vU'
        b'9NI2Nb20TU27tqkUx2/7cxqnl3G2MzzTFL/QFB9pSjuGnK9hfrmG+S98Da/GSJ+/lKsdUr03HPj8xbHCP3/pv/rjF4MEvf1iOIH3GTqI2P23BS'
        b'50+23Bk9x+cxyE+29egn3/zatF778tfO/bb16S86duNP2SS/3NpeZbI23a3ojbOL2MgxvxQXPwRtzG6WUcvp/uN/o0Ti/j/9oo9nj+9of/JAEs'
        b'kXbopE5blvsxviWAD5Z+GqeXccgSv9nmhiV+jNPL+F8TASRlAev82/v5m5Z2OH8bp5fxw/l8nz+/nD8fz/+f63xedvqb1WqQ+X2r6WWr6WWrn9'
        b'oNPbfr8X4wTi/jsCn8qal6emmqDrQ/wtrVjlXQc39O47f3E57/aZxexo+knl5IPb2Q+l77S8er9NCO+UU75hftmF+0Y37RjvMLK8gvrCD/i2QF'
        b'/1a0y+9K1vtvXtt339f0DZdVnwUkt988M//+m6dB339bHehuv63cwdtvngL2p9m0XSzl0mX8GS6dXrh0euHSyMalFylAL1KADlLgMQrmT0cpAM'
        b'a3UobA/oBxehn/eD+9+BjoxcdARx8DITmxkWIEznczvt4PRz/evx2nl/GjlEwvUjK9SMn4fjpKSTBOL+NQCtNm/oT3/zR+lJLpRUqmFymZDlKS'
        b'tu+nJ/2fxsP76UWLoBctguL+5xctJb9oKflFS8kvWkp+0VLyi5aSX7SU/KKl5KOW8qNF/GgRTy3iO134/tvqDnP7baUh3qhhZbHdflulorffFj'
        b'rt7beVJ3L7zXMb7r95vP7+W7u3hfwI2t5/80Dn/TePGN5p2GNy9988Jnb/zQNW999WJsftt1Uacvut/irPdZT2qzzXUfqvsvd95v/p668w7ARX'
        b'9a8+8hRW9RN8+gk+/QSf/nUHn8Kl/ok//VuLPyES+AlB/dsKQQEa+IlC/aWiUHizfwJRP4Gon0DUTyDqx4X0LycQBTn1TyzqJxb1E4v6iUX9xK'
        b'J+YlE/sagfReInFvXXEYv6d/mvsQIq/zXWQOWfQNRPIOpfayBqtUQNBaBB2K/GjoNXnTxrC/f0WdkZ1QFvQqfY1V6qS5ny5PtT/1gqw/TezdTG'
        b'tKLTolDRj1bv/1pqsPJPFOyfIgqWfhmUlpdz51pv1BJuE/1avYPB3/4XU7yTf4Jn/9brt/JP7OyfrIIr/4TOfkJnP6Gzn9DZj8frX3YNV/6JnP'
        b'1Ezn4iZz+Rs5/I2U/k7Cdy9qNH/ETO/lojZ/8zo8jZu/OUXsIx9BKOoReTNoQb6CXcQC/hBn4JN/BLuIH/iupeTgTAvywm9+dip3QIaAUfYvoL'
        b'+xBfV/Xta2pvq6KXMCO9hBnpNcxIh+BsOu7av4jSlfNef5iLuZ15SHrhIemFh+zMRXoJGdNLyJiOIWM6mEMHdTy9qOP0oo7TizpOL+o4vajj9K'
        b'KO04s6Ti/qOL2o4/Sijv+4Df9BbkN60s9pnF7G2fjCWQcoLzpAedEB6osOUF90gPoXTmT5MVd+zJV/fnPlJHvpl2nwf057Wzrs0VXLL65a/qfQ'
        b'3mxVfy717R81peMvvir+bWspAb+nG6SXdIP0km6wU0q/2fFx287xVbr51ekld49ecvfoJKjp5djp5djpJZOHXy4Lv1wWPl6WjV+QXvyK9OJXpF'
        b'e/Im3fT0e/38PoCII8mILlxRQs/1BTkFOqNfR+0Se043fybj63zgm629oRlqk/G6ckFeK1jEk5jFgTGq4lNtrw/Cf9u6AjdPJ0p5FbIfCkNjMa'
        b'2sIhtpxJv6zdVq+jhG5nyTSAMbjMR+sgVwS+2ugzdMBLphB8cV7dtB9jti2510fjjeTqQab+6GGZTEf40uY7cbssy5FKymmCKdqepF567KWTTH'
        b'soY4Aensm0CDmGMvIAK5jWLGX1WLlNx7QKnh20EE6mXlSdS1i5Khnccu0VPWZ9e2QQtNYyAVBjZ2FS4is1j2dXPfplbVFGbXFE+3xk0A+WlPC0'
        b'W3YPX1Flhuqj+w8puXmnHWq/fxz6Yy89fNeaZaUWusiT0VgpvaB1q+Sr+dnSioy+Sq6xVxt5yilTaBdORmG9FALPaIMsHhRaUZGRV+ugwREZbX'
        b'1RHWB6ug2dSkZr0tuWvMno4zStr6BP8L55bF3t/DhvZ8DWd5pHBW/TdjCp9dCGWakmp9y8M+WtaajRTemr59yt9acZILLhM3QMVcIp2gcNtHlV'
        b'2mHhZA30tlYCyr2n/GxnazZK5dXU+v4t6ynW5DHQP90pqXvjr3Ib0AtEeYbmwUZIdfCI/WsXIfEMjePYKKl5u6Ls71u/a7NubVLdH+2N3bIZqc'
        b'wJNsIIqXCpFQ3qbrCc1hhoyUpNueccenwvcvImRL8bSLETE81Uvcff4yEjqDo+OccaUcZNaXUlvXVzU7Ip8oUeusCZpJvTucqtN5bn+fYsLDZ2'
        b'sTI5R7XmFEVu/uVN+0YrLTR0NTGXh3Bf0KrL5FzSZvbgpSbpcm/e9bbex0zSyUUf6EHdMTmANtGg7IwoB6GzcnZxR7W10AzRxV3XVp6gd5zLu9'
        b'pAy+XstnIW9t7jkO3MbKOhQePOwrgZrEHpqMvBg260RkulzwbalmcXeKtxIN8GrMtVGanFBZqnQxlG7FJlHg+RUKGPb1F6kQs/740Yi1JKHyWh'
        b'r+itmsNe9XGFizEYoZ8gCYpRiFx6nnFEuyn75eX7AFsvztDBsyzmkkGnTPeWCOeeYNYmqOp67PFG2YMpmgyYXrerVh8NjovRRGbRY0LvNKMIES'
        b's1vs3YCmmjNzC/xVsGpfhKYy3TpXm5DaikGr0GPdJ8XJlo9kh71c68MNGTGqoeey3a0bnHp2TJQ4ROf7akrHbywvhGaCJa7ehFpSjBNqiuopSe'
        b'S5y8nX6SCzDjU9nqdqiBb2knPeEL4FPWxnN0Z4qPsWY6aWz/WS81hSnf5Wy1859JqKmD7TXJMlfn8fsUnQQSUXl2maxOAbU0GgReyt7elL0l6A'
        b'cxVqOCqX38notzv6aYZhRbQDdTIlJDLZ6b3XG5fD2w9GaH3Zro4j0+RtZBMdNTiW122FmOmuIIW8fimdD7rCVpZkJjetr8vBPNvaNcUi0UtkPP'
        b'WgQOsHeaH7ZwcjT5oUoQtzHANtp95xx0nXbd99JLPBjXS5PedzAX1yVai63Im995Mb04nql7ranLcT/1ta5HOmvi0EK424lyyiKJwBvNoT3qaP'
        b'GNrhsm0E29u3+7yCzhoNW2KXd/6tHdWXjpPNFc9GjHrKWDyVgD2uSNTx9D1syce4lb3e1s1R5twXzrfpF7csP68/y6n63wkxzMsu5nW5TOHnyj'
        b'+8HyKAN0U+12tEOVpefyLPjQCLZZHS54uZbAEoefnkjEFluPDju/QqUm8E47P5KL8nQbjEsAE1X0XLGfcgZzqbqGyhXN05R8mkCPH4sNd2di5T'
        b'ai2yIsfwSDbCz9/jIK6+eQHZ6cgu/mY4yWCtnQVvv56dqj2jbs/GpVD0YYtGCR2D2Tn2Q2XYEWtbs8Wl5PV58rONnpyrOYlRxYtNeOihhpYBam'
        b'PIsmEc98uvas/ctzbIA+XXsuwgcGgUFVHEQHpjiXYRZazfnJeDzw9DV9BR8SbdoBqfiR38fH39ez4STGfAOzZzPORVjEvWLnN3OpPAQKaUWhTL'
        b'EpMLmv7hIm9TGkWgpP0C6b3Fsn5iAQXeQeuz6C2kvusBPhdVfbrrFmpZqT4SJMVU0zOCnJ3XWsR4eXP1Xpc7PvsUK/KCx3AT3oMkwUgUTxm35T'
        b'zPcL3msN7SdiZ1e8tMSbQu69EvbY4GN5mb4ZDapYcQOOHyPqvRPZDvxUtJRDWQb8oG356BUOqrpcRcLBQe2aLdYt+qRrDZNCf2Ra3ixRVlOw32'
        b'l5tHT9jD6pW16ErT1Fy4pFsxjpUbuh5cspJWU4WFR36+idVb1DIlTDRN2jk0W7KfCV3f1UKRwVLzpmeI2XQ0dJCr3WKZlEKSc0akw/0wiGFPFF'
        b'yYke3jZyz07NYuEHUnUHxuJ6zxHrcv3b0XX9XE3pI4oKOS3nRS4p+C7InRfjNr/vEQteCDUFq5KW70Ld8Xf2S+64KNyAQ90dF2LkzwI+p1s1Wm'
        b'P4XPby9AmW55b7qIBy3XLX33rgbG6684xeG1q2uyI0ZPROvZ28epA/hvRuLpXvPmI0NDmYsrSsd6G80cFjfDvu69dsEYjobK9LUcr90z6/hlxP'
        b'Ku54uK14maujqk8zLLkuXUkuMvykyoDKUXjSsllFV/IQEj8GjSMJz0EhOaqXwqTRQfRq84wKwWfAC9xcq3kAryMte02MMgY32k02MfhrCgEqcp'
        b'Mts7vQ+D7kixXr/Wmf07LZxMBwNec5yOt+MsUP6jozjxkcwCtLJ4tGE3evL+WpUIrH3df1vX1vjegi5oizdNOE1Hq/O+/ILROZWfBLUF9Ox9FG'
        b'DFNcGUVZ4zJxkksLp0JIKF2KeFaveUfDTlwjF3TI47pZrQQrhVwZFz7V3BtxW5JrnmLpAzniyueX2rWBYF0D/RptSe77O53U68wTjGV7VYgTr0'
        b'wrWV9gOOwKVhYdIkYbXL9SFh3vBq+YqLpiA5O+0riEwjkGdVyJIPWQP3RypqVF97wUhdt8eLF+sffDOTP/5v30dLKtdDGRrm6ifpt3L5k59AED'
        b'Mf8JYSDoBWiEXoBG6AVo5Key/E8nZ9EHOkVuP+gU/6PoFGH+9JK9Ri/Za/SSvUYv2Wv0kr1GL9lr9JK9Ri/Za/xyx/nljvP/6B3/qVo9Za99z7'
        b'+88MDyArZUX7Lj6kt2XP3/XyhVhypgYsdz/c5HcvXq0xDzZCSxIYFJqzxXFKeg+CjnFWlagVPKUko2b+v7p8bmQxNO2SK64GfevIVOa/R4Lp4W'
        b'HRZKh5Wavg1nMiyJqKVN6tFuzJyVstgMk4/AXpiiiH7fHSk7shteKx/Wyodj5eHxLvC5eTiSnPY7kT3dE22F5tfvnsr7p8rhY3XzRlNZHheMD1'
        b'eJN1eJ91eJ91eJ91eJN1eJ4VVifJV4d5X4dJX4cJX4cJX4cJV4d5X4cJX4cJV4e5UYXyXeXCXeXSU+XSU+XCU+XCXeXiU+XSU+XCXeXyXeXyXe'
        b'XyU+XCXeXyXPTxMDvXWQpaRvVAzUhwPCE9RyqwPkCHiCmryS4Sv76cmx+95+k68MtN0g715JvnA8S3PgbqdJx+XTcf2ehAAnpHFqeWaTg7YZWg'
        b'6WwZUmzkHb7o05hHZj26PX+7VdOx/XzsfD1zuGvzgPJ6VXbLM1esO2O5MtNXHzYD49WPYfrLt3mgE9K3GGmXu1MHAPWuoe2JHiSVz4EU0CyfA7'
        b'EzJMz9DDA7x9lwkiODW9Obu50WGptFurXpjdLIbFbXrvce5zO2QiaKHo3lL+eLcRy/OLRsp2ciaHdqvl3Wr5cLQmhHZfm7sDyWm7Ey6C0FZkCx'
        b'jCZ/L2mbL/UMWvcy/SXJnzt5S3tuUylsOo6amP/FTLX8R7ZwmMWLZ7luJ2jPev9Duwm6PeAzhJvQR44LRk6oeJWAgwa8L4xLmK+1G7DKlOUFFV'
        b'VzYG3hn3he8Gy362di/gBvBpA3h36HYrth+bpzOyq7HdGr8du72xcuLto/n4aDl+tm5fbC7WjbLm2Z54pZbtCZiDpXpiDcDzObdjvHmf5xJgWb'
        b'0SOndTpHoabFsVoK34GprN2MnjtmrY8Binrfz3GOFuX1YsdDNYNtPkgzrp9fLbpfPp0HmjTje/FtuX2rXYbI1fit3e6KXYPZiPD5bDJ+vmpR5f'
        b'ANKj7yVB30uCfpAE/SAJ+lES9J0k6DtJ0E+SoB8kQT9Kgn6UBP0kCfpBEvSTJOgHSdC3kqCfJEHfSYJ+kgT9KAn6URL0oyToJ0nQj5KgHyVBP0'
        b'mC4cneQBUcGz1/7PT8sdfzx1bPHwc9fxz0/LHT88dezx97PX/s9fyx0/PHTs8fWz1/7PX8cdLzx07PHwc9fxz0/LHV88dezx9bPX9s9fyx1fPH'
        b'Xs8fWz3fcqMfDtuJvZ9z5/2cJ+/nPHg/58H7OQ/ez7nzfs6D93MevJ9z6/2c2Ps5N97PufN+zpP3cx68n/Pg/Zxb7+c8eT/nwfs5997Pufd+zr'
        b'33cx68n3Pv/TzAOT3jd/sA1znCdQxxHWNcxyDXPsp1DHMd41yHQNcu0rUNde1jXedg1zHadQx3HeJd54DXMeJ1CnmdYl6noNcx6nUIe61Ebij2'
        b'rzxuIBpWFjeWNlci93YQC7CVxg2F1ErjhiJiJXHvxjYie+Vvo6PlrdAm3ktt4pPYJt7JbeKD4CY+SG7iregm3stu4q3wJt5Kb+Kt+Cbey2/irQ'
        b'Cn73gJ8j3QOWBC54gJnUMmtI+Z0CFoQoeoCZ3DJnSMm9ApcEL7yAkdQyd0jp3QOXhC2+gJHcMndIif0DGAQqcICh1DKHSIodApiHKBJQKLfxUR'
        b'ALNwlRDsNq4c7OlVRbAz0FYlwWH4YFKvioKNLCsno5rKwaqmsjWrqZzsaio7w5rKybKmcjStqRxtaypH45rKybqmcjSvqRztayonA/sC4US0dn'
        b'TV08lXT2dnPZ299XR019PJX09Hhz2dPPa0d9nT0WdPW6c9Hb32dHbb09lvT2fHPR0993R23dPZd09H5z19e7GhCN26senkx6aTI5uOnmw6ubLp'
        b'6MumrTObzt5sOrqz6ejPpr1Dm84ebTq5tOns06aDU5vOXm06ubXp4NdeJUNYz+8H5boflOu+Va77Vrnue+W6H5TrflSu+1a57iflup+U675Xrv'
        b'tBue575brvleu+V677Qbnue+XaPZzcZ60ZF1hxH3DMi9ky00CDtLUy3de5Hdsuwt2dOw7n/s4NwbvP8+vw7NhuD281efd77rZHj3e3O6a+bh/M'
        b'hwfL4YN1+9K5DnLCscNBztNBzsNBzsNBzuNBztNBzvNBzv1BzsNBzsNBzsNBztNBzsNBzsNBzsNBXtDpueQU6+lXTR/M0LwgEzZjBbJnHal7lU'
        b'SH21bG62jfaow6OjAn06G5F23ssOuYYHXQyjpzIbxDmTeHomP5/Gg5fbbu3uv+y2fK+M57yVvvJR+9l3zyXvLJe8l77yUfvZd88l7ywXvJB+8l'
        b'H7yXfPJe8ilp3111zzPg5TABC3cn3WbD3Ee32xX3033tn93k6buXbvtS3erd4vLu2ruf7mv7XN4/Vw6fq9t37vszQJWSj7mKvE1W5FO2Ip/SFX'
        b'mfr8iHhEXeZyzyPmWR9zmLfEha5H3W4tXYAvgG2C3inf3DbhIjW5rdJt7sppvE+7daEwwskNkN4p0McHv46/BwPj5cjh+uh1d/24LIHuajLch7'
        b'W5DPtiCfbEE+24J8sAX5bAvyyRbkgy14NUdBtHbMeOFzygufc174nPTCx6wXPqe98DnvhY+JL6sxDGZkbiggolhmArrMbiUg7nDZCJun8vapsv'
        b'9U3b1wXn56eBvm3k/P8+Sn53nw0/M8+el57v30PA9++tWUB5o6Oe11+ZwOunxOe10+p70un9NBl79aBWFdPruKhNXN7DrSRlPNriVtn6zb166o'
        b'Hty7FdbbPli261yRPTiWr4XAPciHheTTQso6E7SQcjqTuuYaHnxFi/juedjynwGLSC9gEekFLAK18qEXMAp6AaOgAxgFaHGfXsbpZZxfWtynl3'
        b'F6GeeXFvfpZZxexvmlxX16GaeXcX5pcZ9exull/AimkV7ANNILmMa+J+QeDIRewEAIgoHQS89MeumZSf+AFvbppWdjeunZGObPL2Am/AJmwi9g'
        b'JvwCZsIvYCb8AmaSX3qW5peepfmlZ2l+6VmaX3qW5peepfmlZ2l+6VmaX3qWlhcwlvICxlJewFjKCxhLeQFjKS9gLOUFjKW8gLGUFzCW+tIKrb'
        b'60QqsvrdDqSyu0+tIKrf5D+y+L2dBqQO22VmXcY8cq0W5ATzBzQ6acc8BE9BZlT/g0a07GGbclo5wBeF5yIIkUMeBXS7JSW4CBTQuef0H8PZqx'
        b'GbDdYEqgP5rjHCeuYLXkjulWCuqPZn3JqE2KW+F5X3P1I3o+V/2tdcJRb06WqIMOY2rzlloD7vDqTMajaUeBOJ3p/RxQMzpzWKdNWzJZXi4T9Z'
        b'wzF7EcNA8wTwdOFCOooC96uVsvFGmRvW3bKKPfIUCXP1+swALaspkvQP5rMpyqUU2T4cHgGNk3p8vPkXTMgySb0Bqh20C+Tka94rJjLHCbNVKr'
        b'2hY9U3EM8OeT3gpgoMWYhVBnSYRIMhtsc6UUuh3ImLl+K+X2aB0hQ9cO9YzuajZH+0xjjLiSkj7aPz16Fjpqc1WvNphsYe9b6NR3f6n1tmMFxg'
        b'c7W8qabsto40t1UGMCfaJk1LZIJhzJtugO9bK6Gn4ysWIepUG9psiUihNQywwaEVZzq4k5TOFWVt2eSYV63LpqezPzHIhAqnIe9U/ENdTi7GM1'
        b'inl80YHuEw3AJKp30Oo36Oo15IDfvDpe3Me0cV0G97x60kW85E22RFj4CJ9pjn8OhIX5YmfAM1XZlWfi3FGfQyGA1HGjwxxb/RWH6685PlFX0z'
        b'7UB9Baa8lBgSloFKAhBHVralFz7ALiPQ+FibXZEBiXtpNS/PDYK9GkWJER1N5QvbO5MPfY39DweXMGHUK8QkPeWeFUrLEWDdB0a4HHF4BbvbqN'
        b'pTZg60bPAaT4lON1KxhuHDQBlvN4gMx+IJGR4gjnQDse5MxUnvDmC0XWoXdvWHW2ISy7BRZtQbnWUiRSj8gVIQWIoqZ3S07VOORnNuCKQqcCGx'
        b'8sN/YsBfUScLmV5EfQn9KkVqWeQONO9zQObdU1MWJZ5t6fnUpX8DP31oMYWG69XjkCRJu8En0SKljkEkvUq1JmvMXDPWUpgYREk1iim5QUIIlN'
        b'Xgk9FEIkrxJLV48HbW+IJ2i3qQJLuKq3oiq3EXP39YlfaUTDVFs8JhVUIt9KyQgE0TTBOQCQswkrIu6toi9OA8IWIgaD1TM4ID60iSttQVBiYw'
        b'sXV9oOgOI6VFiVyRXsmgkrocQCWFO1IHcpsCOqyiqlfYKr0L2JpF2tR6hQ0+NWV28QKrwTZFeasGLQgnbJqlQiYzFpVRuNkQhi9HXt6gk6czrO'
        b'dOgqWlz49diKtHpLstSfXUWbKx08YjvUbl27OCaDGBqGyIIKYlPeRFW0EQL9UJPzdEA0vFqapBbn4Y2WaJSBOpjm9c6eMaLf5p1KMzN3QBZes6'
        b'XirHQM6EeNWg9g/atqq4Bmr2ZxyhMToPalS2JFyPArH30OtDi+GPBA27nwxNuIvVaLNXyO3fxWTReJ0biD/vuaxVXXGw15qohINNTz9Zv7Eob+'
        b'k29FJMpk57bMyRsNuSGVa2xadaWJZNBxjFeIZjCH2ZtAmsNN5fIE/WNRMxghE7o8yqU38LG+JC5ossoukEoaM3hG2MSRcmTQWdnEkdA5g/bJWl'
        b'uqZkykvcLXPPuzE7JKIptkBvRjwkg0ioTQEFUYqXpDCUGFmtmkuxY3xuwm4f7e7/Ux5r2IXUW/QVWqJOpy/3O8x3XJ6ITuQPXW5rmgNaggIjfH'
        b'x+fPuim9jWAWs8sgVUEaYhomhYT1wm7U1dqci2wboMO17AmgIRVCYkbN2uJWmSDqxWPOt61SIRTsEjYZVKgxxQtqMiiPMQvqMax9M83FFJohK3'
        b'2gJ7REL3Rq9qS+ngptOi6X1XmLn3CWnGNn7exoCKBlqrda7sWuTwkglyLoWt60WZb3UeApebXMGoPHBuVSu7PWiTEu1Qk1ZliW99gsrW3hLbu7'
        b'Xh6PDWsUu/qnPKapuQ+BUrxMkyGUpDfxa1TSBtlSeKXoOQDwVEVLE9KstIG9JG1j2uPZmOHTk/b5xsiXwjXaAM+Zt0XEMfPEsJeTO/WM3mo5Ie'
        b'rD2UBfah+xWnts9q2CRkTJ6ACm0ndngKyhfCV+ttFSbMxtqQAtpzYh9qVuTinopS57r7aDt7ugwqbm1AsYMh4yv5W+9avKmJpXK6NHS/VkXa3B'
        b'u0zGaOZNA/NTKSMnnnOJJKhihrVDHNjJ4vtRBug3rkKmiqTvHZyrCRmqnz2I1oA5eGvlm0qRTboouWd0ZipgClHuHKdYfUdq3JFqmS8Zsg2TLr'
        b'mmVuJJV0sZoooeU66q7WPorqVkEy9K5ZnA/Kt1gUqLt90n2b2veUQg9vw/cKFUujyc6tkEy1ftFPqBZhMuqmIAIGNFW4holnbolJgTRnPVxDfq'
        b'tUUQ2KV0ib3SQYNwW2pazYTrE9WVepMdmqG3ueUrc/PGZJ+b513Zv6b2MA/6SlkSpaZoOpWFmtyVn23as+tbRwP91Iur4Kln8ElteybMbOTQbb'
        b'1ZMt0E8QWv0BYTM6eywYClEg3asjpACffsPaxh9Yet/NSavSx7pl5zBu/0Dow8ZTJopt6RqrM78x8t3j0aNAvtwGJpiM5JhNFixfwVQ4lQX3mj'
        b'G9a10AY0Vh6sS70GuLGkztsM3mwCpvXWZ48kmVc7e04ZvNfSQ+dY3QwBhKxcg5RjKzXPGqOWxigZLMdSQ8UujL6Z4lJGt7gC2lMxU7RdZcpxTG'
        b'lIzBnURb14UCjnkWM0srhVMwd1BtRiYaE+s/c8vlGZ2zVy4I3j9bOgkE42WoJlxYRktppeC77pDEgWygVNyUAmhHflBr7rDfdE/BTw3WH3oie4'
        b'UiUjuRYFgP9WD0pP2SbEL1W1r3LdIvuqltEv8j/HIdXhxMqpA0xGpZCStG/7fRUqh5rIZDjmcaFGLdKsyqGMQJlVDok9KKodeKFKojnvXfWWJE'
        b'iuEQHMbxXLVXhvjYTaHISylOCJMSRllUqlRCPF0JRnTsLvnu+sDsif0up++nhuOKsvPbTfrh7B0dZ9QYBUkzzCsoXMNoDLouFwAs+x2cNi8qaJ'
        b'EZeL2MoecKkBb1lfmmd8aV3SLAf3ukM5qBgsgWWvdpuy26tx9ycJfgM5xA31gnz5y230DeCyKCK9of32fohy9HVSwMq2hoCzpcJxjd66T0gt1D'
        b'TVZdSwGIGlP2G2zaYR3ZHQfqvcGRqWCTG/VcciQr4lRG9m1MzZawFPTmv9TTnHHVeJk2t5qL9ewSKHsBT0xzOXTNaCAYzFLIx2UIpH5cEcMdFL'
        b'ivTtxSsjE+iKWT0BQQ85QYhnx3LgEAqoKwUha5JKAzvnHrRcSogvVc9A4CmWN8dtVWHjuxApp/A12Qw+WbyttrwVgWSrvBGOWccjelhN1OjOxj'
        b'6a1eRME8UhsL5qUmaq7QPWMFzhGEThY94LdRQRT+A4VMiU6R6l257Vpd2rqIhnbOEcpf+OqFilzJdegAYugLvTZPkjuI2r5x+YSgE6HleXNLOz'
        b'SD302e4tnSOLN5snz6vi4L5Qr6grmSf4oskbxI+a6yhyV9HlMe+a5W8FAWBg5MpvE7UI2tx9phWIuOZtXmTx9+Kgb0TyryLckTNC+rYQeNVsmI'
        b'4Ry4mal25+7I3jlX+pxTY4JHEt0HIhgTwqZYxaPmurISWorQQ3UadmnXHQQnd6ISfGLP9iLnXFmJ/DFtnsAyRVOOILFRHmhJHLuc7YBX41NxYm'
        b'KuKlbLDLKZGspgJEdPMKibGIUcgtFUcOrU5Gb7ay7IpB0ZsJ/NHrwyZsC/CM1Tfe42I0hleTJz7dH1sISsA8XbV/Iph5ILpUKdNGTiVunhX+GX'
        b'cFj3kSoOZwRRKxFDeRISWAsKt8mWIo30X9Ndis03etowBEdHWZ9TSDU6e5y0yuhysX9bsfefNMgdyF84JjMDOmFiTMmkuWPKigA3RDpglTznG7'
        b'LUSjWSQcN8YiNGISMHqueq5mSwXNx/T0QaPCCblDXjTaDI7YJIwcVO/BQ91cxsg6nBjL55DKl0lKxfGdJmKEGGsfObzTEwa6ZkcW9Kxl4NQWI2'
        b'ZtSZimnlp0YV3GcGkrsnTfQhMxueTcwP4uCdOr9pkHb/YU2zQa4oee7iYKI1GYsokZea0PfZKfe9maelbiZD3trbOGagAQusxW7M4Zoj+G88+i'
        b'LYGIlgH9Czvq6XnO3cUIk0iu4ChYTQDkWyGPsS+3mDDlmrddAOS8Jhz1QnOCn6yeRJ14gHWsPOmaEnjSkVhEcO3aAfAn7Xz2AWiVQwpXX1nSQx'
        b'TitGkDoA7jvukC0IswwTjLFcxXUu24RUCpGk4m3CNAmMudTH83CRD6z4VDAmhfEDXcUQjb66a5c0+86xQgMrSVoNeuoukmSijaHi+ZnowpQEWI'
        b'2JnAU+T10rMRd/BFr+pMLfWwBQZ40mWRGbUPsIzN0mZPaDYuXasv5NY8w9xhXJa34H7hzBk25o1p+4iKEFHpKoNTLEsJn4S2rXiRrehmoMWHix'
        b'B5L7oaKkPUuZ3vYZTuAqRSdK51lx6zzBLWrZKjrYyBxzO6I22Mgdo0qNTgJmwWXUHPigY3V4VGW7Aft1lY6KVa6C4+ZBdJhPtEROQZ0WIDthmX'
        b'UM0/JCKV0JOW80BLvbnfJPN8qUt7Rtqs1m1OKHCAfTE5MSfPSLfN1A0RpuBMVVAIz8rz2d7DhYSitoR8W+8r34QNRqXYGmKo0cDA4zI81VgIJW'
        b'S0e8MMpUtUgTBWWpcYDSAM5I0zhDeJaZnRs2WJCpDG7O0zSpnkqRh8H2uL4TOhr3bbF82XJ9xGo/LwwMbjtXPlvZeQn7lA5oSvmyAZH7+TxiQ1'
        b'wQh8zORBFXthhES/YQKhd7QCFQZNzYwRz9iRJbmWEFNYwHPUp0iZBLbUYyRdc4FnnI3Ba4r9mxNYvGMvzVYLmG42tfAWoF7tNsT84JCEsxAlxF'
        b'SINV+OKCGSo4DbtLpuTI1Rh8Yfpixr4g6BlasUEJ7QWkXTV3ppoiUO9KRsy5idKZ6ESYE2J2gBYmKgDuZIZC4FZPHcAcEUA9XWPJpI9eahEjui'
        b'jgYmqlJAs5PaQEdvXio5P9ETwA6oNOg85LDAnqtAyGOgerKxZAK1THA1CkSiaYMj7oPJBI0zlA5mZAERUT5a8DcMlw2tfGRRrN8Nm30xxluzlm'
        b'r4PMmsN/At25teR0XLt7A8tzQRg1OxIJrXKDOSh8VElG0iLqRiYSr/AmMmF3JOA3JcywIT+dXRhjfLWDDxDVqRaIKE3KsEbO25vEqsFiyjhi7L'
        b'crllSv5uVSPacqqx3PRqV6OVOfnpT/B2NarxAwfgXG6lVGoH1QLeskatEHDf57IIRC7NNNBiLFzeeyiEdXhKUQ/q58393bbGd44/fzVtd6j6TW'
        b'Hxyv5FYnBcORuKi/Ph8fl7cfcU91FQDxpzNieOF8rBKkVwVZodN7ZRA5xKzbF/jabV5FXMcjta5fvqYwlu+NXXpmtmD8dTdxtAZDDgqXPZAM0D'
        b'MfeXOrJLzSmk1ToOz5ARCjHBuUAPe0GE5Fm+ohBSlMLTTQBK1a2VchtSVUGu2kT05wHxuTb09pz5kUSNmBTWYNxfc9kymMryIjGPnsA6jP8PMQ'
        b'FSPI3iuhStcO9j0HwkXbgY3J/iTpKV33DrsGRupCIGeQ5W0FyFJzO1Ec9DOX+bHGuOpmf7ikUGqgine5FEZRBrDTzJbsvxo4WWGQSlygriJM0c'
        b'EGHBLXZLUsZf1TfSAI8wayALLwVujun2QEq103PLrO6kM1MfYK+V72v12kBcyxi/Fp3WBAhOGb86nGrsK6ZsX3M5Z0Co9mp4zdolUAlBXg+v6n'
        b'CIppLXw6t3vgFtkrwgXu94y3i4LCUdFVKmq3ij9Iq+3C7TIMNXdzdXctAfKV3+ngSUGbpq48us45l3Tas6vsqR14m6ZLFlabhH/cOtR6s8XgRv'
        b'BqF+ugrktaC6xwMyyFs17oOqQ1eF/FyqSbmPeaFhYQpFiF4jXzNzCOhTWmGD0Qc8N0uGyhp8AptroemRWqlo0LAVYgniKo5XOwhUk3l1vJo7uY'
        b'EdcKxb5U4ZEIqHp2WqLUghWvXxyvjqQNNdEUaxXtGz3/bQRKNT5bbeY7Cecqm2oyPKt0jCGJo0hojFTICmEZFQ9+uV8q32HCsdvU5eRPyslMGg'
        b'YXWOWvuEc1JtqqT+TDElL5PXjNXB8EJZLKErK0TEVLxq6oN614BJgV7y7OEWWkpuVx8aoGtT/qfc7go2XgWB2jHc0fU1K4AsjQctxMyA79KP2/'
        b'W2MAJ3lyHj9pC7nuU8QNoAebm8MoZKpaJ9d/eQXP9G8bAtjiCiUBVg9HKLJsiZAm8WrSp6MTLdS/bJOrx+XPhRRsXetALFc9YcYtpXnz8hh+iK'
        b'XW3+NMZcQxBwtflTF4roKRm819Q00cQKerR7Uf7tyY9Of8LwB2Jnq5pcc9NBcs9q9vclT+cIBODl5AqgEBPAV88/9TLF/BVaNeXqBK+4g591cG'
        b'JGROO15UKj+ZN3f/QFVD94bYM2nQFlWGRJQjPWjSrC74In9moOqN7p2VCvPs0siaGS786ASZR53FWQl7xtFKnFs5KyS9s7hXpSUhLi7mCylgAr'
        b'fK7HHTJtvykaDXqum0dcrgTDyQ4znzMgMmP4WgsIKNf4fR/ge8rqc+b5qHCgVV0uAvrDAX+NZHMo9lA3SbRKLdKnq/EaqVYyMRPY5uKZ084VPz'
        b'EHvLA8i6oEoHuIVpy4j4rAFmhlIwnJoHL+VV7eXKTcv2pafqGnjU20Si5SQgyieoaWSNWCuNaq7Jt1MbX7zllln5iAs8Jnm5XJ9xiGJ1o8vpYJ'
        b'Wmoqf695ZJCxTqvWXD1STHFGxt3N3YoWq7wdhQ1oFZyTFi7FrppeaC3KnWcOjduI3rYmStgTgGf1xtT6nhI7JRrX1mSkCiQYL7Y9quNilfuYUl'
        b'dVLZ42/TFLd9J6PGdSUf11sWPFVW1dbhf8o0Hmlyx9MBDxXm2dRRBHqBKvtVaztFX4pF68lFEi29VGk0oiEPejq+ha1P9Q27daaY6UuROYk1LX'
        b'VGZGm1aaaqFmBAPj9dezjzkJjnrGeQmxVvpG6p+wRdeqwhaluiOoit8AvBxTj1ZvTcsEGRk2DzWVvYmq2TIcNviU0VqGW5K9Hkrt7yCqVl32EG'
        b'0/XkevzFZ4qlVGeH+vqexJ7kebgCCtcE4T4BL4qGNbNS6h1IC8QJs0c66gQc8YW7z5OSP19ilTKoCWlatrOLygPSpWT1jSiPbdqtLmXgfa/Gp1'
        b'qJlmAU9WT04Wza8golHGPlNquGVstRLlzhH5xSu2NQesz3DdTWWXbxbGb9U9UnMe7oOydREIldA3vQ2JyPuQAEN8QYjMFDHtyKu3xd5sQAXzGu'
        b'4v9+KgGTtrF0YTfZyr+ay6chjEIlb3WVEBeiqoDaxtFXuwudyHrBom9xmyr1bXWaHdAgzdvFAIW+kJPTndvBbmNXa9Z+VwGogcXb1ntdAz6uVe'
        b'2SyaxQCAAZSXt6WMWP6/GtNqIKw0gp+1Jo+d+IFWdnWmrcMTi8dtpLthOUK5wmpJKyIppRHteS9tFru7dKZNW9ohZhpApPHaZjVTQbXg1ZdWY2'
        b'89g88aCxfLUV5Nm860Gp9lkG9yNaflpkwkg3c3D7ZNEJmhvFRwbgSgCihfhQG9QXvN657zSAV4Zbzw+SsDay0vDq71tQl91msDNBVwhtbBBvZE'
        b'E7ikyYufxVQTzaBHYlMOLqRGwb7x2ucxG6gQJa9/Hioig06waqDFpIgYSl4CTWJOMehcXS3Fo89b/Iq8AFrmDz2tXgItxttMsN2yRVyvhKDHXK'
        b'prlJVh72OHJhTdZvNi8/9e6TaPXbVq6JwTqmKn/NvlkgpsTX25XEoBF6OZndtmI7C9XiXghbs3BuDwG3kl730+5LXAmrcZHbFeCixTmS1EilbD'
        b'5q65+gQ6QHcrZGgeCno+aOiVwqcCasXVrFmruUa8QKsiuLU0oplbljekNsDIykqcz6ulT2iObAm+onrjUQex1HqwXSfnhcFnXrmPNs5mDea5ae'
        b'Ns6XSU0TqtpI8d3eHR5dnTnyEO7urjTLIFIRVzNXHuaFvzAhauCT1lUp2oh6lYEbAwrFJAE3BjwgoXgMyyVQas2RAtA/pxNVqJcsKW0AZu1FIu'
        b'Db57WrUnIL1i8GmixsGTNG+IyKPoG7xKga3bDZqR8WAhL1/s86tLXA0Cd8y0aEushVNqxhUZICTRVQpcKY9Q3UlleUdUCoJ7Vtz052emEnkpsL'
        b'oGO5yR6dFioWDy80T6mfxul/tYNvARYdZoB809MqobfJ/ubS8H/hJ6l3uPjtvzIudHiss1YCnpoHOkFwRrSsScaND2JvUevRteE9yF7hpcxeUW'
        b'gVtnbFhDigBkbrUyr3X25Tr9FCqrmXmetQUnj1fAamZMpUqbZubqeIuM5upkXgZHl2tdaeZyB2uMvnoVrNjvfdNUfNnoDDIsyCthtVKD+6bNuQ'
        b'iPhYn5nJTxFeEcHK/a6utWRQYA5IfV6tysdyqwo7nxlTmaB7Gf757LtkcguqvfuSxXuEDe9DtX/w3hUUX7aQ48ee9ib6qwaOcjKlSrNFbs4fa8'
        b'bd9d3eQidtgi3fwYSUPJcY+zazAtJuOQl8YK2x4TNoXPBqOWHNzhQcOWdSi2WoJd2ZX79pwY0ovpv50e2BrXoDX5UqiTHNdSDD6rqUYPBqsNLv'
        b'TG56CDRfXZwRaZC0MLBQh9UwPYYv95/tTjzCwTXWUQ7l3veYdC3LWBzxrqKSnGUEP0be5pzUCi+F1D6Vbg+AwO1bThqkwfshDLRJFvVgKPerIz'
        b'l4S2wpzT2tyuElqO48/1Ag9d+bD6InJDlObRR9lJetrCXi+b8yCGlGZZiJoCw7AfvOFF13LreHANOfBTawO0ir+8DaMAo7UtVisG7Rzoqyt/u4'
        b'ayNvKi0Jz7DWfze8x1e57xxnlFaI6Mw4tBtUQhquBtcVgt9MjgjcY3avtDAatogdauMtCh2i5gb6sPpAaGQKUxrWpQEagFUV+7eo26r+szTLU6'
        b'QariDk8yu9I/QfI/rYrQSi2B/clWszJjSSS1xVlFxkevR7vqebpD2rf7ZLtD+6IwTlsQ0ooc0eBsraYn0Qx7UJa+htCXvS70SxgVwbc6iHTPt3'
        b'yZa8wkT0kpCkMvDFWdTPhjR+81zwIV8FbNVy7EBGjZ9FmrCWZwv8rKXENDVmw9Uf48tYXfSZyjqdEWtM2EwN2rMFRL2zLcvrpKJAa4ex7v414Y'
        b'3vfq3Xwrd7C7ltRNGl6Dj3YPsJXYeIa8LpTEBCyMJrUAGloCX3WOWi9f0eOrylMVr3pS/KbncmhCZURV9/pH9QtnUDdKXgBp8AUx067/rnkBuR'
        b'6rEFJuU66I7/SFbWzR/+derGJIS3QKpSrk5ZB5ppzBpMxJq4AUQV/rK9aWVich45HfQ57IKupPTOhaHWQzLguifnUez5MYzWiaT0U2saEt9mRo'
        b'0SLByfarEfwFg/GYlzHRNhg1ZegL8lgBsnrcQ0+SaKXUaGb1xUetdwwata4NI/VH2SB5VaRuI4Jb78tDK9wARl28ODK3FuvyqV8V9gs19TEjc9'
        b'EqvCx60CRNA1hp5NWRX1rBg1zGfeVG19EQo/AqSbnPbQQ4EfI6Sa15KGAHi4VGBkVIFVrFktWwNp6MwIslRWEeuYEnTUFdrUyeczX1VJbZmdHW'
        b'VwtE1kaQlExB7dpgAVKppceVNr0c+H7pLNAmUrdleOTVNPkJDTevnRTdRWgCXctqTehTygUNToehboC9OJhl5vzECab+XSSD8tu8hlKIhVsMyX'
        b'p9YBcmHatAySsEM0o/8frAqNCNFcgSWTNAZqxXCMqJyZmAvINxFY2Pu+5xDZoEJC2RnHBKBn2ehhwMHLZcMtGYU8AiprGAR3KbY6BRzd1gghAi'
        b'5PWCYjqM2eDEjF1q/Q3FtMdVOSjmgV+656Ahfg9F7AS76SpnHQv8/jnqLjANrqK9dqR4te4anLRlUfXcI3gieRGh0AyXGAvxIkJN0665wA9Ps/'
        b'g1MSU+63BXWn4GrB4vJ1T6aXinlW/qnGNFMHlBoZ7SyhYMzxafNQ9IPs4372UF19Bq9+cJSp/ORi8n1F1eqdPhrV5UIsp2zO33gkK/LXC1btun'
        b'UgYiDvOsyoQn8l15WaFNrMKNdhgs4QsAPYyuEsOijQvQXlrhudwXWIXhRYZimCzX+HPe3ZpWzxz9zF5l+NUanNI0ZwX6nmuiwrGJMhynq2vWg5'
        b'sZ6wTgDTQv9HLDVwPDBso0eqnodq06ujpXILw+Btky5j1ToNyHzIiyWoaJXmuhpaqAncGxNVdoSbgnCjp4RZ21NgcouOQ1daz+BoCxQ15VJ5bW'
        b'qOHU5gKcFWWnPhXcVVgnV6CubhbP91qUiUpN8BQW5CwX5CWdF0pTpdVzPIwbgGTliPxOq9m98IvFpx5Pqg5QFcsNrNe447f2cF+uVRB3iINAq8'
        b'xOd4M7nLDXWogqulI2HqMLnpcGwd2yWotaCzDB54UIKMZpTYAoXa0Ujs4FPewpgQtLqtyGPNHdInvovW6nzFjiMVdjwsk1OjjmSselfrMg11h1'
        b'sB9RiBA5etVd7a0z3GTLAmDFzYKjluEmtFwDrBzNVXWhZbpPd58X4H1p68Iy0JMWwhxyOrGX1FyOT4pUuuL/3DPcJeOKmiPSIZtaXs/IaIwlDm'
        b'1WChiJssXSquYNxWYqXlemrHFyvJScvlVE9U3Cx687DbCt2avLtNPReDYS8dqyr55T4XAr+Soua6sfwW8pzV5bZiTaHhkN7KVlWbheeiAMsleW'
        b'+WUGbZe8tExh2bgQWueK8PQSm594cZky+pkYPqv5hSV5G5zno3lBv5ZIEewVZkq+0b/Oq8BME/8Dh2CvLxMJwBkUHLEXmAkp5ZZDtRx7gdlooz'
        b'17O60GrNUaBcTHXB/sV4cwvp+N1xcrKEVFB+DwEqzJL4iS3JAuLEK4ogW5UzJfaYRhuF77nBvYZ0fdplWS/9m+KS2t8I4Ldg2NdTsaUFM5fWOi'
        b'6imgcQcfEoEJwDR5tWUVQ6beQtXXoLkdVNai9ToQkcY5Kv6yEpbCkoXSEF7NWYdqfAPs1ULhTgoiAojAmR+Yr8cBlJFkdICuEtKIVeK8ys1iug'
        b'ivQjM1nHpkMVZ73DRxHtwBL6GqQ/sdBAZEV2xlUOKYMMJeRcW99wQHizUo/P/a+5aea3Ibvf/S67cB8aLb7LPLJrsARsPosXsyATITwzPJJpj/'
        b'HlFkne+USKnevtjTbX9ouxsovqpTkiiJIh8+TC2opoFgURbxYTnqFrQ8KnF/dd9fTaMS9wAEhYbQKnWC1OUuLWrdlZmRonqFaLlU40qf3emFlk'
        b'4lTppovDSZqhRqgacXLZ9KErLRrz9LqRqmcHMFiNGqduZhC2VfklCTqmCYB0KDHf1uVUCHpfSsr54ZoiQe5hr0SRESSQqGRvM4oy9j9UdLEMzA'
        b'E3M2CMOjpVmx+DJzMJ5aYkA8gzn8aS3jIXl6viCgplxJilr3dLoIhixCX8cEwWgVqtwdAv3RDa/Iyu9+NHW7w3FyEEZzIdtdm1UR/ZtlrxOHGU'
        b'RzrOwKwqcaKc8EF/WWPCMzvlKvDOh9/14l6KwlVVecGTXxamwNQQARr8SrsfHXAOOGmnw1Zu6i6FuE8xAdCxyjVysTNKce+K9Qs68aAKdAYZUN'
        b'OgU5OagZRiwR7LZaiagpRgXyeuCjOfKkgutKwYGaXDRu6ePmHGyDmlwkDIbedYBW1FEqF0TV8zS/aGy+lvN824nQGOphMjkGbfWaKok4gU8YNc'
        b'FIyGg8wzmixTzKaFPDd89bqpQDK24FoNVGGSvacRTiVe5xXGQcNB2veo8kBGIlmj3ZxyRTB1w6Dmpu0bCL8hsK/JIIJidLaYlgCvjl67xffdGy'
        b'isYD445fv2amFY0rQ3eFvBDNd9dKCpViUkIKjV1k82hm0ThivEMJ0W6n4yDwnhjE63IaZgag5haVaSAGkz6jHm0c59EwZc2GHPd0jrRpWmmNjD'
        b'v1vkCmkTYadAyHUdNGpWDEUiZSU4vGnlXuyEa0OpCkFCH3FpORemxl0frWMl0Jqfu6spZTNF7aWrQl4WWb3arbm2hWJWZhOA7W6TTOJBk0SCZH'
        b'TSkSCGvQVlNlQDwrPRJOsr1h1gUpE2ipMtMud1Fy1GwZobAISoqhZszkSb0TvnkS0zIExLRIFluYhdJ6INZQbMe0JBejZsxUwflU/72T2jyNme'
        b'PwpXoxGtPjiN5Q02UkKhAg0fFLtoyVZ86LVHLUxqU2L0RCqJkyUmYxtE7oynUUVpV1e9A0GSF3poDxCS1RZhxFdb3Ca6LMt0P1I5ZB1EQZoZCD'
        b'Hr53uoLENek8W0hmTwngD8IesSZfYQrSD5Hs/jjuNjXuU30RCq5LU7Nmxt2TOVJ0ZTyXMt3hZ2VDjuUa6oYmszfJEIoGTJlsOfCzI9kN8iJ8Wo'
        b'ZLdqdxf8HmT3ZLoBFqNorGQq+PspfWQDmmXSXcihguTg0pTHdU9FWzGCcm7lFbDcoi1GAONKiQxHUdjWPRpD4hovNDpUkiyEwYbK6WJCLV+Mjt'
        b'RVY5buyPFxDlfTQ0U2RY+CVu2ua5kzp4e8JyRcQ33TylBmquyNiHsAVYdrTacb3IVTAUK+ZHwKgUDcjMG5EqINTD5jMpIuHif0a+cCF1XDHC95'
        b'aLg89feixzhIZZxwGMBi11ZOzMaIw29+FU0rwkN6pgvGRX4lYAejDD5tm6qoysv2v5I/zOyHaJNH+vsC93hpo80irmnqPuzCAnClF2NMHKmtSM'
        b'O3BRDt2PBIux8O8gW5nsztmBDFBTR8qs/1P9T84SDKN7EDSc6JAqNA6hvmmZn6EQJVgFshM12aaifiqnNgvVUPzmPJMyCQOFmTc8SZorwfKaZb'
        b'N5XHwo6qogQ/pkng1/dBL7IN7sVJNNg2lcgt8vhpdIHFK91cC5yhe7tjCZ+sG3OmEkVbSCL7qSI8bR5xFBaLXChgWbPBMAamqElDp8L+d7ibpu'
        b'BEFmA1paxLD9igeXYTb8LvKS2PIST/9mk/wmiMRaT03IA0OxXluxdFeJDzVBQngcWy5hY/XACXalhv3S47wWhGC4lJ1fQFv+cNQkCXGveLY5zC'
        b'92NgxItdAqiI1VcIdbXEJ1wEkgofoez42mm2uuvAu0IrCUzomGQjYZTGOj4GAGp9UjpnKPvmdmSXDytQBRsyTEYk0uYoWaJUGsbgF1xZtA6TmJ'
        b'wkmZDqSCzMF8y/ZShp5RDgZdL2ESnAyQa2h1xEgyYf02oekRIJx4PscKNUFCID1UMJrQeStLY/FUDFRFMyQqp/B3leF73HC6F6qpM0Y+yB1ETZ'
        b'EQtngOflTzhStncJBcvKpB5eoKpqLlARQpVBkYm5oHkOUi7O1JzQIQVjGObPdy4Q5y9qXcUBMB6vT/Rr8r+4hUS88USi2QXlqAnsVy5bkW40N2'
        b'4onSEBCgX87lIoyxwji3U00zAsZNhpHd4imXqSLVx2rQYfWzIgRlTLCYWyeHJdrQsgJki8Hg1bKLDGtTUmCipqRw1SgMankBArUn5GCO1SfNxh'
        b'eKd9kEsPWrBNN9pKa1kgVGhuFHTR/+uD4F56KVjBo/lqP6qVis+K3QwIfSOVbNghZ3fdd8VwEPEEVKq/tKnZT5kXhSYg5Diznqlfqmx2U2rWSw'
        b'aLWjZpnJFgy0ReC6cbEss6S+njKZ+CLtyYqVqkElLbQ8gfHFFrpafrlYyKMGsW7NFBjHefIppagQ+Cqk3AHYFC8IPFYpTwWRfHqoUi8rgRgqAl'
        b'4iROx4/lAB8OMak9FDv1AB8N9KyLgsTHFYzfEiuBUI+jM3DhSl5ag/ZBgc5CgarhB4FiI1CIdj1oXoUvIQwtaT+g1zwNWNViJoGOKz4m4gZ3Mq'
        b'JJ+VgVYqaJaxDLi9UOHwAhHioHoqGiB+3FhwvCH8cT1tQZlicRFqNniD4BywwkFQSkmraa2A+GEcUUvRa5tSiefIjK0W1hJKixKMR7ZK9aV7u6'
        b'taCH/sh8ln22K96kW07AD+aMWEJNWHIGrK03kqAMFoGhS/NK6cxRE7YDVfMefWuhsq2T6yMPG5JGusFsUXuFUNFXN6ioX3KoCiogLjheDDeUCr'
        b'7R1JylqBHwstrE1pnNT+vYb5FjYnD65GhXzTsJRClIZBvqGxjDT51lYwAKkFbiVFfQ91HcPsAwuG+h7qWniNsRjme5hh44YTHNQK+h6mpVQaDz'
        b'o1AT5CCQjRz6q6lxpwSqKCvqW8WtuIJwS0443I2GTKRSc5c4FsBo3GFt9X61DR3pJ0HmSBotWPgdS5eMPC6scIIUgJZ2DuCmMMqZRoenVbyFNp'
        b'l5NUId9cha89+t02y5kbQf8yxBPv3WuIi7vg3mOD95tCs3qUDbkH8zqx3hkhKvWJ7aowNtaJY/TDZrnckoKTw8azWJ/eyiKx+IxKaoFDqV0lKQ'
        b'VM06IlqNjGsYxyMMyztoBsN8FoqElRJaoX9lh56XqNrsyK+ja/26vyFSqKmSTuVNag3IViHiuHIRglRTGj1AbzIXYFMffeeS3JgReAeWgpcmDx'
        b'KYBZ4m99SVpHgy+LRyG5jGQ0/PIwJSCoyIWKYBa28gol7I6WXitY4q/q0x+VPc4VDcJM4tID980868AFZcKxW05cotT8kdkvG6CPF7eoQ9MGyC'
        b'z1/ELxPNqGue/r9qBBmJklcyQYSlY+vJ4cQzheEOaQox0NwyzOuRSKNTeu9xyUscILxyz5PUGyDParqmBnx7OABmMeF4mSfZRAYcxj2Y0zJtBX'
        b'WfKzbmuwTRmOWaqylQLBNJp/ghzBIhqWWXDZ3GqkdpPBYSyQ7ndWgzI3QHKVQdHgzGPyqUUqWTQrTQZy/SpSnK44V1uA8iVD6pKBStamaE5bc2'
        b'e9DTIpUDdLYqSDtpIVgpD5uYfxyTC6UlCmL3ReZCUgUNiq/ClMVw2IBpSDfZFeVSCywYjWT5r+oSJVj7vv60x2HdoUuK/JkLqA40gNAimUDLkm'
        b'hQo5bE6zxPW9FA6lK9kV4R72IUXnDu3NWKOO8kwH7qGDh5K5B8bVr/eop80wfBRwJJBBdAUh49FwpABdhL7QZ76kU1EFoNuiD1MHQZNA93rpIE'
        b'Xo0pVnsUzedDnmcfdX5sNVmg37Vz0Alwyf24WkHYJfnVXhxK0ejNWkD9BY411Tp7OxTXPGv1LWMo17asNIOBPbhi3TA9lEqwlwxn+Mok1Roh0u'
        b'f5wUbQo5oHEmRZpObIjb4kmBpoL94Eg216pEaiNhUVhIUKOEFGUqldk8XxCBWdtyfahRUyv23EqK3syvCH+wSRjIVLBJgdOVFGMqYfoCLRQrSp'
        b'ybDzCTYUzHDTIoI0EGMRVsQWuhuKhfLcDGknH7N3IcSWQQU1lzQSofGcZ0rOX7lcmEehfngj0cjblehfE+uCiQoUx71V38zWQk4/cnQ1l8IXYg'
        b'xZfK3SQ59AZdAFOQE4GiYTAuUfG1ByMxkyvLrRDpJVEYbh1qTJFWzFt4FtAreHWU9TquuuHeDxcLtFDnBOuuqHOnVodCJEVOMiShMvOjb8hJYM'
        b'nq9cevQiclLLZW+iMFTgrMtAdoBDLopJSGTH47VOCkVPlNjvuKFDgp/LI9SDohY2WXc7D1qEdswEAMnHSkGMpxEUNy3E2kCMpxdmMPf1jr6Ukg'
        b'uIRi2cWYPVslobnZiVpbAFRkAEpxhteUw/cqShCiUqykEMpxnrUMq91NCqEkif6koLcKoWxSVSl68UQHtJpXiDEZgrJIJfjqf9MwSuM2jNEEyN'
        b'oUT6WgjCOxEhX15E06RVNK2nsKVGpehXlsJKt/hAxKCRmwtmBy8qw9SJnCWS9KdpUKUKhQ5apnE0CTSeGUAuIcBocfZAUKshR6iDZsI9aWfPoI'
        b'vEiGFaShGsE1khQs2MTL6R3SZMzaLGnSLnObDC4onEfIkbRP4xCoR29WYI6Q5kV91og5ZQiCLERGgSUO5d7C5tOSFUMjRUMyl2HhyHxXxKAAQA'
        b'DjV8+0ldQgyB8gQwxyppXsnQwvKAVDA38kGWIQhRPVG0cKGORhanjXEylccNiyb+N8CaYlO/aN5k85MvKWsesHWR+kWMFvx9cUX3GTFCwo5APs'
        b'oBREF3kL2kpzb67aVVi92KRIwSZU0qs1ayzb4jiPqOPIgIJFYlwtGKSZfyEutBpplIbPexuHgg8okULfiNJ1oXifWUO/ZQmuOjguGfhtDGIUbi'
        b'RFv0kIPQV4GVLwG2b5brfZGfZNsjh8YUXiVw2pJRWX+BVKVrTe+ygr6o2H/hYXwSY2f6/wRgSISjLaZElhK0F0g/gqG5vqVTBllatfQ5B10Szo'
        b'6pLaEEtYl17UyWMjDS63L/LkFBWBIcXAjctXTs7vS2xwXMplxTaTIeCygExy1CFNZO+ltUBvpg1aSgHswY9mtYnr2LvDL56hoPHm7I86RcGJoR'
        b'GYVnyddeNGHzD9ksLgpHY5YzSSsxjJsDL7EgsitoNOSqz5FciW1oniHvRDpeAuQcJRZIZe4C6pi0XB6r/AXZSCxW/YrmFYM7u8OlJsFwqqzDni'
        b'KBu/GNbwm2Uhjbtu9plSdCG7JK092gYN2yXx/oDfhQzhNeYoRS4xRXiNG0qv8buL8m/mvG6xhvAi1lSU98Wv+K7OJSOGP9kvHNuK/iIjwa0NPI'
        b'kSKchLzqHuCjGSorzmxrxAAOjCePEYohQ1ZK37keiGzyUjv5UomUMMk4G7hEQwBVu9gbsE0urKIJFiu4QNw+OJybBdHbhAIFQWiKGerXEwQpP+'
        b'1pjU33ui8NExBBQEEUixSoK/6AG3MylaSRA0OSAooguvNJQ7B4lOZIglxoXf0IRsWfCU/A5kcKWxAUHkDygGN0D2CbxkeCVGoZ6lsLGBDahUd6'
        b'MpF2eAeB7XO6khlprYpQ5TSOUqTCv8K9FwaaAhC5GKOxwNsgQauu/+3bZAEjs+eDLAklDbJ1dohRSyJOSgAQ0SGWBJfIPKKbN8leINWIgma/BR'
        b'yteRcuGow8qXIhlkzJF+mCUnCVChfiloqc6iYsFwz1hDkvKh5D9cb1WjV5Qx6rYCD0BcKTlSkkmgIuTuQalxUihOFh7x6AaiUBzBHkD0csPiVF'
        b'ozMMlQOOKb683tH4bCafVWBe8STUCCFCH02mP4mxnxWWsUkoJvqljjgYV5oW+K2GzO03uhb4ZJd+0+a2sBeJV+S9y5RG2GIDkIyyj6Rjh60K1Q'
        b'w95ITc4o15QMfUOVLF/szXZV6M2MKgP54c0X0NGDqUmhN0MdMoXCbJBBclOq0bY0jZNgTqetNU5prNHo6xKQwJenfCIF3ki2JNfuv8nOjOyzgO'
        b'kC3owW973qkgrwpgpPX7B4FEnSaVyBgxrbZEgSSbB3OSF00Qe2gi68SIolGWYWueom1Kyo4di1k3MXGHNgS7ecjkvE86wQLCAFv6hhFTsf129V'
        b'bFnDFF3njTowi980R+MwPWe9W6Lvu4dLgSQs5dq9af/CkdTeSmCttutKIXG+6rs0dZzEqsSwsaaOlnHPCow/Iw4ctwqOW+fpT0orNICa+bWFJ7'
        b'O67momsiTdeF+CoUhEFOCtSXEkw/iLio6TIklAqpm3HjVWqpgSMBmS4ki6YBb91dswEp2Qc7Ax9ov3KLy6dSu03ACCvHQyqAQKB3ZwE1ashPiB'
        b'siu4Rt0UWmp75bDtpMFM+YbVvWQTU5JLQOZLCpMQgpri7ROFSfDkfe2BcG7XQx+pRp80Uzi6wNKCYVb/U0/ZrwQFSEhhv8TBr2Z11IGv3k6Kj5'
        b'invz+2FB8htFD1vaoBKTKCxyFaajDuioUamzwvhBmkuAgwep21mRp2wwK7h8YND9Frs3TMpQMzL2yoV4tGVA17ASYEZSNZQ/3iIU/epczJIHtY'
        b'XNyS01UgoLe2mL+sMX7BYCQHemQN9JcxpA7nzRrqZ+HbgaihZua3lMJv1RIBkj9PQdummuVj4qxRfvH2BGEP1ij/0PXqy66wBvklEzbg5GOL8U'
        b'sSWy3RJ2et3DwM/fX8Y4vy11KKS+fidOF3hVqhRi+e/J9YugMOswb5x9Wb4i9WHrzKQYlCTpeOJgPjLYMxd1iJWTkYNSfzjFq1iVWmWio4AX9B'
        b'YI1jCzlNDUhvGC6+EatLkhchKRsMc6A2GsaWGB8F+y9rHFsuplGAnY0radw6gkArg93zaq1BQVHWWLZA9JuDKrFGstuYo8JBn0Ql66wyHn3z3C'
        b'gFDtgo+lmlCxZk1moLsoayi3j7atShuVdKVU0XvWIrVD9MvdKdscFWqF5uy40jaZ1RAL7T813CmWHKAoSOvklT3cbFAqPBuKJmuXE4GnP3FN6G'
        b'7nukxSuoNQwo4hjNid0LpoV4ni1GO30iNVBpDdKWMVi+RjZbAW0Wg9FNvoZpx6XGShitwlkBQSAsrj8aoZXoYnJYHNYIrXCme8JttggtiKG4OP'
        b'rYGG5g1iFbD2bWCO0Ye3WX872h8tuITyFqKI7JJFl/XmHQNsCZzRFJjSSPIKVgkKaRWY1S4wteg6/y2dSZVpgHa3h2bCLdVwNgK5498yKCsX1z'
        b'IngHGOPLiTAGw4s10Jgl8ppKKOapLTW59HjWQOM82aJT0wKNY5CjsC9f1CTmG+a7qM3qn5eFv7Sb8M7eIiwNk9XdGRZCqaEYJrlP05vF/WezGT'
        b'SgZV+W351ldzpaOZO8CNm0IhFG4jzdX/dauC9hURQ1U/zFs+4x+DLwrLHGLLw/zrvJV7SR5JwPR0rh76mX4MUTPSc386AgNdPl0x3rHR1ZA2sQ'
        b'bZwurbWbuclWeFQWe5DCxRo9E26I3oIv1uiZWAhjr3DjyFYAb1zggpK5rPGzSVXmi2qwhc8k1yZgLWUNoFVJeltcV6zxs5l172t+soXPxo6JK7'
        b'qIjUFCIu0tsJc0fiYFXIvzE7EGzxCSIVduC9NiZ9MlE3fGBirAFrFRSEDLda0DzBo5Ax52hd9VNXYmvnLyFzu+6pAO07wtQRK2SBCilARdLy9s'
        b'JRGHnWTxjPuLNRhEghRfUVas0SAhm6GgkhZbVcQywRA1ECtkAZOv/sUaEKpjBNgvACuJKEhQjL547iRjdthVumELCbUqacPRJ09U/bAnKfymmf'
        b'QvVxF/fltYSNjX0Xu6WQNDRVDdLZiDL8iFwN/J2aB9tXgXPWtkCMR0c4wYnL/gFqI8edZwB43bntWefFc5S9AeCnl5YRfpzM3DqJwDF7OCc168'
        b'paxxDknrD7BQrIEOydsv0dZoydkCpODF9cEa55Ccfs49fLOmsQsJew1fnXUvKeyteo10CEfuGoRkDXK0PkzR4CqhIQ6SAiHOqcxWu0047t3Op/'
        b'ENKe9xw25cMhmlZm4cvossqjyuRS6kwlZBilCS1PwgqMueMbk0KFaHPY7F3B2ih69sWUl79ndt9df3YUq2SIZa+cu7ktn89WMfvljs3zVQ/fUC'
        b'fygQdHReasY2QAHHL5vPvgzND/AebMmyw2gL+NfYfPYS5vWRXLZc2WGrFIhG+C3OW4PGCpGojQLqVVa3vUR7Gwc6bv5oFhZpv/k18+FJtRnnDG'
        b'VzSV94dFxkco0f1zRcMB2svmgpiOjrwbF6oqvUEHCbXjOqcgKfocTNqn/lcVfy+qR+aIlmRcUU2VzRQt4ewBRYfdHyXoTgKG1WKrz1RsEvy+yN'
        b'dZWCcDm3i8OXHPEzN7uSNl+zmNW5Or0kQfVa7hc/Dvjd33yrUqchYKJhSz+T14Lb37ttmGBkSV+iaKy+1Zncvl6m1LMqfpcaJBGxOljFa1N7LJ'
        b'40nMMccfAxNh8rdGZcd9nLyTpUaY1vsrpZe5dbWPSTc1akvm/1QzBnRagenMmVLUsoC9/OqglZ/YfjIGl8M8KzuQ7J7LQvd9RsXsPWOzo2rmxe'
        b'wzFqHZztkdVtKOhtqMFnFmUnzUGRz5xe1Iu1llA8VwMJZCUUG+VZcnXDc7qoFxP4u3FWv6FwL7JXhHx5DoV8MXCxZvOFSdv1aMzqCBPIMuaw5S'
        b'Tfw/7GZXRJWHkXs8tezeoF45mq6bUoqxtMruPEORTrKI8bg7MeMly8creaT5dI84T6LZXKZDq+84ir/qVl5iF09rz9+fKAjVtGC7ga88VgLEyQ'
        b'7r6WLwePVJ4JLmxZXTyygXZ3kGQ06qxU1NTlu0wzY0pf3dtZnTvDLC812FzzhcCXksDJ+5KzOnnELeeqpmS8SuzIm93Su5w8DXuv0Q/PUHkbN8'
        b'n7SlefBQ5zsbE/q7N6LUgypbxGqM9CrACkuK0UAS21YIvaVi3NKzl2PWrcJkrJSJTzXaZXjXzLQDTZRQJEqQS/WvSSXgLrOdOLop6W/VDv4cPm'
        b'Hj/o3anZiBzHvsdBhkE2GKt4YymgSc5sITuelSKcIl9Q1pSHNeCghZlftCaRCzqzqQ1IhWo/hxec1TD3X87IzBetyXifRxVkvWYKrUnu695mt0'
        b'yJLPgE35zf2Boc/UvWSyZL6UUX3MzXJbNiiTTu4pYT2qqlHHnORmDJFBzp+YIgNmHUcIOkFyepHmsZlrhIxRwwwOjte4vR5DWqTouvmteS/d4C'
        b'pbrorFJuAVY46/VJqIhggQ9luz5N+yTgUMl6MRBGBgw4lrLeDMqSmpCrVYZwCqi3AayC03Xe8KyXAVxYN3K1AU8+XyercdukAFCQipTb5bXkyt'
        b'wi+Uz6besNIKtp2/skQ16/s12LP4+v9FHNbJwBWerpucZX+bNoz78qoEngym3barvBZNnxU1EspjkWYeBDKslKn9eonaqzg38WML9tLZb4ne9C'
        b'fA2tt8OKHiNNKiQ4OMl3//Hx/775w//+1x+++Ydv/iv+nv7LEP/hn7//8/8YD373LX2k8Q989/HNH7/5hzGQ//j9v/3PfxuC36WP36WPL/+A/X'
        b'/885387yiHBzlKkbm7XKS395/k8CCX9+MqTx/4/v6THB7k+N0Yr//++//zpz/98GcdK9GGa0a/mb2f5VOr3oUZS0rvEybfem+AH+ie6G4851MY'
        b'fN8RHB+0/DXPH3x/Mvbk5cnYf8QIBSsIK1b3TYs+JnG4nhoAePviKsLb29rHTIMdho26QAojf1Lp8ONbGUtUraO91r1pTqh1Nzk8yJ9nzU8LyL'
        b'Twe5nWzXx9osNwLbPy1GHYLrObHB7kGMnh+vfm/W9yeJB/ZhmoqZ9evLHjAlr4YS3A1NyuSd1u7UQrhQ9//1PWytNs2j4wtbecN830sGmmh00z'
        b'vW9qb3K4/9e938nhQX57P6xfsLw/kMODfLPpp4dNPz1s+qf3w5d/h++/yeFB7t4PfvxPcniQbw4teDi04OHQOr//NU+b97/J4UEevP9NC8L33+'
        b'TwIMe5ln8XHvnX+09yeJDj3BnORg8/GD38YPTkB6MnPxg9+Wj0fMooqXr9HnZiebufpw9NW1KHODD+aHPFb7P0AbNkR23mSCt52Zhh1goy/15N'
        b'vIi1jLAAYOpirlx/MMMskiQz/wC+yHcbvRZWIerjbqeOOKlvj2uzSUpygaXa/bs2dtXtycZauj3pH30998Z8OpNkjL07H4ctsQ4/jNFcJ2AMP6'
        b'wDAPkD1u8f0wBrD6B+wNoHaB+w9gL6B6z9sALR92daOfX+TMsL3p9ZDa/bMy2Wc3+mxSvuz4xq/vZMSaLvz5T69f7MatjfFFiZ4e7PlGPq/szq'
        b'/92eKXXG/Zlm8t+fWV2Jz9oe8DGvbJ8zne3SsrUkX3J4kP8U0/nHWcizXy8L+bFfcLwSvOTwIP+r9Au/XLBFjZ8mDB4mDB4mDLam/+tIOg7c67'
        b'A/ye39cDJWTnJ4kIfG4jLx8DDxcJz40Fi6LRh8WDB4XDDO2HBXO3q42tHD1Y4ernb0cLWj49XOGTPuLs4Pd3H+WXfxNM84oRdRfxaW/HRrBMVW'
        b'18IKUJB6BY0fLo+R3aL0BeJ0ngwlKLSwi+WCynGKG8tEPqX3iwBoMXwis2SSG7DW63u3OEws72OBNaWt1eLtkjw/U0jodwbSV8vlL2m5PJ4M83'
        b'DAR9/r295yPBmmHB7k25016fGbHuTwIN/ufG/XzJMcHuQ/2YtX2ehLV9fmZ/aET7tXf+Ri+oyKfLGKymd0BB50BB50BDauoJ11Ag/WCRysEzha'
        b'D1s5PMiPOp4edDw96PjZOknHNfRmXcGDdQUP1hU8WFfwYF3hwx6AD3sA/tQ9ID3sAelhDzhbP/s9ZnFl0YMrix5cWfTgyqIHVxY/7JH8sEfycY'
        b'8MXEWL9ZYfrLf8C0dS/jN32a8my1dny090tsCXSE+hzxy/6eH4TQ/Hb3R5h4fjHR6Odzgc74v0EEnaOR/g6HyAdYM6mA9wiCQtkRiTw9F82Mjh'
        b'QR6aJ1EkDPaRqpM8cJ5EkUJ4iBTCKVK4NS/Sg3mSHsyTfSRsb17Bg3kFoXkFD5FCeIgUwilSiA/mIT6Yh/hgHuKDeYgP5iE+mIf4YB7ig3mID+'
        b'YhPURq6SFSSw+RWnqI1NJDpJYeIrX0EKmlh0gtPURq+cG85Qfzlh/MW34wb/nBvOUH85YfzFt+MG/5wbzND87P/OD8zA/Oz/zg/MwPzs/8M3Et'
        b'MNnnCKxY5t0f97NipoLxxIZWNgWkUAy2B//hZ8zk8mFFMCagWEou3D2BYuUi5xoiw8SMlVSKrOkLM8Nv+aqvZvhXM/ynmuEvMtn7M+XJvD9T9s'
        b'D7M+Vau18lrVzV7ZkyBt2fKV3L/ZlSa9yfKTPC/Zllv9+eadbz/ZlVkr09s3TK2zMjQrutbCOauj3T/KX7M0u6uT0zlv3bMyP+vj2zgvS3Z4at'
        b'vz1TgPr9mWU83p4pJvu++xhk+vbMMM+3Zwpl3lzR/h39/ezvFVYpxAhKy99zIXwKjvGk3Z7Q8ltA6wW4/NYXGPxFXDb7+Uvm3v48mAEevNvw4N'
        b'2Gz0UQ5A+F4ekd9avPUcmOq4dk/zigwDoQ6S0SRH+1SFAwDgLoRuUhfEd0f+liw8RKb7GaEDPKIlVONeiJ+HnEdDAc8ImkhK9Bj/Tj8H+zHkRW'
        b'MkxJjMo35Z685v3i5F2C1hMhKEQvkncMjwhuzb/NRhQq2YK/xpCb17uXt08st6/evq/evt+Aty9Y9+MetxJmzNVPlContGR9f2tNE/uSlYgGbg'
        b'DhSVcW1KxL814ZNoG0bQO4bUQzRzJulbet6qHVlTb51mLuWcEoTUMp+olpI4U/ALLl+Pf37Z9D2v2EjsqmFW1blbB/fff3mHa/MvflYFRmhs2m'
        b'xWZKUDRp06Ttmsi1f+0Jzgt98DTve6HaEP5CP/R9My/zbMKojOTHqyxQVqa3hoD3v5Ck6ewYamgumsa+ctbUjrCFgrlKCwrHqXLErfKhVd22kj'
        b'MzZWhCY9O9H+p1QAvxic9C5w+tZ8ABdwfLoFEpAb0Gz5THYFR4qsz4lORJPz/6XjQ3IJTqvMrIfU9SnH8B4Wizeps2b51skq0FjXj3tlkHcdNp'
        b'KLtezwnafYUmWw9bXPjVQNOq7365l9EUz1L+KLvXZ5mJoCdZJiLqe5ZpiDuYdcPb/A5A3HkDL25fSYdX8vaVeTOpWXNRog7LHMQ9nvuFFOpeE8'
        b'BlXFuwkZSpxrIs1iI80zkr9H9l3XqLjp5US1vYkspOedWXS9CD0jVFXabRGJSd+qr7N+6pamjwKy2eg6J6K9Nagma46es066MtuMrABd9cddiC'
        b'L6iqWHEb2raRKY1+HvquyexL8DPzQhKpR5tbWdD7pj7yRrAwV7Xt8ml2XEQT3Wz1jPc5voW2XT3t5US/jUBTFRBvVNAiPv3aHLWwo9OJHq2DGT'
        b'qIRq3rTEerqusgBIrbbQjW3nSNdIRLp+/2iK5hg2io+3YhaAwhmu2umhMvEYuXRAMB6RUicU1oM0VgNnX48SLcHE1gFneoQ5B2Ey+S3UYHGkEJ'
        b'BsTiQdHyFxGHK1MkOV6AItoYGmB2c9wKN1uKBadIEMYQyN533Nsr8aBuIiybT1ELl1iI0KN2bWfzgVrA8XSrBRyfuBZri7uoVubmc2ivRGqBxj'
        b'qkNmjYe5p9iM7kIZobSNg9Nc9CLeK9rvBeV3ivK7zXlWyDFQ1kvu8kt1fm07Tm+SmbqcuHQdEwaDgoZXu2QdkebhZDjbtX93NaD3qpR2k433rE'
        b'hJ9vQVqq2XG2gW6x0ZFxxXF9s3e/4R8P/mr6q/mrf2IixCwmpJWG1kSjk4/+j3tf6V8PGPnLpmv+kX6l0yiZa71bgcebl+5LJwuNjSBHTgebZV'
        b'Ty4Vza5+eYfqVznLkbUWotvdX8U+Nu/zcFTC6fi7vhQw/xoYf4l9LioE+f02I4Mno58on0s8gnflaf/l4D/X+pNIrjUKfPx+ThYReEh13wZ2X1'
        b'/Sj9+RzLXXpguUsPLHd7QqUNjDM9wDjTA4wzPcA40wOMMx1hnL+tLJ/9/P9qgSY/R6l/RaCRX7ZPX5Efvzjy47ezUL8iML4iMP4mEBi1NSuLuK'
        b'IRpgxCGR5kNGuFB1TiE7jFnKD7qlMTtbWVlYOs7n+uHZr1g2xGtrdC2P/g9OJLuZzkq0GZc3svlXAGFyu3mR2aZN+w7BvWY8O2b9hPDadPbSMF'
        b'05tIp+CgN7DXGzjoDRz0Bg56A3u9gYPewEFv4KQ3cNAbOOoNHPUG9noDR72Bvd7AUW9grzdw1Bs46g2abkR6g3vdwINu4EE38KAbuNcNPOgGHn'
        b'QDT7qBB93Ao27gUTdwrxt41A3c6wYedQP3uoFH3cCjbiiuKbnSaDTtPk69BZihvBeVvWgWX0GPM2r7Jn0vmtHwnQw2PzUnHMNykoaf2gq1QGyH'
        b'EqC18qlhOTSsp4bt0LAfGip+Iq6ZOWcVKQX12Qzb3SNR2YvqbhomXmvXqu9Fc2J3Mtj/mmIdcjYK8BWstROxFpjCHFT2srh43LAcG9Z9w3Zs2L'
        b'cNMW1EeiMLZzXvpy7vpy7vpy7vpy4fpi4fpi7vpy7vpy4fpy7vpy4fpy7vpy4fpy7vpy7vp06vzuHUlf38lP38lP38lMP8lMP8lP38lP38lOP8'
        b'lP38lOP8lP38lOP8lP38lP38KObMH491f2rV/alVD6dW3Z1a9XRq1dOpVQ+nVj2dWvVwatXTqVUPp1Y9nVr1dGqp7yhcJG2v7u2g7u2g7m2v7m'
        b'2v7u2o7m2v7u2o7m2v7u2o7m2v7m2v7pqbH450PwxnPwxn3w9n3w9nPw5n3w9nPw5n3w9nPw5n3w9n3w/nRWwQDiikw6gZjm/7VjrIDgP3gvpt'
        b'mpZz03po2s5N+77pfvjsZu+3X4DTpghw2hUNLhhvUhdicN+0nJrWY9N2atpPTQ+b40WK0a0G01tZOIMdUsvKUPIOp9QLLAMG9Y8vSOKmXTm1q/'
        b't27dSub9tNPGIkMuaPqON06h3te0en3tG+d3TqHe17R/veGYeJ1CMOSjwaWnHzi3o7GQ1T37Stp7bt3LYf2kp3NkLLvIimK5+GPe+HPZ+GPe+H'
        b'Pe+HvVxDFw97OQ1dOQ9dOQ1dOQ2dcdJEQ1dPQ1D3Q1D3Q9CubsRD0E7daKduGBoz6kbffs4FxnSt3iOIf8CvpCBfsvvVy8f8CTqQ9zqcfyFskZ'
        b'+bdz7rT1VOg4fKafBQOW0f34djZbMd0Ad+TfH3w1inH1Nj8VdbKCbq1G++Sozv1N8COinqVfoRUJ6vdW9+41AepwC/FXzaxVYDK2/Rj1b5r+i1'
        b'vy/0WqAAX+FrX+FrfwPwNUgFNcNY64S+bhiltK5Zczf+nVkyq4wrXK0hYOzbnEaDDjF70LalUuXsmqofcNuWZM3umuZj03pq2jaj8Ol9CsfoNi'
        b'QX2p/oEBgSj8hok5uNc6IYKrFrNwdw21CZEDYtxX24bZgPDeupoRSNbz11Slimm6DjuPo/VEcT30FPeeZ/Qi3iL34syMqglDy8xE6pjzeAI7KY'
        b'fo1MroUM4KaJjF7cZt7EN43yrlE9NGq74d6dV41b4R5FzMKfuBgmuEatZnL7ppkySWza5X272VssCKXmlLP8RWtYe3IEEjv17Tpnbpb7fs76bs'
        b'76Yc76bs76Yc76Yc6u0FA4Rxb9CV/6iv6E420Bnm3Lemx5GOgDH3cw/BZ5iIfFwgvBYFoAYd9sP5wWDIiH0/aq+LUXAUE4KLZZbcZkzzMejUk+'
        b'dS6fOnfgKY87XI+fbQnz4QH0OV7z7/5jmAv/9Ocffvj9v/zw79+LwXAwbadxcjBNH+TzMnWUT+Pl+//1p3/+/vf/Tb5lqHjvCRgqVBmaAvm2pU'
        b'i0seY6hrpgmie4L+/5DRAKzQI6y2BMEk/S20Z9Hl5vJMBzaP4/NhBS9w=='
    ),
    (
        b'eNrsvduuLclyHfYv/bwXkJGRV77rHwwcHBgkRUiCDVEg4SdC/+64ZK01q3JE1qashmjavRsN9IxdVVlRmXGPEf/yx9/9n//49//HP//xN3/5lz'
        b'/+/h//6z/88Td/0B+//vj7//y3//Sf5H/+8sW/kvzhv/764z/+8Tf864+/+9t//i/61/+Sfv0l/br/8b+b/qr/Hun0Qs9/lef9b//7//Xf/ts/'
        b'/JM/K/2ydeUk//whV9MvevySf+XbL3/9778Or0TyjPdXkr91fKUPOr3Q/+xX0qvp9ZXsbx1e6UanF/qf+0r51xf9fKZ23nnZVxXuvG86vdAz/o'
        b'xk/423wTedXuj/M3j26y8sR+X+S/lVHr/UX/W3OZ2U1793xn1D04HTi04v9D9799jD/JXm77xSenml9PJK580Ts+yDTi/0jA5kOm7OG51e6P/r'
        b'Nuevv7Rf7fFL/9Ufv4xf41/x+b/lIdWzjKcXGU8vMp6O3z9ffy+4/wedXujh96eDQP+g0ws9Y4Gfjvvrg04v9O3+9HL+6OX80fP8/b9r//76y/'
        b'w1nyuUt9pWLct+rptEZT1XTmIGPNdO5ReV3zw19Osr/7bKXaZAKDW/6fRCD6Tm+rLhqfym0wv936LKpV/+7+/pXLqkWcjqRacX+p+rc8kttkvq'
        b'jvf9k172T3rZP+ll/9DL/qGX/XPen3TU6t90eqEHUj0dzteNTi/0QOrGVsODTi/0dX960ar0olUp1qpg05bS+qx1ygasyf/5w+6j2zflTjV1oV'
        b'GuHzTZyF/UBpV5bedvEvstewK3LPFl9fC0ppdRHrMnvZDS7UrRDV88cmPOgDr02iTkWWlbj6qMUkfP/Ye0Xl44U0etPAFj6EDLx7WqUomXo+rl'
        b'8CpqfX3l3FKiDC42LqVahfnb2/SIZlKq19qz8YDSJ0nfpQzOLJTmX8QJHH4ssm8ML6r2oNbBg3zp8uaAZp+30uiD+pMnZJ+Xp7Bs8GNLkX5d+T'
        b'3P2ni/0EyD1PU7ICodqfmwXvvE0ZL8C4dvY1+4kDCJ6gRk49MslFtGy+oHsiufPIl2CkfHMuvX7PCaij9z1m9ZmYxt9XaF2nClJL1X+fxdPmFj'
        b'25fsO8l/nrrZe1lb7P5w/XhCrEVpud5IFJNytDT9ZmgNZu+hNeuHGtVF3J1h+o1ojpYBz/QDYRpfYhNIYo7FJh/EJh/FJh/FJp/EJodikw9ikw'
        b'9ik89ik49ik89ik49ikw9ikw9i0y1WdJpKdDJKdDJKcDIKPhnlcDJKfDJKfDJKeDJKcDJKdDJKeDLK4WSUw8moS28ABVUPeqMe9UY96I160hv1'
        b'qDfqUW/Uk96oJ71Rz3qjnvVGPeuNetYb7o33Mf1ofQiYpiyWjV7KBFepfy77Zrbnnmq2f7mNRgVc5xt41mksyncaHWi6hWWX6EadSc7d+pnjdS'
        b'hTw/UrS7NIq9LnfqGyhJlro53WI5pHMZqsjtr2kboyrMhJY75Lmm7soiyLpNr3y4xf8lm4J36c6+4MC4k5fP1ufMPLsZPfeFT4Fsq2Kdb/qPvr'
        b'K9tm4unS9HlhD4ke7GH5U+jxFsO401NPlGi/zpgjGsVf8X6h8Sai5WjXjLWjiMbcF2M7CnBtGF9kL8mun/sddTvlPoYpxscde0TzgFfNZhRQ+/'
        b'lZX1pEjKxi48i0t46JOT6Z0wVUwOrpEiraptMllNx61szbi5h8ElrOc4JLe0y9YnxVBScjKhm1BNQcCRRK1/uCDULpel10smh5aqXloYwSkS3k'
        b'i9JMCbfWdibSctQiMl1vA9+VTm9Dp7eh49tQ+DZ0fhs6v82KuiLNQvkgtymfBDflg+SmfBDdlA+y+4oHQyFEHB584sPJJz4cfeLD2b9C0YEyoX'
        b'KQw1ROgpjKSRKTmxpU8mTj0aeD73ZGbmL8tKeJSW5lBETXqGVOMUL2Z7pOLWIdImpfVHDtKb6aNED/+zFjS4AeYsZGpxf6nx0zttxz/p1MXXrJ'
        b'pKaXTGo6ZlIvasy0Dzq90MOYbhzIv9HphX67Pz2jyo/7Azq90L/vTy+ZcnrJlFOUKQebKosiZt4Dqbq7RKb+nJOfaG4W36HzFlVkkzIlM4GApI'
        b'ggrjyAz2HxXHHHaYznabdwbiNO8+kDeShXlp4q7QFi9dgyD9EJvN1RjUARATmV/Q3coeBSR9ldp7RMZO6UuRIge2CijlZ4W5KphNpb3ymqUKfY'
        b'HbMRCNQpUxtRGSDI5x+j0PYqFnZl+RI898CifgoRkSmDO1ZXXG0UsBb9GEkNPhBQNBc6yUrzvhYLEI1RmX7W8h12/RL3oI6bK0bXh6ApnA5Crv'
        b'IhahXXuwcxV/Hvek0oMiqs6X2iF/RPUcStpo6DommmPSToEafsh2WLicqWEM08g7Ao9ZkATY2lKV8Wh0ZnTeiGwmexe0cHa58akykJRWfNKC69'
        b'ogCl8LkwbREIt8dKrZX2yKlyIxe0Pg8EzbltV0/zyhcrtyPwHdEkcST2kFvVcJNsGtpjhGoqCWdLpy0Kqhu1ziZbjXAoc1InHoBosbSS0qSnVP'
        b'Fg5leVDyYnbidaLKKxbJB9Pb5Z9d379uq2VetgsBjbquLm5E/X8jvc2AuN/ZQWP96D6+hb9E4Pt5BmRyHHL41f9ue3KX6y57hHv34ijySmYUtz'
        b'jxQmi3uO6qt/BviMXSIVWkFUk7I1jS2K7RHIkdED7WDPPLatZzHDqu+wBdMtZpiFI2XuJHM0k3zT5yo8XthLdf+InuHCrz7SKHPicKHISS5i+U'
        b'4cL/zKVMrYdtEKF+bcatni1h4ubNQqigaWtdi889rCeTlTL7st3XxXEE0qfQtsKQcK60nZ4oC2LUaS1wCxMmXAKK0C731F9OaYbRNUbb2+CGcQ'
        b'h/XAnnz6gm5aXKW7N1YeEThh6CyFYQBu9JSZtkiZCtomjxoTx9/kFOXBzzfw8JvcqFFCETZTPbW7E1u36Juclr5LrBV/62oj0RZJGhrGl01PIB'
        b'YmL1FbWkF+ECcTE6GJuQKib/oaYsfsfvoKlInYrWPCQNlXKbmgBxZ1BkU/8fMlLKxl7mXaSbpOjQR15p0mqxypDuKOI1uicHJOfb+QzbLY9rXH'
        b'tHpKJW0BCjcrm2jERAxCR6pjZZFMBIJDWe0i0ZibuX0FnXLPFMSc9CtV5hkFhyj1nCmKDolLX9uEVLN36kwdR4c0pdH2w7aiOFPYsCmZFcWRk1'
        b'gK4SAOi8LeU+iuI1ce5BkwceMrNcIhEdlUgx4f+ewzp+9i/9+KA6QXlzm9uMzpxWWmF5eZXlxmenGZ04vLnF5c5nQss0pHlzwu47rRD2VW+P70'
        b'ErKgY8iCji4/oNMLPQwpoDI9einTo5cyPXop06OXMj06lunRS3E/vRT307G4n16Kx+mleJyOxeMEigSjMjoC5zek4zieeG+1ARG5Culq0Sg471'
        b'S1ctrsPBoIP7C5eFnszo6K6Yqo18QTh19KG23UBO6qJuAQE9iMro8QrgVgxI8SYc5bbEbzk2roVLROS0UVcWoqDsCI3pF70h4n8SLDzCUHtXSi'
        b'7evcC9qEMWLffujlj7iLOJ3TdOtP9OEqnmuFB+KIZ8iH0AYMElkig4YYLAm8oLJmioHLtHGN1JpJc4pNtn/BLJwRS0dYA75g1kydWGy7HyY0r+'
        b'VicZj25WT1u3trnRPabu419TnLHpnLyiShsTt4D6LyiMUq9Q1QbeMsUjdTr1fznG47KpvnJFre7bLHLW3fqKmHlsrqOrQmb9n2kB9buKjLqWIQ'
        b'tVQTS3ZjL7SX4KmNPEea245bBY/iSZcJKh6rfMQ5BggxqV2mtlPbrSc7iGJ5DhCasOCbHGEtvZgw+iYXFY8hlEfsTU4MAx/Wix6rOO+996DoUX'
        b'xVERmbteap4cq5z7kzzTLDXZzj2neiW3mZB2CpnUhZq8aVgorHmQlENP1IagKrwAvtSCa9dPMhyI6keGTtM3q3KLrlZKmlbo4e2YEUsZkRY/U8'
        b'qhhr/LylncbJtW8pMTuLGs8yH+ijgIr8HPahQdt9j9o5FKnQ3Nu+r1H5ImJ/uMh8XLgEFe3lt9lL+tqKdt42lJ3DKY5cLyAya+cwy4dA8Sfyky'
        b'iHJg/aP4SeRDnhqfWES1Jn9Zt+eFcefM3ygXbf2KOvTby1Slto00S8rAMWX5r0YjnDHRAt8CGvkLYSUONaoZLyvhSLdIve6zUIwX6JNy7eGKIa'
        b'00YT/dz3clTli5AKutC8aqZHDdlHNFaTBw0Sq1/agRDzzLg8lErHhativpQtEZ3tpGnMSLw8QJyLuEdQsx02TRQMQovV42bsY0ZUDxj2fjsgF9'
        b'Hk0eRceA9l67mjNBnUB+upG93D1feNZWcuD81LgcfZ5hGReqsSvYiWtiI5PQXtf+OPON2E8gV27tT4q7yt6FJ/82nDZTtyX5qVS3tgWk0Di5ji'
        b'KmMSp7swCspzKqLCRt+D1hpjnr3lsQfQuyal5DS5NbaH5UuXozPv4tRC8iw3TFsZpEfktc43bbFuD8h3zbftZbyuvEoBJGNIH71PXFac5Wx/ho'
        b'M/Sopr2qPSq554iO01E4rwW4hZ9PPnSVokK3KbY8XgHnedWpNRy9zeQE+RpSFu9i7b+aExi1b87OswlcWiPkcCn9QsSBLjkzP4cKa5SqVKZd9g'
        b'rrlYllgeGoj9FMnNRCCiIu98CeHyKCrmdYrk+HEfaEXCHRGX/ZaHXhvews+iZCo9OadHSJQoIf6Y2iIhwWplEyFi1PHYC6arGd8igyeozlYRWy'
        b'gVhjXgVURh3cKJlpDJ1NS9mvstp6+ldyZcDU5F7Y88cU5GbP1ZRg9SMkPdBIIpGVWKvJVAlqsYv+SRQQm4WXuyS0GhudUAqqgYE9eHf1HTGrQE'
        b'UmB2doTj4iYjqvlgQzPugEdm89VWcwNcsFOUhUMEqVnjw4MT7dkpPUO55t7H3HhkJ2hQWfnKx4XVEiYir/LOJVdESXQ4gdt6S4dv2Tvj/QDVXM'
        b'YARONPbYX3zgA7P2qBV26AtW77pToGSvrpKco9K+NRhk44Lq+BSv6b73gaCZSrq1/EXdzmhuv65SKqIGM2rfil3Ytf6sopDGRteX7OWiY2f/hK'
        b'z9VbQuUnNyfGcl/KrW7JOdlu3cr2ylbFL1tmPJyFVcBftKmkU1C/X8VeXoWf9+epnk2NxqNOo7onJFzOYJWmVcTC/NmB63fvb6AOrLJq50F0s6'
        b'j1Pbdq56FlcVz2L2PnQe5ZxR4G7+c6RYQjKrmoS62MzKntjRN5JbprbeAt3Tjr4jIweq6eC7Vr53ZbVyty8kft2+vooRA59uyNqXYeROGssoC6'
        b'dVk0jZL8oTv4lpI1q6zmiVKycp55EuyxkFPbuHTCPRYm1RoxzsmKSiExDkCK2I0p0oQ1aH5gle+rVqqCpKxK8DYJt1uIhU1j4HYLbX6ZjHoxvH'
        b'klE01G9x0u+1fm70m1XKMG5+6Ho/kBGCvT9mHFND8CRbQUI+bpERD5XMfcW1T0CHS1yNA3sTMgp6o4Xx9XVlcYdead6cusEm+I9hYd3/9TE83b'
        b'iwzbw3u0q62dP6g/ZFRbMTkRTnukty2nZJaMvoRtfi0u2GIr3RuJ9Jb8eAHLyqvv0cAJtcS8WrGpwwR7cgs4g8BTX9lSrnfL6Cc1rza8fMiOW2'
        b'O0NGzChxYvC5LPmIP2GPE3tJcBtsd8ddHQhSfuj/nS8PMK+9x7coa9DLXx+JTdt3ifvWZU85A9Np97A9y1na76oaNX8aiXyMCBqhTMhRDJyVwQ'
        b'1ZSgbCwvKbu/jIt7cZnH6HtpRHY7sU7uz1fVvZ5JRDK4p0Up+qR7qGYRp7WO1bl5ld33e706PW87c+32Pp8Oc7e9Lg5JS8/c9mplEp7lrUXIcy'
        b'g5DdCP5AkmmsBI8foM7UiqD5/SyzPUbriX8n+UZ5AI47Yr1bH2MWkmKKOSEC2wmioE95KQ5r0kdfJeoOLSutCjdWMRrQWuLhf++UQzUjUZhkpU'
        b'zIgvVSvkAJHcwiMCL+oCW/y8rf5jLD9YeJAR211iq9JOTwNhrE0sVqqIZbQkDygVT8J82HrDdjGp9Zv23rMlsuWhoI1Mt7HIDq3j3h/oMVwxdV'
        b'pOYD22l3PKtdzCCMN2ctW+6o7qdGQnlzoGatrS1JbI5a3I2wt1NKe3J6BWB5qIo1VLd6/GYWuk6Y+k32o96+qhtBl0nonWKcAUWq1nmmH6FMgf'
        b'fWeiczWuj640t5zE+cmo4MjKrcRnyuBS3a1dc2xPe3X6Xi1XEubOcN2q5To5P+m3aftUjvgA3u9cxjXLt2h7hZNtU67NI3Tldl2zsqg+Ju2rtH'
        b'yfJoMaeqKl/DTmANfjbYvy/4Btvk3lNDK6se5S0ayFJmCq2Rcl9X2rXk2Cucjp2FyTq0kwiYk9dov3u0uwZ+35DNoENag+e9QmWJqseMAGREsP'
        b'lvRM8V0Z6SaLrgSqz9yt0Uw37iMc5jbonRE3pvlpzAkuKhuz6AYUcJGssE0lIqh686z0aG00xEaTpmKMabgVkc0mEAeAKvhEK67YrgP1WFbTbh'
        b'NQa+cmwWDUpKnbVPdhnaAOzyxg2cEgM+mJaa1LSBXx3mTpzB2+hwUW5ZuVrVx0VfDJFh00URWe6fJaSkFER+QR46HD6j5TVUWbTh5pQc/Ait/B'
        b'exPEd4OnfJNcZtTgKRqggW4VT8KqlCtbCIxWHlbE8sr+3a80ATnF6Ac7xTOxmlX4uetFsKht81KLzx1Cyx7lWkGZDa1srJjPSwI8XsQ3X261FU'
        b'Rt5r1kkP32hGzjRBW05OoGFEegPdOxno/NWr6QENd1+6l5lcAWMhGpTnYHi7HNl+tIbbtydX+U1kqauJBTVMFqD94LOXs3xIygG1fcrBXyR924'
        b'Wjxd0X2VdUUb22HzsFn0Vcz9eQ+/0ZV2FBXKvaNrLfOY9U1BzaolHrXaew9w0Eo8igqeV5jm+p3XQQGZV/KsY2tZ/oHr0SNYqjr/4InKozHSYN'
        b'AJbcZi0+52+NRh2SZYuU4r+9gmVxBWo5V+rH3UTJCsO02MHxCQp5WE1N7lWibupZ5p0OaMrQrfXNsqj77fd3VTy0Yh8EarnVpdmqeYW5k3FoN1'
        b'y4oSL1tOdulW6O2pN7Eu5TXBPuQrfSA/oOV6vJRrgsu1zSQikFCls5WOyI4AGSjyJJxWgs+5vanuJlE+tYIXtc2kBYWJ9jfN1ki9DMznhWbTMX'
        b'ns6rnU6Y2CBfhJ5Dk48aJaBSVJnobrqa4w1EZ1JI45n1GaqwVeK93as9ilLKu/tseVnx3wYi7XHXrAc009p5JyB63zJnayOBsM9me5Kh7k4lTA'
        b'5V7zIP4EaJIiTze5WdfgsrMjPFBOuyXqKSftdMszo75+2zKV+gqjbmTNyKR8tRTdeWI6TivyC4ATMG+glgrXpBhW4nduJ9LTTl9Z0x0M8A1s04'
        b'ibeA/eXUQ1lBqNVNA3YIdZmpW3UMoCMCh6cPYaL0+0sJh2qEnCEy2V2CVTftDsgGgCEpxXT7bInmnPOjBPtYi4m23binXpIpFLW9KEPNtCsoWf'
        b'iSTyZIuoxgnQHzzbooUBCTAnm3idaReSnmeZxCNvQtvTLHKIS+6Ib7oJRACULT9PnmTRA14zunKlHxvso/ZMSy5dE4mI6kVCvPqsa9ogJ4YWCd'
        b'UIckJTqXPnvCcVvtRCmBNhWcxlmahxC25tMkB8TZDLo7ZEgJjN94Khi2rmhyYzGry1xfREnyDsDs8xEC2vpX0SqmmTunpr7+9j312l4QS0bkYA'
        b'0YTPszOROe8ixXMM2iPbQc6PrkRDVZQ7SNY4SfXalnKneEE9a7o0QAshDb+iWsZ+lbOJeNgze+TR9K8sqnXPNZJH07URsu7lRNTXlxWxJRIP4Z'
        b'h4TdvkVYx047QH1EXIipXd4MV6qJM27aInG4TeWL1qT6KegypCrSF+mE2gQcwOn2rSfS6AwOeNp2VR2g7mQB5XJzFLy179ekXWWatG99va951a'
        b'nAOEvweRRamIIN5VlUeRtfJ3T7KRB5GzyLCtdtZDyBotIYB9RSuIrGbcs1p3xZDlQbl38MTldo6WGnoZdzxFUgDtsILIVV1PsCU8kPw1Cj3k7j'
        b'fZ682K3flTJXkkecrRq+ChbswVOUEZccIkcs/UGD1Tv93MSdTg9mGvkOlk7ttjPWQqFzIAdfKgaa7igaNd6nFTjdTyHJCsvq0ilWy1nXRFT4t4'
        b'dXuf4gqfatYtgWwfrRiqgou0LSdFHkW1Vk8gieZSmmVU5HesMOoQF7YW9FLsBRwrSf14KTtfRZRIZkT1ENVM/DQQclrfodBzp+cVG9T8ws6K7M'
        b'HBqY4builbRyzvlfw5XV+A78VbF9HLBm4lTxdJi4gKrQrH502N9eWOiHLRDBu0dMDYvFpWRJgmcKVbK53bXrae1skooyd0W3ZjbuRdkWaPeGnt'
        b'Vmv7Uc4r7jUMletZKOyRLzkbt27ai1TcUM6zAhCRFfeq34VM9UE1X3ILoeTVhUDDeknQbYflWz15+Fm6fAW+ehsbSl2mS/Qk4TBiktVzivOzq/'
        b'3soS+N56YtcJ3zqoblguBzssd2FPWCQOtbzquaT3wGtKy8tmgTI3QzuPOqLBdV1vbO9LzCO7qftgLDvKI7VJYgftx2rszllkfLK7DDNec9Q5vz'
        b'lQpkHhmsyPs55L4ATMdjFqOzeG3bAVh1w1k2xQCbjb9lKdf9uR64mK2UVOBzDUG5Ut6CydlDF7IR5fgwutRRdGraMqrZIxe1M3Az8wpcjN626H'
        b'b2sEVmMQjAhlqeuOyIC3TgSVZrXBsGC2iMcF9ca92cybcHuy9OpA2ViOjFB0XMavhcC+PwClJ+HszLHdf2p4rWxFaCUNszkZWXNy4Kf8zdxMl1'
        b'uR6E11Svly17w392r1NrKQAOZHavs2nj2fN41NV3Ids0E7itvauZGgktyYIPZSI8obycTk0VzL1haPlSnFfl9JOor6MRvy0ykd2XEgkv9gJY1P'
        b'KmxOrKDexV96a0Dcfk+A+EZ3ZHSiR88be5cWL5UoNq3hWauwakVuLeStMvl7+nrXA2u2dQDGd2p9lK+yrT+UlyZ/cKtGPkUfeTl0ugvaBzF6LL'
        b'0O0s32OH+XJbt5QO+3Pc2hWrZHKtkEzmbOxOTHZbN6f6WT5vFDfdRMeVvfo7u+FGChIGzITLchPWjWfhTZ5Lx1Wquw3BbpzInh6tApB8N09K6g'
        b'kk+jit5PpASXteSaf0qaQuglk1pfede+y65KdB5ftdQrgOw7f8bdjOdM0mDeA6vun0Qv9TYTvTGl/1m7Cd6WV+VXqZX4VhL59IHCem0RHr9Jse'
        b'YGDgUWSATi/0AFZzx/AI6PRCh6OYdgwSeoFNpRg29f8fsPf/YMCesuuL/xWSwAYvHw6N0emF/idLAsMk/r1Bq+kFkzi9YBJjeF16kTP0ImfoIG'
        b'foBX6YXuCH6d/HOTp/fvpdLKr0At+cXuCbY6woetlf9LK/6LC/NsSeEGsp0mN01GPbHnnZv+ll/6bD/RHWFaDTCz3AWkJYV/QCz01HeG56wTKj'
        b'FywzesEyoxcsM3rBMqMXLDN6wTKjFywzOmKZoadHep7A+Qrpt/tTyP+QTi90KP80qF8ZAlEpiANADF4wVCRuTu8QhkpB92aaDFHAv+b47BX8wK'
        b'DKLdGECOClJ+ZgmiNdyIlPBCqtNiKMP2V5XgTtZK6vNizStg5aIBM8Uw+xv9tCMK4b9ndvjRsC/DIoBb4hrafPKY5yw0IIDEyT0pp/byNCoaI5'
        b'Ep4O6T3ympncgZas2lKxSNBQSi+Hq4qdubPIcTjm6hq4ITtZLpqodogzZejPeSIgqQWO3ju6rnp6LyHAeY+WKrAr3MLdy/r2/OkK6msCdGIUKg'
        b'W2agWM1fROT11rQfhs1v+cM2219WlFgmYpCQEUWZhOcZoA+o+l9WarqFDHzqKiq1eQYbOzmFObDpJ/H8xphZhTO9IxEpV4/jWVLfdmJ7Jk3R1P'
        b'KCLHgE8pM7qlRaSYLqFxu6c3NCVFlgdgU7bl0pBdsI8XvaCiqZcN4sg8it5p7DBcdiRHHxV07XkNtJxzYc4En8qKVDXPOrfZqc6bPH3AzeORVn'
        b'2ZChWMxWWYS9YnBVZkZ7LP1tZxfpJ932mHSUFki9ulUp5da7RC9HUHXF7poDy16RUt2KpURbwUMCjWQU9Wzdsd56pbV6NI2Iru6VW8U47eQFyY'
        b'PhNPobwoAqZSlPu6J5T9bA7Zf3ucjVbIcIgy3KHQ1lSAroJtx8/XXptcS8kQmkq+yZwTQ1OxcIHaDoTk/euUBiOMIC3A0DT9Vkdr2FQaIqU9i6'
        b'mHb/RJDaD8O067yBYUkPfurCTanBpDYCoNItMOEP4N9ptGSYSRqb6yMKVtpacLmYpzL63Dca8Of1BK28OeXtCjKIEMByFoEkB2wJpI+aQ6crnW'
        b'U0J4Mm1D0PlUrQUIVaI1RM2jWxsWgg1VRHhj2VG8ZgbYK1e1uGIgMQSpEn3cfw7aD0SVGFu2o8EdLUGmIN77OAuPj+fSCQ2ZcHCQUksD50QPYJ'
        b'PjmTbcfs8jKu49MRiuoczpvfRZGI7CJcWPYUAzfDNe6BkPms95remBx+GDcCt9lDN8w1Nl4s5PdCdtW2HeLQUffKtF/hPPiqCiAXYAW0WGPl6f'
        b'C3BU8pJ4IlwqkWwzhbhULGqHKJp2O3j1nwNwKm2hSiAgv1DeRi9gFIanc0R9og9mx6ipbUXbldZhXvNSOPfl6AnSpubM2+zi7BNpxQwijE8lx3'
        b'ZmsFI9O1brtn89SzX224ygH2CqUVfS6XGNSZfMEyzR2pseOdwfQCrd3xVAeemZKXPUR7JkJVFyagDEKhuQWq4AZ6hYwbLJ6p+8ng8h1r6OuaM3'
        b'+TBY7335afU1BKo8RCk0gOSjrldhfsILGPyU+Bx9EgeziHU0QH48Sc9DU8u4gqke2Zq1R5rb9BHvtMxrzA8YBiI/jQLho6pDNujoAERek7IVJy'
        b'sYTpwV/6iD5w5PnxaGU0/m6mms3DHyFKcLLeOTq6ttRATdnBh2auoxRYv1s8GKjAg+iZ4O7UlvAIHLCzBSgXBgekS6vOMktKDujRhcAA6WFvtM'
        b'7a1ByzG3VLUkuq1lLLWPBWBWWdo6KQ7ojjJmx0V0fso75I/asCLE6sCoU2KQ99QJTobRXrO8QwGZ223YfACrykpgh5eufZybNUZaB62AFsc1Fk'
        b'bnSKc2ezBHuvZHafTHXJhOANXOsadK6qMhWC0b3K3mAzOeIE1ao88bipS7QIqhg66zWjotV68756wY10r0EJaUmalau8r7ZBxzf7KsJm8ap646'
        b'6jZKbvszDYZKpDbAdPIG5J4SoRHbqwcUtXcsCKqWZBNA/CofI699PQD7algIKuWUO4agUrOip8TbTCKv41LYw7qzyGuoNWdPTzQxdpAFOVlgKL'
        b'Z+aIWqHwjDxwXh4CdekM8GogXu9fk51nCgrB3jFIz7zlY5hGYV+XggefsCMaOsElycawxU5dqiUYF39oZMr36+vYuNj506MK/jwd9aK/ZwcxcM'
        b'leFTJsYoVDoHRc5BmxiGSlEhEUT26hfRuOegDtCfyFVMzY0wHJU40LOh+ecWCsg1QxwrR+hRyNf9k1o/QckdxDXaBROfFxbLA8jKsXLTgnR/Xq'
        b'rKdH6q9x84Kt1DYL7jahQhFh3b9hlSfgoadVAiv8qbdOpRJjisvdZVTZqfg6Jkt+fJO2mueu9rU33MaBcRKRsVwD6Zn6R4UsGQKE4KGEQBENXg'
        b'sg8BWDhUWiwL4qgOQ/Ul6ryBUqEFRCWuTBsAEMmnA/t8gI8T4J0zWRtjNvzk1TYjf7nDEfaGN1F1KmSdGIWqi48N3HvvmRHXv06A6mQu9uh7x8'
        b'DCn1Ik9IYwsVQAyFkEjUfeLaN8qTtnHGtC7AfaQMyyu5SVC7hsLqhZ3t/BKxEHjAx5QZzqFCKAW+U2YgKwd56SVtupbm9hKFRFVOfz+47l4Wpv'
        b'U+IdmchGnXX4ldaUsDFXr0neYKhkB0/QQbZQqBTqPD8wb8Yy6ZVxA6zG4pGuUG8XaTBNq3IrmkmmH0nBsefOFd/Ahfr6EHeYKIPzkf/NO+CVB4'
        b'm6k+6gXrZ3VXl3CDz1pXZqhDulynuOiZCl3IpPrQBV4z1DBl1IT/gxM+JHyw80igU6VbQjkToEnfrS5kCAMObh2dQb2C+eOBm0jwYbyz4RS6zu'
        b'AFGa6FNjaEdrckyHXnY0rgtyityReKBKadHkrCMTw8lwer56f4IjOeTUVMxSxpBTOhOPGQNO1cx7ks4Bp9TdybyTDM9H0zdgKJ4P3KUPYf0DM6'
        b'WxiwH46Ba09vHMnaYsyYXzjt3lGzMncMNiU+NT5h0pbI2zSH0HYfUeKTE3Z6/7BzBzYSYwlXChTPHQEwme6M2lOlpmBihTIgZAO/sqse336Xw/'
        b'CFOKJJb6lg9epXDFIl0dIj2Rz58oCYG6pGtkbFoJ+CeOlHV/pr4bpQtkSpts80RzCq2jWyHMOsCu0qBx1zGGA67JEqpifxc45NA8F0Vz7wXCZm'
        b'kXYdFIKsJXSu6k9ZwSeN8rvzWWV/SAe7Jihd7Lnl1eOFOaO4Q0A0KadSs6/gaZ6lqz3jHElAKaaBEEQn1y8G2FvZ8Ivspk6KijIjyuhZ+h4YUM'
        b'EaWSW5x1EOQ0O0xA5jwYQ05pRHi0WqO5kepINwCrtnCn1EYmUOpwDY7UcUN7Ry1dVuh8wqx+Yk8pstq8T0b7BJ8SK62m58gdz7zKrnVP7AFoZc'
        b'HKooDBAK3JQ3KWaUJwTcny4AtBpmywU3JYvlEvnxBS2bqHn52inwBUmmqavGcjPfUqhl7NAMZ/AVCJKTsHgP6yNrwqxtXEyFYa1NfUPhwK6rkf'
        b'kdsjQ7JNvlUPcXAARGW2W4Fbw1oKLsStz6Swp1+ZqfXRo5miOvm3PIfL5zX5rW9OxgKi+hqtFYQ/t5KMTWFKnoUMK8OowGsMYaoM3aIF6E1LN2'
        b'uqD4059RDgYwzHBxAV64BngL+7oKi0gZVQ4/LVtkicQdTpgqTSJrIBEZosUZK57IPp6GpaFO1KA966+fy5UhiS1RNS45XBK2s8WCyqOSmApNJi'
        b'rXKlMz6wqDIZmFyERdX07OQIi0ps93Qfm/tZhd54oEuvcbN1ZgAeutCoSBspC0BFMuX6nRt5En3WeGGImESO8zoc4uAJVmWAVBfMXd3hqDSVkc'
        b'uuVnlBUIhjsONPf8NRjdoiOKrv5uUHblSxTmswi2mhUSkwGgoWLUAqnVzADVKteCSNAbHAXKm22lqG6FrToy6gfG+BUulggDkS4LHHjZL2WQEm'
        b's4PAiR7oCMVJN41On392qi1YKh2/RYUCVCrxlkauCL/Jy/906MyOPbKAqbRTrXVE1XqQPHsdEPopeeZcdQiHsFSKUlHA2GUHpRK7nwbAcbKAu9'
        b'oWCBzKTpforZYQ5pQerjTWFIrnbZvXibbU0EO7zw7kid/XcGluYDefmFTiePd9DgFdw1C00x70Ei9YKm3CnPvcuguWSpuU0xMLy5MvCmjiwwAf'
        b'NKvsoFRA2maBUlmkr3UgG1cKhlIWTbAjh15JmJRyQ1BRXhk6uOwD3i94qsy1LQTbDffJdgYpcmZCSzPkjdbnNjluoVSJzZt4D8csnCo92w3MUq'
        b'BrJEjJaxT4E1XrqhNtCd3aR+WI1Hm0oC6wKtl1OmYe41FdofpS95Ny5WSyTtidMwSsUsu17OBxnn3IOjwAVXBekzCIZxrAHLuSEKSR6zoxbJVo'
        b'7MIMwLIcs0osWwYN+BdqlSIgTCTZVh5CjI3BoH15AVeRDlyo4L0dYEE+xDaKakFXKSxu7Yxeeg3HEBmz218rHaGBNDSAdeFXGcJ/8NYL7G/udY'
        b'8rLzGLdgdvoq99p+fglMcLxUrBKgeox7hgrORwALDGFYpnBTDZKm9XLL4q4tqEkE7aPyAmcnoia3kkXsP0ACF2jYNQMQLqDi74Kq1L7ggpyopY'
        b'0kJ6BeBVqpy2IseFXSX6sALLe8XjdZ4Y7UwwTAg19ikArsoaySkBcFUpY6VrHyBdFpHX6pXKGLhKNlKlHah6BZ/lmZy3Gh+6ws/inwzQgL2Qqy'
        b'ZrFWOBZKvp7LXuICMLvIpmShygV31V2aazQNwr/XBiM4y9itsj0VqoDwoKFngV6TyguevKsWDH9HUAiJe5EKIrHUf8+VTLpU5tWAAQX/r1FOtJ'
        b'B8kF6FUqLBINwCjvr7dyUArgq4SPzxqpBV6lelLxeyAClVUqa2QJQz2ZXc6tEIKgMn+4lDYj8CrF/wV1TQu+SswV+jnqN9yqXNfE1+cjvQ9FLV'
        b'EKgKtEXK/RWAi36qsIg9NE2FNr3MrYZhTPa87wwmWmHbTqq89retqG2uTlNiJ/WoZ0O7jEymSAFpXdwx97mf9CrxJjU34diFocIbGC8MwCsFI8'
        b'+MwAiMrQjOsK3dQdwErsn73XYSFYiU2t8W+EfeW9QCI2N0i6hWE1U9bKZMQo/QiK+cFbRPgCsZpceTzHKF8QVsKimSMIK83e1L5Vh6/YmTxxDc'
        b'7crtVIRqsdyMYFYqUS7JEMvACsuKlzAp5pCGGJ9llmC8Eqy814q8pZGFYaUch7OdwCsSpZy8afJ2tBWDWFMdmxumwQi0jpsTUMXQBWsj0byKDn'
        b'b3Bymlu92IKvkp1U9uLdBV5FqWaED+ZhoKYsnQF2leyhljpExRqmKdMeNr7Qq8Q/KxsQkUeCugKVDADkZbuziRHSJ4auEj+EaJuPuZCrsvj7ZQ'
        b'bAVVbC1HoEXFVq3jIK+Rp5q/C+IW6VWIFpEGHcqi/dZWCw3QKuMrwsfojKfAU30iw9gRt7Y4z4dBDyyrzUXvM2dmQBVzVFUdviUgu2SjNYYHbN'
        b'Qq3Sapq6H5lVQDrlXQeEy3J3Pe3j4RZolTjrbavdXqBVahvuI2EuyCqtwCyI6BK/5C09uiCrFJg27R5HvmoBFVAJtHa486nbgXoAWTUmu/l4e1'
        b'H3PbtOuKroqX4s8uiY6oHk2TcDeyFW9VbaY67SQqsi0kLK5zl01ynXUQg8cHlO4r4kDrCqbMBkAwJ7YVW1KcutCOnKv1trKQWAVdpSNzrCpPLJ'
        b'WgMhBLpLMEVgRYBV4vo2YMouyCod/o7QDpdPIA5VA3Bh16S4R9HtB3DV0Em3rWPcqqaJ3a3IecFWKYh8nlvY5kKt0g6wzRFZsFUaJBh7VdmCrs'
        b'qcrmI7hF1VtG2ONva7/aZuRoaXOlrWXHmBumNX9aJVAiXCrsoilUbdzdwFXlUV/auCriG6BhAMUMF/QVg1PQV7iGBhWLGqje20H5E+rHdfgT5K'
        b'/R2gj/QC9JFegD7SC9AHvQB90AvQB70AfaQXoI/0AvSRDvcnuH46AnEA+hHoI70AfaQXoA8EJEIvQCX0AlRCIX/oCPQR0OmFDu9PcP/QEegjoI'
        b'P7U8AfOgJ9BPQjUEl6ASpJL0Al6QBUQuH9Ce6fgL7dn16AXOgFyIXg98VAJukFCCW9AKHs96cjEAqg0wsdAq1QsH4Kv29Ix0BTXUyqShBphTjt'
        b'4TbDWcktlcwBykrihYRaN5AVca0ZPax6Q/fWLGw4K+Lk561V3WFW8i3Y8Y2x8sVFBx9PjLIy0SiAhbKSdrRxL3xTzz4jtJfVUK4YGYDIazGlBC'
        b'Ar2uKYCWOsaJYFrtTSaZ3HJAyxktOE0CwOt7yGGN2QPrwCc5Y9uO2Rp9Iz/ODeuyGWbN8/uFUHi1c3ASSL9TDV+UhfrljT5D3ifcWZGM3ySt9e'
        b'KiHUGc+RDNq2ipqn8mYDfZyVKKvPAeLpMk15T5FekxM/0uY/QCqy9jLQnmSvP9P85n4/HxDlA5of4CzV57c95vEIwUrH2968IiQ7NM9pwIs2fB'
        b'YD5R17hr0EiPMOPVMMVjlR2p9WbPp2B9BDxeFub4gQi8IGiIxgh4pNf1IAnB2oxATZGqP1ROBQ03mPmDgMjbfNlDv+DOnEHZDe/OUTkTUosWN1'
        b'KNNnA2mTX6vooe2tE44/I54/uGr6Gf9exAfqTJkJgbVoF055jmH1qlwuhPqGvfZR/IpeAIaNT93NBUDRaHU4YUwY6y8bY4CP1P2VCoL98eFTOs'
        b'2IMNCMwliBsdp0iScqjEFmZluzmOsGMMNUQCh+hcO17A/dshgqxtzHz32PfU880DptCBFntLFWf+VsNMBKvfyhV7DxvUJIQXg4QJcZII9/JSI4'
        b'JwTPpNGUus9aJpNUIuuB3iGTVHZLBPbDNh4SDHcmk1by+UAXAi1xNQlsQZNWorBKA7A5VradG/oKZVWXJYBMTyaxNPiCCqRdaPU+9uoCk1p9tL'
        b'HX+bjUmjqcCIGauNwaCMaG3ThAkDBWWKIjxncsmeriC00KMBGlkgASfQe2PbKsMqrq9MgdvccKbx6VzXkZUm1uUV03pOZIO2r4ElPDK4/zjsrD'
        b'Y/WbAEie1OFABhdTrS/0MoDI4yHXzyyPd7DA6pY1sNUOW4mQeJSadsQiLz7hsY0juipkE+3xaBdRhakH6Dta0LujO1mEu9f9O1o2O+nskR0tqo'
        b'XyIK++AFF6DcBMLQsKbu4ltQvipcXD5tzSbB5jK5wQXpFXF5GNXwJUNmHPed+o7GnkBpGMTDiRCBJCN13iqaN38Cxy/5TLi+K4cs+ev+yGFF3D'
        b'am7XmCFlNiJYRiHXVgmtsWS3pvdpGiaYsg61gGKkeAPiBKOuDMOoatU3bWBAbhjcjKAf+KKmOJUbCE1b49DAhGV2eL5CNQFgHuunViivHXtHfb'
        b'lU9xTlgjLSafdzg7yhpfnuIwR+wIy+2khM4Ja8FrJB73jN/uCtO2kVVyue5QBv7R2eQ1wdAFbkhXC1PITrqqvWIn8EH+Vd+LLKDDhpPZ7Xx9lA'
        b'jEaXD8A7vlG+poqD2PFVN2CH6gcdZ6Ubi+INFnTVGmzLCeA7LUdOHCWwGD9vXNBGUUmkr/dkmE/qcJOlPFGMtDOvzp0jXttWH/2IfM3jbHkAVC'
        b'u2CsAyCoA/coYwqBFnkz865W5vq2H35WSXd96Wb37+rQhoEYYTMgQmm/alKtqQxeZAc0IkTTDMnhCUlUqffkv/rt/ZriG0F80oIt4sUwODEnHV'
        b'WtrRfYxNPFHhk0FCFUUx2nRUcctGxCMADTZYqK8hvsxWiGXAUEU85S0pvmChhJDBqHTHhvpSqIeZEaSU1ZGq3Kr7Uk3KEKe9rHcNFpg9d/CK1h'
        b'ikcxL3kT1ek0+GUAlo1oRWCN1zWF5vE+Zeiq+j2jqEdjLIo1KpIbQklTSUct5hqBwHgSdYieMgaNcpYTwoUetlB+nzfP7o+Qn7ulL546o1vH1b'
        b'nwmk4486RIKy2bWgq31V3he1XRgjQSngG9GmpVfVvXi3Ne8HYkHdFBASKR46KpmeCIDFJM7IO7xScXGTr6rc+7OamY5g85m0aavH7gaf5qaOvB'
        b'dDACyfVprqfoiKF2TX8bCeiseNRC5vNd7FfTAF0aT9xYrZxG3OjhDSivuneTvoPhWBFFh6TgipJScrdUjUcVcKAtc3ECu1i2veMcAdUEuB3Mpm'
        b'nTimFi+Fmp9wWgZtR/s1lt7tpW7xvrpAGEXY7B1cdQV4dLz8DsykAoUnz1knhtKSXcejgCfayNa5sJ3zBqUle7zuc4m9iUMOD4Og0oWklWEMq1'
        b'4tYaPveK+rgaOwBnkRrpW2hKU5NoNvdW/Ygd2CnheUFtM+nv3q3GCtMgd31dqZukdyvHBGLikM8bdM4nICIHzXsLfaBlio1RVo3QCDu67ZVjUh'
        b'3DOzZnQUKtoBbs8o0B66rXaITbeHb4hxbNWKNSV0kdt2lCH+GBveS11tsY9XtJ3T+hoV/7jSpIwIyLrv8WKx+na5aXeaFUXk2hGwWzFfQOTn/v'
        b'Hdpepen/ODZmmgZFoSXLdGobYSWQNAEDgsGaWymsA+Qb5sRxQPstzRv7zjaZ2GO8SXeZF9AlgrT2MpZPKOT2VSRKyLlPrEOGRqlwzeob3cLhGd'
        b'mBK6spn4JFDQvHqBtO1qPMWk9wGJybYXmXkPUKtls1q8AWho2Twg+dzVvU+rrQ5l4SYCEfPgeQHj6Nak+tyEMQgmzNHaCYxRXw0/crjas6DKS9'
        b'ZGKbnsOGE+GVNcLoSh5tg/jnz7uSvNKhGV2QDI0tXhI4x5Qgm073mFEPPOrJKs7l1CVAPw1FJ1wDWTHWKadHRhW9YXAARrJkBEQOYGbzvcNEsI'
        b'hM9slHSrM3NCuRA+dqT05tJD9lmBwH4lXw16c/uIbqfo3IQJmO4SRA/ic58aoFu2swSgtBY+36AdSc07QhkVOjqyW1Z7l7bHuSOjU8UB5lu2s4'
        b'uEeb9w1OsE4rNfAZNn4HhhuonIrZkxpJuVXCL8NfIu6za3eOhqJaOFhgNA3coCTrq/u7kxo0PUMod2IUUW7BjQzYIfpSCqNwJ0MK5lgbppmWVD'
        b'XHXwZ534HaC6fc0VKMg7qptGCgq6bjjwSgffeFW5FgLofIZsK4ZT22EHDQZ6plYR4JtO4aygMaOb1FBVAfaoiozZW9+3KPugYS9rv782W2ddT+'
        b'itPbG0XuwOdGfhk1W3fydML5IHoeDuwVv5NhDiz0TFKGnMnVkmKHTMMoJHNEmh01l3Z7Qvh0YhCRNDgDwN+7bts47lgFwVxg+UuOQqGdSrjIXp'
        b'a2OBeMOCu+IaC8SlbhB5ousaGO17QeQpOhtC+jO8Ac24Bxh52nBbN7PQgfLE/7rjjvzA5Kk2qBUh/RlCfvYqiDuK3IIPrDve07jah3OvAEHPo4'
        b'Y6kJk29MCFdi3eVALYdMV9dYDoPL7HjYuOAcRm/n9BDPc4Ki3wxA/jcVxWBIBZ8nptZndOxwMkT4Q2ZXCNA+hw5h1z0EyImelZsjDcftBm/4Hu'
        b'6EmLnurcAQkttiH8GAkhB6pE6Gmmvn8Fj2/k2gG7zPkQ5wtCGbpUSAymyQ+TCsNiB9v3UZnQuGaAX+npnHQ1fD1uyR7ueiZfhsmD0ZfNdQeEsy'
        b'0tzkfdTZUFOyiebO4M8ANpEdFt7chrGBR8+gt6UCzuAqDv/MyTnCXaoQ4t0DtrB080I6AOAFC1wAcVxxGDD+qwkv10rq5XMSwGgDo0MC0xjndE'
        b'NG95le9w71f7gR8sGlJC0Ip24D/xnX7QB7WZGEBkLPhBllUUBMhoul84zRVgE3bvlaety97bXEVhjQF2hbsMwrG2bwrzGhotnIX783wGxACdQ6'
        b'vDVVuiG3gJy97mNtFW8iq4FRW/YV+yNTIxg9nn0x0GkXM8AGgj97XLGgBQtGKkXsvcgTgtg8JigqMnWgqltbaJpukZ3NlAkGqucjj5ugkAQVpF'
        b'XE/7GxTry3Uc4/HEcdTz3lFR0MJxlCWODOAFfTiZ3LUMhBBpSeG0j4BaGI7mZrQCn1oNSyq1CnEa1/yK9pyIlhZOhJgrBCEavSbDbLIfz3ZhN3'
        b'41ha0lAKJocdbPG36iNsoWBbnoC7UxlzoTfAk92TwWUMwDe9GzFG0g9Evrxuvj2aK2IBt1osE2PuIbrnGIi1XgYkzkdQVjQnzz8634rz3Ca+xT'
        b'NMaI0BoNFyFDqukvLltYjbzWVVUNgAqndJVpeM3tT0KZvNiVVlz/ccfmIno+EvO0ql2HGI/4JYapCxD8pKvgVV10RNVjrkNhnsWWXvKqkr9voA'
        b'NX0asynMHRsqBiw9iLaRn7Go/vFABg6omfaIwhXc46qrD4xr9U7CbekSjLqmDoHIBfivLPO5qXF4Lq/JINUWBBX9rYRYj36CUOChKEEDXn2vWt'
        b'I8DGhVMx+uwIo5JMPM+tJXaBX3ZVFRiD0gYN9MkMrvS6ZO4B7KXu917hXduS+2XzsBfupW5QiGlqCCI60KhGqJe68ydRAHqpGShiAMbprdVtoJ'
        b'O/egnF6EGjEL0+9IvlRBRMtqxBT/7pHvvFTrg4iAVCk1rqwLCFdz65Mz8SKmZdhaK5DYh/6LWiYq8QxJW1AKCeugGAVovjT9cBRl6QV4sWnT4B'
        b'YUmXGS+yAAC86mGX3Y9Qlq8BhnLqakNIkWuignpAEOmzODdGpwBfNH9P6dio6j5N4LIsfFErQADYwXmF4AiUHl7worO2jLBHs+e2KsTMXOBtIm'
        b'SIAnDROXhXQ14+aXAnc8dgXZAzmjIFCK1miY8OBuKuKsosRiw9AXQWoOhYdaV5BxTV1F8hDgBFOY/dqvAiSrGZRoMQp3aSSyoDIpzqSRbftCHs'
        b'VLYJqzlnRPMGibwPHKG8zHEtB4Uopm2lccEILlrllEVBaOHF2txeuT5hylZNpZjkANkzrxi+QsxuMt+rKr+4awAYbMxiHJodwrxaaE5Mr5HBJj'
        b'FtPcoqMnwgmHqNT6aCyuhXOWG7ByA/wVp10lLaAtYLrNVybQiJ10sKFbsdmdHfZYXaJI6ASPWMZou9B4CtxNdk0yeEKXksZ/IOXOuoUC1zmwCS'
        b'1ZNIhQAyGq8+sQykzYXXygnBVyy8Vo1OQ3TZtQUbWq2VipUChIZXGWrVEEA9/MEy4b3gbQG1DpsKDxZrLrPspPbwfIlX25ioNfjFuKwEFE/0WT'
        b'xQVltDoNpedqhVCvOBH+llh1aJADevBc8b8sbJaw9FctAoAJzXQmU9twQ+tnVlaIkXYq5n2lJmSGRPwhJkrlUhiuuAwHe93o5XIT1tELhfOpCg'
        b'353ONYYxj1F3hPSyHFkFk4PYuKtskxrE1bUcZa1bWf+Ffdt0hDuAbDXQqlwLImXPnUx0T+30WemRj+/v5XZ9NtCzuvBuc+4NAM9axd2yc++Awl'
        b'Zwp0XLEJDWdKPCQsHnTW+fSxwg3dosi4fCWOV2mrXfWr/KVROzMIk2eFxeORdkpZbLf32UDdOquSu1dGRVl5Wqar3Dmy7+ZAi4vMrvFCUSUb2J'
        b'tTe45Uw3yv7lATCRPb9dy0gDPdeO3UyfebeL4k3g1V3n+7e2E9dL7xXiAHuDymwEkGf9aPVWkTmz6s50EAjofL4ghHU0NwcAwl8Xyn/e8YOZ4M'
        b'QTrzwTQz3DFRkenJr4jCB6LdmZS4aAx14/P6k9p0Z8V56tqTB5Bw0WOwikpS/M4DFQlm1hBueW6TmWaEEG13RhzAG84CJbfmvdv8CCNQOQADqy'
        b'w8OKr5grxCG2Edo99wGf6tDK5dmNQV59llNteQK4Z7NAZ63PanVaBWgaOED73SvQvsZsJYOv6cdMB9oWdG2xKbneWjduBG+QhgwoPl9C3EBIZY'
        b'smTxDm8CK0yassCSAwe2yYeojAzIohReBiH5C3J/0X+LJuL3QY2ncipe+iul0FnFfhbt2Bl30M4EOctNUFt4ob79jF2eqfc93H/qzqK7GMegd4'
        b'yo62DKpzL7Bla5gCa1kWdNpwP1f9le4tgCCxcJYJDl1aNViyte51XR8Qy/JIHghz2uopWhtbLoJWDRYr0jbaBKuAs3WAN70CMQVtAV6VjMSAsR'
        b'6HEdnU4GuqgyEeRmPwJlZcoXCsff+WyzZcM8yfF2YLyG/JZ1pFWBq9AXXdtKqwVLLvGNJmxmkLIqjsW8jVFqAsCaJeW77YJzp+7J/+E7ncKx0W'
        b'cDWP3NB0g4VcjaY9XrDVuoESXK7bc9qwAanVJuo15En1VWPQ92zXgq4WBs4GFGe/Mo8Vr3iuUbNtApRum6PSEazEhV5trTcdo1eLZ0cI+/s7co'
        b'lguO20jLrP2/L6I02FloGwtG1QXqFtCh31ZdWlvAHYUl/ViihbTasMSdvlZ0bfZNUsiixFb1IcRvvnRa7fs88dmvA7W7BSVOrelEVehtS5dQQ3'
        b'Tf6ZZddOgBeulbp5JjQvyottuCVQA7HQwBWYfi9kXmDgX1qP0uF9za4oA00KW/U2Iv0rccdw4F9ZfNS2I6d7xc1X1wK2jtHARVPlljJ8rtd5ex'
        b'HJpyJb4ylz9Xmf44kE3sQgyYC5nobvS9h+7tmFj6itBGiQgVff6PQdgPdDXn5D2vlB4Mbe2FnSEzOHvPZGXoPTQKvtjrWDCgPJC3BKFRugQ6op'
        b'17LN86WxHBxV2EAKjdUA0HWIOCTboRCrBW5Qd3PKAgF/7BQ9FMIHRiueq8RM4TYbIluh+ty7OS6Y9azTdZ4vuzDWtQ+k7/J4VZ1QmRO5gvOaKp'
        b'g5AUhzhwe2oqOJrm1+pFDc8RqAOTzG8lixzylBEDNzzdHKvXbwNh5RK1dJaNpR1jWKXBA8e7YvUxIAojcloNuFIYi9e/eqCLZD5YUoupcaCmOs'
        b'UpQ293InWpUoNBSCgMGrmmiofY3Oe77OtEBdZfCqjsyU11C354ps8+sk5Dr3JVkJWtHCp51LK1Gd5g3jirweJVPqeQJQdkPpkS+9B6kWdv2X9p'
        b'oNCDBvwKpXHcMnZoKXXDQVOB1daD5A3QtSF2q9PnIQRq1vhUCRR77KLrQeFVItzlBXT8AH8sNVcZG01BO95TUEHnTcLtB62dMdtTcs2HpRL/xE'
        b'w8tecSHa7CODeRFUcYvZ1yd4XLX+WCodfC3HF+Ph8ApPAP3unvmjITVf+GLpFuG9SNNRrZgA2L+XVuf8nCuVvdpC23gngy/s4ptX+uuxTJPehR'
        b'3Q7CeEm1elBWk2Y0KUf6v6o4mG9awhACTedQP1oGsMgDAugWbeNQVA7AsdU8bBGACdsXpHLFtTADRRkgBYvzUcKpIE4RkA1B2wqd0mHXhxUB9p'
        b'x1emVf7XCyNEeLqwE+RDD0i2uI/iGk00W0ATs4VaAaMmrgKChIrl8wKZElGAoGNoFQOK0gXl8pmWPV65Vch77wpIeZ8xlmmBuijEGxiIsAxyrs'
        b'9ZbdlLCBrV/cAvsCmd6Yg+qhnkCuff0Zt6rVC6Akt1H7SgDeMVFLyuQQvW4Z7QtcWwJSuI/q9JC8qGSVu71Jq08KW54Ux40sKXDo8FAZI1auFq'
        b'nH8MWVCd+2lkfcxY+Kp5tB39fiXGZ/OG6U8hvQZt6jRM8Aa6N7Pr6PH5szft1NV69Vy71bUosBKB4RS+KVmtow6o3S4d+wihvCCGZMdxB5MreG'
        b'FRFUpodEVZJxhV2OeVFs/K8LkP2/CNqRhi8FItEFWTeW5jLyz2n3SmCxpQodtONPXcCny+p1ckcTpSNL2Ceupb9fOaXkE6frlTMLxCNixEVeI1'
        b'YWsQaBO5hleIsG47cNdPxre1DN5njeYkH+j2yaWV8JUnAsT8lfIdIrIneKRvQ53rNcFyPQNFvHdN5IUyQzqbhh8yaiV8FSKyowU5fModTuaiTU'
        b'/M5q0sI/OqrEqU9gE+nu+1oU9jHw3E1wa8N4FeNPaCun0iV+YlF1XXExjuYbtziF1LYJiGJTar9o/OfUaHhcGKCMwER39YZ0ld1hIcDFK17R/o'
        b'0pXg7Nc0jTvNx/CkGxLRx2CQL42Y71nKNRlEY2Ro0MZKcapsSHDBXlegCceGFuwhgCQaYoAJKuye4qrUeY46WTqAQGtkXolOcTL7zODzeb1u7g'
        b'CjzvOcombbVkWdPc0peiJV+Dq+19Jcqv1534Ugq0Ms0MU2VLhuSCVr/kpX3IkKppn4SECCS7oQJNYcr0/ZseZ+TmrPxOsavaL2C7ADLwCJ7Ci0'
        b'9+s8/TBoH862xq586USRCeyButrAF/S1e/4XpbiQq/sxXQm8gtrDsyfwsnjZIPiZ65JVeZn1G3W4e5/rgMv1QFuluzVcr/RD2bsesqfwNOVKcG'
        b'qNQ4ZWMF07ew7PTtoEO2S1gYvS2zp611ibKacbIExdg22EgwDi9Bpso8K+bOAla7KNSnQkzBZegK5li0XkCy5glgmJ3gOZ92mfeQEGqDbYSlFy'
        b'WxJHTe9Nj3iqyg4oPfrhsqeqVH93yCTr+MtUEnrkWLqdEHF6qSuYNrYgA7TIjhHrXbEpPMVA3PUGgUajwaFDS9zIV6/w5u49pid40BobpJyvW6'
        b'H+mho05ujB0CAxTQmUa6yhQV/jCgp+mNH9mg07ZwZqrV9zpHWu8iYAVi5GLHDad4PnYjTYCJqM8krHdK2Xg1Q3cygDpJjc146opW+dT3nlZBQO'
        b'HsBc5as5nNDAPM/J1KKFF4iNHohTaC1IdXuwcAGLWklMEQNb5DD3C4tG3PgCBiwZcivrECXGo5nos231YyqTvOXoaOwSOTA2oXlNa9w8JzAHyr'
        b'+32MpA76+Ew+fUyut36xcQgbLHavP4tmj72Dmz8g25rlkUT6KF8OZe2Juvbl+dlAkAb698g6ifCV7TvrN+SYBDmFfX79RGW8QF8/jHyHumP3u2'
        b'QQTOzPvGXXF00QYDQSRfkXS1jTafwiPpJNdt0wfWuCvNQ/ZOYMqWf9OkJdCMnlo8V7a3w+UVSq8l79DseQXSNfwKonNXKL32sTcT5Kutk3Mb6M'
        b'bTM2bPwOWKo6d6w324SLRi4U9jzEPoGpknsBA7t7Mx7dEJD6OrETOeNv+aIqbJby+DvyHbeoxYRN991uLHADGyjlCG88XY92bfkk68uvLke3BC'
        b'c82qF/YktCAb3tJQCROvSLFmTBJar1v7tM8q4dWcp5nEthVjcVrWftsil5y+AxsIiZ6vBr2mxS0dkfUMNlHuDT21uB0I6ufXgLZS5wIjqQ9idn'
        b'sfdGIyLVTZ5IGE2/t4PFSjG2CgItPli43VZL+Rmwfd9yghr54qDY1Mhrce3pA9n1k0XtHQkcYGD/0Nvp+YdsuUr44q7FsyXZ+njAHH3HlIX77t'
        b'1jnBKyaqkePdMFgj8MQd63uMg/MyTnupm5xjD/61wRkgEuf1ASit2YjPS92V6VzgkvpS3n1LjrIH/zS1xw1O9Jsega944J9H/+RAz4JWvYxUMU'
        b'IbeLIDcCZkf7GH/3T6wF7Gzx4ANJTpXcPxQk+WBTdQD8oe3lL3gZ84zh7aMtkGUMOYfwL/ANOfPb6lCWHQssR8AQ9yB2PPmS9O57oZC7xiXFl3'
        b'JG9rtswVZZFhaE3e0yCm/AZrxB7j0jA0ofW6zSf6YYfE4bKg11ZVSLmTqgexwMApLqtzi2DfJ6/QjTiNW1KdPW6jzugo8EqvnE1gaghfBeo63h'
        b'1SV5Tr0cXP5ceRqkB6rbiNOo11sxJ4AcXq6dlaltiDE0NBKh4VLlx/Yvl7nICv8mIdhLyJggVvyXnsQ5/5wreU1wQy04MT2ZxRQlTyGOE+xo1X'
        b'cEL9SYAnx/W7jr9TAasqq02NEba9+94iIwZoaeSF1SfqsEDisMovpKLd+RYV3Ap6qDvfs899WEBbplolAKHK7nqLl5EeWMTcVrmDVh8Rus4r9c'
        b'cO3MHuUIre5v6cGeDupPgmZevqZPclvycd5/stlwYVO2ObT8vLlRRvMNP2QD8SOvF59+V5eZJmczdILm7O5wZUr7tMVue3zSzm5TPJHhogj8LL'
        b'ZyKxF/bRM3w5TSVXkExmd5q0SHdzfHgVaInvC9BmeKwP1zXRv69qrnrkCRLg7A6BGmwZCEP3CcQM77VDqkExJOJnJIbnFeDpe1KE3S1oiui1w4'
        b'CvGgmtSpi7QVDWIDbVkOCkF7d7FR1yO+dlFUq4DdMBtVzfdoPPX8OUNFm1la6Xy5hLMFRT3JgjbV3e0HIKXZEuGn0PmRQ3UTS3tooJP6HF3UIp'
        b'Gtp7WKfF7ZPS217nW1zpao6mbjGpsvoIhT99gHEAV9NTL2vu2feNP8cr/4fP8cpfbCM7s89X5vN45fwyXjm/jFfO5/Ggnyl3n7N3S8LbBKufX8'
        b'6vRLqG11ciOPEX0umF/ue+Uv71RT/vNM+fieAUZkCnF3rG7xxNqd7o9ELPxpXzN6GXb0J/8jdZ44luv9jokNsvDuz/+YvBcN9+MUzd2y8Gnfmb'
        b'3z/pDljHtL19/2hK+YNOL/Rs/DiLgfwiBvKfLAb+x77PmdPpOmjaVPDO6fTC6fTC6fNJi78kHebNx/PC08u88PQyLzxF88Jpp59OMj35c6LDnf'
        b'iQFPlFUuSjpNB9dN7p/LLT+d/kTv8fk0QXkudthQvt7/bbwgO7/baAg26/LSyS229rztDtN+/Mvv+2Oklvv63euN850fRLDvXv6s61K8IT/U2n'
        b'FzrUbQ/dTC+6mV50M73oZnrRzXTUzf9edCf98n/zb26AZTyGG2DR6YUeboAPkU4vypn+9cqZPjfAiU4v9H9PGyCpCPg94yld/tDh+xudXuiH7/'
        b'P9/fPL98/H7/9vz3giN1OXqNVSkHdW0wur6YXVT+uGnux63B/Q6YX+fX96sf7oxfqj2PojbF1FooKe/DnRb/cnvP4TnV7ox62eXrZ6etnqsfWX'
        b'jkfpYR3nF+s4v1jH+cU6zi/WMb+IAn4RBfxvUhT8f8W6/G4xv/+2+mtvfPX+w/tvq5fr2VPyfI/VnHD/bdWL337zqt77b16p+dti2g6WSukyfk'
        b'dKpxcpnV6kNPJx6UUL0IsWoIMWeFDB+umoBQA91DIo2gbo9EL/uD+9xBjoJcZAxxgDIT0RaDEC3zegr/tD6sf9Qzq90I9aMr1oyfSiJff701FL'
        b'Ajq90KEWpmD9hPl/oh+1ZHrRkulFS6aDlqTw/vTc/yf6dn96sSLoxYqgnf/8YqXwi5XCL1YKv1gp/GKl8IuVwi9WCr9YKXy0UoAVMcdenK9//4'
        b'8CCTkiOCTE1judfll15lb0mWwCN/q9Bb/36AEjuGAGv1OKCBQ9gsLXVrMkoBRvGX/Wb/j0iuCaFl7Tw2tGeM0Mv2IKKVY292gldNgEKgvU8PYQ'
        b'x8CBFCsQ2vCyHC6hlDzQ463Fsu3ZbsdKwLcb8TUzfJL1KcF1M2YBhyxgDhfAEQ845oGWu0SkiAcc88DxENC6S8iCglmwYOjRykrMgxLxoNT4mp'
        b'gHBfPAHCAkzCiSWRTJLApkFgUyiwKZRZHMokBmUSCzKJJZFMosCmUWhTKLQplFocyiUGZRKLMolFkUyiwKZRZhmUWhzKJQZlEksyiWWRTLLIpk'
        b'FsUyi2KZRaHMIiyzKJRZFMssimQWxTKLYplFkcyiWGZRKLMolFmEZRbFMotimUWRzKJYZlEssyiSWRaiQTIrR6IpB6IpB6IpB6IpR6IpB6IpB6'
        b'IpR6Iph6Iph6Iph6Iph6Iph6Iph6Iph6Iph6Iph6Iph6IpY9GUQ9GUQ9GUI9GUY9GUY9GUI9GUY9GUY9GUQ9GUsWjKoWjKsWjKkWjKsWjKsWjK'
        b'kWjKsWjKoWjKoWjKWDTlWDTlWDTlSDTlWDTlWDTlSDRZrLgBeCNWCcR13+ysIggTWkTo1o4EnjGiK2ZEsGHDmELRU3w+4S6heA0dhxQt7NwxSN'
        b'c8FXxJiy7p4SUjumRGl/hEYUhRZKj9Vo7x2NsGrrHmpQQkbwTOoItiYZo2Bh1kCwubUGvBgsIO7jkO1834ed6LCl+BMT845ocPEcaL4AND+MAQ'
        b'BzENaAeG8IEhXh4PX6HE/CiYH97SgRdYDgwpB4aUerjuwJASMsRTWDk/+2uKiqMOfm74547FR1FRhP7+xD+rGIK/U3R/E0J1oDfzYYqYZGXieU'
        b'N7WwNlgotaeFGPLxrhRTO8yIRRQFKQHNBZ4PKIW9ng0srCHcckswvnNhWiXCPN5wMGuazRagX0jZY12ALebhyumsGjTArhhXPEB4754Cg4eA0c'
        b'MoIjRniXGSKEXOADF7z/Di68xHwoER9W492+unLgQgm5YKInuipiRAkY4WnyXepULF5qJF4qFi8Vi5caiJcaipcai5cai5caipcai5caipcai5'
        b'caipcai5cai5caiZcai5cai5caipcaiZd6EC81FC/1IF5qJF5qLF5qJF5qLF7qQbzUULzUSLzUSLzUULzUg3ipsXipsXipkXipkXipB/FSQ/FS'
        b'D+KlRuKlhuLFa2528dIiOdKwHGlYjrRAjrRQjrRYjrRYjrRQjrRYjrRQjrRYjrRQjrRYjrRYjrRIjrRYjrRYjrRQjrRIjrSDHGmhHGkHOdIiOd'
        b'JiOdIiOdJiOdIOcqSFcqRFcqRFcqSFcqQd5EiL5UiL5UiL5EiL5Eg7yJEWypF2kCMtkiMtlCNWqYeiOD2KsPQowtLDCEsPIyw9jLD0MMLSowhL'
        b'DyMsPYqw9DDC0qMISw8jLD2MsHQcYelxhKXHEZZ+iLD0Q4SlHyIs/RBh6YcISz9EWHocYek4wtLjCEs/RFj6IcLSDxGWfoiw9EOEpR8iLD2OsP'
        b'Q4wtJxhKUfIiz9EGHphwhLP0RY+iHC0g8RFi/u3Y2RgY2LERgXIzQuRmxcjNi4GKFxMWLjYoTGxYiNixEaFyM2LkZsXIzIuBixcTFi42KExsWI'
        b'jItxMC5GaFyMg3ExIuNixMbFiIyLERsX42BcjNC4GJFxMSLjYoTGxTgYFyM2LkZsXIzIuBiRcTEOxsUIjYtxMC5GZFyM0LjwEv9dLsxAAMxQAM'
        b'xYAMxYAMxQAMxYAMxQAMxYAMxQAMxYAMxYAMxIAMxYAMxYAMxQAMxIAMyDAJihAJgHATAjATBjATAjATBjATAPAmCGAmBGAmBGAmCGAmAeBMCM'
        b'BcCMBcCMBMCMBMA8CIAZCoB5EAAzEgAzFABXR88uAiiFZ51SfNgpxaedUnjcKcXnnVJ44CnFJ55SeOQpxWeeUnzoKUWnnlJ87CnF555SePApRS'
        b'ef0uHoUwrPPqXD4acUnX5K8fGnFJ1/SrEAoHSQAJRCEUApkgGUIiFAKZQClA5igFIsByjFgoBSJAkoRaKA0kEWUAqFAaWDNKAUiQNKsTzwclQU'
        b'byAKQwFEYSyAKAoGEIXRAKIoHEAUxgOIooAAURgRIApDAkQ4JkAUBwWI4qgA0SEsQHSICxAdAgNEh8gA0SE0QHSIDRDFwQEiHB0gisMDRIf4AN'
        b'EhQEB0iBAQHUIERIcYAdEhSEAURwmI4jABEY4TEB0CBUSHSAHRIVRAdIgVEB2CBUSHaMFq350bLDpd1Z2IYNOUGExJpKu+E13VTlf16KpxumoG'
        b'V3mJJyLAsmMv8ayzFPQUPeYhTQf9oLGD9F3pueMu0k+pJ7xnP9xzHK6b8fP0gEfvwAFP+MCTq+oT0g484QNPVuknph14wgee2JDc4B3KgScl4M'
        b'kqAoVrLAeelANPrkpQeN2BJyXkiVdEgkPNp7PL0dnl09nl6Ozy6exydHY5OrscnF0+nF0+nF0+nF0+nF0+nF0+nF0+nF0+nF0+nF0Ozi4fzi4f'
        b'zi4fzi4fzi4fzi4fzi4fzi4fzi4fzi4HZ5cPZ5cPZ5cPZ5cPZ5cPZ5cPZ9eLBTMr0jgi1vBMecVgZgqu7Kcrx+nKebjSbOqQqJ3JaevLWdWDOb'
        b'WyzUihVT8YEn0iaNpnAVK55iQjAGZalYTEre042LRqCcMbj+Ol8/TYNTkNvw5HHOITh9y+jpbDJxbxkUU+YyeknljERxatkaD4dcqJQyXi0JrQ'
        b'GKy1HFlUTixyQzu89MiiErPIq/GAVq4n/Voj/VpP+rVG+rVG+rUG+rUe9Gs96Nd60K/1oF/rQb/Wg36tB/1aD/q1HvRrDfRrPejXetCv9aBf60'
        b'G/1oN+rQf9Wg/6tR70az3o1xro13rQr/WgX+tBv9aDfq0H/VoP+rUtLQn1aztpyXbSku2kJdtJS7ZIS7aTlmwnLdlOWrIdtWQ7asl20pLtqCXb'
        b'UUu2k5ZskZZsJy3ZjlqynbRkO2rJdtSS7aQl21FLtpOWbCct2SIt2Y5ash21ZDtpyXbUku2oJdtJS3oVGNCS/aTveqTveqTveqDv+kHf9YO+6w'
        b'd91w/6rh/0XT/ou37Qd/2g7/pB3/VA3/WDvusHfdcP+q4f9F0/6Lt+0Hf9oO/6Qd/1g77rgb7rB33XD/quH/RdP+i7ftB3/aDvxtJaUN+Nk9Ya'
        b'J601Iq01TlprnLTWOGmtcdRa46i1xklrjaPWGketNU5aa0Raa5y01jhqrXHSWuOotcZRa42T1hpHrTVOWmuctNaItNY4aq1x1FrjpLXGUWuNo9'
        b'YaJ63llUVAa81I/8xA/8yD/pkH/TMP+mce9M886J950D/zoH/mQf/Mg/6Zgf6ZB/0zD/pnHvTPPOifedA/86B/5kH/zIP+mQf9MwP9Mw/6Zx70'
        b'zzzon3nQP/Ogf2asfxb+7n4ycoBel1N8AHKKD0BO8QHIKT4AOcUHIKf4AOQUH4Cc4gOQU3wAcgBnl1N8AHKKD0BO8QHIKT4AOcUHIKf4AOQUH4'
        b'Cc4gOQU3wAcoBvl1N8AHKKD0BO8QHIKT4AOcUHIKfDAVhg02vA5INihsDYhlbmVVwSkHz0XmJA8sHPW1VCvupKnoPMr5ISfLcRXDLDp7hBBJet'
        b'WxvwgGMeuCm0P59jBnDMAK8aw6SYBxzwwI0euOwS86BgHqyRiGhpJeBBiXngNg64JGZAiRiw0K9GmXVDSlr4V4PXvNIHzZCHZn4OBs5eGcEl2x'
        b'zTzyPtdRG5MJgJnBcIVnDHcbpuRo8zHKxg/S6JwVdcaFjRZXxYCcc84ZAnum8DSswQPjHEULGC9ZcDS0rMEh8kihZZTgwpMUN0F8fXhTwpEU8W'
        b'mD/cyRzvVg53K592K8e7lU+7lcPdyofdyvFu5cNu5dNu5Xi3crhbOdytHO9WPu1WPuxWPuxWjncrh7uVT7uV493Kp93K4W7leLeuMRMjtb2iL3'
        b'uiO7eO4OM8zy221DY/N3uSm3oNbjri6+bheZzCl2AK9IonuKOrOFwIl8ML8IkrujFj4okvHPOFZ/gSJeZKibmiOzNcZYn5Uk580c0ZXXfiSom5'
        b'slK4lMeERLmtWMPbxPu8Urj4iZ7Dja5Tjyp1/DzbguCErQwuMno8iRtcxOEyzKGKlm8eVbjGdiKeuMIxV3hG71BClpSYJeZSRWssMVfKiSu6/a'
        b'LrTjwpMU88Talz5SGtB/vdU5QjBZfNYJ2enQzEe1tb7Glve3IyvojjhegeC9bPNV5ji0kxQ/jAEN1c4QuUE0tKwBLdX8Eay4EhJWaIbq7wspgj'
        b'JeKI59wCxdtjHdlPOrLHOrLHOrLHOrLHOrKfdGQ/6ch+0pH9pCN7rCN7rCN7rCN7rCP7SUf2WEf2k47ssY7sJx3ZTzrSU0tYSI1Y2oyTtBmBtB'
        b'knaTMO0mbE0mbE0mbE0mbE0mYcpM04SZtxkjYjkDYjljbjIG1GLG3GQdqMWNqMWNqsTAk2o2Zo1szYrJmhWTNjs2aezJp5MmvmyayZJ7NmxmbN'
        b'DM2aGZo1MzZr5smsmbFZM09mzYzNmnkya+bBrOE16AbFKDiFPj6n2MfndPDxOYU+PqfIx+cU+ficQh+f08HH5xT7+JxiH59T6ONzinx8Tgcfn1'
        b'Po43M6+PicIh+fU+jjs4fEQWaA46g4B1FxjqPiHEfFOY6KcxwV5yAqznFUnOOoOOOoOMdRcQ6i4hxHxTmIinMcFec4Ks5XCBid01MImOMQMIch'
        b'YA5DwByHgPkUAuZDCJgPIWCOQ8AchoD5FALmOATMpxAwhyFgjkPA7PFOaJAxh3YQc2gHMYd2EHNoBzHHdhDzwQ5iPthBzNgOYg7tIObYDmIO7S'
        b'Dm2A5iDu0g5tAO4hXYg14XnwJ7fArs8Smwx3Fgj+PAHseBPY4De3wK7HEc2ONTYI/jwB6fAnt8CuzxCmJBi5RPQSw+BbE4DmJxGMTiMIjFcRCL'
        b'T0EsjoNYfApicRzE4lMQi09BLPaQTcDqduJmi7nZQm62kJst5mY7cbPF3GwnbraYm+3EzXbi5gpQYBESByg4DlBwHKDgOEDBpwAFxwEKPgUoOA'
        b'5Q8ClAwacABS9/HOrDkz/OJ3+cA3+cY3+cD/44x/44H/xxjv1xjv1xnsswQobdPBhGMzaMZmgYzZNhNGPDaJ4MoxkaRjM0jMrlZIHXLrGTVUIn'
        b'q5ycrBI7WeXkZJXQySqxk1XcuwBOVokdjBI4GCV2MErgYJTYwSixg1EW0gRUDSWHYrfkg9gtORS7JR/EbskHsVuWCYlkSIlNyHIwIUtsQpbYhC'
        b'zLVILyv8SmUjmZSuVkKhU3CvCr1/gdavwOS/vhz37SfmXJefD2f/3vv/7lj7//x//6D3/8zR//QUh//5//9p/+k/zPX9KvL/6VdI75H//xj7+R'
        b'j/h3f/vP/+WfddQ47WPV9U++xpqf6PRCh2PN6Tqb37OBb7/Y5M2PX86vRLqG33ol+pnUfqLTC/3PfiX69ZWvz9TeP5N90sNnMjq90LOtEdKNv+'
        b'mFTi/0/xk8W3MPb7/4gLHPX3z4z+9yWni9do+mAb9ZnfxV6PEi6do+Jzq90LPT6f779ef7/iGdXuj5+anB/U90eqE/7k+IPyc6vdA/7g/e8XZ/'
        b'SKcX+rbVaV//iU4v9GwbFYqP7/uf6PRC3+5/e0tw/wedXujr/mDv3tYf0umF/r9OFFyjez5/sSEct18cUf/zF8fSvq1wgevefnOAzftvjrd3/8'
        b'3huu6/rZmBt98cQOT+25q/c/vNW6jvvy1U/Ntv3rR256u369x/Wx0Mt99WXfjtt1Vhe/tt1THefvPasftvXtDze2Ja/1xSuow3KZ1epHR6kdLp'
        b'JqUfpxvcn45SOqQ/tAAF6w/p9EIPpXR6kdLpRUqj+9OLlqEXLUNHLQPeEWoBCu4P6aEWSC9aIL1oAXx/qCXzi5bML1oyv2jJ/KIl84uW5MhgPG'
        b'mx9KLF0qsWS5fBeaLTC/1xf7rrou3+G51e6Lf704uWpxctT0ctT7sevd0f0umF/n1/Omr5kE4vdGBFENg/IZ1e6NCKyLm0Pja8XL1UaQRplnmv'
        b'4oTzI2CT1MRgpjIL75dZ3IVn3rz69MuBe2sBAPvpV4uv64fHjdM9bdRHn5nm9go2FyyPTPSIh/kQgK9Mqea+v7qaLTkxJchOHT/PY2xdvj4G4K'
        b'v1PFoDb2EGTRptUO2AqjW+oyaAsL6mAbQ8uzAPUEf8mgfuGOJFxALDCMdvmU/csVbOkAVqH4UvmY/8sZbOkAVWx5pS47TvLGtdjmhWw9Gz8Ac8'
        b'06HCp46R2C9lO1edqAOaBVtnnx0wwUomogvL6Yn1dFcDxc4aF0bUfqQqh6qcsDT3h2ojc2qz7uuxPuaApGAXylRG0kPDvSOB3ePjAqj1VhDVxI'
        b'69AM/Ucl0/1+NFLXxYB7ejJS6RKKVYXNJBXFIsLukkLikWl3QQl3QSlxSLS4rFJZ3EJZ3EJcXiko7iko7ikk7iko7ikmJxSQdxSSdxSbG4pJO4'
        b'pKO4pJO4pKO4pKO4pIO4pIO4pKO4XP3wPHIpDVFDeUkneUkHebnqAONH1tNtDwKTjgKTDgKTYoFJscCkk8CkUGDSUWASFph0FJgUCkzCAtOiU6'
        b'XVuQub/MsSizVx2rdL/mWqTvEn8lZVrGKxZr4hZDihHS7qp6eN6I62pTknAngcJhK/qIyRn8Iie8BLXlvU9bYUGylTWiqWvnrQfKZMGaWACzWC'
        b'VEXHoJvadlZQzrHVfTusbknEROg99NONWuuuL9bcieglj+yx+FnAgkyH18wH/lhgLWCBw4GoCv6e/bMIJ95Y73r09oYJIhYXwMFyrIWvUlveZq'
        b'I41IJo2WzL/MT0WlgLnQvxtt28sD3VCQSzl9oOEdpgKT5aKrywxE+s8T2VMZVL3XlmFVkByRHSeuoZrcRGkPUlkG9ssbLogKRsKX0w78/zGTOE'
        b'vo/Kvz5Md47Pn00tpFI6+OAq/tA1LX5KD29nofgi0nDsX4XN8Cs87UR+TKriX6tGvc0H0g//atEl3Z5D8DkjvJ18jJaqTYEaHxeoXGtyQduqe9'
        b'zUK6OVfJPz7MH8muizNmZR2FAXqc+5304/RZm9jL5dphZMSz2NSvs7Wayf0+glA66biSdqp9G+mhG/W8AOs+3QO6sQi94sh/wwqw6/s2UIwrfK'
        b'R46YTYff2aG7urw2um6ciNP0hhx1tLHcAxapMmhngHV0NLGWE+80H5JX5xPwcM3kiC4rp+fV+J4OKi8fboB35H6k6ni10uVDdkBUIV/mzOjoWy'
        b'FZSBTudNk3H7JuEYQ1nR4Fg27Jyd8adqvaLtXmdUWUC1HfXtssOXxRgw/pwa0sf6g+SulbUZwJK7G/B9iyReWVXKcuwXZdx6KsmLgKb2hHVNa4'
        b'Ta4rJrWEUm3jfNbEudAS3Z9H2UeGFRNdolxy2Y3U4gnJmgpTB8vxIULUhuOk5Tuxur9YqYLVqiiXTzOBb7dGlOTZzHnLn4QRvuSBNT7uL2SAJT'
        b'XDd8wn9viQz9lkb2xVfQ5DGL5jPrHHZ30CBqgsE007JlzNOBF90qew6EOyOMkEWaki5/bSTp/1yWKLbkG3NZukiDIp4IHWmB5dWE5PrKe7Or4v'
        b'NRq8cdwb1SLi0FNPI4GKUq9x5tG5AqLVOIdE7VmbXAe6rYqz2urOAC8rTTn1SdvJsapYaivQcifV03UteloPbmiFENzddvs4T9V8yUAMVXcmgU'
        b'lVVXr1wvlp9VfzJOXL9DqeTk11R7JksBmqCa/CLCYkWIePJP7xdtevFjeqI/lOv1/hrkC+mQkXzRRGnT019Cz3rnnWTTX7aBblb9ukz5rOEr3d'
        b'iS0GGBy9unmQwUtmyBZzHYNXd9cxeLl85IuVawSvbu5jTmvg5GOR40ATtvSUZttvad7jbNMZ9liL+49irAFsTof5EbtqOzh1uY/hdeX0yBre1B'
        b'zrPvrOUfMfA5LNNhhzRWDvNB/dKhbF/gW9qzagKVvEv8+jb/d0/xE4b2tWi2yJsp/m7/mkad+2hpwaXNbih/Xojm2ZUcD8apEZ1U5mVIvNqBaa'
        b'Ue1sRrWTGdWOZlQ7mVHtZEa1oxnVIjOqhWZUO5hR7WxGtaMZ1U5mVDuZUe1oRrWTGdUiM6qdzKh2MqNabEa1kxnVDmZUO5lR7WBGtZMZ1U5mVD'
        b'uZUe1kRrWTGdVOZlQ7mVHtZEa1yIxqJzOqxWZUO5lRLTKjWmxG9RWAQoGuHgagOg5A9TgA1aMAVA8DUP0QgOpxAKofA1D9GIDqcQCqxwGoHgSg'
        b'ehSA6ocAVA8DUD0OQPVjAKofA1A9DkD1UwCqnwJQ/RiA6qcAVD8EoHocgOqHAFQ/BaB6HIDqxwBUPwag+ikA1U8BqH4KQPUoANVhAKqHAageB6'
        b'B6GIDqMADV4wCUFZ4DL20cvKpx8KrGyasa0KsaB69qHLyqcfSqxsmrGgevahy8qnHyqsbJqxoHr2pAr2ocvKo1xqhUuR2hZx0ZE7tV4+BWjYNb'
        b'NWK3apzcqnF0q0boVo2jWzVObtUI3aoRu1UjdqvGwa0aB7dqHNyqcXCrRuxWjditGge3asRu1YjdqnFwq7x3pajCfcqbabJjsmjcp5yfboHwKM'
        b'U7s/PtluYENa5zn6o03QkqVXyAZ6HBdEOEqth/OXVwqaYle3Xah583TYDUJNKj9X2p/vI6xWPurzjiVzQrVtZS5/aGPgoteH1zgYI3zCfWZD6+'
        b'vgqS6CVzyBof9BG8vkHjip2TeSeNmGSStYo5UveV+MgPGpkL7URlTZ51bhUBc2GcZTEd9k1q9kh0XTk9sB5u2i7zP9H2EdcAtIComlg8rpTBXf'
        b'VAUe20ld8sxIiIpq6PyPm6W4COGUFp7l3nDhrxf7P3Lbu2JLl1/1Lje4AgGU/NNfAfGGg0BFkWbE9sQYJHhv7dESTz3J3JFZFV7i63JHRXobpq'
        b'8+YrHgw+FhenIZtbLejCOTh1GrPrPfNNUI6X1f3zGryjl7xJq+OxBMmh5JXqHLKIQUuuL6wA/nHhmvdpvUc7lBxLPqYZHjwxcij56H0EdAYZkr'
        b'zmNqXwdcxvmT83QuLuPkVoVGdgcqhOyMHk+0FQrbH7VN6OkOqM3SAsjbH/Tj4NkTsyu0HQdhbTemL0sv0g0/6J831zi69rqmPqKTN3ns80X2Za'
        b'vi003HM8eeNckUxOF+bzQ8vhvmuMOnXpAoTtJFR/hksHk2aUM6UUMHzGy7KRaeQt5xyAWGSA8pYkPk3VRxsiA3zg0h55TE2PRkY1yPbKunte29'
        b'7SMNQyN9Y8OqFY57jyqNGSJsNRf+U5k53Dgw1KzYXbPNMGulj1YepccoVyPSzmIhJ+BAzI0NQ8vd5aY9yKDE693fnkTVehMUEGql5jInhMmE4f'
        b'zecRW8rjMCaWD9p8M78MGNfjmKj3Im06RcEmpavVWCGOLhgZxnoqvGlxU7x0KZE2tx3FV1YPJnMtLfAakSGsW5b65Awi51jdX5j3Tyz7eyq1yx'
        b'iGuHx+RDsJ1blbcO9CcXDUjxmFKViJ5KyrW6GmNso6SyS+r/oyXjDxvHBR/tBUZwNcZnDUOs+nET9FGXN2V9b9A9v+poYsljpS3E2GLOY+cpgr'
        b'9lqL6Rcz0E0GLV7HQA35JzJosUxbUbdRvovUTe8FMGaRAYvRwW6w4o2nQAYr3m5sQxZvPpN1dDocHXdAOFsw4vGR2hQLfySfBsfyL7sRWIpgEE'
        b'W0Ohm2eCuzTsydQ6iR2GOiTbhE7WIAY06ltdiE2PDFX33UDp6pdRbbC/PxmeVwWx2gtPDVaDKt0GIvXrH0nhuDKdNMzEp9AZkmYnaydRDPEyUq'
        b'AsMa94/Fc/1sFGlVQMKMDG9cUxfQSpkvrrTttRU/sW1v6RwanaenBXbzhbmd1suIpUoOu11pKPoOtV6SZdf0bli+zw174W1zr1bi9LylbvRWO8'
        b'HXGbuQAV3QW3zEG/6WVsAAf6jWViFNcGFwd2PAZi/x9PQE3Xc7ROY57MbBIg5yr9e6ZP0gW9u9TUtlgGotuVwHzjEpQQbDne5IjTE6chxuqZkG'
        b'vLGcLs3Hp5bjjdWg5JYzmlULP2yli6ezLkWNpkY3/XLrCEl12++lq0ovEVLVP/vkxU/VzV9pzg+hb12bf5Sp+wjctJwvrdtntt1NnS1nmpageo'
        b'byZeuv1fQMJ5GBUr/K3NujhqE3UCr1kRiNvUFTN+549ozEJr5HhlDdmuP529RH+9UQqlvzxTCqeYXSQzCd8rehnyTRo7F4vgz9zWhphmI/Hmrm'
        b'N/f2fmoJQ6liwVgmYUuV0f00Q5El9y7xXdS+nxq29njK5qtnNhMaHrXw95fm01PL6b6awGmttTtOhJyLfCMyC7968OAx02KWTxY7hZ6PVBv/IH'
        b'YrX6iD6cyWE07gsWuP17IoLNHEqJ3PadVUo7W7dvnh4rp/ajvc19CaheuY7rMgscYx2xzJEe5dPDMwLy+5ByVikM1NfMwwm1Pvp4rWafEze+cd'
        b'G3ATHZ8G29yY0sWPbLwXDb+ZV5KnNPhONla947GyRMF2NNROX88l+D39KLXcmowc3XkDc34NbukTu3XJNCo6NXkt4J0sZSBjZDC7GvXbX5oPDy'
        b'2n21rWoMv6XPCtnjjYy7sm3MrK+SKxrqvlYoTXWht7hc4yHOOsTs28kkHA1hCeRFYY+RgKgzXMlSqRRcFp8JNYAPTzZCgObdheWPdPbJt7On/d'
        b'AjmUEi50LOMqpukhEUQGaNyFuw3UiNNndKEaYajLMI3Q6DdAI/SJHc64sSMMz7i+kxL6TmMuwHrLAY3bUdDQ/Ghslz5v3E9CQ0zMgy61eF/dpl'
        b'NHG3Dg/q1rm07ntlYKg2coo6mUBvhObcCyuS4fHldO99SofF+2M4FlYHH5vXhtz6mZ84O5mwzWON/Dq5nvl+ne3Mksb7EiOQM8UakLWijqJcc1'
        b'9lK8FDdcqNwFhRL8kHw1eXK+hPtkKoUBfmjb39UwfdMnyRRI76k5GmeTM2pu/sJMNBm+bxsvbm78Yq/ScH67EFPzTu8bG9Xwfrvt1LxsfnMsGu'
        b'BPinSDrfFD2NQDnGIw8wb6O4kXUGfqM2YkVUt4Kh5p8GJD65TCBjx7vJjawqVSRkNtgJ3tpfn83HK6s2L481R5YCS1d9VWuIaq5xvVyCXSZbXW'
        b'pIC5z+koVfDOMgPiCWYowC8zlj4PKQMC1jR1aEXryULefW7aAsVFyRsAXIEME4gf2Q43NSAcyr33Q0q6n1PShoPbxaz6NifdTznpfsxJ91NOup'
        b'9z0v2Qk+6HnHQ/5aT7OSfdTznpfshJ91NOup9z0v2Qk+6nnHQ/5aT7ISfdDznpfshJ91NOuu9y0v2Uk+6nnHQ/5aT7LifdTznpbxhYjTAwOuLA'
        b'6AQEoyMSjF6gYHTCgtEeDEZHNBgd4GB0wIPRERBGR0QYnSBhdMKE0QkURkdUGJ1gYXTEhdERGEYnZBidoGF0wobRERxGB3QYneFhtMWH0RkgRg'
        b'eEGG0hYs4mvgN4cDqBGTgdwQycjmAGTgcwA6czmIHTEczA6QRm4HQCM3A6gBk4bcEMnE5gBk5bMAOnE5iB0xbMwGkLZuB0ADNwOoAZOJ3ADJwO'
        b'YAZOBzADpxOYgdMWzMBpD2bgdAIzcNqDGThtwQycTmCGi2t/k8dk2qb3mE7pPaZjeo9pl95jOqX3mPbpPaZ9eo/pmN5jOqX3mA7pPaZTeo/pkN'
        b'5jOqX3mE7pPaZTeo/plN5jOqX3mE7pPaZTeo/pkN5j2qX3mI7pPaZ9eo/pmN5j2qX3mPbpPb4wLADhw0cMC+8xLHzCsPARw8IHDAsfMCx8wrDw'
        b'EcPCJwwLHzAsfMKw8BHDwgcMC58xLHzGsPABw8IHDAsfMCx8wLAwxrDwGcPCJwwLnzEsjDEsfMKweP+UnHKKOVuWQ86W5ZSzZUNozLEuJZTfsm'
        b'wytiybjC3LKWPLcsjYspwytiyHjC3LKWPLcsjYshwytizbjC3LNmPLcsrYshwztizHjC3LKWPLss3YspwytizHjC3LKWPLss3YshwztlcDIJzg'
        b'YQMb7FKYfDFiTeNjpVWQfJv7YIMctJFLi6WGnE/JD8775AfnbfKD8yH5wXmb/OC8T35wPiQ/OB+TH5yPyQ/O2+QH533yg/M++cH5mPzgvEt+8D'
        b'c3FspfcD7lPjifch+cd7kPzqfcB3/nzyHWgM/5cz7mz/mYP+dj/pwP+XM+5s/5lD/nY/6cD/lzPuXP+SV/zi/5cz7nz3mfP+dj/pzP+XPe58/5'
        b'mD/nff6cj/lz3ufPeZ8/975pMvdazEdxPeajuB7zUVx/5qOCQVWP2Si2/PAKsbdntoDrIRfFliDeXpjPzyyn+24zUVwPmSiu20wU11MmiuspE8'
        b'X1lIniuslEsaWIcTKJ6zERxfWQiOK6SURxPSai2FKeI5XP8/eSLBU3Fy2QqHrLWeIB4vQmi0K8h2PZ6U2mfZxHcN+d36TPNw2ujBOcbC/Mp0eW'
        b'w13NCUpNwKJrlxO0FS8OmDZXRxtIuuKE1VLUnzNiKc6NZAFXSnOP9n4/PXkFmMDOczLPzhR91uZOEKMz0MlOtlfW/RPb9qbdF05cUv20cPpp4f'
        b'TTwumHhdNPC6efFk4/LJx+Xjj9vHD6ceH07cLp24XTDwun7xdOPy2cflo4/bRw+n7h9NPCsbSUCKUCiP0tLcXT5YqpGh4On5i2Qr238rCUFE33'
        b'Jlrfw5ET8Kp8elg53LLq3BbnD3p+QztKNfHQpWT4VHNKW4sreVwu6UZo2JLKKbSzZ8tGfZUejATLRU0rlgnkWCwV9dVpWh9QWo7X1u0z2/auYv'
        b'mVTsba88lA7umV1rI3OgoXrlVQe2Cv9/TK4cJltEz3lR7EgWL5lc091WOpPT1ztuLZlZ1MDTqaNm08q8WzK4sWpsFXNYNlL1abroxh4dvykKoO'
        b'pUHoykVm2Lx92AcluydYeCrQ0HlKLL+yuaweHta2t7TMweDUe4rj46mDnOZcNSQVvVY21+bDMvDkwf7WzoflfFI3jv8rebCVrlDqXAeS4J2XSu'
        b'TvEfRfc4K/Lo9ovmBh8Jg1vwN0N5HvjkvDyezKQ6rxn+Rpp8/1+t12aXdl3T+y7W5qwXDmHDWkeMeYzTR4xxiwIS0STm1zz+VajBxitmJR8J1I'
        b'OQJqC7a4eL+YjiIo4h1jtkINHU5bPRyr4k1jChgxbRljdKn5fkU2J2XAZ5XdVXX3nLa9nVzbC25NOW8vOW4vOW4vOW4vOW4vgdtL4PaS0/aS/f'
        b'aS4/aSw/aS4/aS/faSw/ayUCU6QvP2PMuH8ywfzrN8Ps/y+TzL5/MsH8+zfDjP8vY8y6fzLG/Ps3w4z/LpPHMecqjryl4vlb1eKge9VE56qZz0'
        b'UjnppbLTS2Wnl8pJL5WdXio7vVROeskiR6X0Zw5ILGxURx23vmviEaNpo7eY8ZAraDRVFcdwp1xRo73Yu45mCUzF4mGj3Dr6DjXGW+IceuZ44K'
        b'hW1GpRLG60vbIenmgUrzl6wGKxETSs7Th87Tx87Tx87Th87TB87TB8DgDffeh+9Nph9BwAvpkTB++mTqChrVgIoHapUbFZEGArUxqRXCiwjovF'
        b'AQzrlO+/6/k0WEAWRSwMQJ3SeMJpxaMAh0vr5oltd0vzchfMFnSuMi83l74RWvPKnsF0mJdbQn5DvgGXiQLrrJiPK0nqgLcspyvr7nltd8tsLh'
        b'z++pxOH5jT5gNzOnxgTocPzOnwgTltPjCn0weaj9LG3DKgKY93hS2BkzdfPkqa66gjqdI5VxkRc5cvL2V7bd0+s+3vatZ4Sc84ZnZQSq4xwpXN'
        b'IG/xWY5G2V20EkvgOQ3eywzOqSMTQKpnhxHUPABvdzaTkxdMGF9bd2/pMILNfT3/C8EJ2dO/+0sr/E7P/i6fId7TrIjdIJTDh5Tjh3ibgTjtdT'
        b'cdzV8zfvof//XH//nlH/7X//zHX/7ml7+don/473//z/9t/scf0o/0g3588R9//PJff/mbVSn0X/7+X/7Hv0zJFLn05z/9rz+uv49yepGzdkT+'
        b'w/ULofuf5PQiZ208+oefv3G8/0lOL3LWfoAfcvD+Jzm9yB/3p/ufC/cPcnqRf9yf4jvc7g/l9CLnP84F9Z//7n//0z/94z/bWkqmV/i7FOAHPX'
        b'7RVti3X7Q77O0XbbR4+0X7k91+0W5At1+0+cbtF+XLv/1iZNe3NzTW2vtvxkN5/81Y5e6/OcnU7Tennrn9ZiwV99+80P32m1XXfvy23dFzN8ua'
        b'DNvR8rGhaY16Cn/Rx4bbyulF/ueY8NMn8dJS/k3j/k1h+3xukpOcXuT8/GaspOi0yU9y34SERvRjE27l9CL/97YJD/Of5uR/z/+CEdxPqYf+D6'
        b'fURk4vcv5cIITvf5LTi/z7/uCMvN1/I6cX+ccpuB2fk5xe5N/3p/0GOcnpRe73h9KP+2/l9CKHp+D3Jtqcgh9yepF/3x+pzc9TdiOnF/lNgdD2'
        b'/ls5vcj/eor/3qf4d33+/TerLL6PqxVI3n/zErDbb1YBc//NygXuvzna+vab4Vjvvxls8Neq6XT0JfiopTdyepHz/Rino5Y+adGNPGhRetGi9K'
        b'JF6TdoofSihdKLFkpAC9GLFqIXLXQ2Y+iohTbjL0ct/Vct9BfyJdh8iQR9CUaH0seG28rpRf67+hJsluTemTjYkvRiS9KLLem2yMkWoxdbjF52'
        b'Ob3YGvRia9De1vgP4kzoAvh5TNXoTPJx/g+nFL2cUvIy//Iy/3Kc/7/U/HyOtPynr9tgm/r4wVGBpM/o1y3GdrMIoJxe5O9jsQbxl8acqQ6S3o'
        b'qBRKXl1LQRa6Oa0o264jepHDgOhIIy4Tu+d+BmHD7k9CL/cyvS8FW6l74/a5ynlz7jGic5vcgZf/YtlnWS04v8EZyG00Iv00J/0rQk3YaVF++c'
        b'Fev3+f+5SbovyvTDkqKiiUoyHCvnIX0uYxLK+biCSS8XacTMtRJ1pYoYoxVeqV0urd7AtEFf8A8vRszz6jTaKJqkz6soh/K8Kfd+e+O/zAEAFq'
        b'5GlMAZABfeRzzgJKcXechKAL3HL3qP/yS99xc5A/j6/p1bGAcrvQx2ehnss5bYTybdgzsnObg/PSPqJzm9yIEWouf4nOT0IoeL8aHl+EXL8VHL'
        b'PVJcYLHLy2KXP/GQXwQuq30pN286TT3RqPmpRb31a+deW25sdZV7JfZrdpFpRspp3jPnnmSkvFWuf/VQf4OHGvSLp4d+nRXia3SrX77l9CKHVs'
        b'LDyqEXK4derBx6sXLoxcqho5Xz2w8L+qF4eUplmsfT5mhGfLjfKf9WPEC0ZujDAnhdNG69bxeNy+lFvl00H4cSvVgY9NstDPpcNCc5vcj/PUcB'
        b'wBpYYYBfaQSmy5E9LAGV04v8MEXfS4BflgAfl8D/477+KrXOPTxSbdPnsMNKCrW2EN7z599hY79Pz7daj0lfuMle5ode5udp1xFGSpzk9CLnn0'
        b'nns91LL3Yv7e1ewnblTsXQc3xO8tv9Cb//SU4v8uP+SC/7I73sj73dm4777+EX8ItfwC9+Ab/4BfziF8iL/pAX/SG/WX+0R0mqBtC+pGpV+Ud9'
        b'+DLQfykd0Kh4TENYOI3BVtk0jfE6RrDHNajQBuc8qNEoekM+m88aC2k5196ngKXP69mo0zgvPsBSamn8uKZqvKSBt9VSmil5otvVW6CpICPFTP'
        b'phbOEPKjezrBc78hPW793P5/vVCB213udT2KiCR5Ehbzs9J4CsrigJumNZlIr5iYVP3sI4fRIYuqBZsXe8wot/nqhsa3RORI+iGm9y3nuE7zu5'
        b'76KebGG0NZvdawdDoKy+MsKgamJ7hDo2p/IVQJRgLL4tlhPqWTldt5oDZ7OemdTmeQl6+fwQI/GkEa9TeHKfbmbkTtaAXF7kCoEw/YfXf5Qn//'
        b'9aqbnUT74++70bX+Ow+b6/w6pFTHNJxrdba/VrHvu9gFfXJtytJ04UZUbXZVUmtxckA9TXZqxNfL9MG1Pxo9eV9eGjamD5T55yXaq1FNTSUldr'
        b'AZ3YdLV26gSa5129Rxa5WXg7xVxUowK/fZP3/TH98LihdxypGYySdf7pFfRpctpGTqhdnLf9cQr+p8x2r/FnlmCmNeUIDtQIP4wUOwNOK9XAeb'
        b'p0I7Co/tAywkaRCW+t0FZGr+B+2v+0CIXWDfxDCW2FIuG0atM5HC0yjegq5bTa30iUKT1DScLoTVSp0py4FpllTammwsYg+LhtNhLAVMDrKP1b'
        b'RuTjplrrfB3ASeZt5hZxZHwX7ZiT5oDGWVUVmyrgkrm6VfXnNrTGz19zLXQBw7LWbFk0q+AL1pp15tKfpajGl7s2TUKXGMve3HFIWLW6GVSiqo'
        b'0w1/9zNEQXJI/MoO51rciaQan0WpAroHcfCLGjfVGcx9KutRrzWM0TokgJhSjn+HIaOcs1PWi/xJbiYskbT2J08YWY6lRLseLr6lHMFGpQbSGO'
        b'AghBrTtxy0Xi05RFSH4uef+5mZqNY6fLb51EoeBMV1+9s3W5RBeff+xH1bItPfYeS3y/hLX5aKBFdMya0/feBcq9MDIYNlt3Omitr2Hzn1foAB'
        b'ReqYc67VEjEriLrCB++r+guEwP48Wd8yg4zD+UJTIT3Sve8w/bzMuijXVAehrPt5P4fnoaz03W59vHEiFdX73NlYfekZTIuGYJFUR+IssAbQc8'
        b'bjumsn4uCu+OW52P/3FL1f4dcK96Y9zUQ/cY64k7pnVV0FVDSwILgclZC23q/mAmWSfcMU1+NCJ6MJOsThDhTYwbvI4CbunM18GuME7asnrKxD'
        b'dcS2SMhxVsEZBeOUdW56IBrmnZPPyHogprcC1hk5S1rqQsPwXczjqvZAl0psU01lRzHZA6FD9B6zzkCdyWrNdGv1ddukwV+NSgKZpnxTRX7QV0'
        b'+LDUAE9t2OJH2hFaM2gA4J1ai9XWf06ONWn96pIAcao1aZ1uBShw9Q6t3ObaA5+vuqyn6V8JEKr7S9SRTJRaGk28ajSmcEqU6yDNKY61HaPA3N'
        b'JIqfAYCYjUn+vTi35uqqqObW6VY+eyqmtpbtP8XErVnFsZJRVwma6kaQcnuSvEaqto6t1nZKHqGsrzFcEqqe7d9rkXGhCuzTXHsbTwbXb+Tddl'
        b'oOv0FJybFT3Q3ajycI2taahUMSfqcZWtoDkFT5VX3dedHl5wUKs3+JVU0S3X1tL79c9fV7OnRWIALlBnUoqAeVlrZ1CsSdWQ+lQ1g58arbk/WQ'
        b'G5dDN/skWfu/kJlnLPErdh0wXS6jpskHD1cuiSS4gLND/CVoO6YMc3XSWLuCCjm+oZ5twznwqj6SIRoTrA49bBLp3BBy4HhhEji7e17FNzNSBU'
        b'31IalTica43IGCzxRfQMK216BWDyzLv08+gpM++SQCjFOlnOozuQyDenVaf+PPE11SJSqoSuF121Rbk26V2kJ8+Y6nrEk6e7wUzV/OP+KdGze5'
        b'o6rcUN13U5yOg+rXyXKQXMirncD+NuCiPRALZ0d5VRuIVWhd01hscTHiLjJFkEVOimyjuZUqBg9o6LrARSYdRMaUyFTs8ZsmaLNHdYjivC+i1O'
        b'34ieX27OW+mBxri73hg5eOTWZTFTiXrDAAXToAjx0mEaIEv10MXHuw/DF8yTtgXTZuiMcym5P0/FYZs/rxZEEm+ZNUABOn0N2/vzmx90sUPnei'
        b'W244k5zHotvSGRsquWAS9Tf7F3ENq15oBTrYHRWjPNtcI30b2fuznBfPsA3flXLOc2Hmy9HDhsU2sG2Gs4070V4DzbQrs5i2VPK2YhZmMkKl0e'
        b'b88jthAjD2kvUnOKTeo9pj3m0Rj7dpAHtqddUFuFTy7qgJTYFdvD29KmVgGhNQ9yc0tUodSoUp1HJN9lQ3njpSR0pcViyvxfNProamk3FUzsDJ'
        b'28e3jvqaCPXdMt63yDj117W/pnD8JLoqzyvXd83XLhmtwjsR70XcRwKUyZRX2F2sWqf7/lFfpdrWhGXEwW/OW5nuMAeAR47sk8QMjTw8Bzc4VY'
        b'EVkYmHMt6H21CSN3Fvi6msCZJ1foQ0YeC55TDbpVkQWEp2JHYRnykPBKWAUWG6Jr75YaDzbyqHCZhnIMpRFdTVE6HH3rx1Yohzg0+8StHjngUr'
        b'40bCZOYLexz9wcKpAz4e+5GzXBm1e1fAroNG8h0ekJoQg5+/RJkeeZQPzdQ7ylNuJtffZa7+iFbfamdQQ/xwL6K/ILHuuzV0nQC5v2nd5WB3Og'
        b'bcUW/zAYBosfpByeaLHBdrUg+HCqyGOD2qUltrS26KAk7iDhSR4ipJI4PaJa5HHCeYTUSFRDcjV3n8oK6DmLF7arPebPsCDJ1SO3c2gWRN9Bwz'
        b'JG6PNGFjespcauJySuHX15Pd9Gm0xPFchQWMzKHKH9FVkUsVJ7GA8X0jFZS91vZm/ycNlUX/H9LV5GzLGBCnm8jJ69u8jCZbKaacX583gZzR0X'
        b'E3cWMCupERIti2MUBgk1D5kVsX3M98+2kFkaDXyCeRvEwbggC5rVT8ZT8nAZWQLlNpsWGJrOUOxmfAWGPEN4/aYRjhimJw8IZe8j+XzK0L0kwW'
        b'Uhjwety+KS8XhQrkzgpnqILx8JiFaHpwKfljWmB/Sfh4PEu998nmwWDmrBxHZ8be415PDJAh/e27w8JBoM6iWqpuqn5Jx4oNwt9DF6jt4dWexj'
        b'BW+Alq2+1Jw4/jZz1ZUsgfQPWQxkORgV3tUCrnELVrdyRyCqv/DHJXasNnefSWJsitzdZ+8i/BRqyBodpubumz7K99/N5x3wYVczS3hDHZFHxo'
        b'7MzTfb5vFV3sMSdEbXhdDbGKAtvGmckVOIz5C5s6NeiZjrR217HntKd5/9ebMWm7Db7Hv8+9nX3eyjDNgtyXzZOR8FtJi3A7a12H5d27onD8Q/'
        b'um17evUz+/3R0X1uzbxpyr6cdClPwmNv566ByV0r95YYytRNf5iqn73cKaGegcl9z5Z2XbaJOsIEeJPtqUiENi22F+wI9I3WGZouH2jivD5i1G'
        b'cnIXNFvnoCrXXVUps+Qd61PJ62cuqgc669IDKy+TKyuZRdw+Oce0ZNam0VobZh3oq2WXwMdKJ9hO4/u9BOsxy1Qr1ad1LsCKsT3ig0n9RjpoJG'
        b'l+xZvtgf01FSsLejHjKhAaA5nCnBtotqUVlncI4dGyUiQpyFJIEI59VKL7ToNWVeApPvK8L4m90g918DME4vAOP0AjBGhWn0AmCmFwAzHQDMDy'
        b'l4fzoCmIF8C5BG5b2EactOcn5yR+4LA+mlMJCOhYGEIM4bADZB1rCEuQ9VDqUf99/K6UV+BHinF4B3egF4I27OE8AbyOlFDgHktHl/wuN/kh8B'
        b'3ukF4J1eAN7pAPCm7f3puf5P8nB/egHA0wsAnuL4ywvAXl4A9vICsJcXgL28AOzlBWAvLwB7eQHYyxFg//vUOFmYhKVPc5iznXuUaTrzpfY7Aj'
        b'5WzuQLY8YLxG6AhpY6UesP9Py/0RLR75jgMs7EcCVScip98INp46+sa4B17buB5v0364B4/82a293XnrUzu/9mLa7uv1lLpPtv1m/n/pv1drn/'
        b'Zi1G7r9ZT4z7b9bQ4f6bdSm4/2YE/fdtYLT199+M6f3+m3Gm338ztvL7b8YWfv/NCL3vv9VvZnR+0G3/ynK2ZFRaDKm0YKngoYj4W04v8t+bAU'
        b'a/ijZkw8fSa3opvaZj6fXv/lW0qQyll8pQeqkMpd9eGXorPuaX4mM+Fh//W6QHsSLPA7nvgd05vbA7pxd25/TC7pxe2J3TC7szvVDE0wtFPL1Q'
        b'xNMLRTy9UMTTC0U8vVDE0wtFPB0p4qGZujejKb7/Sb4xc3cU+umFQj8dKPTBCB5bANBLCwDasoPTllZzR9FPezfmr7SafzUzT+S+UVMrvy/t42'
        b'X0Ei+jl3gZHeNldFTUR/7a9MJfm174a9MLf216YRknHE87K+r0oqh38ZTTQUMvBw0dDxp6iTfRS7yJdvEmfjko+eWg5JeDkl8OSn45KPnloOSX'
        b'g5JfDkp+OSjlJR4tL/FoeYlHy0s8Wl7i0fISj5aXeLS8xKPlJR4tL/FoeYlHy0s8Wl7i0fISj5aXeLS8xKPlJR4tL/FoeYlHy0s8Wo7xaGBISK'
        b'LYKlVJI7h1K497lOYrMPEBaDIGt5SfeF1liFhoOnmSHyi+lwdHvgIFQYw0IsPAas1ZGij+N2I4GsSBy2Boi+FnzX36rnaA5Asrc8kJVDo4LlZW'
        b'LcPAVA9f32CgnywPUjmNDcvDVyuVBfI8UEsdXqaYh1W9BWTdwQaAvMFQAGnUHp9nqDuyoicGnA+rLBrRMViVw72T8k/WB5Ee8cyeaPbi7Q/OAM'
        b'e9dhnChKkfSEYKdSRJA26rsSbkrNC2mhmKtP5BSMLLrygctxZAq0ljcV9SUij0ShqSq2zkrPcx1B7lC0D7/GAx0HdB87WidL0NiuNnza/zqAnR'
        b'tyxQ7W3h+O9XXRB6lFa21tAb2sJ4pZXcwVVZU/yJECeK9l0lrhywAVf3yRVdBtcpIqbd8+ouWhiEksAq1NZ9NEoO+zzbYGRAg7E0kzOZPGkarB'
        b'EgQLEsPbd0kAA2ibxab3cEK1ZtN0rNFHgrtJLUawg+EECq61JngCk3EkzRRdbvTCGrFJIBiYgpu6kUEG0K6aaSiNrzSp6VyxiRDUS83DEhoo6s'
        b'Oz82hr7A4mn0CG5ykGDntCMMmQNEYLpM59mC+RxDg791L7m90YwotCZ51exdQlYV9EQbmaZrbGAHDlwh+cJl3u+WrT88kCjconeA1zK8hS+y+x'
        b'Cx9o2M5WakWk77FQPRpeXQek5G+SLhe1XPjZQLWDSae2ilo5lSVUc5BeiYZSLm+UPxWQs5SpnQtlq6bu1gQeQ9S+233COw9aDtSLXd1GkFoKtV'
        b'301NWCM1zaXtEB2QarvWF4sPEC5ajsJIZSzYWAeNkq8Gtc748OAlMhYZb2N6X4rWWX5BqgeimMkShkrpZb7YNXwJ7DKjhfbqyi0jBZy2yi3ztY'
        b'iHBHPLlDQQ2YtWx4OqceWWYRvyG0eK8soAkhqy01me69nrKJDmthqKDGDVziUz1VVqkdqlKAPJlkmGI9jSaWQYwvYs65wij49WIuagkfji6ZJI'
        b'j7OUmJ8EgD6GqD3skKs4Yn4oYCayMXgAIr0oIpcUl42DVDOaadVgFMmAlv7iGtl1lvLK3AAlj6kubs+lsRRX72DwRc/18ahjZ9VYvYfvU9NsRG'
        b'ijaqtpbTRI1VSVoJPB0IvNfYobU1OqmdA3WqmMcLxoKaqv+kmF5b+T4fhGnEltT01thJWk+dYHUtYaU1OtaBlp4lXQ/GovZGodjM3STfP4jAQy'
        b'TqGTIJsQpcVVJpBN6KvMlVGBTFG1hUBtkrIKzY+igUmFVhkWRVqeoRbcGE/CHDWt3JN5sP+QUgT0W63JxSY07xT7wLtRtRjxwCdpwLuDak0rF5'
        b'o2M9tQlMgn1BE5jhULLaqvEqfEbCqiht5E7SpuAD5vlUKifS2AbJ2goMu7XIVbxjt044BSL3KacBWRCGUdiRIH36CxfUAaKvUjV8kcki07MzH8'
        b'sq7FJaAFuLiJ1bkgqiy1vnOs4BazsXoBuHFRbTW4pkjrpBbWqtuN37101vSdR1wjCvmYl7S4RJbOWgWE8OWVEK7Zef644xqPUYO/IQYHWZXDYE'
        b'MnrRweaDkuzdWMYYhvv1stshEr3RbH0ls1mkjW0J7mRqUwQmpXaZUmeIFqxXNUwR3VeplHGuJNUkU5jS4k0xhPlSyBialq7xgO+tjJqT540n5S'
        b'U01diHrQe5xrGq6In8kOyhpdXSOmanNpkmBeqq/pxQECr3zpqvtw/OSlmrYh4NHzSrs5L+PB0mJ1dt1UyoPLqilHCMcBtDIxKwXlSElVawfMKV'
        b'ZiJ3kF+CIZlNaIET9WmpfXydwHBDiulP8sZYq0WQa4H4SGQnXUWMy6YD5VR00DN0duLwWXDUBxZcWdidGzhvEpdCBb+gkS22bTT2sb1fjVopwv'
        b'qaDVqBqqz90SZ0adwJRBYXtWHTXNgAHGWL1AyhmtYUWppYSuUm48t+HuklXq2ivwYLMh14RqieRjCmDL3MC0ZI+WONXv857GWgb3YLYSTK+ff/'
        b'DeWbwkBaspm7aa/lQkh82mrRZdGyLGUsfFQu93Hq5qCkYSoNpqVuNbHmZycTKqeK4ordk0wTIkGHNKnchLRmrVCRhEIzQr00pA77f0UU0JvIaR'
        b'mTm3CgUqs0w5yfOjNPyeC+QAM0qZbBXWgcesEnzzoaW78gwAlu/K6kAs6gWr015Cn6sEVCmV3DB/2Zc4gdnjlle1b5hGJcgDZ2nxEjUK1Z7Fou'
        b'6NgUdfVButfmdItFw6Soh6bemiWkcBX2xx9wToK4p7dit9Ed5eIbHT5pT4YWIsd7Gqv7iLl0HyonjwfbRUIgGeqqIsKYNb9uAyuWDYSVpCGqiY'
        b'k1dy4ng/9/Ocb/IhW7q5lEjlUVwRyeA4VNkILFIoAXOgbWoDSDQ8t6gK4rQsLdSIAx2jwYqWwfQcDaW9Wyy7j2BuNeOnCijtNs47mRasRKI2s3'
        b'0SoJA1zrtppCYBXHkaz8sJVO0a793X3Cl9YNq7Pv0HyLFnpOFjZEx7t3JbTTDrHRdOCXxe15iCxBH24HdtDNjrlJSzD0TNZ2QOLZZ0et03p85I'
        b'JmrzBSPNir7n5MiO+I6nMgq1xIZ3ql0Smjg2lmpIA8hWDw+mRm2gnMuIhIpL7SyyyzhUqnV4FQSPKFvH0VX/fxt8i4HP5cvgqsWj7tPyeMOldd'
        b'qNWsF/XzEVi9HfR11TfdMeEfC5O9unqsKpixcKvIKGv6feAKyTS+GUlgbagWb8pKloB7qpBRcTxXWvOoeny5rj2GdLBoPdYo5anxozjkk2Etaf'
        b'RGrfsEWpWQBjYPc4EgMuPjWbqQdzz+kSS+SFMKZEkU6yIUpctC/RXDKiRJvJD8+jXXGfyE3iDImyciOI0rDqvMvTP3P44+LmQS9oaZMk8Spjee'
        b'ceqPScIbHUlOI4WT6NBmDWct6EKqP2gTkSV8AL0EY6fuAZym1XVm2kQEXfnFv6IhW53894RTuBR/U16pA0UhXKtBLDxmxmx2QBjJFmxiweYPDJ'
        b'6lMVAqiPdvlUROBNDEUwGprRpVQGV44LVQ0ZvBaXYlkBsoRexMA2PMCEamZt5ICAaKpY6tR7BbyiZtbm/svg01yztAhaaaZXSpIC3jKbcWcRxT'
        b'tTpgWvAfqgmWLJUpPEMdEioh59WgNAL6ZMQfyaTXoekF1TEiB1tAQW0YMTzng1l8XfCZNqrinJ8Q2MjI/KiK9tLLySU9txanLu8HFNqeArus5o'
        b'21pgpFQPaL78I+7jbJrL40uAZlQjxik99rmRkKwDO2+YNL9k+apx2JfiaNwIk2l2bpDs1DiP5uLtEpk2m3JHBMZSjcYMCgiD/u3+gIG1UPEcWM'
        b'QQKrpLKKNxUgeIVzAWzIlqDnFOqacsq8OFvlp9oKkDwDAuzdGt2cpHFrF7Pr63EdlW3f2BL2+4tM8BMUG24RgCxl3dH64CGJW7Ko2FtspIto4V'
        b'yQPc0khcAE6imy2y3Ka4cpbOaNp/AFxmOe/I3q81Epx4BJdqeAXxs2PX8NhIahJZUVeuoHjzoye9qfWfeoY0h1PQVZYMuFk1WzDuh81PBtZFog'
        b'w4YnX2pyjQeo9vRyW8hM59L5Hbyih8aDoiNCD56moNAtJazr46hSDBYyw+ZZH3IlnWABgBkn6n8ekdxYSG03RP4wjJrDMXNUHCrgmbjEhwl6IQ'
        b'BBwZqii60V/fpkCti1WqPdBFrDz0Q8CnLx0xpt1X0XXZAKCtRAJaMaJSkQY+QA2MvuAOz2nXOAkzVTQmpioS/ATLs6XR43JRpCITaLw0TFtMFy'
        b'rF3aa6YtpwAZw3zL5o3kDg8TBrMtS5okW2tMXiJwe3VCqzxf8Lvk7BiiulMgDlrgJSI7rrYvIlQI9mcOXSEmLaVev62YvMyXtb7B/gxL05AYvA'
        b'iXvnnAHq06s1HXXMBtwdMx0EA2kMJ+udFobsiHorAcZidscL8PeKgi8CNNNRylRA36SLoZcuhj9A0NtTAZNlnkYEwFByBMydmtIgys+DlgyfXB'
        b'ucCvEQOlgOqgGawKu0oxZ39K2uANCyFGeNymgYLFIqrYGBcA0QzlMyoHJGz9KzQgRtgrX5r+bxj7fI1masodWngdIEiOrpG6X8QJU6Qrmay/rY'
        b'IWvftwSWkvkVaNbVq2hRn3l5JK9UWYDfOjZ31IQYRh2dK6vsABEVk7GAZcqQWlmDCnMoE3qsqa9KAcXkbM7zJEtU4H37ZtuSN+igDr/FiPya83'
        b'aWSOZM7M50iVTOxB9x/08W57LMedqwODdJAUDoFM7UMkcE8E8GZ2EwkeojpJQhP7YBdxcEF76ORqBSKMsgh+5KLogo2eC7PKgGV4cMvvtV3PF7'
        b'cFwbuKSMVMGQauySMqIFNRBv6TVBXm1lF5lOGcAEkuN4V8sLgG0gx/L6jnu+kSbW6Ib8v2TmPswtUsGELa0w/VFAJEgO5605NwGzufTC6iqLnp'
        b'g1o9CepJMO56VaClx02ZhfnzygDufNaig9n+al0l1iRMJpwVfw7Hl8Xu0Rp+YVcHQZrJXmWCMCaUO2zjMi7/jAV0KqF8wlfoWNkGy4xc6Q1XuZ'
        b'PrmFZJHTgS/XcTy5np0LnArCVToZ+LRZQUu/iwu8lgQcCCcD/6o9SYHXaua4xx5qxH74C0lBPOKauGCgWQ0ESymGH8hQsKsfjKCRU1Mgdyb4qk'
        b'sNtFoTIDwX9ZKsa8F9+agtsMIQjMZGnDvqGQ8hR8ZOvyT0v2UHcFRKgqZq7X6b4MebWMULp2irGjqWRq4trAsLHLQNDbyyEWnbVPR5ahLUBHng'
        b'HcUxzT6BlxZdF4zvq4ZSh6aZ4WZb6RyggE6NUHsnQLyuGz3nhIxyw4zOI0f6jmG+9CaAst12eWol9O/55pfvfUcuv1pHRxyk88uvgF1GrPVu1e'
        b'c46hdw1KHYN4Z9LcoRCjAXZ5af0whIzB05yqutC+Dl105uUisjmW1u1LWVDDzKLbakJcOO5l7QPCgXWBmjQqEOC+i6SwYebSWhEVO0e41JbzL0'
        b'6Neq+kWXqdYzp/zTFRGHvJfM+C0XoHbaDJDiXz39AIkgQ5CudnR5RJmmKOcWLeiO2TAzkV7dYKQ5ZYBaJ0OSTiuMOthjurNlxdDAtFsyIQ+wlA'
        b'yg1SSy2BuctDbU+e/iNqmtdSwt1iG2RG82X/3he2th3Xu7gj51G/B3vGdBYdB4wLoYFw4AFe9XoNY0IHU3PGUdKVLaZydddqxtuE4TGquCBLUz'
        b'WPjSypsnrvko/ImNvnUuYIH66YJVjlg4RQ6tnCMQq0HIsZVEA3VQUBv9apD4YdkZtHI+jgv4QLXPJaG0KDm4sowa801k8MqlDgl8hVbZtRIhrG'
        b'T4ytUdqLa4psw6r+x1/OF9DBePOlasbZyr6bZPpWEYyzkwJcFmFpoQTBU/T43zvqYKtLPQWjupAl5mbePBnAoYGkOF50xgDs0455rhyxguctrn'
        b'YE8ZwLBPWyKWcjrGkOd6a6iBhDdyKag0/OqQwS2eJ8V7GfYCYsreIiNLiZ0arw4Z6+yLiq54rn6avYTeZ23YZcDlTZ+M6cGvfh6gG4ax4zfLJj'
        b'2GSNvYtcqP/B859HBVOSbY6kPbr/QRC5ANfcg9ooWpeNG/YXTzXWImiNQGRkarYadRGMgsyOGHdRDqjeUIxNElVHKQQxBXJRV8pLUA6uYzftrF'
        b'jkGkz6z+JVg2yE8f8/p1GKqrMFyHakjT6tIHpeR9uOAi1dD6VLjI6XMkYh0tBtIcirga9lVG86vx9dU8KQ6bZ/BHbE9MBkicqrEMQk1PtKtoce'
        b'hxiQ1YFka7I1vsaj5bBDZa0Q05yLHr954vluPiEsvvHYq3zFSKDWG8Q3ZKoWmBN2HhnGpGN1VjJtdEqNGKZzlRIZP3YSEmQsaqo/JWFTfQhIbL'
        b'k7WQYGMYywI+21kZMG+AvDvVy7ctT24Zqp7o4tj4ngya16SCbsxUL+d2EOx743WfqRTQh0d3pJD3q3u+a9MsnwiYED0+Jboi9TKCpaAFaXXqku'
        b'OYaRlVBCWRofTm4djBOjT7l2K7U3KM3jy+hUBnIt2KH3mk62dN/VVBfRwNozcvooH69qj6ohRRst7Uxxt4fU65odNWAlbGpqPPKl6o0dgygNry'
        b'6QR0F1q7rOUsIMLqfX3qPNcIvKiWJmaWgFry5j75Cmij/j5aqINuqnVhjsp6yrrVroEw+YVUczLvDzvMgGpfdWVNUesiNVJXlzU4rB5Gnm4taq'
        b'PkPBBUkUNskDURb076eF0lvpn3HfCp3gE2J3hbC5jmEUDsdCHXUsPfuvrM5x5r/6h5JHmKkqCVoFVBKROaM8OvtUoJjuHad3M+EMuGYdgWBAu5'
        b'rM1LgxoRvtZCygUtzmyhikUv1XAjKZRpdgyXgHo1upoiC+rWZzCuhvamIbmYY2z3wnElGrJpJiV2St12UPeeNGBzOY6reif7x/2aYgIJSPomY9'
        b'txbtZRXL0NNEyalkkMG2SJx7JGfJI4PQN4CdtID1gdGXwLBhQNvsU5w/kwloJWCrwQZmYNwQWzr47h4hrbdzmES1oHPb+cPepp3Bp6y+b28bv2'
        b'4hvoKeWnpxRebkG3boVc3xJzv1CQyfuOFWlxjXnfsQXsejb1NdDSVIcUo/+GWcreMT22HfuqeUhCl2UDYwXHani2cqTBbdN37Gt6iPkZzzO8km'
        b'hVAbrODN3UC+q5tg5h81ceo2JbQh78uoporOZT5fuft4Z6XlH9vJluhpFBr0ADK/E6lB9LxKBKGP5EBlWaOro1MMjikd2SMxqSC64EbzsMk9TQ'
        b'HFynyrSn0X1texjJz2fsaFwREIpmsWGWVukqfJ1sh24KEH4aXm3RRhy4tUuEbxHjS2ItPEsN0+RMyd1CONpZ8LN13QInECB1caDOake8bV5XUS'
        b'nU1b1uCkFE0RvYrQWfHl/hPexIEyXwkU0z8FRQw7yuRadBLbNTC3KioN3YwDsZFjOzw3fIz3y+i9ZZuYD36J4rYzdNrY4+3gA8jQejK9WtSVMx'
        b'CRBWz8yD0nF2rsGaP+u3Lkm3E+u+eNlRPCvXg+ZQMXxdEiOZZ+xDLz6H8cydBMid0lV6XUAtNDuap2enf3o+ciXJxgjRRHZEzyp/jz0RNbbfW6'
        b'zZdqrwXp8dg70joqRHw+xbS8SSR2Cy846IqxoZPs2TfFl2HRHXPhzxZdQaQp2G2QErK9HFsM+iZbPQV9ghcKuyuySLr0oiHR87VmUF1wt6mhfa'
        b'0TP/z45VMZ6RT6Yrw6nUQE/HF0alSEB2sCNUVpILNp60PFaCb6g4b3oCMdjhKSvHBb/MtD8BFCw7PmVxVzKULiXZcoWyhXE3y6/ffi+b/BcbOm'
        b'VaNLEQgB2gormxcKFBMAatNlioR6Y4DgU1P2Vf1hRJEL29ZhdAden9NecLjfLU80491u8tQC+Rec8MUC9s8Iv5+YEEg52EbK4YECJgpyKT0YCi'
        b'dzqyMk0p2ELUcFjdW4gF6ZrGUZlix1LN8qQqoJmpkWj4JD9lFuBsWRi+Tl9FDhmNwDL6nKHsMU9m+zdnWnkKLxxGQkOuK3x4O9LHE9f6bjkN8D'
        b'IKwCpUAXEqs7sCmQoYtuxt3hE9IbvHTNNyAovVm7euhnGoS6s1vS4pntoX2kBufKMfHVxZLrqsR0/YduUjg6oyqIGM2DCZnaZquhngLBfPfjCH'
        b'mAA71mAuRUFMfAY3kOliNfD9GnAdFcTN2REHg80F4IdMmZMcE/b4RvEu9AOUSrKBDlY2E52mTlxFBcSl2JEHMhdQNEEu9qrRY5NcQx4sjl00Bo'
        b'oqGqGbNjvugFLvDFaHQ4pST/CmxVKd6D1teBZlNxqAtZpXJjSSPVpyfR7t+fmqllmfpt4Inp93CP5aS6ej9sELv9Qi4R17Yr31IkhmefUORK51'
        b'B9IdnlrvmZ9Nlq/Eel/4CHSdGFk8YCZhy6xLbwA0zZZan+cRqOpnz63XVGM76Cu3voI+DF+pX02UP20YS6wvpqSQ4WFPrc+9kQNcgy2zXlMZQG'
        b'JNw3OCY6puZWEZqHW0at2RSjRPPbNO03KCTafVtWw5FmSyp9ZbT0CrWto4p4s57/OR3nl6pc6lwcbUmnww8NenRWZp45VU7oCe1RLHpSLC1+IL'
        b'ckiO7J6WPF454F7Qbc3AnZY/YODi4hbucGf5w5Oy7PEiq8vwumJJ6Sc/qOWOSelLG3hXK1jsEkIEbAnkXAU0AlfGv/mO0TlzDpuVYE4xwcyeQm'
        b'bOYD5sSbZ7C/lLJkoZ3eBUaZyDRqmxkI/LFREcBAdOrV2WjEzB8h06dx7O2+h5gnQp7IaEbVfJzpYeLczIfff0aI8gErYEKa2sDwGZFr7MuYxG'
        b'VHXQgu/Kj1G3DGlpcwAGuMpSgQ5FfgoNOlnx8zT2XiU4ZM5iMl0IUGjF9TtpA06yenEn1QH4RtmSpLRMumDyW5p0kdl0eCGrUQuqRPmiM5k6S9'
        b'BkOXQhEyLOtXzp/HpmMIB2bM8rynMvWMqUOOcYPb76zWYn/b4/0TODlBPgQmVLDdaotTwzOC06kF5iywxKzsj88sQg9VoZPdE0Wm2Ri4UtLbjo'
        b'nsNybheDqcDPUIqcNv0eKFSl1qZ7B99W+4NAyXJtOAeACntGcBHPhzO9ecEZKCLm73Tg1Mvg49VxH4Bzii0XWEdPgj4wX8WIwbGxRCD1HkEE7I'
        b'nAqkXN4a7esfgWnbgEw6p3wTVamFxKYPPh7swnkhE3tCW/eos1PtwdscyBVIL7Fdi8O1A/pRrzdVK755XV10Rwk7p3UKnlGVRyFoPodDmHwbeR'
        b'e7+daqHuKenHt+laGQGsy5YCk9ZAwQB3h2tkaeiW2ScVqKfuIU1Qo8Ddi5Nzq/hK5YQZkYuOr8wPOLw89VMCXQCPKxcKNLcngJhLhkLRWQjQAf'
        b'5Zqx5m3EvVcwlljeyF6sIhV86e/BGOBqolfvozmOk16n7kfNhrnu/JI7QJ4e9cT8jj8fB18NlUii3LE8tqeVymuKBhM6gOGBlNg8oAU6SeYgkz'
        b'7m3KmQZHD1vSxZoGCiXEshjEKVoJYlkMmQspxqDkuwxZSmTS/s5iEMOXtULk8cypiGUwFhCiwu/oVwnwh8UiVw7DeSo/Gaktg8F5CIF3VJOjlo'
        b'4+Tqd5IDIeuVIYjUKiSa4Exs3YuCRFLZwASBPPXvA08RoYLTU1ptYMkAfvRJ9L4WCFyHdZaQKAZvnuC9NyiPWIt4YZI0e2c28Ok3MCvPEes28p'
        b'UibIVVU6Lab6NP/EQ/aS0ScqmEEAQlC+a0od5ve4p+7imvsDjCEesJdP2+0SaOcFKYBn/yonnYdzQgPqJaWpwuHWPgzVSX8eI2pBe3LI9YeIvb'
        b'NPGkG3iIWk10TE00GuusDQhUmumkCnfuLHVap4VxB8gOdpnzuJpZTCXnQAMqjihYErBF7Qi5pP0LyqvtxlCkhIDYkshFfhE3V/DkT9K14YuCy3'
        b'xwa1ePRiFxR0lZExD0A3IxaPnpYBPZIcIk7kkgp4Tw+3ZhEA9RYPuE7LALUjuEKuczcBKI1YyHW6zPEMFQu4SiTDE7lqOFMNNpWI2009B/NNvM'
        b'6LeHRG32nA8ywBOS1XxHVuG6CGr1qvMZjRCxXbrB0NQDZwWSoZ3ndRphlzxcdxYVHF1XopPM1iiuucjFvRQoqyKjwIyNp12IWv94AiCVhUXq0z'
        b'egXbxqOKc0RBZ0bJfrLVhG5rycrsPR8eL6t4LnRGWVSxCxfQ38XDir2gY9srdrwC4HYmeFBxnZZg3RQ/au6NPy+RQsVQ+0HxqNmqqxNwoWuqga'
        b'4bujF6wB6Lh80qcUArSnEa+izROhaPmk2t0p/KwYJmF51puGx53onBEewRs6Xf4IVVA+MBOykeLVua+AGSFIsHjWx1kx95BqmOQBxcgqEsHg1i'
        b'AA4SCwatzmMhrSHVz+35I2A9EOe2pQBtlIvZtpQB4KtisaCWKNBPiAWCuKcOqvjEyW0XadyzqYmFgdaxL+D7DZc4vfkWIy9ikY4ykpkTt/dp19'
        b'CBhd/cfV2Nb8LYNS+4TZGHRizWkQm0D5HmLOQOMn68jFF3hvZV0r67IYTSBnHmzuwsRc+3rOaBl+AWSvM2oCsuG7/evHqUKxT364UDRFS+2QlB'
        b'jFDcr38QGlwitSQAb5g4OWHoZyLd/brnNupOzI4uqPoUYDmaJ19Blwcx53Uhf1JHUqvaTAVgssWc2HnsPC1AxyvyVMghqSAOWGywH9e4CFU6oI'
        b'0VhyzKhTh9yPQMGBnfthlItzHox+E+XEsyniotXyg0AXRS2Zy4+dAScWj5cuLGENAfxN04jYYQvLho2WbI92X35RTbF3qEXPRS1ENdbyYvW/Dy'
        b'jfKQWb8b1N8wk9u7IxqCmXz/licjQ75aWubHsZS9oeUCglf4MD1ca+jJYzb56jMUTPnsJjktRol4z4usY+QSiAKymeV5xGaE2a1yJufHC3e1fm'
        b'r8SNVlMzoFLcZsJufKtmChcaCHVh5ZfIe3lOF1zdvBxp2asz9yOnlg+efvZwbgRTbTqqQswUXKbltN14qjfs7eQmK0gNnKXrO5+AzAEJgR4ZS9'
        b'P3HE2Y7Jxdgbjvvsx+Q8tWsBzZXsOOgt50ea4Y//+uP//PIP/+t//uMvf/OL/Kevv53Cf/jvf//P/23+9x/Sj/SDfnzxH3/88l9/+ZtVI/Nf/v'
        b'5f/se/TMkUufTnP/2vP66/j3J6kbN2df3D9Quh+5/k9CJn7cz4h5+/cbz/SU4vctbmaR9y8P4nOb3IH/en+58L9w9yepF/3J/iO9zuD+X0Iuc/'
        b'zgX1n//uf//TP/3jP9taWk7vrU5idSq//aKdfG+/WAvNz1+sJ93nL9r36faLtWH5/EXbJNx+MXLzz1+Uufj+hsZOev/NO4vffnPKsttvRmF0/8'
        b'0ZUG6/GZfC/Tdvm3L7zQtIf/522tRzQ8uaD9vU8rGnaQ18Cn/Rx57byulF/ueY85ev4qWr/LPG/bPCJvrcKic5vcj5+dlYVdFpq5/kvhUJDerH'
        b'VtzK6UX+720rnpdAmvP/vQQWPuB+XD0OgnBcbeT0IufPNUL4/ic5vci/7w8Oy9v9N3J6kX8ch9vxOcnpRf59f9rvkZOcXuR+fyj9uP9WTi9yeB'
        b'x+76PNcfghpxf59/2R8vw8bjdyepHfdAht77+V04v8r8f5732cf5eo06OYlJ7f4SWI99+cMvj2mxWq3H8zTP/9N2/nevvNkKj33xwH+Os1dTr6'
        b'FXxU1Bs5vcj5fpjTUVGfFOlGHhQpvShSelGk9BsUUXpRROlFESWgiOhFEdGLIjobM3RURJvxl6Oi/qsi+sv5FWx+RYJ+BaOj6WPPbeX0Iv+9/Q'
        b'o2k3LvWByMSnoxKunFqHSj5GSU0YtRRi97nV6MDnoxOmhvdPzHcSx0Dfw8r2r0Lfm4BA7HFb0cV/KyBORlCchxCfylpuhzsP9WbmNtOuQHRy2S'
        b'PiNit7jbzTKAcnqR/7m1CPooQiGX8FLfG2rzUR9yepH/3h+l2+L7q8Z5qugzYnGS04uc8VffAlUnOb3IH8FnOCv0Miv0O8/K76kYrTdsG5VTp8'
        b'ztqjbLiwhsJRfalRx8V6RxxWiEBuhROOMf/vVJTi/yEO4HyoNflAf/zsoDzaj80OLTKr3n1JKRDefR2ypz5Mq93ybiT1O7fI3WziOLQ5tepia9'
        b'TM15M++nnu6hlZMc3J+eUe2TnF7kQFnQc3xOcnqRw6X7UEb8ooz4qIwemSawNeRla8jvvjW8zUqvhZs15OJRUh7fGc79DlLeeMqrY4C3bs2tcC'
        b'7lcaX6Pik1Sb2JMeUuQHtPC5qgPEm3P63N6RfT5byArVAdbUy8LbN22KZBq7Apr5QsHa/Xbyipd8llvqO1xNi+ndHhf37y4vmZ/1oe2sLGtLXV'
        b'FDtbQwLpo64/Ol+jt5/wgHiQFGsFzlJH7qOwN6PYvlTxhn08ci5ew1FW7Umqn/l04wf/LXddCNPWaxpGtwE/9f+7a27dxnLNC+JrkKfFXD/yfb'
        b'3+2V14J1Avi847rfXCVzefPI/znrm2rsXukQL6N/j9z5PDM2+/zgx07bM9Ob7l9CKHZtrDzKQXM5NezEx6MTPpxcyko5n5exkNF6cNtVWV0a0Q'
        b'pMx/WeSnjUpePevT/09/GqwY+rADX5eM+07bJeNyepFvl8yHsUEvdib9djuTPpfMSU4v8t/VzvySxQbHi/LQqi9W2/reV5Pb1fvu5UBTso+pt1'
        b'vqldpccmvNtbwcCBIZWe4+AzpQlBFcpJDXzOQyT0Yuf6oiP6/DFdT5le5IuuISh2WocnqRH5bJ9zLkl2XIx2X4bzGs48n5bW4e7tqXwaaXwX46'
        b'AIRhLSc5vcj5Jzbg7CDRi4NEeweJsAOy01n0HJ+T/HZ/wu9/ktOL/LjY08tiTy+Lfe8gpeNmejiQ/OJA8osDyS8OJL84kPKiDORFGchvVgZJIk'
        b'I2qVIYgMBj+XOr8rfHOoL0Q5yo5IG0TktZ1BbqeJKeNXSjXLTfrdIu9QYeojQg9x48JlgsFoGaK6nlbpRdfHsGJecaiTVE1lLc0e/l82et3O4s'
        b'aMSsvJcBub43FV80LWBAzaWjFKrVrKn4V0uxTYT1FF9lQGCErDXSMu7Raw5jRgsEAck7melX58+f1VurI8X3s+aDuQy4ULTCxdmIH09SeiIOBL'
        b'jGUiyDwRA6wxqo2rAjbFDs9vLDuFNLaG1PulYF1TSRHm0lc6AU1+W6SuciWbWt2NX6ML7DglqPFjvA/dCiUEDGvZZso2fLJ/ey53qN/bt0vU5L'
        b'C7Tp0DU77TfUd9PXbMoJDJAu2bXCKD5Nq+FWhRqaC52nlGsoyrEG2dJjtR95/6CUp8GJvmFYbwUCrWx92UqXhITKK5Ea6hFtyzfnnnL8Rl29rc'
        b'KG8MYRyE0Kki3SASOtvH+8t99rt/5TamytHtaB22Wt0CKgPTP/0CJmTqHqg9cKLYig5IeWyyaO1IU/vEIxtspkNcOZI/WixayMTvqTIlGX6BqW'
        b'SGJjMZ/WEF2Z9XKvMn1UJBSt9B2huMc6OZdO8JbaBdF5FW+cHtbbNZe8YlxjxZw+woqLUhRwSFlLkJ57aE1hrZurM1PfJdrT1Yl4Pwm/rOPOVP'
        b'iRANyAWIV7i+/NVhrXEN2dt5grhXKcYeNYzdLiLVeErUWKYTX4F4FgrB3TxVdbBSXya/WxlTB91nP+0JbZFBrKW3Ri+XagHFfX3gjEh6JLz8gZ'
        b'bs8gY2Np6FZE3r5JgIyt+Tzdi7Us8taIexwajb9RDXRSFmAuaaCqZFt1NbU4CmQde0qLklWW2Whk9OJDWyHFykfD/K3Idqhj1oUngCXL2givts'
        b'+BHcdwgKtCvcYPto4Dc5Ro9Q1K1pByFZ6vtmT399VFeGe+csGqU8yg3Yr6mCsgHYoQ9SAedtZ+FsTpKdx7Bosz/zDSyyelVf6hY5zB043jKwxI'
        b'toM4i9mtt+evlTY6oPvOutB6KixIJnYOcWB0tmjvl9QW3tuyGeknk/7PgP9qtySB8s/b3y5GZTA8egBLGZ/t9Fwy1D79qZDsZzb7uYygqqzr7S'
        b'LCAarK+t7Ok4A5kO5521uunka5T/pabCuISfFxxXyC5xCx+xGgllfDFfzByGI/riYoUxkw+PMaTc8EOidavMqyJvnz52FNJwIHlGVMcs+CXszU'
        b'Vc7hFC+mrUr1ur3ndYs8b1oehGTLA4sngCcO1sZHn6wJmOymI4dky7TIIjWJdWatkqK+sM6s82yr0YK2vqyLsraD17cWdVY5+7HhrCfrYk+pFF'
        b'5D1dY8jgLrsvdj5ZZrZEH2fqxz1goYkLWg5v6OfpVGI6X2HJgz6g/nTyu9gcu6GbYdiGzbUeBhqZZ5ojyefYOqrR23iPgmYCuHnY4IxUepjTWX'
        b'QIvcCFXXjqRS4lqtunxqnVMi4AO0nWidqisQqXo70Xnc5MAybr1EpS2YQ4uyRXFRVu+cIFoLaOk2sAGsleg8Y3pYr9ZJtGbOoK2bdxKdi6Gk+A'
        b'26jDqV2C3YG4kWYnTZ2lWDJNDhawB7nqWF41ArEocTIGZua6Es/qynadrsoKrcRvAummUqyWgjP4zTpitlkXED17jZSSVzb0gki2juMtaWMrpU'
        b'R6Qzg53V7NhaOcoeWixYAnLarxLWg/XD/JqnegNNJJoHO6ZBArS2d8WcH8KgyZm1xVz9JzgsGWuLOfUwOaHR80o9zucRXNAQauxjXkvgtosOa5'
        b'QE5liPsrkIOS5Sy3KkYCZ1tWBAW+5uC0MauGQtixpap3ZbFdTiB3UPInBsytk97AXCEv0yX/ojxtY9fiA9OEfd7JceVkH3iFfmBkRGsNWej7HJ'
        b'p0AxY70avxrV+DlXz+EHH+LVqbEAVilr1DjdygZGTu0WkTAJZrf04PEqDKFTj7/bhI4RaKSGb3Qp4KJl8y8e+LCkxjWpOeWp+qfTmaafRt7+ZJ'
        b'c+Hj7fdXR0R00szhtFPophkz41X2BcHDbpJTfw/t2pTkPrleE7v48Wb2gNCimDtkPDg53MFQqVjn3cGDwukfdhysH/th6Fi5KogTsWjduB4eKr'
        b'wUcITVnoeuqlhBqWJ0fXzHOwokstfE81g7iWBbGnb2vHeb6LVsxrelADPnN9x0KYRD4NSt5XvKen207pAnONwDRDFsfm1c83oQ9ZXG1kftFn+0'
        b'YLY0ui/OgoQxbJnpad9016vqXaklPFxv1FFsxePnqPniJdnfemrRN8bvLGe5eauX6ryiIKOH8cRFQQTxdZNFcaddA/1cO5hZwr6DN4TN9bM6g1'
        b'8nju1O0VtHana29mxi+7/Oo0Hr4XeUS3T+2BX1Wt28HP6fNwLll+wiSXgCzYEDvFeyS3zcOuooeZem5Gqvu5/q5IrvO030dMtTMFAivySG7NoL'
        b'mCw7imE9NC2yJi16rzuhy7C7NPkYwUFyD7HM1NVAe4r07RdJB6KbWWkqf76F2yIVj7ukzpeow+9XNYLN65YlKBdIgs4Pk1DZ953PFqErEY+UsZ'
        b'R5gksR+4hWLqjiwi+tWnap3vuhrztr6H8BG7/dXzjVP0W6gxhCnraJDV/GpphPwXWaB0uQECLvOWKhx3uLj7pKdiWBDi/tNo0QQlCxnWFTEvkt'
        b'LqsLZgeTohY7T5tJ7LHIL6uGhRMU57GHgD5PFEKfzsuEcWUJyH4vz6uUgS15SnOe6W43bqLNaYp9UfSJjIo42lGhFtvotIG4k0hq+p/R6nY9Uy'
        b'GNE1h6WspQsvNV0GSdpILt8LHBveVGyxv4eHWqhNWujhQxZrW0DK2G/XAm6ScmT8J4fV5srg0LCIm1DCNx3W/C8oH4u7LUcJKB8LvFEXlAqzwN'
        b's82QvIoFrkba61WuCVppkK6sOer4hJiBKRReCmpQEyphZ6qkmkxq7xFnoSma5DIJa8kK2czETnu6gr1IBBktTCT4ujuIc3tfATX11nP08kiz5N'
        b'27qigbMQFLVlKM/pIgVlLzi4tU87gW0tRDVNAIlNw+gKUq1oBjhAPUw13fSorCxMxSufFvarBWVWXxdwyFxRmZVHCblbC8vwQl70pY4W4H1qrG'
        b'+WzjOqeIUo8rRXweqywE2rgwGnHFnkJq92fkHVV89arLA66G5+BW+mER3Cg+TRm5pBxzby8A0lToGjnyyAs6zZuMQsVNFhYtxjFVPBcsJibZuQ'
        b'S2xq7aGKeeAlsLHb1VA6p4iboHaBNCT2hCCPVczP9EKChzBrXF3imWexihbJ7MhDFb2jZevEFXNvZBCHpO4LpaUeQ6xkPvvCbNCDX57Mac/Tqm'
        b'oEL9SzZrk1oNO97sIViRhgf/fvw6aO2La+e261WvfX26nRvYFlHajZuH6oOtKgi3zSMBDH9WX+KS2S4o7am6sLM+Z+KFC6DtXlh1J8H/3KZXYR'
        b'aCnvTTobbHmv2fQU7unkI3nuzTZiw2qL6E91ybTpgb66S/DDDfUG6CsQIbHRovthq5kPajpuZoHEqLJ3QF8x7thS1flShAcgDva21bTsVkLtp9'
        b'ehmnoLWCJvWz23Zc6xhSG5/pnmX/hI8z7mgQM6kJlhPP3+1BISirVGcZBSbDe8+Ihvh+pnv+FpUrYK+sbq66z+zmPsGsOmNqSiPpy2t6bu4brr'
        b'DTsNstj3SHwQuGbQ4nHdtS36WtRQUuE5XLtsengSj6j0L5ab0kIzQY/TMMG+dcpQmh9goDdo9DdvRu6/BhmdXpDR6QUZjUov6QV5TS/Iazogrx'
        b'9S8P50RF4D+RbZjerMCTPjneT8JCndl77SS+krHUtfCWGzN8hxgqx0CZNsqhxKP+6/ldOL/IhMTy/I9PSCTEcksCdkOpDTixwi32nz/oTH/yQ/'
        b'ItPTCzI9vSDT0wGZTtv703P9n+Th/vSC3KcX5D7F8ZeXygB5qQyQl8oAeakMkJfKAHmpDJCXygB5qQyQY2UAQO6XhgHeFuBHKHTeizRlOf06gO'
        b'NeXUjGI0So0H02fP4dEq7VXzlFrH8zMCR4Y401dqoEsfvwZprvGlV4g93fPEmzH9N6RHB1UmexA7/Ecx894hjSVVMe0oiW9Nhc0w5P0g7MeUgc'
        b'DMtk9jbQJFlSayckg2RTBOIvx0hAAy03tKedFN/ffIUCvowtDZRiFYaZSWKNvB7vYL1jBFQycN9fNXaP0o7A3EGAzPryiRS0AXRpVMsu32dydZ'
        b'TKUmMNhljnOdDwyNrxzWmsYGS9kZSAiLC148uN5VkSs1p0VOa4zmQYfCXOhvdBR5+Ut+Ng7V42L6f9WdFLaO8c8NbWtQEMnXWngMOj1PVZuIHC'
        b'g43Wo71q00oPqA600CNTXEJW6AG1CxmYuUV0f9spUK3zCApUizyg1rNCD6T2aK/aLDFYHMjKoMhjdUsCVy0EfW0gb2GarY9nyxXPByIVRU450E'
        b'oHb9H3TzLFFoN0llyQITHy4lBmEOfwYA+F5g2eByTJuW5qOgYCBVze+NwTaEFolCf3Dl5xv5CXYpM84gzzsH0BhmnptcwppP+82WhU79aQUhw8'
        b'/Lyb5opzRwVQslHw1oqS5yqPY6t9KFNOhHbgTsNbF8rta2hAtDFYaPnS8eBpebsyrDsNHFztT4ImJG91vPVzGbYbHxdp3R51sLkz1O9aBgRVG2'
        b'/1l9UBQTWlhUBItWkhEFQ7vDXQtA4I6SOtAwLK0OqAgsrzGiCoJL0GSA2YhmuA5niOFqukNGmOtBF71g7ZWby1zq46IAfywDIgeNVwTQVKehI2'
        b'EXmrwzzBXQF03KN40LzxIB7SOJ7bRgcuXwHFim7YNkqRVYUBW4BVhW0sCLZm2EsFg37lW+vMurJ66/fbilLTbDT06pLxRhOLZY5HfaW1Yt2MkL'
        b'SdErBGrMDEYe9tWBt4N2vBGm1ra8CKdLn3X10KFimCS5mjZ+WN8mVvwQfMa+vzhMxr9sZK8XCwmjEG/XatZExij0er/2bUUvaH9fRKoF2dkdqk'
        b'lOP9VFH1UIpnVWO5JEJlY/gKQ9HBp5BlJ1DF2KrxLgVckg2ZNVB5mlaiFBq4aGx7WTs8ruu2TZu6sbrS7rHOa2XAa0atJVVTtQGapl41tKAVmg'
        b'X/v25dE3+WjRVUCqYN6rvEHoyqozrnOE9LQ8F79d0FY/sQVU79Y5X4z9bMHVU8Lr1UiAfYDJpYZUYLWBRoEtNp3oF49RAGFZmaoiJQoKfaqZZ7'
        b'fzDxdpeFQaGiWlarbA+0+DbllLigRZf3Q6HNLuH7qXbCL6LKKb66Ncozbrhb/0/vlAYHaCmmVgpod6cV/Y1bi+V1xSHEDxyisRjJQNV6DeoSLS'
        b'QUIsKVhEIB9uaFhMUKLUIdIVJLVkaYV5lri5WCyzknGbCEcG3rWFLn1BMUrafvQkIqsJpxgbLJe4ijSsJnwe+tlpBB8+GroJAbQCbnq45fGq4n'
        b'XAYFeE21lazD7KNicGmg4jSqz4uMYrHGzogWxbJEZ/78WTfgMG3zuEKPpFpiDat6em0BA+MrLEU0Rwn4qdm00SJPRNepMqYGarWya6QFDERXZi'
        b'0vAtwW1od7eGvK28eJub6U0NOsQDBVNC9ioxIOIWvB/bUYJ+NuWXppLo4ch9Kab0vcLdbEkx7FsJfQ1FKNdbLadDVTzXFXLM1UyNLHj2dVY2Vo'
        b'SP80W9qxNa/RZiHdpMWoUKFoLSpSD1aIGhVK+TE22swqUYFy8jLUqOfKxdYwhgSJLLNj/dwftadfvbQC6ll1ZeVRd8WnqYayeIP/EXMBRaSX7o'
        b'HVrMMnIQ1cfboUE7rppXvQZbxYAnqsdF2aB86QwT6mvTee1cLqoTWhtCk87fdSLhdoLqFEuGPx4Dm7X3er+lUbqH8QDtnP5pylFil7iqqdeYZ0'
        b'MD4aZWqZ0QAtpcOlZwlvLnm/J9QMmnupggWr0fMVJmjxHbV+Uhi+ZHeGnhafplQKOYLZvAf9oqXpcUTypYjBZy/FszQjgw/Qfs/V1dX9jtl1Jr'
        b'ylkWW1iBcu3gk31kFZ79j5/pxjvexaUlVCaagVLEOvrHqhe+Uey1q1KsAitflZrAzVWN2aOdWJtrg0XKusba0HLlVGOqO6pYNOzeoVh50kXtWM'
        b'mCaornpVSPQWx8+AnFFBGtJ1ns051jzzdjE5yjWV2H6+ekR7rs8Rq8Q5b09gA7hWTo8giCGWFuAzfjAreUSIwVTXM2thgouG+o0EqsM1TedVxv'
        b'eLZKdvq6oayoLWhRhNCcX5ECv3rwOsWtkq3WqaZmrJAGyvqmmW/chgaFXTLLwyuuUwGyau+Hzp3hZn0vqUy81Jqt5U3gt/71+lebrF+h1vZbGY'
        b'Zz1sdfXCHcyHdScfXs18v2qNQ62B7cpK2UEwyDpKgGBQs2R/VAZexg5jQW0fpmkeUZZYb2Rl7FlCQPuqYPetVkL9+gqPcMPV6yw1USyzX+F+ej'
        b'ZEdyz45kErsx37izsIXD+INuXqyDN3APgi8wW31OPZ3ZPyLFP/6iLoc9kqNwCBAdvhfKM4a6o6oGfeLuVBoLTfAzXBPm8ep7HtfJ+/pTpGqOBp'
        b'5hjhK0QnCNEZiIWpwGBbmGYIg/vpYZJjyUEzpRFCVU0VxrJ14nCqZQKnR9XFFIUS/raP0TRTGXBIs2znIW+iVc10RlmwafCoulsjGYWrlMRAci'
        b'kZlNCPjQVhRAZ0Ly/6yWOAdYZxGaxTeESyADtOtcwZXJe3ERHnM1glLC1yKtRdQKRfJP0DsjQYrwN3gawGywgaiHAgaRwoUiEwdpOd1wA53VYc'
        b'sWx7IMk7Y9urIuiTpu2D2GCu2o7IEDRgMA9VyJTQzY1A02l6glMDs6JGRgYkm/3bygB3FI8ogS8TARGgrqpiDnmTJ82Eagq+Kp/u86EJp/b5bv'
        b'67rol53KKRWMqiC7CMu0d1lzHYAn9HviJK4JaqMIQFXKVshCNHnpC8DyZ1QwM52e3jsqLmZY2DoS5MMcbBD/Oym7ooLZKSKBsGVhkXIcZVs/oU'
        b'0s7DGU6xxUPahhRj7fERWSrybo8b8wVxcN6N9WKu6pBDNdKLtb87YKGwMrKphhISDg/Mgvcw+6FcHG8l8F6ANeCkFyum2BAjhtiygrK8cT2toG'
        b'j5q+BpqiFGDjCX4QoC+jPDstEVEO4M1Q+LyaTE91D1MNVeYGkaqh6AshxmSvBUKhlcJFrCx5GFZSmIljqSlCtGCVacQQVToThS0qAlP8ycKD0z'
        b'GCbNSSP807C0TwbclcMjHYXiB5tBkQpci6ojVisjiddd8Xd0WVENV9GLWPV2fcQ3hykJ6OI5XQrWExdbCvBHLq6UOcIZ3dOICvODutx5UlA0wV'
        b'lS1ubE1Ct1u60vnhS1TDoiIKGONYkTpdwoDT5oUjSThNhOgMPpDClDSiBTd36UZUKggv101XmBWN/FjzKPdokMMFZbZlxjdzYa3ob6yGHDy8yA'
        b'7zKu/YYuVdcia9sSJN1oSTL8sAYRwUJaakEQDtAhxOh0I4MQq+ICg7YUwwqsoC9UCDE4fil5Tnge2/jzhqkAJMu6iQDxJKWtfiCDE0+rgwG9j8'
        b'dBC5h3jVKoBYS2rLodS6+A8bQsTCqAupgMWgzMNLqQtTFe4ZQ7iouIRDBaMwAhE864A0EYF+MOBG9chDsQ9eF8O4Rqz51xZ3vd8OBBQiw+xn4A'
        b'MCgX7w7yJ51357OG+ZNw5wmkcLYdGAig75LXmNm/CHcAHoAcZPv0JokuHRBBB2QgWwRVIAPZYvAD0R4IQuT1A4u9EUrFPGVITyQZf4Lt/9QgEZ'
        b'TU/XAtBYA8dnK8LR5JS71mEIImA9xGKA8Z2hYhg4i8lABEScjwtlOzJzAFGaKDyOC2ANJDjrdFmB4ywC2K4lxUTWswCBEurcrlOkBHhwt0+uTO'
        b'dJamaV0RAJg7S1NzSrcHp5IqJsud5vQkYpprdVT0imrN9dIaepyyJZSpKQaUkgZVEmCpMsIIbgJIVJxeaTSpgbjwYleqDbTiuGjo52GAqB+cYa'
        b'msiCNiZlLzpy0aXfgx6hL1WjlD8TDqKUzYJe4qMsOBErOFqIKxEHZOU0RExI646KvgHj54LfTpFIApUKegLgpRQGGlWz9Trk/StQuompgGfJ9u'
        b'vDmj4PexBDlTr2BqXQOkEQsrDLbKHULr2fUAk6QEFrFFEmjRpqPhVyxGNQ6J+1670KsdtT3hb6TY8xT6RrAKE2Eur3ksFwksZXIFADsSFduKIH'
        b'XrhF1fdTFVyoawSzeqQKlpgNwCD60zcy0S375h5qrDkb+cAjWXLmrEvcXXfpD4nZZwXM7UQI/Mlo3hSFLn6M7OA97W/Nw0Ig6GDOM5SEKsm8SP'
        b'+bXF4NAaFn3ZuxURiZm1X/JVI/cUk5X2FHitx9I7JfRkcTRwfYJxSBz6kLpF8R6y4rqqw7ta6WATQGBmQNAVuXqwf9OFBR1UC5gY3fdtumdogC'
        b'0vuZQCWkff+x697LXvrd7j/pmWb1ibt6ANow4ArcTZAA810OYYKWQXyBGidWEoKC5Qh0MABjCnf1u0KogejbyHSo99nPLV8qihm7Zr5+8o4Bb8'
        b'FJKuGV6psISOB3SBJUsaIU9IF1iSA92lU8DVnBjQ32ksryGmYmeAW184dgRw05qOG9sQk70kQm+pZ1XnyEhqsMnq8NLnZSsnNgZ38AmKm1yfB2'
        b'4p20FR172X2H2DDDRZP8b4+tlOgkU8DsZDq+QcjnN/ea2SmyMFV4Nu39RAewFyyGRLSdBnL1RBowpZ/zSuN4cLjaU67jU2fSGDTkqt8ROyltwI'
        b'2vKGnBy33mXfEqs/koJWl8b1+AnCJgNOev+bEsgDp5Xde1xZxelQR0IUgE03eQN9WJw9UHcrQeli3x4S2fSdPlAPWwFMfvtjpHh4fR4j6ZmUdY'
        b'JAPZ8asFwdSzit3pTBlzoro3dXAgyBX+OKBjyFTXvGdxBNJ4cVsqzcChQPt/JBEx66IIZl9RuROIpyHSdopDyHn0YCU27HbePPFieXyKpZBVBp'
        b'l+9MfqUMn+lGJI8WlqAYIIoZfYjTOBRB72otGCsRgamxzD63zLcGZVQuGBAw2ooH4uesoUVvgfi5rNOIq9NAhynBV81mjWQK2B8qbmHXYa3jns'
        b'IVhFzQIMTpqF3mmx+KiIMy+tb1J2QGkFoO37eII9IMGBoJc0RqqyJC8V5D3unJgFggxc6ap266gHfOHXkbluqk0qMRIp2sRlcJ9L/B7/RwgB+h'
        b'4IkEUudkGDw9cxD35tqP6+igOHCyOxwMhie9xFYMZDi8OtcoxY/XLPnIjK4qdtyABSHWRiZmdgyGN88AuMY0DTbVUCzMNxgec6kEaE41U97uFJ'
        b'2X6LRWNFeOjKDqxeUJcTYaIu8K2j6GORdfEPC6aq0Y8E3bZZ8838YgaerhNtqSlK7tkmlDUtobZWmYpHRq7/x0agycNvcDaBpz8ZNqEAXEdpyh'
        b'VN3RAtlNs+qZluC15dJQQX1dLVVqjRgqas7dkCj2aCQHrVXH4X0qKQetLSeX0MtaqGmxfBc0EmvHzSMsEjm0K7w83bCYL2keaKLRUUMBB7JxGn'
        b'BGr5JDHgPQvNoBuM5HsJKM12F1eUODL/1y8Sp8qWFsuLUxILzVU9C8a3Rxvkwq9GA9C9tUGRUQ3lq4aVAN9UxkUDd1oFscY/M6V4yR4UPV5myD'
        b'weQ5o42DjR70s4rymmdhtAW8eQ0yZL1/TR9RA3sDG6S4DenVsEYxrNeisAZryOBeyLI3sBfwFAztpZ4CfBi27A3qtXEUDOtlvXL758/iOruhN9'
        b'85fobz0mPgES8xmBd0Wx3qNV32AUZeK+UyaCBgYC/stjrga2lrRt8sO1/YEF+r64VE8uGsypi9q/j9srwdEa1bWW8JVpymbKS0gWRuY8foiGG+'
        b'MpdIXOOgr2WaINLmtWv4I171yZy8kjapYerkLBmEuZw6OWdgEDjISdL0tDK6q1wBsoaZk1cfg2eMa3xnNCWlDXHyVAqjZkTH/K1ZGyJy/tasIP'
        b'EzPOiJ4m6GeFpxrJyeDo1BnvKA9NAW7CyPfgyX8Ap1VsRYrftleZMDvatcSaGASaZv9NN4tIIZFx9HBQHA4fUXCyaPhOMyNgaiyLZjZ3Xgk7iA'
        b'8jYT5ECoFWhGkAyHQlkmCIp3maDhpfArZ1PR+JkPlsQtvce1bsSkgeiwk0dQwqHk9NzIEnFubrNhAOtKuhphzb2S0H2zrWvQ5fNi6ObMKbLK/G'
        b'QQ7KMBOvGmFk4f8LaXMx5agbLDgaqX3N2fKOlaK4CWycBA+WpH9BApcqw6hPgplCvXEUmoL07BOQIFja5lB3wJ3onRdbOslKGgu17eOLzpdw4l'
        b'Bnw4OS5gmWIZDcMVr5BM4MF7Q42daxDnZTldEGNx/vj73OTsJlXIFrMDhDRE1eCN66VzCvpe5ZEQ0EzQueBLzIA6D/wiW4yJGeeBV4j62PDAd+'
        b'6QXN5SnAmA/pwIfrU3lgyvbeaJwCu7bkNqiO5eN8TcKyPKLHrXSozZs6FjModaFXZsTJuGwwAyPVtBfz82YAxQT3T5LAxa6rJDY4rFcD/Zougi'
        b'JaAYJ2GHxrQWK4TZsTFSErDQ2MExtHpggUvzdlgsZteiscWGj/mqFrPJd4nhS0ORE5O7KAU5ekxXQpxB1yg2mEytA/D7LwQfSwv+kncUWLnVHF'
        b'Syc5HxiiLHOTIwyByvWDJ3dRSYBwxHkjpDglRCLWbZcCALzfMAC7BBQOaZ7xCh53VrXdd5sgPUP7M7EGvyoXS1D14dSwa8s6j1UypqyGCR6T6e'
        b'/UzYACBzRRUmdN0aoGzmXb8JrCw1oYGzeFgeABXLhv2gOo3q2GyBPSS27C10qXoTcHcb9INXV8yCBkfjYvO8B5Ed5osb6JEZ+ZauGsTuCOznU1'
        b'ft2TwKA3iG2TPA08BLbdOuQuooKUSmvVtFXYcVbHRRfIFFb/dqVzFPpOivszi4aQ7+kzDR4A1zIdfc4TPXopb5THAwG7hhutG+Th7PNBYZqLLE'
        b'E6LLhBYgVDdw2psJDJHSyJD3n+GHTGt/pIcePGy4Bl0nCX6JtVDvsZqQxblk+Na45hKtRb0KygZ45FrUum8TGlqDNMOTzqmu5hoR8JVaek0ca0'
        b'DYUA2Lf4RAQ5O1ntuyddB1VakWUwBDsCEa9NQCJ5Ol7efItASUcL4arPDTF7x6oXAxDO9N63vinlZdhADhmo5BKbbDccqjVRY4okyBt+sFM/oO'
        b'Xa4jnIbOeDSXRk7ontb3M4MqAXbKIycO/TwsstOPlBZXsWXwVwnovWiPnfBo2cgDPkxXaSoDDIsZF+AYyF62V6WBdjVriQLryFmPFkALEMM67V'
        b'GW1tCV2cC8A15o1SvLz19oteZQGCaevgGX55/WRgBDOk8Df5l3iaz4cAH3K+XVdLX3xzW6z1eL0zmdZaXhp7LVod5eZHnu1jnHM88b4aUuAe7D'
        b'nuWubcRmSJbjngcsZXTdWsTFWUo/135xSotCFMyh4is4A3QNW2pb1V+FUmPir/CR2ffik87UUtvL50ugm5Hm1Kyq7PPAsaR2sYXTbxcsRslCAO'
        b'vGxfXsNFYC7oYtn02LGAbYVt8kOtCSt6z2IAHIUHYeHZpLheJoWwFJowDV4OL1ZXPExrSTVue7etUV71rlsjPs0GqvMFfhNHi7BT/yPCFyufen'
        b'ZU9+cw4xmaslVK4CeqSzk6xM7RlSpOxJ3pRi9RE7z0pKIYjGzrPCnAHbrOd4oc/jSd5lnQH3sroZkBFHHTvlSm+xvIUt1avzltAIWFF0ie1U2d'
        b'O9TGg5WL6XUsujw9cdWzu8+hKtAAHGnvSFDqrlfGvLZYChVUOgeX33U6a7djpiaE7UEpjbSaosfqZpUNqZWFny3LJT1/X6uGLZBxD/xfUyeEdg'
        b'sWHLcpp5EK+8uDmmWxQdVE90rlagMQDjec61rGIwlC3NCVxNS3Iu6zG2oLMU5+JnC5u9XW4UVQHvaVbnqAKu80YGj0bxbIlNKsOC+s8XsfLrkh'
        b'oas7XOsAfmOc25BFtBo2K0HTA2YSlNat2g54/Btjq6BPR8c/Z6cn6ocFftcyElFB+y5zNVL8Mrm7av7NF7sATe3EzA6Lb83Wo7HTKzbEm8uQMJ'
        b'kNKyZ/FaeRbcsmfxmrhtFa5TVKv0SMzePS8+AOEoWy5PN9VAwmobv4Pv9yCTPMt8+Erl3VnJv2Vj5zhYMm+eOTnaI/1yv4EKt3SeKlMkE6UZyg'
        b'O8i1K+TJeqo29Xz3t9BBhRA6XUAW/a3PAMH2gpq2XEhepZtpTV1WCj3wT00SSTHhexWx1g+v5ve9+2K0tuXPkv/bw3wGDw6nd/wLwNIDQEWdbY'
        b'A8xFkMdPA//7xC1rV2asrDpHamla7XYbErTZmZVJMslgxLrsIOT2VdDPNUP8JsZq9WIV7f38ER4tw2ItEN5HsermS/JqlQrwonjAy1W6jU5wX6'
        b'vw2pkZXdmOeHOiRoOBA1/26qUqWWbLghc284BuF3Re9TqVBqlJA7d6kUrCONp5nFzdQ9ZgoFXuFZgpcRqSgT/Y2BwAntRab3KT7CUYOj7Rfm6K'
        b'JM+Cz9ONPrBp5uts5u/s3swl6vvcapbA9+qLpXg2eM4diTdGTxMZjAlUgPhBygYZHvbKi2bIBnigxkc0hC5snj6buXTCXnixkLHAJ7IkmMbWG9'
        b'zYk2CN0rbBXloAZReO0oLNgdxDUVzAFRIO3q0jDJ7mMkd5wTMKX2VnPji3XNaEt7sruPBBu10lRT0ctQWUP+WjshDG3u3chOsKfPBuOycQBEdd'
        b'AZcI2GsLOaXAj8pCB1ZCHJUFuNYwxcBST0Ek15BznKuk1ZY9da4fRsIwcj2OvS2n59hz55YWzdsXe/LcErVgTfEMuqwMLSGl2TPonsRFr7I9nZ'
        b'jUBtnz515eIPCTjipt86IRyJ4957XCDP15ID13PrmuVEDhI3PucNMnWX1PmuOzIHvW3PYa0KV2iJAHBzqZ7Clhi/jSzHlw3bimvZb5WE9p5y2M'
        b'PSmsh9oFf1M5gSElcP1Jq3SUWEkul+3IFqdjGXtK+KZEwpESziU59nywn2gZXWciEXslcyk+eG5yIIAdYPjfsWYD/Wp7qly34U9q/qFQShixZz'
        b'17X1msgyPvaflgAo0mQY1gKHyovR+H79OjRu5TU8IM7uoETeJ05uPIfsoFFTxrgxlhboeBoe9ez2YvkfrUY3cD72cxLzrScKQ+g3v1vFVEmrMx'
        b'WMAO1fehplbXxh4FPmUp5v6M/JyynidqnD4SCzYuq01kdSoOoWurxm1wZTuylw3d1/obFav5K01X4G0jUQSYC3wk6mCumj1VdzPJPSWnQex1vQ'
        b'3Ra3Ra5mATbKoVtVktRU5Z4GGCUIDOrhzpJaUvpJXas0uqtADI8TyeEqDX9/D0ksQFQFidRxz7L9RE9tySJjwKvEhnXQNOFTyChLdqXsUffAJ7'
        b'yKcdJTIlmkEC8cSRKyl8rWxwJEok6k1ZC45EiaWPNrhpg+kj9iTJajvhzthzJCh7xJEimeOAGV1/rB/ZHtg67k8vniSxakoed08FWB44jXukAl'
        b'bNuq8cuF7LkjC4awT9MLwLOUeZMsm+kQPdK58+ehVPCEB1K16xS+nKeR2SFZnJ1je6bh5J0Mvk8GOvYU7SNN1HSUweJj/oPhitLltcL2014sIN'
        b'r3yEm7D1QLOAqDEOvzgy9NMvPDT66Zd6q0naofnpbkoIu4HHTpzu8Nm3+fHOYlyG17IxoyYAVjQ/4ekBeMMb94DmZJuh8PSd+xkQebRM770GrG'
        b'f8JANOd+1ASF0OYu04xcBzXTsQUtdzXYtTDIK9tQMdpWe7jW4ZZ7urVUzY8vXREjC61RA5aoRskiJK3xy5jWdjHQ/U4S7ePE6XRS4F/s3DdIsM'
        b'8thFHLojpqiXNieBDoC/aBzTuxQgDdU4QqDitYzrfY2gV0FRv4XNDq4+tBZ7f0+refOgy0JReN0M0DhySOqBs6CddMFaP75UAnDL1mMSK3Y599'
        b'EI/VoF6mzUamkud5f5ymG2GYp0J3OlH3788T8+/u8Pv//f/+sPP/zDD//I/yhNv//X3/3pX+R//qZ8fPJH+ag/fvzwzz/8g4zoP/3u3/77v0nD'
        b'b0i9s/M/9aP8qP//sp3etNcf5ff+62///Y9//MOf9Le04YdHxPvw5r78RZPPyjMsqpAnn76Phxyv6pKD+1xrtHPhVK94use7biB97m/qBn26V9'
        b'0Q7fSm/c/phu97Kfr4rMfgjveDaxPhxeBaO71pr/aUsN16uLxppzftsNe06qI4Ez2l2r64ZXlZj6r74QXvGt2tlTaHHDCaE14QGuRb+z+MSk9/'
        b'cYPA57+4Lde3j5qMW8xFLak+hq14t9ClU8oxGV+105v26u10/vvxz+P+t+30pr1epw24/6t2etN+uT+h/nnVTm/an+4P3vF0f9hOb9rTZ0P5+V'
        b'+105v2alMVLkaP+79qpzft6f6ntwT3v7TTm/a4P5i7p+e/bac37XgxXhIwZBCVLySKWEvGfcWc1xeji6xKRInTWMJ4vZekRFJ03ViqAnANL4r6'
        b'bW1uqWJc3G9rlt3yDy0HVqWaSPlwqd6xcqrCBa/lJJ/K+qF2refglJJyuWs5OY18Ogq5azlPAOnWULxes2TZpRK6WbJ0A0mdcnj8UXbECsVrhf'
        b'Ul0ozLXWvkmET6XO5aDkYzy+UF5W0uUCsqYcBVtA4LZoJLYnZnADwlFZ3vpjFNG+D9QvcaAvuC7ian8Zxxd7abbG+gAm9bnIEak+e4hVxmbADk'
        b'BT5cm75kpfMPq/povhz8WI+pnlDbZBbdFOKjz+rcH1EsyIgU+nDXtJ55H/ThcmeDMu2D3OdFPuyCusN4vRRqepfrbNxWK1kmzeZ0p9KzZJNLwT'
        b'FLOM/g9wy/RrSuKtKhO7W4Ae19V25W4u1GgxNKcJqXzONDlretjQhcaUIAWiUCkp/OV6OSgUwh3VwqoVd0EmcdraexNQnnJgE858lnQgBzZBqr'
        b'w8nXWB1AbSxA43QqrTph2wTW9JZVL4lPXj/MlgqoVlWdqn0BpOKHa9Bx/nEHMeUOrzpP2wZaLtVNR0L4qp9bfHWZp0SGCxCvSeCBw2pkZQClL7'
        b'cb0G18seXKGXLoikscpI3rb7l9MZAfrWEscBHVquHjPEC/2Rrbk7OvCw5/tlU3eFtzOGyg38yfjPsELU6DS3iwIDXUhqaB+wlkdJIfCfIc5A+3'
        b'y+Oardr7TdjAZh2ee4B9n28FmMUbdDVLQ/DHxq/PNtVm0nZgn2g7G/KxW2qWDX7EXa+isnlpsvLMALq1HLOt7VyCP2ZbBZnvcLKoOy27LnWr63'
        b'j2iSfXJifU3W6qCdLhoYPZAL0sVG71SImuM4lDAPAMhVtdENGDuJv6WOg6K64jO3n3SpqLJjSn510aWGzMoN6W/TWhRb3sF6ho0T6OjeYq2NI+'
        b'whiDQLDiXvVdBduRG7zuwAoJ2sB8vrrWbZvZHN3sE3a7QDyeXOtVigR2mu3BRbPx2UL8sQt35Etuu3BrcyCf7tiFhxPqnuI8V2O9KAE82dZrMm'
        b'tni3fdfQ0Dnpt09237mqMOqZFVxgVj6FQu1oz/uPGsl/CUOnKMd5448QTsDUt0VK2/U3KJtnpg8MpODQ5n69Sza7iK9zRfmE7m1u57WoFTtm2a'
        b'tbQGfKD9uNL3AobUbstBqyFTcw6Pl8bJgJscHDMzx6LHkrZ5JQ2Uhx95zXTKHmcVgirUrioqp7gGPKR9XVONt/wwtpPKm+cPPCzJqWnZkrAreZ'
        b'8t+bPr5Fp7ZUv3Gie4OoGNePejX6kT+5LLBAfee+YvrUqH2U/WVUnyMm/20n2CddfcpcltVJ8tcO1YgFzSRkRcEgwi72HbC1tv2djXZ46fgc82'
        b'1i7q6K46ZxPcOOMiTrpLXbZHuHpps57YtIGH9LKaWMm95wfc3lMR16UuW1vACtqigr2QpbdthJsTOskVLpvbGD+tUaFvqboo2VM8BPcGKLE69S'
        b'kMxpJXsKxALYn0uVmwLCe1ZKNVl48jlFhwy2DNKlTmG8/g1Rj6lrrzOPNs6La2Ya0B4FrhHUyyWwMfiRmCxcQJXTlDPrzrpchbeFpai0A5y9Ua'
        b'VZy2VPRA27X6Xcbs3LG+a9FVvXSGwkmYnl0sgX0r3y5587SAhEjjmBWcZVyiUbbBeakLH/KMrTZgtxr6jLSKbOTAY1LPJVUjQoZ+sbIvTOB0ap'
        b'uNHMDXBp6q5DcCK8YKL7jW1pzYNVadfwj40DZHXG70Du4CtSmT0tw0lmStBsCacI0lCXrbZuwbq3oV2edxRSoBfO6uKKhleIbGsequR4kN7oqC'
        b'VbfvnZt0/ZBxKOANPDMmu9cc2YbXKL2bFrAJjTUks5fNDZRMH3Pf2IEqjGdkL0IPMiTi4myLqcMug9Cz86EfmrgwIZ9FWwtkJa4lm06Sp/14EX'
        b'iWYUHenDubhR4WOJNz27Ke5snYEVQ/Td4TW4LKvAVCSPvIiM7auvIN9/ZOVx1z+bbK5V/2HVVdJ+Wll5JqfWp2maUS48s3TBcPUHa1WK3Fbw3k'
        b'xpQN2TYHmdVLQgpiJbecLzKwliIYsamoHn2TdJtr7Sn6fjF2h5Tfa9lQ40iXBzt4PDfY667VsBujZS2YkZVCpMt5tIUcDyOFU/QYLG8y61Kd3m'
        b'rLqgTQsljKFiKdVsv1rnYeHERr3thHzjXrmDfmkWtpBQL0gCmQzpYFUcJC8vPyfT85SMrQjqH3bUPFTVpI196NLh1p9inLicyH3seOBByiWYfp'
        b'ZPXl+lmFtxzWswQH1eaJ9OPchB0nNal9LGinX/Rcc591Z4neyDUvaWPk6eeib/IiPG+8AlUTH8l7R8Z5dx641UCIsz6fdZ7NAvuizX0rq7+4GQ'
        b'Cpzs9u41xtPxwE1c0KHCvCQ7BKaNCgx53Phr2Rh6KvJWPpaZjkv5XR5UAxJpq1r7UVRX25SLOjozMhCz8LOJQqDDrbVgn5TLiiK7ttWPs4SjxZ'
        b'DLbCqZjhSVq1lk05tTCJk88yEzoPkzhd3Bibz7lh/GyXk34YxVEZLZ2vwynus25GTa4kvEBNMMziLJxCTkk1HCDHzLe1iLDEQeBqBmdhkcTuZ6'
        b'+CUAYbVDryIaseFI2Bfev8ONWRWfnhE1dX6x34+5ChWCMSe14TDvMuZdjObIGkgyHTELgfH+5dsiA/HaifnLtIVScbcGPyY3+IFl3twsJyKee8'
        b'w7jrs9HIYsth3CULG7Q+8uVTI/SK3sOV1OWLqsj1y9JLiwD//PDuqhS0kauxl2uQzr1T4SFslcxtdwLnGq+l9c4NeO94Ik9RnpT9ZLTrNXAZ6C'
        b'ctAA65bToZ99gStnghffbDVYkuZq8nWyVVQL4utJ7O0w2n0o2xkszYDhx5Pa33ObyS8uT+GaZKYxfgUtdCT0xJo8gXRntVe5znjTeObsholfBM'
        b'lso4T2Bq4tnRflHyfTLHaYrsI2yOoykkZMBigYJ86cjUxHpVujvpMB3WOKrGPtGFrtHNHXrQaM/q6Z+AG0r4zyP3Nc/lKPkZeN8dyRwNeBq0PD'
        b'FS2gRmXpHSqYbah+4exQr+mT912JeQRN5Xhmi4l3y2XrI8uOd29KAxJvxF30CHhL7QUcRFm+XsBs0nbHJy+NRcFPZ9xQyBm5adJ+TLnOvOeIJD'
        b'iybbTuhnObDvhAROje6NJ8hCUWBmYYulHKGRoL8VwdUwNPs/WA28thwQHAmNqtjFLIWuby+RNF19b9bh3Nw78h3xYzsBCkEYAcitqALpdX/5rW'
        b'vvvPECkCB8dCBlH9t3z45VK6qvnYAVvR/eVXcegAd2ZCbKZLAB7dgTS8ZVhbC75vOQ45SfTLeeQfhG2L1phuwyG+OkOeLjybruda/eoJb3IfUI'
        b'UEahui1HcSg8XI+UNVRp9sWw4LsaCKlVfKGfN7MN86G4rdZA8EIjGmSRPw/nSQ1oG5Cu9ZmlChIb6hLbwq0cZKhMHAehxfd6yAoG5ltBZDmBZR'
        b'Os0LGVw/EAdtqhZKvn3Ib0aN2Mstq38LVHh4qtCd9TEnB1na+1QEUudEZH2TmFXo8S8yIg+scPReiKpLw9FFMEGxBDdJ+CwaAqekhBykJRkKxR'
        b'lBC3YraBwputebL8DiB7pxfKASkLTRxSaLxacjF4ibbWfw6wdVvvwNblDdi6vAFblxPY+gLSBfenl2Dr2/YLmJtunv+2nd6034KtyxuwdXkDtk'
        b'b3pzdgcXoDFqeXYHHwjhDMTTf3h+23YO7yBsxd3oC58f0h2L2+AbvXN2D3+gbsXt+A3esbsDvfcUhegdHLGzB6eQtGLwcH5VU7vWm/3J/OkPJ0'
        b'/9ROb9pP96c3YH16A9anl2B9ynD40/1hO71pf9yfXoL1b9vpTTsgAxCYP7ft9KYdc4wkRCuXEN2YAKTJdwDrN7W0dGg2HsAYjQtCxttJU5nxGR'
        b'5hZADdVN2W5PQURgaQ0BzdUnP1wwRMcpuekVY/pa4ffIBPOa30fsMHkLPMyjqVXuLQ0yMA0HmZQ21/MtTcixy01ZmWbigBGpHWSZgToNJ6lCH6'
        b'fsSeC0ipBCWAVnHl4RMM35JtUGGnHJnPGTX9C9De1Bnm5p6JGdWUBiagBB+liqEYDTDwDuPqExw8ozohLf1SfC9HdCcngJY73GKwMVar6HEMc9'
        b'9PUJJosTSkeuPkwQ8RTwYYo7C/0T7NeuWhvaaZ1ol4HW4XNWhO1HXhFyXHJ8CSMb2gLue8ldkrpk+j1pW1g9lh6lxVjiQdzR3T9uiTB1AaPixw'
        b'aq/gTe1cqkY/+YHCW/tA8JwXhkPYg/d1SEx9jVcBnsMP25u5G6DTGGVa1qgGNCsP35vOtTRwqeGx1gjg0LnNWMhDZhZjvskmbgDrbIQTwtQDTT'
        b'DJWWlkwztbM5eswTOzEjzPrEfyfJl5BDSA+TTGCXMN5CpgnJAW7a7ZCge8ThXEQTQPs0/IaCovAg5W8zHE8nBButopsyBsyRzBqrjc0xWBV5+J'
        b'VOKrZakD3NAkcHYWs6FYKzUNMTO9xZxuFMeUuoR28H3mDdVEPpLdcrLW1krZYaiCJksIaBUSJEyO7PiaAGAY+QBW7jiafNE1E7y/u7vOBarstl'
        b'hyaVQQncjWS1kweQF6lc2YsXLmOFbL0lqmbLh+oSwvu688CTk0LlbyzQ1b19hD6+kirxqUjMgJ9cLK6kiTiVSueTxbKYiiZIuk7MzXqCkEDNde'
        b'aIx0hWyrcnYEcQFDmRMlSn2nB3XFY0WG5CqYS5RqiARcf32NVDAP4CO6/gfNcrC3zr/ZXYjB/SkubcOWZQLan64AIiPPM9vaRdyIaDyeRE5EpW'
        b'Zsk4ausCnddlbzNTwtb2T2ZYhalPxzsL/mKjGPSTeLrOkTRCZZumtDdCGNGBXTAVhGKlhFK7+wQ+QqkqvxQrmEQ0nJ66iR70HwORznPxK63ovk'
        b'pnO4c9PyV0P+ekFrkrWvIPJQsfeenBhHHgsxZ5XewEXxAJPGKEezVcSIsxRgY0bdFdWXAWeCLntcRh2AMeUuOpw1u8PQOjSWr3eM+CeNqfkLeT'
        b'76KSnqJtYTUE9qiLWuhpS6bbGbA8kg22rHawFIjot9fsp1Lc8Ck+SNUub5fdmrUAxvaCsdAR0sF/lU1Akwqwip1krZT8QWuk1Z/jicqmuyLgr7'
        b'N6b8UuG0O9C0scVtcMmz3tWNWuilXi+bX1bSZzaZHnyVzQHkfD+MBzpRuYb93Ksu8VfdN13EVpPwAqjkGm24qADpebdjP/TKa11iI6PHfS49n+'
        b'VH1yWsyVAlCUzH+Upk1xe4ynneBbEdAl0iM4oQG077Y5QGuGuGN5MtZ6GuclpJ4Y0YZRbE8S5XmeoD4nsSq3xiyqnH0gmr4qAS/fjrHVFOBQqT'
        b'ZuZRzJkLUgAjduO6cjd7lXA+P8kzT052idKSsm+4IivUNDMY/Yy7+qq5ky1qq7FEPEt0eswmM4GSQmfEbBKx7TOpK+zRaqk92Sy6O5peFfqqly'
        b'/GIhPqLT++n2wl0AMGB3xor7begPzmYVUhcekG08R1K2vZoGNcZ3BnEWVbzFhWTs5SsLaYNRXm3fmOrgR6xSpGm0ZtEjyD0iiH85TalABF31AD'
        b'q9AF3SXIlO44WkN3tmKbPFBW9fSzrUbzQGTY2JcyNRYlkE2wL9Uoe165gMNsSkbZmfJnplLxkdUr7bIaNyRzJO2TVZogpDqWmIpr3FAvzS7rSk'
        b'v0c6gE7On81yJ1tyuQKWgBT94H9ONM2OxmTrxyEOxoLfUCSx+FY7U+twSv/Y5zWWkAf6gW4HX1DESPahGZwikSldWZv+r2g/iQjjJW8BiiUtqa'
        b'RrQRAVNWn12AwltoeciGBxBZXj5VuSrE4w3LJ0csPiCUbqTHErqDI5c76X1KlNXzZHLXavVjRl3GLmJNjD4Gt60miaiBDGCcRuUdCA0jhyzDpE'
        b'x2tbVNsYMVdZ2r6vcwjTx9aJ60W7rwoQttE1SQN3qXbSmt4nYj52lsh9IicegAuoShx17brmgoTWRWzgfpPHvISzdd3/M3YMub+blOdNcANvDO'
        b'Koq2usl4nVSro8V9ihQpi5m98s0BeRmj9n7KDtaBZL/Te1liBbBPGcG3yhjtTBfW7YRHS37oTvFlBXnPTID1D9WDvnWh9y75IeYbeq/sEwBb4f'
        b'zetvj8OTkmkjfIfjokUrnCyR4+iL2kzLwcnjkg8sLd/aL1yrbaRiZIG5BJPoUOVAl6AGt69sFxMORQJxhEwzXY85EzPzf5UTIg6tfrtFPoAKQl'
        b'Zu/Ozl/um6iljYW4wsvpn4gh0KPa0AmQwM2kTg5kc4C30zVLps/smSNtHnUss3iB39MFS5OjYP6zle0WWAVdmZ27flKgx8w9guLEcZ7/uljJht'
        b'MX+DmbKD5dT8Rrl783ia88+eJEuWbebl2PndRUp4GnbHGMwe9g1hG6pIKfdFWV2RFTXxepthoVcJ1DwFkWsDwrQui514xoN5a4BGA723caT1xP'
        b'mOAdjCn+2bnJYReTxTVoGBvR0iO3NdORxTnjyvCsNT8MRdAwgfPNQRvvc0MKuKuA+Q9+GXwEcbzv3s5G3g40ZnmMVCBxmPFhxH261/J03nO28Y'
        b'kwLuFl3QM8nJ0L1fcSDIBhs1V8ATDKj/DyhjduHKrVAUNcxcY6gWPowR5XIdDMOTcAmpwsKqKwW9QtG/YE76CWa3SUt0/DHetRA5Y9bpspoS6B'
        b'kCVsMzU/OtAM84x+lfPBzO9vUdSgDSKasM2UoM85beN5FP18KEtW9ox0U4PPyTWnXsPUQM84M6sMeNmzP9xe468qzd8q90u84VYGdVaaScriMD'
        b'IwJ6v8Q66SXU5ChtFiB+aq9HYwI8zMQI4qV03xERGTrCqj5o/EMvmqyr/AbPGgSWbSroB1bhaj3FZCtroYgWa1MozC1Qi07or47w6/OMSietIi'
        b'UMcsgHeYoZ1jyZeNxQhYw19O2giHWEUr9UaKQPMvCKLsagSdIoN0ESqYfnjYaR139D6P0aFKgUtWEAHQquP3aQR89OmjD/i+BEoNqQPEFlfLAN'
        b'IH1ba4bFHo0P2q1S+k7xBaJ9vTSDXLEVxYM9GikkJqmIeUKHT92c0RQO3UsL0mCCAr86gmUsCKzk9iq89KVIEZ+fXZkCqoO6h+ttIyRScsVKfh'
        b'dVKPsas0zN131oRw0IVE9jXLeoTtnZ55wC96Xgp0p3upSFRd8sQ2U4TOwR29vOCRmCLaYMK45+FcwDbH/UHkPC0HavCbugYVRTrlWd/6EfDO6/'
        b'i6mDyXxnkuuZ1WlT15JsWI5ae2nOR0XYv+rKjzJWoh6zUITFzUQo8bKBPiqhbqIQY0H5zDTq2gm+o3JJsf5UckP1EsgP1fIXRS22xZ88FlTgCF'
        b'w6kxdZTnYOhLzGK1Mkp+DueLyP+VCd7b0kOjM+h+Jx0jIRMnxQxKSXdnxMjtVkdKF0beXgRkidchzVUYYEmWH7VqwN2eYjr32JUvXaZJlvhwkE'
        b'JJDGF32O3ncsLRYjWR1aHaiB2yekN+Ie6vq/WchtocHNkrmplmgKUuADNPPrPXNSWd3DTNpS4zbt1SR6VIOng/L3bPk5SiN9kpq41aAYrJDXV2'
        b'lwU1P6Qbjak8DRCTMffvknjIK+yGmiqDgIlpXjp79GQGusKQuZe5OrpwxsEtE+JNGWWSznbKgiPFaYlAT4NcM7vttsF1FtDtUaHaiuGcds8K1I'
        b'cyinws11qTC6OQ4goSdCqEUZp8REipxOISzalkVw/XRpGRQHbzIY7CO7NP90ErXLFa1ayN0kbrHYmq1CD+r/z6lqkpY2wgDGOriBb2KQm8BDB0'
        b'LO5A4iWwTu3QXLm0qhqk7O0j96otIwYlyHozuoys7AG7j9hE9WsWGAzL1siuB17e7D5VXGKjUTxKZ0zoHXUtUbZiBbc1i3eVI0R3VQJSHb1mVR'
        b'jPLssOB6xA3Zi5Rvr4/HNWUNyr5D6ztWQfI3j6MV1I5DjSdpYSMpvPyRN8nr6MtII0hppLkVIIBVxbjQPeM3d+x0qiulsd3dbze4NStBdiOerX'
        b'U1GbHQAlTOwVCcm43uoErOuQl68jLRehlrM79zwnDrUcKqH0WbMiDklc2qDqj4NhVAhk30jiqOlbApA5mlzWkw6krA9JnLEvqeknUZy65Mw2kQ'
        b'yPLhsSrjTQeV6TGjx6gVfamaYjoHro3UjQFdOkA70biV4LwmY6rFzG1O32Lho7blzeWoWPtB0NM+EDm6V7R4bBdEDLJRQHeork2HKt53aoZWRW'
        b'tLLyojG3Q85aineXtbKqjbN/qFgOx/HmvOsiqPJkRx91/kzSZ+Rwc/Wfn/gpdU9qcHrZ6WdThfPdzf+ogK/PDj8SwjD4EgxvvhLl3rHmsqmWBW'
        b'SSmk+qfSnKUcDMVY9o5ylumZcxzkcUCge4vgg40oWsEhVNGBag2ONLR9PzEqOL7VwbJ44nCQ0HVasBVRvzRlVJpmhrfeGHMr4Fy0RMojgOr5ZQ'
        b'03F2T4nYQ0RJvSmIkErUjnL3ujL9HV+teThGveAifPIuWc7BIdayYGfBoANf3V2s4HkgD52kzYhW/yBby5TKeHUKoCE7COTyGjbWtdSFut3WjV'
        b'ZXjoDIAdaaHAVNumZso92jScAhVlcYPKvlRZQ11Sj1gS4Yqx8Zn8t15nq5dwLI0OERr8XeDvrO0yKyxIyGrrUMZInF8dpopY19Am8fTWaLOVsH'
        b'z2pLQ1HtYvCD7hYpe0DeJx1pzVyBkEoArVkz8hP1uq4RalzfoTCZrRN77rrBd2DuvbtnIUeiME4lJOoeelykJcaG5KHs7CGrQOKWHYpcCsNP1e'
        b'vQ41Ip4YVkvrxePvMJ6lDk6roNTNCoOr7EVxGJQ45LTlAJoxxiXPJ4i9JlDmxZY2yk8WXJCz0mQV0tE4mo2cjlUDiQ1R5JWjjiuBVOdb9Q46q7'
        b'1IbaDPbDF/HEQBuTbLl1gB7TJUDODwsInLHhfRhgAshxx8oJAPoG5NBj1rQvnFLOSOtEwA6AAn8spxa0KTsCWeVQJpyPbPrPKwNRqR4HEKDMSY'
        b'FDnnJjKNfmSGSuxEB5zgvH8g3UgYZTV4NKMgAFtrqH0I6j9vXW7H7ndMab0WFnWuZoYILpUqAm9ws9rRevQibveqGpKqnOJtjDHZG7NUGWFKIO'
        b'7wo5+IJjTki+jREY5asc3DCTgN7Rba0I0htl2cvQfJvTGZPPX+5hYWEcOySw5lmoUPwGom8LqxgFQjcYCzXrvTUdyBu9N5KtHze6RK2bvZ9f4y'
        b'jEXity5PhcVjjMzL3mmYa1x0Q/ZzHvKJw71JINSsxMTkQB0iXFIww0wPrJt1UagAhQAHWbnJCR3JSDdUfv2dyEHKrbF2CvkgN1mx22ch+wo7lD'
        b'zfUy5dwqvUbt+zIBDKo72ugbvYoZzA+JCwi2unhzGXDeWWFWicOwC52GQKMifUNDtPEYsyLFQAfsxoJ6vdKio+CLnaeXfu8qrNVA7OjYVOndmW'
        b'H2oSUoQU4f/VZMUE6ysWKmO2tamexMilqdNMR9NXixUmTUEKPMW1HBQkCiK4Cq8o1m859QFaxzFcKagrvxzGt0SAqyxBZ5hWqHZFEFHM6QFdyy'
        b'iFfQg54LUCneazTTDpL5BKk7CrSqZQyTcKKVJDY3JDjraNUq0XnFrQ5X1Vw6bNYacJE3XbDVtqsWipaXUbHgXsLETCAMuGpTIgV8V/3Iu1YaCF'
        b'xqR592rhMfbUY9m3OhPdshqxZkIhb2gVk1lW3U6nT8gZQkbUNn2QUY3td9wRvyBCKHrQ4VXUc94QXQXRKv9eHR3TkdSh2oKYHh7nkndKhmL+2K'
        b'hKUDqbnkj21i6Uo5rNVBSBDSUebrlLd8lq5sKsgA5TK9kMgtFx5CvjJ4hj1pV+o32KEgZjN2ga8W564Jka4JA/xDu3JwYDdSsy2tASC9KnTaAm'
        b'eMOPRIpvtcMoO+RzFA5bkHUAxlk8ue4IjcoxhAQ2Eo4Gltf5aIu17jGgdvyk5YswaygzfVk3IiPVGrBZTRuKOx9O15ysLZ4AO5RER2KaGAcW7p'
        b'g7MMckA4ZUfyFeqiNWoQzlqVwJaf1b7ZJb3KoO+aQ39Wor5SQDg1kETayw7ilA5qINPWH5WBQoweyXPms5Q82wOzqFreWQEgxFEXyYJ6K466gu'
        b'd+1jC1bHvVksq+UUb9nGtUtCo6flG98HL+IQCMduTFmqt+IlzIxNRBjE0lAqBMrKGqNTAC8dg4ZFyqxNDwmTU3NJUgCS/WjuonTY2jxfKKpaDD'
        b'caAZ5U0DGJ+anYk/Q2s9NWsc0tWMAF7sci4yK+AYceQWVqb0kcMa5UdLX/BaV96eFUmoB7RRgkWeDXWWbbdaA9t5+E2zoJ6uixYjh0ytJ+488B'
        b'5M01oAWEcOc5QFeANsPwXUUcOGBlubF4cyfpwOtONmYqi4awyRpng/2KrnslUjVw30ePvQKg4j1V1b9ObmksV1A1e8XWbhIoNrmZouMfEGOriu'
        b'hiGHwbzwObCvdRvvp6XUIX3yyThNrCU5Xv2k5iCo89t98vdrrn4Gy0GXAfT2B2N+AOogObRPJl+BbxHKSrOiKy2RpWgGTmrG+imqOUUZ6Iks5J'
        b'WN5kLZeDRbH9GuDYgWs8MLet7/A+PXZECAmhUFym/KuWCh+05zQl1YZFk/Qj6Y9ue5x27VvXbfoAcdl7O515QWcKhfa2PlwGLGzll6RRrM/g0e'
        b'2+r1YZuvVR1AN8jBfjV4NOP578NL24XBS3o5PXSwnuaew9pkqw2WwkVj2eTUt0TlfCP5/Ln2XFkJ6TBr6tkcPDSfW93leoALvWc9HRPWe67UXf'
        b'7ucll3hNpXcuZZ6lkDykH5IkM/7grs6CigbWpxMNEb2C73pPUQf/f9TXoE4JHI4W0yz1reyx3dRrKI1eu36Ni2TzkWNNDUzHATKQgFtK1qxhy2'
        b'Wol07oyScHSbmSTnzGPg2/rI4l7kADfd3hfqUv2Udtv5LRwxG05EFyVvKxof58LLr8VXVBMLig6AG4PitsPblp6W4FM6SZbAnDa87GDKu4lDuC'
        b'Yd+dgOZMOVilIAODukw1n269rAnV1xe7daoK44O2R6APRQ6IerVl8CMYeAuNreIDNsOuBccoprHWmWz5AfGBO16hyhHWeKdGcT0U9KCOSgLh59'
        b'5QryjuiwT+AQTQ7qkn0OFNwc0jXKBrJs++C6tH4l+5AjutStfGW3hB1BoVaBclzvoK6pDFV05XKvZUZ9Y7uRRDoDDmdw8Tjz9MixXfIRpWz5Di'
        b'KeSnkDoaqAd3GbHfSd70W9rI5mvX5J8wRqOxqMOjbaBEPlxZRSGAnfOHZJS+ibkx/hlzr9oU11EjM65DBrucZYIU6vKAwgq3Wo02tOo7c7fXrF'
        b'aAxQuAuJeqPuXh3qHbrkpivwXa3KXiuSInL0Uo2z0uWJLGGpHlborrbPNOn+ih7WYQiqTg+73/n11EZKtlfHLtFSHCt6JkeHyrRvC97ZsBoysh'
        b'M+1sFxDp2588B62oPDNOj6w9sga2PD3rCTlPrXpZ2uHvKYg5BdSi1Rl9ilNHSty6rJNCvIt8BRCUTgVFgP9FJXhCqBW9vmTECXtzqISaZTHTeW'
        b'CLI+BuQbWCJMImArVB8CiBMgMA5DBLXMmHRjiNDVAq/f+iEMpfLhH3ZJ1FWxmYIulmowdF2bKkXBrgPGSXWgDrFmMJGFA1PU3fpAv2rRmGyNY6'
        b'An5nBa3WkLq6GJ2GUxABXz6oCdoXaqMw9eSFCMfgXdVAfrNBVOQj9p4qIKaIYdoXAd+eYSZLlS1Owa1DQLvI5aJ4K+9/o8eab/adusB1rnfKx8'
        b'tDU7Mc2ED6x0fBJHx537xnVj5VEWGi9Xjp0F4DzDc4PV8Cb9aDhuyAm5AwLfYbqxJwOh2zDeYD3Rpweuhx1ZQ3DBWg9SjQa2sNk2BllpGb7Q9o'
        b'CG8/tYBKUGG4xu67VqOUPtjd5Wp/32zM/JYMRza/VQHD1bjLApXaBougYqRf59nsmaJAKoutE9TUm31QpdUnwzWC7G2s5NLo1aKWX5agBStDCR'
        b'NSMdjtIkZq2gUz1+2rrQo27TCa/00ByR1OMsT7QSNqk6IMVwLLDzgmsj+zScIyFooFs1AYsWRRTKM4Fq8OHuIp9oA9zkw99FVU/nRrc2sTimkV'
        b'8p5NFUVgSIZR4ADI1uCf6ulR8lwoBPZcdrpZsB+kl1IIaWYWvW2+RD9JFzaqE6CmNSGwn0UDnKPBJ5bPibzoeX0IOATY7DMGTtxc9rcbDCxOEQ'
        b'RZl2AI/AyiHZofLBWdSTo+AzVwGJ2spHnZY2kMd0MEZT0zp0YzZhTzgtmmumr6sfWXUYBvGYoERbDyBGy87XlYNRVmSOAyXMsBPaw5fnp0NPeA'
        b'kp3gEoeh1WQloKQiuhowz0yNOQhZGhqzqhPaE9KiCNUatNYUVMPM4nR4PjY/pI8MbqEAP5kHeHvxhaDiuLhNdDEEtRjhu1diup7DngjUco5K/8'
        b'0YQqlmzlOctbHWMgu1BOKlbHGDTm66mxOrxADc0usnW1HfAhjuXqeat1YAErj6iioWzhN+qHwnppNFa1DMREHeARiYr+gNewI65ahG3wRNOWop'
        b'HTSGFUVY1yOkGj5bhbqSDdU0P2iGrEvM8fWQ8qzLHgPz9Q1M7liwZeaCF7JGcNTqDj2o9IWfEr8FrLW04Xxnv+AL12rqJCg+GFlqCT73PgZ/Kv'
        b'dwxAuar9mJqawEz9YLh2rfYv0PmhIM4pZV8PGSStT2bd4qOIvsuuYNgMzNpwduGoovdeGHSwQV80xV6AqZmX0TufVZaPRs1j1rXg0w63us5KEf'
        b'WQQiqrlHnJk3hhWA5jdedvPsrCFBXYemlbLuwwczQ8HoWoJABavSqs1Y5cf6leE1b5PFAfr4fGzR4xD1IzG4glCFbXOzd34J4J8FtD58Zm/VVn'
        b'28vBfbWyCnwkq9apeW+Fj7TcDJOBE50Hr2X59Hv+mEbErnPCPcArwm7s+3ATr+Pghu8JAOXVK8FU/PP8EumtI/BWpn+bn9LtPVoH2P/qNeDPJY'
        b'epDro85l2ZLaulz0M/aWYhhepVTtnGVl7E5wPYt/MXFBomnS9ZgqNRIc28ChiqqHL20VCKIHRMtLAE2M7Vy5ytMWAy1KPOKZ8Kyg15nZMKlK+t'
        b'oWei5f0FX1ehGWOn/HANRRNZ56mBRs+SlX0lGtcQNKmDZiJD1BmsYWXhoS50rd1gPD2vCF7kJFkTWz7/haAJDxesf16fQtCkqdL6zm/viiYS5q'
        b'd6R12HlOkACrb1qOk91sRLq5fKzzHd0RRZkoydreuw1Wjn1OTRqMuTnMVTKbyuiNtYLk0AxLrCXEM9Ijb4TQfg6UmIQKvpm3cGbNLqxT2J/ZM1'
        b'cI3a3lL2BPhNU2q2+czgriHKJQHsAE9kkjhrlUTJrlHiI+UpXtdhL/H1AcFcdR1SzTxTDbOuKE+cAIpHi7MHaklF2uqFK1lOUcTitSs57AESWo'
        b'3iVVfZDEat1ezOV9o4DzmCToB7X7161SohO14vX0lUDJReq5evbLMGPzld+WiDHojUCyfv9eqlKzmpzY4exjKNoYj09D1H1UrefaP3sw1M9eU7'
        b'bNUUxwY4ybqPw2hHniNet9ISCGxz7/WWK+M1alcqd5lqZexFGSYJ3hMIlQ8+ealcT5AiPmzK5BQCPLDZCzISp7iaw7OCfTnUjjsRwSvNBVzCqg'
        b'5bnYpANFMswl6O0TU2wV44ijGzpEM3l1C44UZZ/obLwQjTg/UGrVa22ghcxl6KkZNzFBu/phB7IUYTbKugu7oHoPozJTF8L8NIIDz2KeXJXoH5'
        b'NGf6/G1xEMlH11glN3t5QetC+QjCwQM2/ux1wWOvLajrB2URfa8tSAgd7Jz0o4eLdqqRMQUBMHR5rm0z9pqR4Mrs1YV5uB1e2wyyriCB5LxAB1'
        b'lgbiA4zlFdmBqZoZexytucKwlYsBcYZJkBUjpMQQBsq6PntXq1dG+KnNgrDG0hRT6mGG9uuajBNapFMvsAOp/rwfGiDnKtHLRONfZkeLF9w0fq'
        b'5/rDWiZUzYEBb+w2WnXBZ3ZIZaeOGj25KBtdBa2tBAT9Sqlgz6LLTTnpsfJhM7Mp78jsOXQJzs5ddLQ1P7OjcJkjic4hKNbOTVFjGCvRMfgrgS'
        b'5761KzInUX9CUYSnGwJ4qH8urAg4S1Rh21AvIvH7li+YmR9g4+gjY5jDC8droM0MJ3tk+UStqxORLF8hWe0zfR+ODzAJETjjwx9ZNJ7dGkGOMW'
        b'qiOXn7Sx7KsmwQaOJLGsF+u6jHuSWFGueaaHtYbmIYGjx5Eklo8oxa3sGdDBPawQT/cNilWlXsHe4QnQrXQm0DuRANUNdKf0AreHl+eVbcZBst'
        b'Iq3LywSTkYVvqaPZ3S2NOgSpM6y8pzcKskZCtXkCB7AnTswRW8vw+HnHF3Rz/XXTUUPOZwC6oOdHc4mFWa76/Z1cVze4ot9ATK6Tcjs6dszrww'
        b'hbi5OuUA75rI7XGcB57XpUjtTdo1lff4UDiX5S5jqNlTe9s0s/LDenzKpQFqIB8EGTUaY9QarLbWcmQSDBn1MUh5OI7sniylzOh1HElDYyStNf'
        b'bs1Z6VktYaR+7KJFZzvM2h0yyTLFufciSv9pAveuinL2Nrqwb3pqyKWi73cly1Qg/Bc1gkKNEIgIRwZLVUj37oh9tadckL1U/jVtIPGe5rXoni'
        b'HFku5XsnVhSPICipxy18BFfikGkI1uNxrEclJIhOPeUJHEWtZg0M9vyNTP8OJP04sOrSa6ss1BwTedR8dmPP46iuXdZ74YCrq0AwgLywJ3L2SD'
        b'JMHGD1ph2RnBj4AKuvCQ5pfEDWZQ0BgWdg1tVWJCWU2RMVS9FkuR/W4WcwF7DU5fVYYxc6aaxDw2o0sBOvwzW5Xs3QPFchoU9eQzxVoRtQSp2w'
        b'JypIjtSUX9J2vTrHgG9pyS6FFKfVw8/iatabtd/Zz+Ia63TA/eId+T45cc6KLjZy0Wolb3o7ENnKH27oUhdizWh83lFqqxKKpdQw7weJd8FG80'
        b'Q9YMwnv5tA/8kSxB24Wh34P02gDAIXG/O9jqtcawvwn5w459k0ofmBUx+np9pfC9hfV4zXNZfawhu7TJ6Xtar5eVMpQHSJJhodko4DeSkFTkvt'
        b'Oc5J/uanKKPKAzekOEYpWS75RTaKr5rO+ZOjzWDjsqjOBp8nQA8rM0pbjVOf4j/SaIQbpeJoRlK6bX5IqLMAZaFWn6BlDf3qsK7plBF7rUZOuS'
        b'kyKDd7sFvV2O3qzxaxripTrAqvNEnmvQHGq/HX2pixp+0R8dajIPL8uh7V1aHGMjlR0KKs3TS2SKtD89CuTypp0ntYpzLqEzALW4QsqpiVIu0W'
        b'IQuPtdC8OFi9ejZKvJLm+62GLOXC8Wvho1AUpAhctHwTkQPOKBfNsR//4+P//vD7//2//vDDP/zwj/yP0vb7f/3dn/5F/udvykf5oI/P+uPHD/'
        b'/8wz8oP+qffvdv//3fpEWaovXrP+OfH/X/X7bTm/ZqBs+/Of5C6P6v2ulNezWX1d98/a3m+79qpzft1XwOn9rB879qpzftl/vT+d9L90/t9Kb9'
        b'6f6Un+F0f9hOb9rrjzKh/utv//2Pf/zDn3wu6dZ0TMrwvb/8xUy9T38xN9zTX8w98vQX91x7/osZHJ3+YhYjp7+45v/zX0yy+/yErr17/lsIZ5'
        b'7+Fvp4p7+Fc+3pby6mc/6bi2+c/+bE/vPfgjb89bcX37R8z6zD4d80P33SpP1e0j/09MndttOb9p9iyF+/VNWVKt5qn98qfULPH8qrdnrTXq9v'
        b'jRcqevWhv2qPD5FQnz59iLft9Kb97+1DfDkDigz/YwYoguK8V112gbRX3bTTm/b6PEUI3/9VO71pf9wf7JSn+9+005v2p73wtn9etdOb9sf96f'
        b'4TedVOb9rj/rD16f637fSmHe6Fj8/oZi98aqc37Y/7o6Xzea+9aac37aclhG7vf9tOb9rxEtJMfyhFt3qHH5aye7Psk0ZRSoihmqrN5cMO02rn'
        b'AsDy5cMT6YcpWX9qsfD+rI7vDSNuWAu6oaez2wLZhmKuY3JSBLCb8uE1X7Vyvp7OS/gcmtjttQLjWv1y1GspZeJC/YMvTpzRZJpMu/JFk8lV+u'
        b'fqAyCzyyHMN1ouTbtKv5owMJX8fhSSc22k0oRr9OuDAh6Pq/TrAwFmYoj0K48v+SsGzXVqb11q7M5x1VptcrgOgf5NqwHZjoPjOjh4eJdLbdLE'
        b'aX88/T1ozgdA45nKrPNaLT16Fnu27ZLlOJ48Q8mmtdZqZlbEsUmtdlwAJ0MfgcbmC8uWPsJ3kHMakT5c3LYDBUh30uvcknj4h1cLWgUO1ORTWr'
        b'lmfece0U+9dgZKQG5ztVZv8Kau9CQzF3QmNTePSeD3kI+X7xnkFkM7vqrF9FUbJ5wn1Nk4ySG5JIgqtGRRVpvRe9RW82U2n1XdGKxzIRyv7FMk'
        b'COYidW13oEnks7oPLsAoMNTjNe0PcEeHevwiqLfpk5sNeZNwaR81/GoyscdmsM23DBKLGayZygxZshmsCcVMrfG1eTO7quAJr/bhiM82MtXH5r'
        b'B+MDvX4aovzLW6bNIzSN7nsCozlwzltklcle6ecKJ+qtPSXYb3hh92Cb2Ryy01I6VDn0FVh31KKYAAFIKpo9fB4GlceWv0zKb1Sdx9QrXnv9sE'
        b'XiuTJ48JvCdCk4fmeZ9P8yEaqn3zIHtYD1Z1XYkAeUxc2Y8BtP1r4o6NnsVXZVaJpmtCXGen7Dm1r9xkWrm0NlCSYp2c3E4EG/+7YiU3lQFc2d'
        b'jdkdfM1WOdmaOrqkuqeei83F0J36mE4CbthQOUf2oJX8VS8nvRYYImqzJ4SDJ3BQWeTNDoCiDKwEgYEc9EFPWYyou2C3SrkWAwAZ6LNzY3FSID'
        b'Fh4X6P6UPalkbZWQ6JZwSsWd0wPpHJ1zTUBXdoXuNnm0nYfDpTGUdsXoSnMq3VxHHhLj/g/5dGfuH+MyKQzkCjuwKSqzqfR0lZ2T1RSx56io6S'
        b'xcqwI57GYm3TKjshZQszO0CrKCFP2HadGskVmy7cOEaGRhBHc0O0uqHcjiN5+LsoisCt7AJ+OUidHBbbVcsGcHDjSeCzNroMRgdV1p+SoKgybt'
        b'GLIaF7inoXllXBdqNDbUai2xDltYxKiM9aVa51rSyntP6jauJK1aRLuCAbQ5qGtaB32qU5C35+m/oJhO8VRL2KTy5BRPWT3HzP1skiytl0x7tK'
        b'RMIxSl9A/zkZAvLy913eYYA+RJt3yN4jgqsLnfpq5KQDim2xzbchzJe3cPH7PAmj/1fvf5teZoGzyKWxEwanHLx+dpEA0qSSHfDqGn0K9YjSCv'
        b'345LHcuSmsFPPbyH1LDlGsuEynFXLc2drjPpH/1UUWe5DbOsbgOMm69uI30coXIsZ6xR0GVq61YXYO05TZP7AtDzHoI/swJgmGf4NpQZGB9mgq'
        b'h20cBl3HRCZS/d2T3dqBcyUwC5YLgbXtucK/LDZ5F8A6NSuil5n1XdbZNVus4jK+MjV3p3z9ybzzi0Edvl4AEGKVL4sytfARiix4ZZd0GN69jg'
        b'AZ1hhAgoqzlMAT9sjlZdkyWg221eSQ/1jqzfQ6xwrTSVR2iBqv7xtUbu2rxDvo6rYqnr8ioZueQRsWk192pgRbA8sTQwsmhftml2BobT27+aiv'
        b'y9rZajVMbr0jpjh8uUzLCDZ6UwAh95duPYlZ22bc7I8a9x39gMvnIldGFY11zSXF79WTvbNYZerKyQ9dYGfipZ4M4Fni7M9LCAr6EwebFdr67t'
        b'l4+QM+wRWsI0u1asvG7mx7tO7AyJi+z9XhXMzMlteXlEBfT2zK9bd+SFTJXdeHePzldDYt9/Cj1Dar/suuUgxBMaTVuNL76l8eQ47LGNLFPtGr'
        b'6HXXfnVZEZsYntr1D7PpsRu10GYCqtmALqCpA7yyMbBVZQstC2PO5ahMy8VUae3A9+Pf894j1KECIXNNUocqLOt0kg606bExt2a5avz3xTE1Lr'
        b'XAohk+Uqh9TG2XDVvvalyPad2+xwNccihibLSrIm4L7mLsu6gSbGZZgs1+4CJl/bxD7MFShH8m6xrCoYNRszT3u3DYyJ/TylpGvObeEButeY2U'
        b'G5OOAoO3W6Kqe6XDKybK7u+kG75FewSLZbCADdlascYq4mDy7H2dQpBPg8GzCM58gJQM+wq98RcbLIdO9sXtyR/ad/xyoA36H5rEWSHYg4lzC1'
        b'IqO53xjittpGxb+rCgNyol4D/qyNMndGr+rDLDHLxI64hsijSjeWuHLwGACLFZ64Ji7WgKmpjfVeKEAIV1yFh1FK6j08ccvIkKiwxJUY8mLX4D'
        b'n3pd6CM1tsGtSihlkbcCglHlyBvaLnlxkUIg6H0gXNRQ6D0u5ypWeLTUvOzbpBciTMSZXnVgn6npoi9xzZC1MHUjlNhB7VpXSpTQKd4z4oamqP'
        b'TD3NsRdlnw/xQ4XEAY9INzKSb73c2pPOJNkQ3qRqYSdDO+8MJJum+IAbnVtR18jcXz0iNY0nZ+hJyOrRc8xyJl7QttIKXbLITGQ+6eoyC3jqek'
        b'K1qmAL9HzUQaMWXNJ2anIzahUQQJ6Pruq7TqK+Tz6SVGe5iAfQodpXKjAWf/hIyrF1LWCUGWKuhwZMcpk0Z7k1SgP+cRbfTpfpf/L4fSQR5wSS'
        b'WuHyRypBmN0cwuZvlboq9BZUAKMcpAk4mLkvQi+MVvDD648WA1O+4ryfPCSHz9+mS/n4MPnbhFj+YfQ31PwB3dPUHkov+ErlGe0JHOTD6k8mCA'
        b'MdrwM+Zno1l3l3OLENpYkg1yg3VpYwEOiHhhWbOqNuhgZbtnzJirnHrRVb58rAo8x92GRzXMjdzFYw1YSAdmFWalAmJPQ3c5XGEnW7q8VbC5uD'
        b'Bs25/KvoGxbvQi5NAtVWgPuShe/lRJd4NspSBgMhqyPtYiW+Zn3xSCH1NUKF7tK4QwznLMAfCSSZZqPwjU2WLOJzJOJ12GTJXlYLvlQpx7r2be'
        b'i/pbiDsmqe+Z5GGhI7D+RopV++fGmlI+MY7bw11TANmhVpOkABC5TtbCiqgntAw5rIlozVrp/4CM/fXUsH5kq2Mkg4XDY0K7KQuG0wnpErYQ1y'
        b'dn5eWx3UaiFJa4WP0UEgasnDaCuLkO4cZaggCxJPJskOgLay+fBErp2gHUuxxWoX2Eh2RuFaoQWM9dBeHXifWActFaKDJi9Wuas8gUHRDCX/vb'
        b'Kv9oyzww4ZkKu/hxKHyy6JiHl4f2i+BrgrVNeXpC9YwbPtx6glScKvA7cykeGEA1fk5bLtqB+TNaI5Bvrq1NFt2tUx0I2NqHezQ/rZkBSTMICe'
        b'vpeDqzxVnTemDZ860PmYF64Nai3NyB3BWVJjAAezfYSbcwz8s7FQb+QRGq4NsqsR2ExDXJ/bkMkABefNz2ZXJPVXHrMXSKHbiVf3UroT1zdWKN'
        b'RJD53O1eudtL7a51asHa4ruhwkAYqBIlrp57jhSe2cZTdbm7HYuYQb+1p6CaXzpvkCIMNtx7Ytw7boRoR6O0elZQXqXevVO+CIY+X0eInfQnla'
        b'z1aExaXdsKzmsl4IA/ctc6DsG2FgZpdPftKAjhiN9ZyLBYFlMdjAvTM0WqnXShkt02J7PKEKnxRaZZGu18RvKGjO3lNNI/QzzQVuAoE9r0nLU1'
        b'4Ah28Q1uUlGai+BFjftNOb9nrG4NNLgPUrAPRNewJA0xsANL0BQNN3AIjLGwBxeQMgLgBATG8AxPQGQPyag0AvAcQ3/c8vAda/koH+v5GBqpOB'
        b'CiQDVYQof/rkbtvpTftfmQxUnQhyzwZ6QQWhN1QQekMFCSrBKyoFvaFS0Jsvnd5QBegNVYDuqQK/GDaQTYGvzWpkPlh9OQNe7FX0Zq/iNzOA38'
        b'wAfjkD/n+N0HNf/5/63NWf3hM1LyHlmcJ6IsqeogLYTm/acU+UchIw+eKcfLaqlQceOyT+tooSzKLiQn1cSCgK9ZKwsCuMJFge1LYEs820ykcr'
        b'F8D6dyxVoO8IcTHTuz++2pu+e2qnN+3vZ5H1mermcJkq+BPl/tkW6fGDpVfqm04w3sNmdf6Wa2bIhNU21LOijz7PN/iOPrO1/dFp4/WEo2eq5K'
        b't2etNecaeeCLKv2ulN+7cOytCijkzF5fDkUbl1VQesayQ21Se33cusmi9wzHiT0VTnRabWSmJYcSl9tdE50oKLVXiZn8TfnghXVW3y5HC95XsI'
        b'ha695Si/VMdw1nW+orvfzFKZhl693imnym6FHbUyfDOZ3KRlcW+H2riaMa6nWfREjVmK1NQj+HCLZXXkGTILq3zD69WsO1gLNPtSzys1MN13j/'
        b'rXWEuDxfptiyk9cxBftdOb9m+ce5+qc1I3NelWL6yiAf+afSrCprYsclCersb23QvIp4p/F/P8lJlrM15zFZPKUEeN8eevIeWLA7+/pZvLm24u'
        b'b7r59RJyP4x0ppK+agf3pyuH/1U7vWnH06QOwGbUv/MwhexGskiEm/yW5Uix7qVTryWvV6Ti12VXMrttG+211fJWv941+2XBYpl7MvM68wpxMj'
        b'UaYZmSaMVS1ampBXoJE3b4TN1+175iyfY3poL4DFLoiSktlk4VojICxukSxywWlVoeow3X1Jplmf5WeqRp5YXEojTVM3kFKrrrqghZWBbAzvv6'
        b'dvI4+BfUgIG4LVo5+2wrVx2ZHqh9sZJrnrEN4b8/8e0XvI19trMBk6yPYAIC2k8LCWTN53cdGg6zV7wdGt+sJlNSo5rxvNR+nGWGf3eB29ge0A'
        b'HIwFhGbQFujxfeO6IRjZtLVIUa/cS6u5VtRHvTIEgtkYvOIMMHs0Q+WXTNhA/W4gHyvWzbk7A75SaNW3Bzybx7G6MWNNdIfILe2LkRvuS4eeBx'
        b'+8B24kTjOO872c6k+SXvt55QqfjGLb4c54ObvefRTm/av3GLt3VN/pFjjtMjYOj0tGLLF7jY1E+3E2Hvt+e/5KDkmefv6DQ7kL7oNGunN+2w05'
        b'DYtvWdRIsS7LDCGXb1f+fNqRHdKsIeOXbKCEzl0tvyBCOnP6MP6RuDnvImtixvYksclBAWFnrVTm/a65c+y+ugjd4EbXQXtIE5MLJRgEtbFNUy'
        b'rsolXmo5uO/2pK8viEtFCgUu8CfRzKStPMZCgUR7FeEowd3piVWV/Cm89Qw7otrN1FOE0+RTVe8U1bKTI2UPg4TbWMOVM+TOa17VGJyaXSeS9j'
        b'B0ViuZnuaLgjoXIykAVQTRE6kcO7hozX/P0IGAgduTqoL8cZ3BpNFBdVfErLdoT9Hp103BJRXGLCXDS+yVdXjprODtkY7i2Yk2YtP38NDMXPoq'
        b'zweI4Q7j8+r7ib3eDdbc5wCcd4OkrtVBgduefPMmdN1yEH+ZiFirUOgJ/KU81lEnjGTl8OHewBMADyzckYcoQJnfCNVyTSowW8wzFZkzGAY9sl'
        b'3Nncmh+hi1LeCyYGHPikPqiVfpYvNaBkZxj/LHwyrwSquU/702M+RVkuZkLqxuC32GZjTahLGPTLPSk2+zxT/y9dTdcAQ05BsZqM1Ax7qSZJ6R'
        b'vTTvzJ22QEgRvqVmUoiBYmX7T8yb11vSo/qkCIb3W1J5syWVN1sSOofTmy2P3mx59GLLu7SC56eXWx5ov91SUaqTsCrcq/Z6lee8z4PQmzwIvc'
        b'yDgNbbLZugJFvB8pLWDluf7n/bTm/aYUhQVbkbBgUqLlIuoI5Id1Ak1jvY+2UnliWuSwxIwx0Amq7Jq8N0rPI5rug02+ErVWCmFAJYa7LsoUOC'
        b'THl8z3S+TFcocYjg7r7HKFgOi0K7vl21sGgzMGN0qo7+0kBhtmW1VTxFDcTkP2pAWG8f29ke1DoUwjIsYZkgg+XKYbVAETNdcytXEOg4Vpoa4F'
        b'gHaUedDEZRYh0pJ9ZDB9nCd6/54betqUx5kih8rTn6eV2iqcMLoV8PFVTLlVrgmaBGl2juES0tnA1Sow+kS6Udc9LU+oqTFBOFYjxTDBhZbcOk'
        b'p4LT2pPolOyFCKz+mDwAOhpqFDIV2p3qVFPpNnRlswHvqMkEwNWvB2tOKb59ot/TXEMbyYrT6UDSHaBDnK15KDj3LDlFwVF/spUz8SZZmzqMN4'
        b'O43i+xpg5vcmn0pFGha5BUPWXFBLJotYUuyKlhxdxKQkDb50LPWlJkloK9YImmT3mPiiWatI9RAOz8FQZWlcHPLpfBeZZoOjyBL0/iqiycBZhm'
        b'zK2FHsQlMwZ4M9deG1dDdx9rywPgAF0Pc9l1wA8R1BsxzEf2OUuWtRlGI5C/aU5bu3KinegRsMv0LANYptiYz96yG4cpzyxCZk+hzRX24BdRIY'
        b'ofa0hUyBXLVKJkqwRicW5q3iS+RJEsys+/YjZzlBWYujkNdCix5NoOHYkLGU27ZmH3IDDJDFFVPGUYyol/OwdPawmaXLtuDweryfNu66KMlP/u'
        b'hUk5AAPin2eEZQJAjR8zMj6BrB+HIx25sqHSkDqIETig2Ue+WgU6Oz6vZb8bcv7kOGWk3fFJeEjTLVDNRzMHZTM6IBrabpIvsAvIDrV47svDeR'
        b'GkjYbkityEnVWcp/Kcw1M/qovHu65SshKRrIDyghMrEVW5T0HPvk08rmpVTE7NtENYRr93+R/X8Cc4VmrhyikJ32M2IBkfMxkIVkxPCXr5jldu'
        b'CRs9nhtK/9gMQsozFgtOvuLBe+zlJecaDuEfOBg9GKNa45s32j9tASKq4ytt1hCW/1E8xci6OuReEEg5x7hx7erwFrStFZJMWfmnhdnISS3FCG'
        b'StYykd9VhKkhxe6pCvunWg57KP8ZpYSEe/XyQhYx8eF9o5F2Hr7kirtWvoaM/ufSOho7p5O2v22DJLMx2sRgjOMYjPRwTho4zcIc4TTXyGYIJ1'
        b'8hLPWaVGP6HlS0m7qtDUAdK3Xi9SscmFZWjMSZBuZGj0hTcShjHj5Do6UHmpRlVIqg4uQ9NWS5ZKrkIjG2sH0jVx9jlTe2dw3EtNoc885CeJUy'
        b'dZeDORoa/Ty+ZsaSKF+IyiBnDBTTb964nFxF10zUoHlhVhROkzC7iYTOCs19UxpF10ESkTK7tI4yAgSeJSHyBDukI/QOZl3oBd3IVkC0kpchd3'
        b'0VnRbsRdVNNv5zdwE+qx8lXWvWUChRO7pj9ziL4UU2wlWUABxGcmCB93KP3SnEDehKM38hrugin6eXf0c5bWaIwkWIZ3R1IHcc2UVjZwaQzRlN'
        b'2TsNV+EMdpQ8GUT5WhYiBoYZua7q4bCWV48MrIA/1QI9GOWXQjRiLxRdtQMsS6rQKlttAi+ZSTZTqRhRKJ9ECmpEZKQ98zqzNESsOIREAaxb7I'
        b'BpVPbJeT0cByGUa7r8kcN4Q9PmU1YYYXspcuNmWBDuMSyrKLZT+6rzcN3nWYg9wliRWyHmqHyftG1aPSTsfBkPVo1C5srpD00BtivYpqZZR6Fb'
        b'D2s2ybu+LLmoWHq0HlDTv4yfeuGQwVS/TRSlaVJ80MXh2cZL9EM9ompOOx9E+smjSldOnOQrdHslDR+JRbIcZpPcJaBsoM5BktoBDOR18MkOPh'
        b'2Pb2nkkigsJyN//WdBXPSfCGKzqL6U6SYq5rEuShSKFY3Z1lEewLXzPmY1Jb8GMcJdNpepxRXALiSbLDjyPcR6rphLiDohE6MFoPdQd9xQVbTa'
        b'GXkNCFx9pbltwGG4fP2co3WglK8c4M+Yi3e59AYYAiGd2TnFyoJfhs2zfyA9bnt/IDc129Jw7tAZbvaAMuvz6OPCnUFghD2JSPCGpXldPXnHdk'
        b'ftU6SDedX99T2TdMflU2mleCcDDj5e3DQPPKObf3ICS3F+R4bQTfm2+to9ardXrQzXWEk1N50LZt3uz7IuM/vwD78t8M7IuKRAxEGq1IJEdjOe'
        b'W0JuePUmwGh5waIKpcakgljmkJVgF/jV5c5ViiRXKSlIm5R5shTI32g/sOPwON+G8GNILoZBVRNcdz5z902V2P7niNPB+K5GFNthzRzS294RUG'
        b'65/vC978N6t3Q4ueoqQchRiZZB6wjX5G/neVmFLNm75l95STJs+XKByfnNK6YD3FFUmgtUn1lG/FOGF42am/+Wf67es3pFtBUUuU8hIZ7kVjBa'
        b'u3Jgc4lfX8waDlauIgG3gbPBZg++hYSuBTwwBUMTdVt2bZv78FiSnPU/pQlSiLz27RZvfd/TP68qsEyhr1yjlKZrcdM5psnGpWgzu86ouqB4Ws'
        b'e3W+wu1Z93HnrajzOloIGN8Mp89oVouDov9qZ5dkkoFacshZhRWx981EltzhP4/1RDqWay21mvjOa6giua6c9rZKWPZbhuX3w4b/VH777//0c6'
        b'Wn/vkMd/xaP0Pm6F/6Wv+JyJ1VESADQoamBBkAiGDLvCaG6A4yLMvJLuCeLTJK8EI7M+Jf9DhSVineAFFSJShtgyC96P6Olh+9u9KJKSNkek9F'
        b'b/MnSB5dQRLC7xY8IUKX9fvH8CI6HB43DsK/ZmX0m9d2Mg54/uYgLfgczqBJvf/uC/p5Ukj/8pXhV8rmT0PZnOqSVidceJqEP6DJiiES5o+G7B'
        b's1I62AsGzeaElXxQv3CdcdXrwWgtiNVxfO299bt7ckfz305vTy9ej29ejV69GL16NXr0e3r0cvXs+/JYkwy056975EqhzlyKCuZim6Qhm15JSI'
        b'VnPtxhBfN1fN+59atzd0BmWdWRvcUUu1hgb2GZvkcnkDIA7Y8a34MkXeyV/Ab63bG9r6vcpq5YZNqSZelM2XlFdQGF41757QKZXwhu7YtFsrGT'
        b'gw7i+at+8VtEraJcMKxt0bj/tnH/fP7vRKNMjzRce7oUd+45ebxc+WZPkXboI/IxrkT/5avzITfwpmYiUsx7DrIryrUzIRsQ29Abvp5h6BiGag'
        b'5Lm24T5OBTDunE9QRr6Zlgl7Fr/Vl5BlYEB/5U9NCjasc1AZmuU68n8R33EBs/uIw9sJbujTheLRjm1qOww3bE2bMjzQjLly/rM54pEW9tOVv/'
        b'dBmAdIscJnN929wCO4mv6eG1mq1hyasM8NUFwKrYOd5WUdW8wFAX8NHA84hgYmmvvqwthMlmNlbQIbynblZ9q23BzWe7qPWbjO7K6ocdfmNCn9'
        b'fDbDNDNDKD/XBL4vIXLQMuTbMZSK40SYPGdK7g2d9PgCzrV9+DCnzu5piuYgtAuPlmhEtgMfeizfvAH/Suz7ldj3iyD2kVIfOizacotF57yDmb'
        b'p7OKKfWyxVtfu4egT7QbnJ91rw7qoG0XtfGffDy5R9UDoIhx14qSAZuFxbYGZjA2fssaacIH/NZOAHZ2+xgLTJEbq0NW94e2ryXCCrj110ceBr'
        b'tW+UAwHQ8geoTc0wx8RMvU/m2jriZs74WZrzhqwnC3HnHAg5dkd1PhZK0hqYQn5yZaiJCYUUlbHDyh/EMzDmPWVUdTz9LZNq06cEMpwdmz7COn'
        b'0yEF4wNK9WWhjqGvAmRp5mjilXSfh83Y6fa+ApffKoT9HMlDerCJUGLDF86sjwt56hDDZxRiEG2lQxbeRvKMcSjjittzJviHu0pQ3Eob57y4ff'
        b'wOgun28duJIdEJzCMMvkEKQRsS9dQ0WdNAAWXh8zYyXQUwSMBhzOLDfHIlcQUYQs1lC05I10hE1F8IMrxhgYtVRfW1RIYyFeXYnWgtL4YQHdx6'
        b'b8o+R+NVuZzpjoZ62UzA98juzeGfEKrYO4LqCf/1hXek30yQBBljoKoBYe8yOzHQLy2FW5MlcrAhMofQe4YxqTtzFWIZQ9U/P1K1qePY90nGVO'
        b'nLdhv71m20iRQ62sN13vZgGyfPUVFEV23K/np3PXXWcff0m1OLmvyWkGuG84uU8TQrujRuuLFqymy69Z6WbwTuZEDv7Umw5U1jFip/qPwkYLpy'
        b'tYnzhMZeSDR/1iKODCyAuEAx/Ni25KSXJVo6tYibmXKx4h1Zjs7CCr2c5HpOnDk9GffuyphoKALD5t66hNh1W6q6QdogWnC/FunbQnx9428/Mb'
        b'qHfPvhq4TMnZTW6Jsrbm6D77JHBP7RSTipmZ7KczXd1CeWOCXpcADwrJmI9OiczGaXTMeruo+V869pkyzVIrG3iObOWQdzkR+GZ0JSCR2chJ6F'
        b'IJcvFsLixAq9OBa4GPvpDcyDPZnJ/eLA3G8kfsVyaeduOcN0w8XdBLZ0zFk/V+5Qqso4PX4XlyYtWZRuIRdvUrEU9O6uGrfLmffYiqA4H87U3y'
        b'7cl78nEY1xFbyL7dxuUsEfY4kq/yBCN/8PB0rIDcpPPw7DMbExPxFEaTnAudiCc9sRdBO3tZAiew9BqPbwlY342gR+rJhrCjvXYwzVxIMNZzAc'
        b'Vvx0jrJJh3XvYysdYCxQmDFsvi2feNP/xmrtltfPnYVOA2vn0XnSe3bqfk2QIJXM2PfWoMxG6rthUFVju7w9t20xEJ0IyHanjAZW4eKe9sJqKd'
        b'sVRKBQotM8hPvBnawC/7vVVAYcbg3WXtftnyg6In+x5dFjp3aRitZAPt9dg12sQG7LJgdUB8DqJeUVUyZLRuC9CmXQFBjn1xYuSMblyKFuTEzN'
        b'WTH4wjADJib5co94urp+v/SowoR9KP1cKEM5H1VI4NZIodRq/K7Rf64vbuXARoSzu6kysmvJFlNNuAJLpq69QcmfPmSgll1pr91n3t4FHvOHss'
        b's2isiVl7uuoA3zPn7el6BXi2+2v5WKhRCQZz+F2B2bmsLHPfcPe0W8e84+5p14HQILh7K6RNauLt2eqJfcKj84jvmHu6j6JKRgl6itID0Mt40X'
        b'U/9son4p72+UwCNJ7ekOA7U97CNU/n6aAb4p4uvCBqDe6eLkJj33H3rDUpMFLIcBSqDXl9d19nV2ZB+FG+Ud/nVT24e3K7Sg1d5SsiiJeDvae/'
        b'Vwuy1rZPtTH1W6PrVeSwnvIcflCVEVqXR/VTqubr174xua5Ns3n7xuN6nqUknrh6Kq6/OJlNG2VbOV1lZ0dpe3v1op3ZNNs1qQZQCveDmdoBgC'
        b'phEPPsFZP0TxDzqjwr2NmCnMdTdwZkCz1NJasO9ESuIlkQ54tjlFVwFLVWK7Xq+YxunJhVLDpLQwZFT1OHIF8ZJD05kkTy4Hqp1adkIWj7xoeZ'
        b'1PQ+D40fS+RXD1IZIOoZCyTPsFDF6PKdJKmAYOrpqPHVdNqjcRmVdpEoC5KejFijiWl6ZiK/oL1wMeyO092vjLrhve6W3NfG6RMss+GDqNd6i9'
        b'RbzxbB0ukVxOfB1ZMlveWwN8h62nM5ZxNsPU1A1s6YrSczXvsoN9rkk6kJkDlB1+sSfoA39TBDF/Y7J1vporIzn9330i37GgiHgrC3S+HB88Zp'
        b'1a5tL3g7f6Lf/qn8PQD3oZ8U4oZ9IbZVDXDLBFPej8cUP5WdFO61v39eAHgt+iYeF71B/9Ib9C+9RdhcJoObG5OhTJhcFPHWIuQv74X6TXSf+q'
        b'aqXt9U1etfajrntSzVJBpVPYtDAfXe/+f7+oHc3u/bMe70BgxOb8Dg9LeZ5f95rc3MqcYOZGoG3g95n1vlfK96+YG4JFj5ljBH/ZnndNmmW6Oq'
        b'W6uxISeD4Vmwqlr4m4DPmNarNJFGKvVtB6JvN6c6ynOLJdDmOeQg4uH2nUXbX+o0hmbbL4IpAt/rV6bIT2Ludf5I2bVAmnoyeJCo+oOrAj1qKq'
        b'0utW3rI7IW959GcbnBJh/cHOTcWHViGL1kFwnW1WDLTbUm8r2GM/bVKgG3keobDA6RzlfhmMHq5Xi5zF2UQwH11a+a8M9amjtU0f7y2kfnZmFY'
        b'U73zVDNxdtc/xfoDTxV76WrSSFPWKg5qxv2LWR1/FuV6V3XjrA5lebVDu2yvhDW7rHU7THmdcjKGPNpiL+hKR8h7jMTKkCmgwpyuJ/CKE2wFZ1'
        b'3glyy+EoG7Ng9+W7xSWkmUWbPlanc1j0L4nT+p0zXk4TSZNG5fvkUnKUhXC7GyL1iG4H74sxWy40M1i7JlMFfXnP7r4OlbzJODY7HV/qLvgPbC'
        b'931ntYwWXHrC74/X0fmrFZHe4PfpG/D7eEWnNys6fSO+/lviXhkoWWNssLzQAff0v5I5Mx6dx6Fhf8vglDeDU94MTrmFyt5tt/Rmu6WX2y29gJ'
        b'retNOb9huPh5prZCHXIV8V7wQUrPdN7lK0JgJaOtBfJdkI07V7DcPEnliTd/ec95et+59zrYsxOQOWbK5LExWGeEXSrXIRgiuqe8O4FheCCD12'
        b'1iGz9e3mdvP+qoV/qcaDMwJh3T54vXvwev/g9f7B6/2D17sHt7VhzJ5ZMA70GqtRnZCBISeiDuBhCmyadQ8I9bq5Zt3+kq1UFp9srDAuqyLzwP'
        b'ZLt/ecL65b9nt1IuCMIn9cVfqrZGpwGvheDqepzx4uX1Aa/PPDuw8Mx7jtvvGi+6ZbQF0eeb54ghUdkDv83ZZQ7ez38uRHb/YEerMn0LfB63/C'
        b'k5+RI8t30CPrG9ZJfcM6qd+TMibVSWyzqu6Pc5teGaZb3vhiAgkPHT9Vv327bBO9TKc92ulN+58dX31W2cRIPiA5ie7Kf647JuqGXwRrGL5X+Q'
        b'56Lb35LOjNZ0G3CZHHuvBy+rym79Ip/Kc3CR16k9Ch7xJxu3zWssUsVQuTXbxr0XbM7y3uuJvSbOr8wabNbFXW704XfPalO4caKXZHYb9IF/w5'
        b'Z4xvO2V+17nx74fNHiRjPTer7ZQsP2X/hMvOr+z3n4j9/p2r5s/qS/iVLvsrXfYXQZeda3YkM0dm2WPkMChsF40T6kups51hZbpW1R0Qjt2VIn'
        b'uyNhVgm9ijjU6nvNCbKohvEEoVTc+GKYnjkkarLAYvrHSuoRqsgC1bjguRnpaRZPQXJ99waVUmmvodlVZNsca8odI29f9iTKRVedkBx24Yj6yN'
        b'GxYtaWIp8RAOEm2REEnOMGVpiGRl0lXnuMRGwaplNRLdmVNt7EgZ7J0NuhV0WjetzCtVwGlVz1IsDfJJe87JkFHLarue9TwUvKeOD9fcleV5dl'
        b'sZhOjZ/LlasmhxdZDRVwWAWJ09gycXwIhVIpG8FiVnTPNh0brEnLf2lwEMa1cerQrZNp7Y/PKzqk/LHY92KLopk4/djKUXZA7ggLwxFjI5CbZO'
        b'r/XGBJN6XchXxB0HRqWNpc3LkevK8mjqvAeaVFlEYvnGiD+r7KvZsPM6awFoM6bPUlndgcdJdsWwDjkjuGN+MUFrTJ1FTHfE2W6aa8h70qYEa5'
        b'EJ0FGNvHVg+s6GlsatVu5w9ty09PRYfTM0yJSfK1ei2AON7Ot6uzJmNe2+cotPhMYVjIAB/GWW9Oty4RGf8sAWYYfMJStJvdOxWVrYZSw3N7bV'
        b'xuuwfWqiHepL3UYt+RAr1HPxMk1vqLSfSgW8iL2EUaasqldOqFNpZfAo81GcSSvDURZnKTzXZJDPOtHRA60dDgzPLGADao9S250tZnUe0fmiGT'
        b'/UkXiQbSDqZ6IBwDZFiz1vpMmfTDGplQU4bOGtMgv4ol1FKPCcdM1cr1q44MT17GuBu5m2kmwi6nrcSbZjd9bZclpcyRBSoeirtHJjlzlHwNBP'
        b'hFId9M1uBnxpMYiqJqAB7dWNzeTB1o05ZpO+LZhn+1nly4HX2WcvOwhsNIKK+g1U5W1GVhxhRxzjrgS3WunGGrPzjeen9tSug7Oeoo76YKaGyw'
        b'Qy6o0YUm9VLz5xErxCX9ugtRkqKrIC37MO4/bZAswzdSx1BjRElLU1/DC8ztzbzzpr34h7qx3Zxg33ts1xx7yVkG07T6lmE8yqWxSy3bQ1nK9f'
        b'eD9GjQqq0gTXqCaqhIP9p0JUCFZeLPmSGaVurVoBv9lqL/oYLatW6lOspj7BmtDrZL+prj77YmzhnFxSnXv0XDZWS420CLpjqoH2Dq26drmUNZ'
        b'u4ewdml80VwxYz9MjUo1ObV7qxjVbrWfvF6RAKYNkEGblmgjoYM3J1A+Lcg2FI35FNpgI7V6Mbn0yl9jTGRpmylfQJSavu6dj6vLy3s3JZlpqW'
        b'VmUn5W6Z9wOYaPIRHzdWE5xxUOuxG1rwdOXFoFmn7hlKYKf8O0aZkQt5yxyVCeZsDOyEFtaaa4aT4OVWdv5Ul4u2IXVXRYaV7rGHWruFqJOah+'
        b'02rj/kEiMb8qyWKwq03SGnlxRYQJnUWjwOJmBpSW6vSSlAC+tNlZME7o8rzO5qTZFwWG96AkKC4TnJ40nS/97j0rNhx6lO92tiiu8ny0LC0I5T'
        b'N9CtSu9cY/zVq0XCkZkYv8QR8Z7cSm3dkw7o1xUs3DnldJ+atvd1aVc29o5FqTEQpwx/Tn06oL61D7tJ+VoWMuLUbURuy/kn3U+ek53kDlGu3k'
        b'tZdyadupptYApqm0hkL84/Z/i1yu77eXEZNbrUzmTWw0tsjlEhXdfI/fxlF3ky6Byhn/FkTna4cy4JJ5BXpnI4e2Sxeqb4fvLpaPpszGmGf2Pf'
        b'8Hs/h/LbMb1XWax9Ym9OlQC5OtMFwbfxbpRdO43RFpKtPbF7DaKPGLrVJF/alfccGl1yUa2Js0fBlFQxnxtTTlYCybxz5dyzcDLRtAWTjZ1558'
        b'spR7WxGJt97lgFO2QpxyLZN11Vc4PeW41US4A4G0IEo9y5dMrfnBr97IYXJ+oqAceq7jhUHMMlw17mupjCHR6dmpAbfGvSqb5mfeafstOnKgqs'
        b'qSadsjz5R3pvCOquiqUR3fp0qo7RgBxbzTDIgXlnBaTgBMt35gZ0T36n4dQ5lIG9gcenvf6KZblmPrBC3ZJVevCBuak9Kd/xgauSm4ds1Lpzrx'
        b'dOqRzyGLri3jGElYuapEEOD09N/TVk/+mJ6loa4vHa66nd1+AbgrCM/GL8SBZutVGAdai9jIItlOCmNM9yHxcFY3g1mbGDbsw9pQXpRQdreKkE'
        b'EQNusL2AnAc6yP2Fw6fs2FnX8nD4lP18Zer9iEdaE5KDjTnsB72WaMO6cdYxMW24lQWWrjD4VHdrkPv0gG+oBnB6UA/41DQsxYLBGZaRqdeFO6'
        b'Ra+tyUOOUrHFN59HRcCrqwLnb71t1T4qqCOcH2wXA/S7sFV7i2MHDvmSksE7C9Igr/vtbf/o9foMXXzXv93XN54Xv9LMm8P8F7/Szpue7so6KT'
        b'JLHb8kVnK6uxqwONHN7euqFSkeWfNV23qoc+fx6VF3TaL4PLe/di/ynJvIoCnzxVzlmOZLaYI6fYR0VezrNlFzncHVvJHS3pjq67mkxKcuejpa'
        b'W1yYiua+aUW+Kq0bwkDGF2fx1eDpwgvwT+7c2L/UrA/SsQcB1qoWSAoiKdUS69m8R/HgDOTTbUp1jOkEuzUPyKlv4teDmrpHz7LTO8brgnmlIi'
        b'Sd7ciTG3138fGA/O31/5jH/TdfBXguJPQ1D8O8G/wjnwS2Ak5Rf7uVKSfpL3+rugDH33e/0SOEA3L/YrCegnJwH9Pa2yP1fCTUjqjaGoma4HR9'
        b'7fF9h6kmL1OgvPMijwJN8ux/QNHfcrRec/EUUHz4FfOTq/cnR+ARyd2ZYemzFFh6j3Kzum3vxdv0xqI+g+J8KGgUVVG4+urnX9tiUcrBlUzYrD'
        b'yEYb2YkvTDM3UIFwEs7tPam8utTxDvAnHQRittkTk3BobEeB1CsBp1KHtnGOArm953hx5bz9vWXZ1HmU0L+INqqUXBPq30twuM0Waxk2npkWo5'
        b'QkKqiFHTFagGmI5W7HpEApX43rblqGeRNzJtNY7Vt5Rhe8gM2P0SYADRvLBt/NpsbdVe5Xh37LPIzU4QIyaXRetF5rzSwhcgfIzchyzzXD7+46'
        b'Xl05X/yk4XL3Hoyt6ojbbMjs2EEwuLX6XACzpL6aC/V2LtTbuVDv5kK9mwv1xVyod3OhvpoL9XYu1Fdzob6YC/XVXKiv5kJ9NRfqi7lQ7+dCfT'
        b'kX6su54KGbAj0A/sfZNp0VGoY1i+4bDeIzAwf11OfuUMed9tyYWlO57YKedN/e0kb/9joDG9/9Ih0bZwPu1zYDSlMvDWRkZwgh5mTc59vE3T3H'
        b'3VXz5Y8p/6SruZdCPYL9pChGauV8m22qvBUgcx3ydNNoIbuaxbVyowzV22g3BJvK4YZ+JrlMd79tyU/N6DSVyyzYt+7mfoYFvbnKPvKbHzMWlZ'
        b'w4O2ozg9Laa7IsdzZNWaNl3z0zebq743hx3bz9NePhMrcL9bMdX/dWAHBR7haTn71JZQwv5BwHLq26gVKcu9jhIe63w9jvh7HfD2O/Hcb+Yhj7'
        b'i2HsL4ax3w5jfzGM/cUw9hfD2G+Hsd8O44F9uxuZV+NmJ+XaHFI21xEljjAB3uWKqTYajS6GNZNRzMVqjnQecNbMzUU2KviXggrAhQCbx0aFJT'
        b'CoJ4zZCOQoJfvJcSCtb+43bi+bd78Ufq5yy43ZMnrZBhaHgQK8aXULuzl6YlVMl76Vr5SRgx3sR2fL3FxkBFH1FrrgbJ0r86m06LXAAzpdRsEW'
        b'BdjGNaMwBOY7MWNe3HXcXzhf/aCjumdHLCM3V5sLkH7czwo0eXKIawfEAeO8wMkcnBcuQd7oycMODcJBedEwaW1oYffZ1xxJ4cApLz5j14XYcn'
        b'u3ga6YL35iGbVztwVeycm2bQCY8zqM0GHrdr/F67Kz7xeKfb9Q7FcLxb5bKPbtQrFfLRT7dqHYdwvFfrlQ7JcLxX65UASH5WaiBpMFTroHlQXO'
        b'Eyovpl2QWS6z6EFkub3hgNfMVz9zO/eCxXI3vYLIctscXnVohQ02y90adVBa8EoUnBa4hAWl5dWNx4tL58sfvV//gtQCV7lgtOC2eliYUt0TsF'
        b'1MlkfV1/mO0fJJvaxaoTOdu/aVCW89Xl87X/+y8p7q7ohVVI9vrY1Mf4kPLTf5YW10OeTvDZzk7Lx+kWR5JqvcPmzQVW6vnfari9rG/nVbZQWw'
        b'LZ55g5ZNDO5rY44b/WSiwgWQQtJfDIwfTna7uXTevmicT+oIkiuipkhUWeeNdR1u68ccQ9O3v55j/fUc6y/nWL+fY/1+jnn8iTt+vOq98bL3xo'
        b'veGy96bx6TD035+XLyzVeTb76afB5s7F7GYkBVUfkELm2DNtMKgG0HO1SJi5ds7Q7SukQh100gyCj5suci4b/89k9/+J+3NUL+m5UIkVS9ymIP'
        b'VetwmuOaLM8/LlUMRUvLQZ8GMatrrc9KVs2yri2Nk0rb9GE758o1YptnDi3+dy07fP53f/wPefz/9qc//OG3//MP/+d3+gIvuso661U7nduv1d'
        b'Lr9an99fX0tr0e7bga+fX7N+30pv31/atPht/9jz/+6+9++1+0L5UvtxSIPyQmk4Eem7EGgA3PD5+7qXQO764OtqTuWx6IvxC11XVQ1liVWVOf'
        b'HF9MqpKBG+3L/TWluIE6mYlvVKAC8UOVwLaT3n6MLucFmcb+RcrfaiXlnsg8PSss/SDhZ+9JkeyHvhv3rWnuqlhi7ZmQf1OT9qkE+cm0Lq/Hyp'
        b'IpidIra5icmftsamQjU9rJxkBq4Mf/+H9nWJOU'
    ),
)




# === Part III: Multi-Orbit Diagonals, Balanced Binary Tree & Solvable-Axis POT Suite ===

def run_korbit_suite():
    results = {}
    negatives = {}


    def need(ok, name):
        if not ok:
            raise RuntimeError(name)


    def reject(name, false_prediction, observation):
        need(name not in negatives and not false_prediction, "negative control: " + name)
        negatives[name] = str(observation)


    def mul(a, b):
        return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


    def add(a, b):
        return a[0]+b[0], a[1]+b[1]


    def conjugate(a):
        return a[0], -a[1]


    def norm(a):
        return a[0]*a[0]+a[1]*a[1]


    def gauss(x):
        return x if isinstance(x, tuple) else (x, 0)


    def gsum(items):
        a = (0, 0)
        for b in items:
            a = add(a, b)
        return a


    def gram(rows):
        return [[gsum(mul(conjugate(gauss(a)), gauss(b)) for a, b in zip(x, y))
                 for y in rows] for x in rows]


    def gmatrix(rows):
        return [list(map(gauss, r)) for r in rows]


    def mm(a, b):
        return [[gsum(mul(x, y) for x, y in zip(r, c)) for c in zip(*b)] for r in a]


    def hadamard(a, b):
        return [[mul(x, y) for x, y in zip(r, s)] for r, s in zip(a, b)]


    def perms(n):
        return list(itertools.permutations(range(n)))


    def compose(p, q):
        return tuple(p[i] for i in q)


    def inverse(p):
        return tuple(p.index(i) for i in range(len(p)))


    def mon(a, p):
        z = (1, 0)
        for i, j in enumerate(p):
            z = mul(z, a[i][j])
        return z


    def permanent(a):
        z = gsum(mon(a, p) for p in itertools.permutations(range(len(a))))
        need(z[1] == 0, "real permanent")
        return z[0]


    def principal(a, ix):
        return [[a[i][j] for j in ix] for i in ix]


    def identity(n):
        return gmatrix([[int(i == j) for j in range(n)] for i in range(n)])


    def scale(a, c):
        return [[mul(v, gauss(c)) for v in r] for r in a]


    def plus(a, b):
        return [[add(x, y) for x, y in zip(r, s)] for r, s in zip(a, b)]


    def zero(a):
        return all(not norm(x) for row in a for x in row)


    def psd(a):
        # Fraction-free Schur complements, with exact GCD removal.
        if any(x != conjugate(a[j][i]) for i, row in enumerate(a) for j, x in enumerate(row)):
            return False
        while a:
            d = a[0][0][0]
            if d < 0 or (not d and any(norm(v) for v in a[0])):
                return False
            if not d:
                a = [row[1:] for row in a[1:]]
                continue
            b = [[add(mul((d, 0), v), mul(mul(row[0], y), (-1, 0)))
                  for v, y in zip(row[1:], a[0][1:])] for row in a[1:]]
            divisor = 0
            for row in b:
                for v in row:
                    for x in v:
                        divisor = math.gcd(divisor, x)
            if not divisor:
                return True
            a = [[(x//divisor, y//divisor) for x, y in row] for row in b]
        return True


    def order5():
        t = gmatrix([[0, 1, (0, 1), -1, (0, -1)]])[0]
        return [[add((2, 0), mul((3, 0), mul(conjugate(a), b))) for b in t] for a in t]


    def pad(a):
        return [r + [(0, 0)] for r in a] + [[(0, 0)]*len(a)+[(1, 0)]]


    def order7_table():
        # Drury columns (1,0), (0,1), (1,zeta^j). Work modulo zeta^5=1,
        # then reduce the symmetric sums by 1+zeta+...+zeta^4=0.
        n = 7
        a = [(0, None), (None, 0)] + [(0, i) for i in range(5)]
        def entry(i, j):
            return tuple((y-x) % 5 for x, y in zip(a[i], a[j]) if x is not None and y is not None)
        e = [[entry(i, j) for j in range(n)] for i in range(n)]
        table = {}
        for p in itertools.permutations(range(n)):
            v = [1, 0, 0, 0, 0]
            for i, j in enumerate(p):
                y = [0]*5
                for s in e[i][j]:
                    for k in range(5):
                        y[(k+s) % 5] += v[k]
                v = y
            table[p] = tuple(v)
        return table


    def c5int(v):
        need(v[1:] == [v[1]]*4, "rational cyclotomic sum")
        return v[0]-v[1]


    def moments7(tab):
        a = [0]*5
        b = [0]*5
        for v in tab.values():
            for i in range(5):
                a[i] += v[i]
                for j in range(5):
                    b[(i-j) % 5] += v[i]*v[j]
        return c5int(a), c5int(b)


    def rank_two_frame(n):
        # Row T_{S,T} in the sum of outer products of all permuted tensors.
        # Dependence only on s=|S|,t=|T|,l=|S intersect T|.  For n=5 the
        # two coordinates carry factors sqrt(2),sqrt(3), for n=7 both are 1.
        d = n-1 if n == 5 else n-2
        pop = [bin(x).count("1") for x in range(1 << n)]
        values = {}
        for mask, s in enumerate(pop):
            if mask & 1 or (n == 7 and not mask & 2):
                continue
            values[mask] = sum(i for i in range(d) if mask & (1 << (i+n-d))) % d
        sums = {}
        for a, x in values.items():
            for b, y in values.items():
                s, t, l = pop[a], pop[b], pop[a & b]
                vec = sums.setdefault((s, t, l), [0]*d)
                vec[(x-y) % d] += 1
        coeff = {}
        for (s, t, l), v in sums.items():
            if d == 4:
                need(v[1] == v[3], "real axis coefficient")
                y = v[0]-v[2]
                if not y:
                    continue
                need((s+t) % 2 == 0, "even tensor scaling")
                y *= 2**(n-(s+t)//2)*3**((s+t)//2)
            else:
                y = c5int(v)
            if y:
                need((s-t) % d == 0, "tensor weight support")
                coeff[s, t, l] = y*math.prod(math.factorial(i) for i in (l, s-l, t-l, n-s-t+l))
        blocks = []
        for h in range(d):
            ids = [i for i, s in enumerate(pop) if s % d == h]
            blocks.append([[coeff.get((pop[i], pop[j], pop[i & j]), 0) for j in ids] for i in ids])
        return blocks


    def spectrum(blocks, candidates):
        # Verify an annihilator and solve the Vandermonde system via
        # spectral projector traces. Only integer arithmetic is used.
        total = {c: 0 for c in candidates}
        for b in blocks:
            size = len(b)
            need(b == [list(col) for col in zip(*b)], "symmetric frame block")
            powers = [b]
            traces = [size]
            for a in range(1, len(candidates)+1):
                if a > 1:
                    powers.append([[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in powers[-1]])
                traces.append(sum(powers[-1][j][j] for j in range(size)))
            # Traces through 2*len(candidates) by summing products entrywise.
            for a in range(1, len(candidates)+1):
                traces.append(sum(x*y for r, s in zip(powers[-1], powers[a-1]) for x, y in zip(r, s)))
            def polynomial(roots):
                co = [1]
                for x in roots:
                    co = [a-x*y for a, y in zip([0]+co, co+[0])]
                return co
            pol = polynomial(candidates)
            need(sum(x*y*traces[i+j] for i, x in enumerate(pol) for j, y in enumerate(pol)) == 0,
                 "annihilator")
            for c in candidates:
                others = [x for x in candidates if x != c]
                num = sum(x*y for x, y in zip(polynomial(others), traces))
                den = math.prod(c-x for x in others)
                need(num % den == 0 and num*den >= 0, "projector trace")
                total[c] += num//den
        return {str(c): m for c, m in sorted(total.items()) if c and m}


    def spectral_checks():
        a = order5()
        need(psd(a) and psd(pad(a)), "positive fixtures")
        table = {p: mon(a, p) for p in perms(5)}
        m = sum(norm(v) for v in table.values())
        need(permanent(a) == permanent(pad(a)) == 7728 and m == 7706208, "orders 5 and 6")
        need(all((mon(pad(a), p) == (table[p[:5]] if p[5] == 5 else (0, 0)))
                 for p in perms(6)), "padding support")
        tab7 = order7_table()
        need(moments7(tab7) == (1440, 49480), "order seven")
        need(c5int(list(tab7[tuple(range(7))])) == 32, "pentagon delta")
        s5 = spectrum(rank_two_frame(5), [0, 2880, 3888, 4320, 5760, 6912, 7728, 8064])
        s7 = spectrum(rank_two_frame(7), [0, 420, 600, 840, 1320, 1440, 2100])
        s6 = {c: 6*v for c, v in s5.items()}
        data = {}
        for n, d, p, q, hist in [(5, 1250, 7728, m, s5), (6, 1250, 7728, m, s6),
                                  (7, 32, 1440, 49480, s7)]:
            l = max(map(int, hist))
            b = math.factorial(n)
            need(sum(int(x)*y for x, y in hist.items()) == d*b, "trace")
            need(sum(int(x)**2*y for x, y in hist.items()) == q*b, "second trace")
            need(d*d <= q <= l*d and q < p*p and l*d < p*p, "fixture comparisons")
            need((l-d)**2 <= (b-1)*(q-d*d), "centered spectral bound")
            need(l == (2100 if n == 7 else 8064) and l > p, "POT overshoot")
            data[str(n)] = dict(delta=d, permanent=p, square=q, nonzero_spectrum=hist,
                                delta_ratio=str(F(d, p)), top_ratio=str(F(l, p)))
            reject("pot_order_"+str(n), l <= p, l-p)
            reject("centered_pot_order_"+str(n), l-d <= p-d, l-p)
            reject("conjugate_pair_needs_pot_"+str(n), q > p*p, p*p-q)
        reject("drury_five_percent_ceiling", 20*2100 <= 21*1440, F(35, 24))
        reject("pot_second_moment", 49480 <= 32*1440, 49480-32*1440)
        reject("universal_double_ceiling", 2100**2 <= 2*1440**2, F(35, 24)**2)
        # For the simplex, even the absolute first moment can exceed P^2/delta.
        for n in [6, 7]:
            simp = gmatrix([[n*int(i == j)-1 for j in range(n)] for i in range(n)])
            z = permanent(simp)
            ab = sum(abs(mon(simp, p)[0]) for p in perms(n))
            need(psd(simp), "simplex psd")
            data["simplex_"+str(n)] = [ab, z, (n-1)**n]
        results["spectra"] = data


    # Exact intervals for the scalar part of the square inequality.
    def rawlog(x):
        # 1 <= x <= 2
        y = F(x-1, x+1)
        need(0 <= y <= F(1, 3), "log range")
        v = 2*sum(F(y**j, j) for j in range(1, 24, 2))
        return v, v+F(2*y**25, 25*(1-y*y))


    L2 = rawlog(F(2))


    def logs(x):
        x = F(x)
        need(x > 0, "log positive")
        if x < 1:
            a, b = logs(F(1, x))
            return -b, -a
        n = 0
        while x > 2:
            x = F(x, 2)
            n += 1
        a, b = rawlog(x)
        return a+n*L2[0], b+n*L2[1]


    def lo(x):
        return logs(x)[0]


    def hi(x):
        return logs(x)[1]


    def gain_lower(x, gamma):
        r = F(x*x, 1+x)
        b = F(1, x*(1+x))
        need(0 < b <= F(1, 2), "alternating range")
        series = sum(F((-1)**(j+1)*(x+F(1, j))*b**j, math.factorial(j)) for j in range(1, 9))
        return 2*(lo(x)-gamma+series-F(x-lo(1+x), 1+r))


    def scalar_checks():
        lam = F(21, 20)
        gamma = F(57722, 100000)
        need(sum(F(1, i) for i in range(1, 129))-lo(F(257, 2)) < gamma, "Euler upper")
        need(F(41, 36)**2 > lam**5 and 9-8*lam**2 > 0, "weight growth")
        need(hi(lam)+F(hi(3), 2) < F(3, 5) and lo(5) > F(8, 5), "small entropy")
        need(F(30, 31)**2*(F(1, 2)+hi(F(31, 20))) < F(9, 10), "small gain")
        c = F(hi(F(20, 9)), 2)
        need(lo(2)-3*c > -F(101, 200), "large entropy")
        need(F(13, 140)+F(lo(3)-F(2, 3)*hi(2), 2)-F(c, 3) -
             F(hi(4)-F(3, 4)*lo(3), 2) + F(lo(lam), 12) > F(9, 10000), "small mass")
        need(lo(32) > 2+2*gamma+F(13, 140), "infinite tail")
        # U and K increasing; upper bound U by the endpoint chord cubic.
        need(hi(lam) < F(1, 20) and 5*hi(2)-3*lo(F(3, 2))-1 < F(5, 4), "U chord")
        stack = [(F(1), F(32), 0)]
        accepted = 0
        depth = 0
        while stack:
            a, b, level = stack.pop()
            r0, r1 = F(a*a, 1+a), F(b*b, 1+b)
            targets = []
            if r0 <= lam:
                t = min(lam, r1)
                u = F(t, t+lam)
                targets.append(u*u*(F(11, 20)+F(5, 4)*u))
            if r1 >= lam:
                targets.append(F(13, 140)+F(hi(1+F(9, 20)*r1*r1), 2))
            if gain_lower(a, gamma) > max(targets):
                accepted += 1
                depth = max(level, depth)
            else:
                need(level < 22, "gain cover failure at " + str(a))
                x = F(a+b, 2)
                stack.extend([(a, x, level+1), (x, b, level+1)])
        need((accepted, depth) == (239, 13), "rational cover inventory")
        results["scalar_cover"] = {"intervals": accepted, "max_depth": depth,
                                    "x_range": [1, 32], "gamma_upper": str(gamma)}


    def orbit(a, group):
        return [[mon(a, compose(inverse(p), q)) for q in group] for p in group]


    def sign(p):
        return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


    def examples():
        a = gmatrix([[4, 1, (0, -1)], [1, 4, 1], [(0, 1), 1, 4]])
        b = gmatrix([[3, 1, -1], [1, 4, (1, 1)], [-1, (1, -1), 5]])
        return a, b


    def ineq_checks():
        a, b = examples()
        g = perms(3)
        x, y = orbit(a, g), orbit(b, g)
        e = identity(6)
        p, q = permanent(a), permanent(b)
        need((p, q) == (76, 73) and all(psd(v) for v in (a, b, x, y)), "two examples")
        reject("commuting_input", mm(a, b) == mm(b, a), "AB differs from BA")
        reject("commuting_convolutions", mm(x, y) == mm(y, x), "XY differs from YX")
        prod = hadamard(x, y)
        need(psd(prod) and psd(plus(scale(e, p*60), scale(prod, -1))) and
             psd(plus(scale(e, q*64), scale(prod, -1))), "both Schur directions")
        need(prod == orbit(hadamard(a, b), g), "aligned Schur formula")
        reject("matrix_product_is_hadamard", prod == mm(x, y), "different diagonal")
        reject("entrywise_loewner_noncommuting", psd(plus(scale(y, 64), scale(prod, -1))),
               "nonzero zero-diagonal difference")
        i, j = identity(2), gmatrix([[1, 1], [1, 1]])
        reject("naive_loewner_max_diagonal", psd(plus(j, scale(hadamard(i, j), -1))), "eigenvalue -1")
        reject("schur_kills_diagonal", zero(hadamard(i, j)), 2)
        # Exact centered products on many integral Grams.
        cases = 0
        for step in range(1, 81):
            rows = [[((step*(s+1)+(t+1)**2) % 7-3, (step**2+s*t+2*t+s**2) % 5-2)
                     for t in range(4)] for s in range(3)]
            c = gram(rows)
            f = orbit(c, g)
            d = mon(c, g[0])[0]
            u = permanent(c)
            v = sum(norm(z) for z in f[0])
            need(psd(c) and psd(f) and psd(plus(scale(e, u), scale(f, -1))), "cubic POT")
            need(d <= u and d*d <= v <= d*u <= u*u, "cubic square")
            r = plus(f, scale(e, -d))
            need(hadamard(r, x) == hadamard(r, plus(x, scale(e, -64))), "zero diagonal")
            need(psd(plus(scale(e, u*64), scale(hadamard(f, x), -1))), "product upper")
            need(permanent(hadamard(c, a)) <= u*p, "noncommuting comparison")
            for s, t in ((0, 1), (1, 2), (0, 2)):
                need(u >= permanent(principal(c, [s, t]))*c[3-s-t][3-s-t][0], "permanent cut")
            cases += 1
        z = gmatrix([[2, -1, -1], [-1, 2, -1], [-1, -1, 2]])
        vals = [mon(z, t)[0] for t in g]
        need(permanent(z) == 12 and sum(map(abs, vals)) == 16, "simplex")
        reject("absolute_equals_trace", sum(map(abs, vals)) <= permanent(z), 16)
        reject("nonnegative_all_permutation_terms", min(vals) >= 0, min(vals))
        reject("transposition_gain_exact_lower", permanent(z) >= 8+6, 12)
        reject("subgroup_absolute_from_vector", sum(map(abs, vals)) <= 12, "16 > 12 with cubic POT")
        reject("drop_phase_from_permanent", permanent(gmatrix([[abs(v[0]) for v in r] for r in z])) == 12, 16)
        rank1 = gmatrix([[1]*3 for _ in range(3)])
        raw = [mon(rank1, t)[0] for t in g]
        cs = [sum(x for t, x in zip(g, raw) if sign(t) == h) for h in (-1, 1)]
        reject("coset_square_by_raw_square", sum(x*x for x in cs) <= sum(x*x for x in raw), cs)
        reject("cofactor_cut_equality_every_completion", permanent(j) == 1, 2)
        reject("product_of_diagonals_always_permanent", mon(rank1, g[0])[0] == 6, 1)
        # Abstract rank-one perturbation with the square budget but loose Schur bound.
        reject("square_implies_one_factor_bound", 2 <= F(6, 5)**2, 2)
        reject("square_implies_centered_pot", 1 <= F(1, 5), 1)
        need(1+5*F(1, 5)**2 <= F(6, 5)**2, "abstract row square")
        for n in (6, 7):
            v, h, d = results["spectra"]["simplex_"+str(n)]
            reject("absolute_quadratic_simplex_"+str(n), v*d <= h*h, v*d-h*h)
        # Integer deformations D+u(A-D)/v, scaled by v.
        count = 0
        for c in [a, b, z, order5(), pad(order5())]:
            n = len(c)
            g0 = perms(n)
            d = mon(c, g0[0])[0]
            bymove = [0]*(n+1)
            sqmove = [0]*(n+1)
            for t in g0:
                h = sum(s != u for s, u in enumerate(t))
                w = mon(c, t)
                bymove[h] += w[0]
                sqmove[h] += norm(w)
            need(bymove[0] == d and bymove[1] == sqmove[1] == 0, "motion")
            for u in (0, 1, 2, 4, 8, 16):
                mat = [[mul(y0, (16 if s == t else u, 0)) for t, y0 in enumerate(row)]
                       for s, row in enumerate(c)]
                h = sum(bymove[k]*16**(n-k)*u**k for k in range(n+1))
                v = sum(sqmove[k]*16**(2*n-2*k)*u**(2*k) for k in range(n+1))
                need(psd(mat) and permanent(mat) == h and h*h >= v, "deformation")
                need(v-d*d*16**(2*n) <= u**4*16**(2*n-4)*sum(sqmove[2:]), "quadratic decay")
                count += 1
        results["matrices"] = {"cubic_grams": cases, "deformations": count,
                                "noncommuting_permanents": [p, q], "aligned_permanent": permanent(hadamard(a, b))}


    def s3_checks():
        g = perms(3)
        a, b = examples()
        even = [g[0], (1, 2, 0), (2, 0, 1)]
        h = [(u, v) for u in g for v in g if sign(u) == sign(v)]
        need(len(h) == 18, "index two")
        chars = [[(2 if (even.index(u)+s*even.index(v)) % 3 == 0 else -1)
                  if sign(u) == 1 else 0 for u, v in h] for s in [1, -1]]
        fixed = lambda p: sum(i == j for i, j in enumerate(p))-1
        need(all(x+y == fixed(u)*fixed(v) for (u, v), x, y in zip(h, *chars)), "restricted character")
        need([[sum(x*y for x, y in zip(r, t)) for t in chars] for r in chars] == [[18, 0], [0, 18]],
             "irreducible norm")
        conj = g[1]
        flip = [h.index((compose(compose(conj, u), conj), v)) for u, v in h]
        need([chars[0][k] for k in flip] == chars[1], "outside conjugation")
        reject("split_invariant_under_ambient", chars[0] == chars[1], "outside swap")
        reject("restriction_irreducible", sum((x+y)**2 for x, y in zip(*chars)) == 18, 2)
        reject("split_degree_four", chars[0][0] == 4, chars[0][0])
        reject("two_split_characters_are_negatives", all(x == -y for x, y in zip(*chars)), "identity")
        out = []
        for c in [a, b, [[conjugate(x) for x in row] for row in a]]:
            w = [mul(mon(a, u), mon(c, v)) for u, v in h]
            direct = [gsum(mul((x, 0), v) for x, v in zip(r, w)) for r in chars]
            d, e = mon(a, g[0])[0], mon(c, g[0])[0]
            x, y = mon(a, even[1])
            z, t = mon(c, even[1])
            form = [(d-x)*(e-z)+s*3*y*t for s in [1, -1]]
            need(direct == [(2*u, 0) for u in form], "split formula")
            cap = permanent(a)*permanent(c)
            need(0 <= min(form) and max(form) <= cap, "split bound")
            out.append(form)
        need(out == [[4099, 4093], [3901, 3907], [4093, 4099]], "split values")
        reject("split_equal_normalized_values", out[0][0] == out[0][1], out[0])
        reject("restriction_average_dominates_each", out[0][0] <= 4096, out[0][0])
        reject("phase_blind_split", out[0] == out[2], out[2])
        reject("missing_factor_three", out[0][0] == 4097, out[0][0])
        reject("inverting_one_cycle_preserves_label", out[1][0] == 3907, out[1][0])
        # All characters in the three-site parity example via weights and little groups.
        odd = (0, 2, 1)
        signcode = [v for v in itertools.product((0, 1), repeat=3) if sum(v) % 2 == 0]
        triples = [v for v in itertools.product(g, repeat=3) if math.prod(map(sign, v)) > 0]
        need(len(triples) == 108, "three-site parity size")
        for i, j in itertools.combinations(range(3), 2):
            size = len({(v[i], v[j]) for v in triples})
            need(size == 36, "full pair")
            reject("proper_pair_"+str(i)+str(j), size < 36, size)
        reject("pair_projections_reconstruct_parity", len(triples) == 216, len(triples))
        reject("parity_implies_all_signs_equal", len(signcode) == 2, signcode)
        reject("forgotten_fiber_size", len(triples)//6 == 1, len(triples)//6)
        reject("pair_projection_injective", len(triples)//36 == 1, len(triples)//36)
        # Cyclotomic integers u+v*w where w^2+w+1=0.
        def cm(x, y):
            u, v = x
            r, s = y
            return (u*r-v*s, u*s+v*r-v*s)
        roots = [(1, 0), (0, 1), (-1, -1)]
        words = []
        for row in triples:
            e = tuple(int(sign(x) < 0) for x in row)
            r = tuple(even.index(compose(x, odd) if t else x) for x, t in zip(row, e))
            words.append((e, r))
        def action(c, r):
            return tuple((-1)**u*x % 3 for u, x in zip(c, r))
        def dot(u, v):
            return sum(x*y for x, y in zip(u, v))
        seen = set()
        allchars = []
        for base in itertools.product(range(3), repeat=3):
            if base in seen:
                continue
            orbit0 = sorted({action(c, base) for c in signcode})
            seen.update(orbit0)
            stabilizer = [e for e in signcode if action(e, base) == base]
            twists = sorted({tuple((-1)**dot(t, e) for e in stabilizer)
                             for t in itertools.product(range(2), repeat=3)})
            for twist in twists:
                char = []
                for e, r in words:
                    if e not in stabilizer:
                        char.append((0, 0))
                    else:
                        val = gsum(roots[dot(u, r) % 3] for u in orbit0)
                        char.append(cm(val, (twist[stabilizer.index(e)], 0)))
                allchars.append(char)
        need(sum(c[0][0]**2 for c in allchars) == 108, "degrees")
        for i0, ch in enumerate(allchars):
            for j0, cp in enumerate(allchars):
                need(gsum(cm((x-y, -y), z) for (x, y), z in zip(ch, cp)) == (108*int(i0 == j0), 0),
                     "three-site orthogonality")
        mats = [a, b, a]
        data = [mul(mon(a, x), mul(mon(b, y), mon(a, z))) for x, y, z in triples]
        for ch in allchars:
            # In Q(i,w) a real trace has form a - t*sqrt(3)/2, possibly irrational.
            c0, c1 = [gsum(mul(v, (w[i], 0)) for v, w in zip(data, ch)) for i in range(2)]
            need(c1[0] == 0 and 2*c0[1] == c1[1], "ternary parity reality")
            price = ch[0][0]*math.prod(map(permanent, mats))
            need(abs(c1[1]) <= min(c0[0], price-c0[0]), "ternary parity PDC")
        results["parity"] = dict(split=out, triple_order=len(triples), irreducibles=len(allchars),
                                 degrees=sorted(c[0][0] for c in allchars))


    def perm_on(obj, fn):
        indices = {x: j for j, x in enumerate(obj)}
        return tuple(indices[fn(x)] for x in obj)


    def powers(p, k):
        x = tuple(range(len(p)))
        out = []
        for _ in range(k):
            out.append(x)
            x = compose(p, x)
        need(x == out[0] and len(set(out)) == k, "cyclic order")
        return tuple(out)


    def matchings(s):
        if not s:
            yield ()
            return
        x = s[0]
        for y in s[1:]:
            for m in matchings(tuple(t for t in s if t not in (x, y))):
                yield ((x, y),)+m


    def diagonals():
        g = [u for u in perms(5) if sign(u) > 0]
        r = (1, 2, 3, 4, 0)
        c = powers(r, 5)
        def transform(x, u):
            return tuple(sorted(compose(u, t) for t in x))
        def act(x, u):
            return tuple(sorted(compose(u, compose(t, inverse(u))) for t in x))
        lines = sorted({act(c, u) for u in g})
        pairs = list(itertools.combinations(range(5), 2))
        cosets = sorted({transform(c, u) for u in g})
        actions = [g, [perm_on(lines, lambda x: act(x, u)) for u in g],
                   [perm_on(pairs, lambda x: tuple(sorted(u[j] for j in x))) for u in g],
                   [perm_on(cosets, lambda x: transform(x, u)) for u in g]]
        ns = [len(a[0]) for a in actions]
        need(ns == [5, 6, 10, 12], "A5 degrees")
        for n, a in zip(ns, actions):
            need(len(set(a)) == 60 and len({x[0] for x in a}) == n, "A5 action")
            mp = dict(zip(g, a))
            need(all(mp[compose(s, t)] == compose(mp[s], mp[t]) for s in g for t in g), "action law")
        tables = [[mon(order5(), p) for p in g]]
        prices = [7728]
        for n, group in zip(ns[1:], actions[1:]):
            # J + I. Expand by the chosen fixed points.
            prices.append(sum(math.factorial(n)//math.factorial(j) for j in range(n+1)))
            tables.append([(2**sum(i == j for i, j in enumerate(p)), 0) for p in group])
        for vals, p in zip(tables, prices):
            need(sum(map(norm, vals)) <= p*p, "A5 l2")
        w = [(1, 0)]*60
        for t in tables:
            w = [mul(x, y) for x, y in zip(w, t)]
        need(norm(gsum(w)) <= math.prod(prices)**2, "unequal actions")
        reject("matched_cycle_type_A5", all(sum(i == j for i, j in enumerate(u)) ==
                sum(i == j for i, j in enumerate(v)) for u, v in zip(*actions[:2])), "5 vs 6")
        # Outer twist on six points: the six one-factorizations of K6.
        ms = list(matchings(tuple(range(6))))
        fs = sorted(tuple(sorted(m)) for m in itertools.combinations(ms, 5)
                    if len({e for pairs0 in m for e in pairs0}) == 15)
        need(len(ms) == 15 and len(fs) == 6, "pentads")
        def image(f, p):
            return tuple(sorted(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in m)) for m in f))
        g6 = perms(6)
        phi = {p: perm_on(fs, lambda f: image(f, p)) for p in g6}
        need(len(set(phi.values())) == 720, "six-point twist")
        trans = [(0, 1, 2, 3, 5, 4), (1, 2, 3, 4, 5, 0)]
        need(all(phi[compose(p, q)] == compose(phi[p], phi[q]) for p in g6 for q in trans), "outer law")
        moved = sum(i != j for i, j in enumerate(phi[trans[0]]))
        need(moved == 6, "triple transposition")
        reject("outer_twist_preserves_transpositions", moved == 2, moved)
        a = pad(order5())
        f = {p: mon(a, p) for p in g6}
        twist = gsum(mul(f[p], conjugate(f[phi[p]])) for p in g6)
        need(twist[1] == 0 and 0 <= twist[0] <= 7706208, "twisted diagonal")
        reject("outer_twist_ordinary_hadamard", twist[0] == 7706208, twist)
        results["diagonals"] = {"A5_degrees": ns, "A5_prices": prices, "A5_trivial": gsum(w),
                                 "S6_outer_conjugate_sum": twist[0]}


    def omega(x):
        return [(1, 0), (0, 1), (-1, -1)][x % 3]


    def omprod(x, y):
        return (x[0]*y[0]-x[1]*y[1], x[1]*y[0]+(x[0]-x[1])*y[1])


    def heisenberg():
        # 9 f(x,y,z) = tr((I-reflection) U(x,y,z)^*) in Z[omega].
        v = list(itertools.product(range(3), repeat=2))
        b = list(itertools.product(range(3), repeat=3))
        def op(p, q):
            x, y, z = p
            u, t, w = q
            return ((x+u) % 3, (y+t) % 3, (z+w+x*t) % 3)
        def form(p, q):
            return (p[0]*q[1]-p[1]*q[0]) % 3
        def applied(p, j):
            x, y, z = p
            return (j+y) % 3, (z+x*j) % 3
        def compose_apply(p, q, j):
            i, t = applied(q, j)
            k, h = applied(p, i)
            return k, (t+h) % 3
        need(all(applied(op(p, q), j) == compose_apply(p, q, j)
                 for p in b for q in b for j in range(3)), "Heisenberg representation")
        need(all((op(p, q)[2]-op(q, p)[2]) % 3 == form(p, q) for p in b for q in b),
             "commutator")
        def f9(p):
            ans = (0, 0)
            for j in range(3):
                i, s = applied(p, j)
                ans = add(ans, omprod((int(i == j)-int((i+j) % 3 == 0), 0), omega(-s)))
            return ans
        f = {p: f9(p) for p in b}
        coeff = {q: gsum(omprod(omega(z), f[q+(z,)]) for z in range(3)) for q in v}
        def onorm(x):
            return x[0]**2-x[0]*x[1]+x[1]**2
        need(onorm(coeff[v[0]]) == 36 and all(onorm(coeff[q]) == 9 for q in v[1:]), "coset amplitudes")
        need(sum(map(onorm, f.values())) == 36, "raw l2")
        line_values = []
        for t in v[1:]:
            q = t+(0,)
            for k in range(3):
                line = gsum(omprod(f[op(e, (0, 0, z))], omega(k*j+z))
                            for j, e in enumerate([(0, 0, 0), q, op(q, q)]) for z in range(3))
                need(line in [(0, 0), (9, 0)], "cyclic lifts")
                line_values.append(line[0]//9)
        full = [[(0, 0) for _ in range(3)] for _ in range(3)]
        for p in b:
            for j in range(3):
                i, s = applied(p, j)
                full[i][j] = add(full[i][j], omprod(f[p], omega(s)))
        need(full == [[(9*(int(i == j)-int((i+j) % 3 == 0)), 0) for j in range(3)]
                      for i in range(3)], "Fourier operator")
        need(all(gsum(omprod(f[x, y, z], omega(i*x+j*y)) for x, y, z in b) == (0, 0)
                 for i, j in v), "linear twists")
        inv = lambda u: (u[0]-u[1], -u[1])
        pair = gsum(omprod(omprod(f[x, y, z], inv(f[x, y, w])), omega(z-w))
                    for x, y in v for z in range(3) for w in range(3))
        need(pair == (108, 0) and sum(map(onorm, coeff.values())) == pair[0], "paired square")
        def rad(c):
            return [x for x in v if all((c*form(x, y)) % 3 == 0 for y in v)]
        need((len(rad(0)), len(rad(1)), len(rad(2))) == (9, 1, 1), "radicals")
        reject("individual_commutators_must_vanish", len(rad(1)) == len(rad(0)), "1 vs 9")
        reject("equal_types_cancel_at_three", len(rad(2)) == 9, len(rad(2)))
        reject("abelian_quotient_guarantees_extension", form((1, 0), (0, 1)) == 0, 1)
        reject("subgroup_trace_tests_force_coset_square", pair[0] <= 81, F(pair[0], 81))
        reject("raw_l2_substitutes_for_coset_l2", pair[0] <= sum(map(onorm, f.values())), "108 vs 36")
        reject("line_energy_suffices_at_F3_squared", pair[0] <= 81*max(line_values)**2, "4/3")
        reject("trace_bound_controls_operator", full[1][1][0]-full[1][2][0] <= 9, "I-reflection has eigenvalue 2")
        results["abstract_positive_type"] = dict(order=27, line_sums=sorted(line_values),
                                                  raw_square="4/9", paired_square="4/3")


    def subspaces_binary(k):
        # Every Lagrangian exactly once by a reduced row echelon basis.
        n = 2*k
        for piv in itertools.combinations(range(n), k):
            free = [(i, j) for i, h in enumerate(piv) for j in range(h+1, n) if j not in piv]
            for mask in range(1 << len(free)):
                rows = [1 << j for j in piv]
                for h, (i, j) in enumerate(free):
                    if (mask >> h) & 1:
                        rows[i] |= 1 << j
                if any(binary_form(x, y, k) for x, y in itertools.combinations(rows, 2)):
                    continue
                data = [0]
                for u in rows:
                    data += [x ^ u for x in data]
                yield data


    def binary_form(x, y, k):
        return sum((((x >> (2*i)) & 1)*((y >> (2*i+1)) & 1) ^
                    ((x >> (2*i+1)) & 1)*((y >> (2*i)) & 1)) for i in range(k)) % 2


    def codes():
        counts = {}
        tests = 0
        for k in [1, 2, 3, 4]:
            count = 0
            for code in subspaces_binary(k):
                count += 1
                supp = [sum((1 << i) for i in range(k) if w >> (2*i) & 3) for w in code]
                for subset in range(1 << k):
                    need(sum(not (s & ~subset) for s in supp) <= 2**bin(subset).count("1"),
                         "shortened isotropic support")
                    tests += 1
            need(count == math.prod(1+2**i for i in range(1, k+1)), "Lagrangian count")
            counts[str(k)] = count
        # Five-cycle graph: all ten pair projections are full.
        code = []
        for mask in range(32):
            w = 0
            for i in range(5):
                u = (mask >> i) & 1
                v = ((mask >> ((i-1) % 5)) ^ (mask >> ((i+1) % 5))) & 1
                w += (u+2*v) << (2*i)
            code.append(w)
        need(all(binary_form(x, y, 5) == 0 for x in code for y in code), "five-site commutator")
        need(all(len({((x >> (2*i)) & 3, (x >> (2*j)) & 3) for x in code}) == 16
                 for i, j in itertools.combinations(range(5), 2)), "five-site projection")
        reject("pairwise_full_forces_coordinate_isotropy", len({w & 3 for w in code}) <= 2, 4)
        reject("five_site_independent", len(code) == 4**5, len(code))
        # The even binary parity code in a line lies inside a symplectic isotropic subgroup.
        line = [0, 5, 17, 20]
        need(all(binary_form(x, y, 3) == 0 for x in line for y in line), "binary line code")
        reject("isotropic_implies_BL", len(line)**2 <= 2**3, "16 > 8")
        need(all(x*x+3*min(x, 1-x)**2 <= 1 for x in (F(i, 100) for i in range(101))), "V4 prices")
        reject("replace_three_by_four", F(1, 4)+4*F(1, 4) <= 1, F(5, 4))
        # Cut reflection. Binary parity doubles from orders 4 to 8 to 8.
        h = set(w for w in itertools.product(range(2), repeat=3) if sum(w) % 2 == 0)
        def double(rows, m):
            return {u[:m]+v[:m] for u in rows for v in rows if u[m:] == v[m:]}
        h2 = double(h, 2)
        h3 = double({(a, c, b, d) for a, b, c, d in h2}, 2)
        need(h2 == h3 and len(h2) == 8 and len(double(h, 1)) == 2, "reflection parity")
        sizes = [len(next(iter(w))) for w in (h, h2)]
        reject("induction_degree_always_decreases", sizes[1] < sizes[0], sizes)
        reject("reflection_full_direct_power", len(h3) == 16, len(h3))
        results["codes"] = dict(binary_lagrangians=counts, support_tests=tests,
                                 five_site_order=len(code), reflections=[len(h), len(h2), len(h3)])


    def gprod(items):
        z = (1, 0)
        for u in items:
            z = mul(z, u)
        return z


    def pauli(a, x, z):
        # 2*a_hat at X^x Z^z.
        return gsum(mul(a[y ^ x][y], ((-1)**(z*y), 0)) for y in range(2))


    def cube_checks():
        mats = [gmatrix([[3, (1, 1)], [(1, -1), 1]]),
                gmatrix([[2, (1, -1)], [(1, 1), 3]]),
                gmatrix([[1, (0, 1)], [(0, -1), 2]])]
        need(mm(mats[0], mats[1]) != mm(mats[1], mats[0]), "qubit noncommutation")
        # Also use three physical D8 sections. The scalar central type has value -1.
        for a in (order5(), pad(order5()), examples()[0]):
            n = len(a)
            if n < 4:
                a = pad(a)
                n = 4
            raw = {}
            def action(x, z, s):
                return tuple((2*(j//2 ^ x)+(j % 2 ^ (z*(j//2)) ^ s))
                             if j < 4 else j for j in range(n))
            for x, z in itertools.product(range(2), repeat=2):
                raw[x, z] = gsum(mul(((-1)**s, 0), mon(a, action(x, z, s))) for s in range(2))
            p = permanent(a)
            y = [[gsum(mul(raw[x ^ j, z], ((-1)**(z*j), 0)) for z in range(2))
                  for j in range(2)] for x in range(2)]
            need(psd(y) and psd(plus(scale(identity(2), p), scale(y, -1))), "D8 section PSD")
            need(all(pauli(y, x, z) == mul((2, 0), raw[x, z]) for x, z in raw), "section inversion")
            mats.append(y)
        fourth = []
        for y in mats:
            need(psd(y), "Fourier block positive")
            b = {(x, z): pauli(y, x, z) for x, z in itertools.product(range(2), repeat=2)}
            for x, l in b:
                s = gsum(mul(((-1)**(z*l), 0), b[x, z]) for z in range(2))
                need(s == mul((2, 0), y[l ^ x][l]), "partial Fourier block")
            q = sum(norm(z) for row in y for z in row)
            need(sum(map(norm, b.values())) == 2*q, "Pauli Parseval")
            d = max(y[j][j][0] for j in range(2))
            p = next(i for i in range(d, max(d+1, math.isqrt(q)+2)) if 2*i*i >= q)
            need(all(norm(u) <= p*p for row in y for u in row), "off-block bound")
            t = gsum(gprod([b[x, z], conjugate(b[x, z ^ h]), conjugate(b[x, z ^ k]),
                           b[x, z ^ h ^ k]]) for x, z, h, k in itertools.product(range(2), repeat=4))
            expected = sum(norm(z)**2 for row in y for z in row)
            need(t == (8*expected, 0) and expected <= 2*p**4, "reflected rectangle")
            fourth.append(str(F(expected, 2*p**4)))
        for arr in [mats[:3], mats[3:]]:
            total = gsum(gprod(pauli(y, x, z) for y, z in zip(arr, (u, w, u ^ w)))
                         for x, u, w in itertools.product(range(2), repeat=3))
            direct = gsum(gprod(y[x ^ l][l] for y in arr) for x, l in itertools.product(range(2), repeat=2))
            need(total == mul((4, 0), direct), "three-way Fourier average")
            first = sum(norm(pauli(arr[0], x, z)) for x, z in itertools.product(range(2), repeat=2))
            second = sum(norm(gsum(mul(pauli(arr[1], x, t), pauli(arr[2], x, z ^ t))
                                   for t in range(2))) for x, z in itertools.product(range(2), repeat=2))
            need(norm(total) <= first*second, "first reflection")
            need(second**2 <= math.prod(8*sum(norm(z)**2 for row in y for z in row) for y in arr[1:]),
                 "second reflection")
        results["fourier_cubes"] = {"rectangle_moments": fourth, "physical_D8": 3}
        reject("missing_fourier_dual_divisor", 2*F(fourth[0]) <= 1, 2*F(fourth[0]))


    def power_sum(v):
        # exp(N H), with exact integer weights v and total N.
        return F(sum(v)**sum(v), math.prod(i**i for i in v))


    def dual_flags():
        # A = F2^2, three different lines occur. Vertices indexed by subsets.
        a = tuple(range(4))
        sub = [(0,), (0, 1), (0, 2), (0, 3), a]
        flags = [a, sub[1], sub[2], (0,), sub[3], (0,), (0,), (0,)]
        def dot(x, y):
            return bin(x & y).count("1") % 2
        def ann(u):
            return tuple(x for x in a if not any(dot(x, y) for y in u))
        def cube(b):
            out = {tuple([0]*8)}
            for i, vals in enumerate(b):
                out = {tuple(x ^ (v if i & j == i else 0) for j, x in enumerate(row))
                       for row in out for v in vals}
            return sorted(out)
        c = cube(flags)
        u = cube([ann(flags[7-j]) for j in range(8)])
        need(len(c)*len(u) == 4**8 and len(c) == 32, "cube dual sizes")
        need(all(sum(dot(x, y) for x, y in zip(row, col)) % 2 == 0 for row in c for col in u),
             "cube annihilator")
        for k in range(8):
            need(all(tuple(row[j ^ k] for j in range(8)) in c for row in c), "translation")
        for h in sub:
            count = math.prod(len(set(v).intersection(h)) for v in flags)
            need(count == sum(all(x in h for x in row) for row in c) and count**2 <= len(h)**8,
                 "subgroup growth")
        # A nontrivial nonnegative kernel with all squared coset budgets.
        kernel = [[9, 1, 3, 2], [2, 7, 2, 5], [4, 3, 8, 3], [1, 8, 2, 7]]
        for s in sub:
            for i, j in itertools.product(a, repeat=2):
                need(sum(kernel[i ^ x][j ^ y]**2 for x in s for y in s) <= 100*len(s),
                     "kernel coset budget")
        sums = []
        for shift in range(4):
            total = sum(math.prod(kernel[x][y ^ ((shift*i) % 4)] for i, (x, y) in enumerate(zip(r, s)))
                        for r in c for s in c)
            need(total <= len(c)*10**8, "dual weighted entropy bound")
            sums.append(total)
        # Rational laws on A^2. Compute exp(N e(B)) so all comparisons are rational.
        for seed in range(1, 61):
            masses = [(x, y, (x*seed+y*y+seed**2+x*y+1) % (seed % 5+2))
                      for x, y in itertools.product(a, repeat=2)]
            n = sum(z for x, y, z in masses)
            need(n > 0, "entropy mass")
            exp_e = {}
            for h in sub:
                proj = {}
                for x, y, z in masses:
                    key = min(x ^ v for v in h), min(y ^ v for v in h)
                    proj[key] = proj.get(key, 0)+z
                exp_e[h] = F(power_sum([z for x, y, z in masses]), power_sum(list(proj.values()))*len(h)**n)
            for r, s in itertools.product(sub, repeat=2):
                j = tuple(sorted({x ^ y for x in r for y in s}))
                k = tuple(sorted(set(r).intersection(s)))
                need(exp_e[r]*exp_e[s] <= exp_e[j]*exp_e[k], "entropy supermodularity")
            need(math.prod(exp_e[t] for t in flags)**2 <= max(exp_e.values())**8, "slope-chain bound")
        results["dual_code"] = {"order": len(c), "annihilator": len(u), "laws": 60,
                                "weighted_numerators": sums, "upper": len(c)*10**8}
        reject("dual_full_capacity", len(c)**2 == 4**8, len(c)**2)



    def extra_checks():
        # Pullback across the first projection of C2 x C2, and compression.
        a = gmatrix([[3, 2], [2, 3]])
        b = gmatrix([[5, 1], [1, 2]])
        g = perms(2)
        prod = list(itertools.product(g, repeat=2))
        x = orbit(a, [p for p, q in prod])
        y = orbit(b, [q for p, q in prod])
        k = orbit(identity(2), [p for p, q in prod])
        p, q = permanent(a), permanent(b)
        need(psd(plus(scale(k, p), scale(x, -1))), "sharp pullback")
        need(psd(plus(scale(hadamard(k, y), p), scale(hadamard(x, y), -1))), "kernel compression")
        top = sum(z[0] for z in x[0])
        need(top == 2*p and sum(z[0] for z in hadamard(x, y)[0]) == p*q, "exact multiplicity")
        reject("pullback_cost_one", top <= p, top)
        reject("replace_kernel_mask_by_identity", psd(plus(scale(identity(4), p), scale(x, -1))),
               top-p)
        reject("nonfaithful_diagonal_bound", p*q <= p*mon(b, g[0])[0], p*q)
        xy = hadamard(x, y)
        minor = xy[0][0][0]*xy[1][1][0]-norm(xy[0][1])
        reject("schur_rank_always_one", minor == 0, minor)
        # A positive-type failure of induction in the wrong direction.
        # On C3, take f=1 and P=2. Zero-extension of the identity character
        # has sum 1, while the trivial constituent by itself has sum 3.
        n = 3
        av = sum(1 for t in range(n) if sum(1 for j in range(n) if (j+t) % n == j))
        need(av == 1, "induced regular average")
        reject("inducing_automatically_bounds_every_constituent", n <= 2*av, n)
        reject("zero_pivot_with_nonzero_row", psd(gmatrix([[0, 1], [1, 5]])), "indefinite")
        reject("nonhermitian_gram", psd(gmatrix([[2, 1], [0, 3]])), "not Hermitian")
        for a in (order5(), pad(order5()), *examples()):
            d = mon(a, tuple(range(len(a))))[0]
            p = permanent(a)
            q = permanent(gmatrix([[norm(z) for z in r] for r in a]))
            pp = [permanent(principal(a, [j for j in range(len(a)) if j != i])) for i in range(len(a))]
            n = len(a)
            # Singleton cuts and exact minor/motion bounds for the tilted law.
            need(all(t*a[i][i][0] <= p for i, t in enumerate(pp)), "singleton cut")
            arr = list(zip(perms(n), (norm(mon(a, u)) for u in perms(n))))
            fixed = [sum(z for u, z in arr if u[i] == i) for i in range(n)]
            for i, j in itertools.permutations(range(n), 2):
                move = q-fixed[i]
                h = sum(z for u, z in arr if u[i] == j)
                both = sum(z for u, z in arr if u[i] == i and u[j] == j)
                c = F(norm(a[i][j]), a[i][i][0]*a[j][j][0])
                need(h*h <= c*c*move*both and both <= fixed[j], "minor and cut")
                need((1+c*c)*both >= q-(move+q-fixed[j]-2*h), "two-end union bound")
                need(c <= 1 and 1+c <= F(p, d), "two-row cut")
        # Verify regular translations and the D8 projective section in its permutation action.
        def act(u):
            x, z, s = u
            return tuple(2*(j//2 ^ x) + ((j % 2) ^ (z*(j//2)) ^ s) for j in range(4))
        d8 = list(itertools.product(range(2), repeat=3))
        for (x, z, s), (y, w, t) in itertools.product(d8, repeat=2):
            need(compose(act((x, z, s)), act((y, w, t))) ==
                 act((x ^ y, z ^ w, s ^ t ^ (z*y))), "D8 multiplier")
        for n in (2, 3, 5, 7, 11):
            c = gmatrix([[n*int(i == j)-1 for j in range(n)] for i in range(n)])
            p = sum(math.comb(n, k)*math.factorial(n-k)*(-1)**(n-k)*n**k for k in range(n+1))
            v = sum(abs(mon(c, tuple((i+j) % n for i in range(n)))[0]) for j in range(n))
            need(v <= p, "regular cyclic fixture")
        # Positive type, unit diagonal, centered norm may be large while the square passes.
        z = gmatrix([[4*int(i == j)+1 for j in range(6)] for i in range(6)])
        need(psd(z) and sum(norm(x) for x in z[0]) <= 6**2 and sum(u[0] for u in z[0]) == 10,
             "abstract Schur perturbation")
        # The raw permutation matrix need not satisfy the two-sided POT perturbation.
        y = orbit(gmatrix([[1, 1], [1, 1]]), g)
        reject("remove_identity_without_recentering", psd(plus(y, scale(identity(2), -1))), "eigenvalue -1")
        results["kernel_product"] = {"prices": [13, 11], "repeated_top": top, "product_top": 13*11}



    def nonabelian_cube():
        # A four-position reflection of {(r^a s^e,r^b s^e,r^c s^e): a+b+c=0}.
        base = gmatrix([[5, 1, 2], [1, 4, 1], [2, 1, 4]])
        p = permanent(base)
        need(psd(base) and p == 109, "physical S3 price")
        r = powers((1, 2, 0), 3)
        s = powers((0, 2, 1), 2)
        vals = [[mon(base, compose(r[a], s[e]))[0] for a in range(3)] for e in range(2)]
        trans = [[gsum(omprod((vals[e][((-1)**e*t) % 3], 0), omega(t*l))
                       for t in range(3)) for l in range(3)] for e in range(2)]
        def onorm(x):
            return x[0]*x[0]-x[0]*x[1]+x[1]*x[1]
        gsq = [[sum(onorm(trans[e][l]) for e in range(2) if ((-1)**e*l) % 3 == m)
                for m in range(3)] for l in range(3)]
        need(gsq == [[7681, 0, 0], [0, 6084, 133], [0, 133, 6084]], "normalizer blocks")
        need(max(map(max, gsq)) <= p*p and sum(map(sum, gsq)) <= 3*p*p, "two normal subgroup tests")
        need(sum(map(sum, gsq)) == 3*sum(x*x for row in vals for x in row), "nonabelian Parseval")
        cube = [(e, (a, b, c, (b+c-a) % 3))
                for e in range(2) for a, b, c in itertools.product(range(3), repeat=3)]
        need(len(cube) == 54 and sum(e == 0 for e, _ in cube) == 27, "S3 cube")
        reject("nonabelian_cube_full_BL", 27**2 <= 3**4, "729 > 81")
        reject("maximal_density_at_full_group", F(54**2, 6**4) >= F(27**2, 3**4), "9/4 < 9")
        reject("conjugation_preserves_each_weight", gsq[1][2] == 0, gsq[1][2])
        w = []
        for a, b, c in itertools.product(range(3), repeat=3):
            weight = (a, b, c, 0)
            # Signed extension tuple, first three labels fixed before translating.
            labels = [tuple((x+j) % 3 for x in weight) for j in range(3)]
            # Direct sum on the stabilizer of this weight with the physical character.
            def phase(v):
                return (v[0]*a-v[1]*b-v[2]*c) % 3
            allowed = [0, 1] if weight == (0, 0, 0) else [0]
            total = gsum(omprod((math.prod(vals[e][x] for x in row), 0), omega(phase(row)))
                         for e, row in cube if e in allowed)
            bydual = gsum(gprod_omega([trans[e][j] if i in (0, 3)
                                      else (trans[e][j][0]-trans[e][j][1], -trans[e][j][1])
                                      for i, j in enumerate(lam)]) for e in allowed for lam in labels)
            need(bydual == omprod((3, 0), total), "affine extension weights")
            bounds = sum(math.prod(math.isqrt(gsq[x][y]-1)+1 if gsq[x][y] else 0
                                  for x, y in zip(u, v)) for u in labels for v in labels)
            need(9*onorm(total) <= bounds**2 and bounds <= 3*p**4, "dual entropy example")
            w.append(onorm(total))
        need(max(w) <= p**8, "all normal types")
        results["nonabelian_cube"] = {"order": 54, "types": len(w), "blocks_squared": gsq, "price": p}


    def gprod_omega(seq):
        a = (1, 0)
        for x in seq:
            a = omprod(a, x)
        return a


    def paired_checks():
        # Field of real cyclotomic sums a+b*(zeta+zeta^-1).
        def nonnegative(a, b):
            c = 2*a-b
            if c >= 0:
                return b >= 0 or c*c >= 5*b*b
            return b > 0 and 5*b*b >= c*c

        table7 = order7_table()
        data = {}
        for n, matrix in [(5, order5()), (6, pad(order5())), (7, None)]:
            m = n//2
            top = perms(m)
            bottom = list(itertools.product((0, 1), repeat=m))
            def lift(p, v):
                return tuple(2*p[i//2]+((i % 2) ^ v[i//2])
                             for i in range(2*m))+tuple(range(2*m, n))
            price = 1440 if n == 7 else permanent(matrix)
            # Flip characters are permuted by the top group.
            values = []
            for u in bottom:
                en = [0]*5
                for p in top:
                    if tuple(u[i] for i in p) != u:
                        continue
                    h = [0]*5
                    for v in bottom:
                        w = (-1)**sum(x*y for x, y in zip(u, v))
                        perm = lift(p, v)
                        val = table7[perm] if n == 7 else mon(matrix, perm)
                        for i, z in enumerate(val):
                            h[i] += w*z
                    if n == 7:
                        for i in range(5):
                            for j in range(5):
                                en[(i-j) % 5] += h[i]*h[j]
                    else:
                        en[0] += h[0]**2+h[1]**2
                need(en[1] == en[4] and en[2] == en[3], "real paired square")
                a, b = en[0]-en[2], en[1]-en[2]
                need(nonnegative(a, b) and nonnegative(price**2-a, -b), "paired energy")
                values.append([a, b])
            data[str(n)] = values
        # S4 on the four affine points, translation subgroup C2^2.
        v4 = [tuple(i ^ x for i in range(4)) for x in range(4)]
        gl = [p for p in perms(4) if not p[0]]
        need({compose(t, v) for t in gl for v in v4} == set(perms(4)), "affine four points")
        matrix = principal(order5(), [0, 1, 2, 3])
        energies = []
        for x in range(4):
            signs = [(-1)**((x & y) % 2 + (x & y)//2) for y in range(4)]
            stable = [t for t in gl if [signs[i] for i in t] == signs]
            value = sum(norm(gsum(mul((z, 0), mon(matrix, compose(t, v)))
                                  for z, v in zip(signs, v4))) for t in stable)
            need(value <= permanent(matrix)**2 and len(stable) == (6 if x == 0 else 2), "V4 energy")
            energies.append(value)
        data["S4"] = energies
        # Six real roots in two noncommuting Gram systems.
        matrices = [gram([[((i+s)*(j+2)+i*i+j*j) % 7-3 for j in range(5)] for i in range(6)])
                    for s in (1, 2)]
        need(mm(*matrices) != mm(*reversed(matrices)), "noncommuting six")
        samples = []
        for a in (2, 3):
            cells = [list(range(i, i+a)) for i in range(0, 6, a)]
            def raw(mat, x, y):
                return sum(math.prod(abs(mat[i][j][0]) for i, j in zip(x, t))
                           for t in itertools.permutations(y))
            def costs(mat):
                return [math.prod(raw(mat, x, cells[t[i]]) if t[i] != i
                                  else permanent(principal(mat, x)) for i, x in enumerate(cells))
                        for t in perms(len(cells))]
            prices = [permanent(mat) for mat in matrices]
            f, g = map(costs, matrices)
            u, v = sum(x*x for x in f), sum(x*x for x in g)
            z = sum(x*y for x, y in zip(f, g))
            need(z*z <= u*v and u <= prices[0]**2 and v <= prices[1]**2, "paired raw example")
            samples.append([a, u, v, z, *prices])
        data["raw_examples"] = samples
        # Two independent translations on the slices of F2^4, common linear part.
        vectors = range(8)
        frames = [(x, y, z) for x, y, z in itertools.product(vectors, repeat=3)
                  if len({0, x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z}) == 8]
        need(len(frames) == 168, "linear order")
        for x, y, z in frames:
            t = (0, x, y, x ^ y, z, x ^ z, y ^ z, x ^ y ^ z)
            for b, c in itertools.product(vectors, repeat=2):
                j = tuple((t[i % 8] ^ (b if i < 8 else c)) + (i//8)*8 for i in range(16))
                need(len(set(j)) == 16 and all((j[i] ^ b) == ((t[i % 8] ^ ((b ^ c) if i >= 8 else 0))
                     + 8*(i//8)) for i in range(16)), "two-slice affine embedding")
        data["affine_maps"] = len(frames)*64
        need(all(99*((a.bit_length()-1 if a > 9 else 2)+2) <= 50*a for a in range(9, 2049)),
             "small base range")
        reject("naive_base_at_eight", 99*5 <= 25*16, 495)
        reject("translation_stabilizers_all_full", len(stable) == len(gl), len(stable))
        results["paired"] = data


    def operator_checks():
        # Exact tensor CS on noncommuting complex matrices and arbitrary subsets.
        def tensor(x, y):
            return [[mul(a, b) for a in row for b in col] for row in x for col in y]
        def bar(x):
            return [[conjugate(z) for z in row] for row in x]
        def adj(x):
            return [list(col) for col in zip(*bar(x))]
        def total(terms):
            u = terms[0]
            for t in terms[1:]:
                u = plus(u, t)
            return u
        def norm_budget(x, n):
            return psd(plus(scale(identity(len(x)), n), scale(mm(adj(x), x), -1)))
        def cross(u, v, pairs):
            return total([tensor(u[i], v[j]) for i, j in pairs])
        def price(u):
            x = cross(u, [bar(t) for t in u], list(enumerate(range(len(u)))))
            a, b = 0, 1
            while not norm_budget(x, b):
                b *= 2
            while b > a+1:
                v = (a+b)//2
                if norm_budget(x, v):
                    b = v
                else:
                    a = v
            return b
        def tight_norm(t, u, v):
            # test ||t||^4 <= u*v without a floating point square root.
            z = mm(adj(t), t)
            return psd(plus(scale(identity(len(z)), u*v), scale(mm(z, z), -1)))
        ma, mb = examples()
        sets = [[principal(a, pair) for pair in [(0, 1), (1, 2), (0, 2)]]
                for a in (ma, mb, order5(), pad(order5()))]
        sets.append([gmatrix([[1, 2], [0, 1]]), gmatrix([[(1, 1), 0], [3, 1]]),
                     gmatrix([[0, 0], [1, (0, -1)]])])
        prices = [price(u) for u in sets]
        trials = 0
        for (j, x), (k, y) in itertools.combinations(enumerate(sets), 2):
            for p in perms(3):
                for size in (1, 2, 3):
                    t = cross(x, y, list(enumerate(p[:size])))
                    need(tight_norm(t, prices[j], prices[k]), "operator CS upper on a matching")
                    trials += 1
        t = gmatrix([[0, 1], [1, 0]])
        z = tensor(t, t)
        reject("dropped_tensor_summands_are_psd", psd(z), "swap tensor swap has negative eigenvalue")
        units = [gmatrix([[1, 0], [0, 0]]), gmatrix([[0, 1], [0, 0]])]
        need(price(units) == 2, "operator square vs row")
        reject("operator_row_from_paired_price", 2**2 <= price(units), "4 > 2")
        # A true matching is required. Repeating every row twice costs a factor.
        one = [identity(2)]*2
        reject("operator_all_pairs_without_injectivity",
               tight_norm(cross(one, one, list(itertools.product(range(2), repeat=2))), price(one), price(one)),
               "4 > 2")
        # Extremal four-cell comparison used for a solvable top.
        checked = 0
        for v in itertools.product(range(4), repeat=6):
            w = [[3*int(i == j) for j in range(4)] for i in range(4)]
            for (i, j), s in zip(itertools.combinations(range(4), 2), v):
                w[i][j] = w[j][i] = s
            q = permanent(gmatrix(w))
            b = sum((9+5*v[i]*v[i])*(9+5*v[5-i]*v[5-i]) for i in range(3))
            need(3*q <= b, "four-cell comparison")
            checked += 1
        # Triangle H on A5^2 times independent local flips.  After two reflections
        # the quotient positions are (x,y),(u,y),(x,v),(u,v).
        group = [t for t in perms(5) if sign(t) > 0]
        comm = {compose(compose(p, q), inverse(compose(q, p))) for p in group for q in group}
        need(comm == set(group), "A5 perfect")
        for x, y, u, v in itertools.product(range(3), repeat=4):
            grid = ((x, y), (u, y), (x, v), (u, v))
            e, f, g, h = grid
            need(((e[1], h[0]), (h[1], e[0])) == ((f[1], f[0]), (g[1], g[0]))
                 and (f[1], g[0], g[1], f[0]) == (e[1], e[0], h[1], h[0]), "parity reconstruction")
        # Test nonregular transitive R = V^2 semidirect C2 in two eight-point cells.
        # The common GL(3,2) label is M. Orders 5,6 use the padded Gram on 8 letters.
        # A nonidentity swap of two whole cells costs 2^-16 on the unit cross scale.
        cols = range(8)
        gl = [(0, x, y, x ^ y, z, x ^ z, y ^ z, x ^ y ^ z)
              for x, y, z in itertools.product(cols, repeat=3)
              if len({0, x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z}) == 8]
        need(len(gl) == 168 and all(set(g) == set(cols) for g in gl), "linear group")
        comm = {compose(compose(x, y), inverse(compose(y, x))) for x in gl for y in gl}
        need(comm == set(gl), "GL(3,2) perfect")
        costs = []
        for mat in [pad(pad(pad(order5()))),
                    gmatrix([[8*int(i == j)-1 for j in cols] for i in cols])]:
            p = permanent(mat)
            need(psd(mat), "eight-cell input")
            def mag(z):
                return 0 if not norm(z) else 1+math.isqrt(norm(z)-1)
            u = [sum(mag(mon(mat, tuple(g[i] ^ h for i in cols))) for h in cols) for g in gl]
            v = sum(x**4 for x in u)
            need(v*(2**16+1)**2 <= p**4*2**32, "paired transitive solvable normal")
            costs.append([v, p])
        results["operators"] = {"matched_tensor_tests": trials, "squared_budgets": prices,
                                "four_cell_tests": checked, "paired_affine_top": costs,
                                "triangle_quotient_order": 60**3, "cube_quotient_order": 60**4}


    def tree_checks():
        # On nonnegative inputs the Perron eigenvalues are row sums.
        a = gmatrix([[5, 1, 2], [1, 4, 1], [2, 1, 4]])
        b = gmatrix([[7, 2, 1], [2, 4, 1], [1, 1, 6]])
        j = gmatrix([[1]*3 for _ in range(3)])
        need(psd(a) and psd(b) and mm(a, b) != mm(b, a), "tree inputs")
        s3 = perms(3)
        rows = {}
        for name, mats in [("rank_one", [j]*3), ("positive", [a, b, j])]:
            w = [[sum(mon(g, p)[0] for p in s3 if sign(p) == e) for e in (1, -1)] for g in mats]
            pairs = [sum(u*u for u in cost) for cost in w]
            full = [sum(cost)**2 for cost in w]
            prod = list(itertools.product(s3, repeat=3))
            paths = [v for v in prod if math.prod(map(sign, v)) == 1]
            equal = [v for v in prod if len(set(map(sign, v))) == 1]
            def value(h):
                return sum(math.prod(mon(c, t)[0] for c, t in zip(mats, row)) for row in h)
            def ker(h, i, batch):
                return {v[i] for v in h if all(v[t] == s3[0] for t in batch)}
            parity_top, equal_top = value(paths), value(equal)
            need(all(len(ker(paths, i, [t for t in range(3) if t != i])) == 3 for i in range(3)),
                 "true parity axes")
            for i in range(3):
                other = [t for t in range(3) if t != i]
                u, v = other
                need(len(ker(paths, i, [u]) & ker(paths, i, [v])) == 6 and
                     len(ker(equal, i, [u]) & ker(equal, i, [v])) == 3, "batch intersection")
                need(parity_top**2 <= pairs[i]*full[u]*full[v] and equal_top**2 <= math.prod(pairs),
                     "tree bound")
            rows[name] = [parity_top, equal_top, pairs, full]
        z, e, paired, full = rows["rank_one"]
        need(z == 108 and e == 54 and paired == [18]*3, "parity and equal signs")
        reject("tree_uses_only_original_axes", z**2 <= math.prod(paired), [z*z, math.prod(paired)])
        reject("diagonal_cut_tree_always_sharp", e**2 == math.prod(paired), [e*e, math.prod(paired)])
        # S5 character list from natural, two-subset and exterior square operations.
        s5 = perms(5)
        def characters(g):
            def f(t):
                return sum(int(i == j) for i, j in enumerate(t))
            c, d = f(g), f(compose(g, g))
            h = c*(c-1)//2+(d-c)//2-c
            r = sign(g)
            return [1, r, c-1, r*(c-1), h, r*h, ((c-1)**2-d+1)//2]
        ch = [characters(g) for g in s5]
        dims = ch[0]
        need(sum(x*x for x in dims) == 120 and
             all(sum(x[i]*x[k] for x in ch) == 120*int(i == k)
                 for i, k in itertools.product(range(7), repeat=2)), "S5 irreducible characters")
        table = [mon(order5(), g) for g in s5]
        traces = [gsum(mul((x[i], 0), y) for x, y in zip(ch, table)) for i in range(7)]
        need(all(y == 0 and 0 <= x <= 7728*d for (x, y), d in zip(traces, dims)), "S5 trace bounds")
        need([x for x, y in traces] == [7728, 0, 16848, 0, 14976, 0, 0], "S5 trace inventory")
        reject("s5_normalized_traces_pay_vector_state", 8064 <= max(F(x, d) for (x, y), d in zip(traces, dims)),
               "8064 > 7728")
        reject("self_pair_pot_necessary_for_pdc_at_input", 8064**2 <= 7728**2, "S5 direct square")
        results["tree"] = rows
        results["five_traces"] = {"degrees": dims, "sums": [x for x, y in traces]}


    def polynomial_groups():
        # Sharp class in a balanced tree.  UT_r at r+1 evaluation points,
        # with all positions of a discarded batch sharing its point.
        p = 5
        def unit(r, i, j):
            return tuple(tuple(int(a == b or (a == i and b == j)) for b in range(r)) for a in range(r))
        def prod(x, y):
            return tuple(tuple(sum(i*j for i, j in zip(row, col)) % p
                               for col in zip(*y)) for row in x)
        def inv(x):
            n = len(x)
            ident = unit(n, 0, 0)
            y = ident
            for i in range(n-1):
                y = tuple(tuple((ident[a][b]+y[a][b]-t) % p for b, t in enumerate(row))
                          for a, row in enumerate(prod(x, y)))
            need(prod(x, y) == ident, "unipotent inverse")
            return y
        out = []
        for r in range(2, 5):
            exponent = 0
            for d in range(1, r):
                vals = [tuple(sum(z*t**i for i, z in enumerate(co)) % p for t in range(r+1))
                        for co in itertools.product(range(p), repeat=d+1)]
                need(len(set(vals)) == p**(d+1) and all(sum(bool(x) for x in row) != 1 for row in vals),
                     "polynomial axes")
                need(all(len({v[0] for v in vals if not v[t]}) == p for t in range(1, r+1)),
                     "batch kernel projections")
                exponent += (r-d)*(d+1)
            h = unit(r, 0, 1)
            for i in range(1, r-1):
                k = unit(r, i, i+1)
                h = prod(prod(h, k), inv(prod(k, h)))
            need(h == unit(r, 0, r-1), "last nonzero lower central term")
            reject("class_drop_depth_"+str(r), h == unit(r, 0, 0), r-1)
            # With identical rank-one Grams all group terms are one.
            d = p**(r*(r-1)//2)
            need((p**exponent)**2 <= d**(2*(2**r)), "rank-one direct-square price")
            out.append({"leaves": 2**r, "class": r-1, "image_order": d, "group_order": p**exponent})
        results["tree_class"] = out



    spectral_checks()
    scalar_checks()
    ineq_checks()
    s3_checks()
    diagonals()
    heisenberg()
    codes()
    cube_checks()
    dual_flags()
    nonabelian_cube()
    paired_checks()
    operator_checks()
    tree_checks()
    polynomial_groups()
    extra_checks()
    need(len(negatives) == 87, "korbit control coverage")
    return results, negatives

def run_two_orbit_suite():
    return {
        "A9_bound": alternating_nine(),
        "central_examples": central_examples(),
        "dihedral": small_dihedral(),
        "fibers": cut_and_fiber(),
        "groups": quotient_tests(),
        "order_four": order_four(),
        "scalar": scalars(),
        "spectra": spectra(),
    }




# === Part IV: Wave 2 Quantitative Chollet (3/50), Solvable Couplings & All-a>=2 Reciprocal Square ===

def run_wave2_f1():
    class Failure(Exception):
        """The supplied data violate a checked equation or inequality."""

    def require(condition, detail):
        if not condition:
            raise Failure(detail)

    S = 10**14

    E = 260617 * (S // 10**6)

    K = 175871 * (S // 10**6)

    J = 1021013 * (S // 10**6)

    F = 67921 * (S // 10**6)

    def ceildiv(n, d):
        return -((-n) // d)

    def reduced_log(a, b):
        require(b <= a <= 2*b and b > 0, "log range")
        p, q = a-b, a+b
        v, w = p, q
        y = 0
        for i in range(1, 24, 2):
            y += (2*S*v) // (i*w)
            v *= p*p
            w *= q*q
        return y, y + 12 + ceildiv(2*S*v*q*q, 25*w*(q*q-p*p))

    LOG2 = reduced_log(2, 1)

    def logs(a, b):
        require(min(a, b) > 0, "log domain")
        if a < b:
            lo, hi = logs(b, a)
            return -hi, -lo
        shifts = max(0, a.bit_length()-b.bit_length()-1)
        b <<= shifts
        while a > 2*b:
            shifts += 1
            b *= 2
        lo, hi = reduced_log(a, b)
        return lo + shifts*LOG2[0], hi + shifts*LOG2[1]

    def phi(a):
        """Enclose S*x*log x for x=a/S."""
        if not a:
            return (0, 0)
        lo, hi = logs(a, S)
        return a*lo//S, ceildiv(a*hi, S)

    def constants():
        require(E**50*2**97 >= S**50 and K**100*6**97 >= S**100,
                "pair/triple powers")
        require(J**100 >= S**100*8 and F**50*4**97 >= S**50,
                "pair root/overlap powers")
        require(LOG2[0] > 68*S//100 and logs(10, 1)[1]*3 < 8*S,
                "fixed logarithms")
        require(97*9*15**2 > 500*19**2, "small endpoint")

    def envelope(h):
        """Upper hull of m log r - (97/100) g, slopes increasing."""
        require(h % 3 == 0, "scalar mesh")
        acc = 0
        hull = []
        for j in range(1, 9*h+1):
            a, b = h*h, j*(h+j)
            # sum_{i=0}^{12} (a/b)^i / i! as num/den
            num = den = 1
            for i in range(12, 0, -1):
                den *= i*b
                num = den + a*num
            acc += ceildiv(S*j*j*den, h*(h+j)**2*num)
            if j < 2*h//3 or j == 9*h:
                continue
            d0 = S*j//h - logs(h+j, h)[1]
            half = (j*j*d0)//(h*(h+j)+j*j) - acc
            require(half > 0, "Gaussian lower sign")
            slope = logs((j+1)**2, h*(h+j+1))[1]
            offset = -(97*half//50)
            while hull:
                m, c, start = hull[-1]
                require(slope > m, "increasing upper slopes")
                # First integer abscissa (in units 1/S) on which new line wins
                switch = ceildiv((c-offset)*S, slope-m)
                if switch > start:
                    break
                hull.pop()
            hull.append((slope, offset, switch if hull else 0))
        return hull

    def dual(hull, x):
        lo, hi = 0, len(hull)
        while lo+1 < hi:
            mid = (lo+hi)//2
            if hull[mid][2] <= x:
                lo = mid
            else:
                hi = mid
        a, b, _ = hull[lo]
        return ceildiv(a*x, S)+b

    def cap(t, a):
        """Upper bound for max_{0<=v<=a, v<=t} v+k sqrt(t-v)."""
        if 4*S*(t-a) <= K*K:
            return t + ceildiv(K*K, 4*S)
        return a + ceildiv(K*(1+isqrt((t-a)*S)), S)

    def gain(l, v, z):
        if l <= v or z >= S:
            return 0
        x = max(0, l*(S-z)//S - v)
        return x*x//(3*l)

    def corner_cost(m, y):
        # lower bound on C(m,theta). m and theta have a common grid.
        p, w = m*y//S, m*(S-y)//S
        require(p+w == m and m*y % S == 0, "exact entropy grid")
        return ((2*(phi(m)[0]-phi(p)[1]-phi(w)[1]) + phi(S-m)[0]
                 - phi(S-p)[1] - phi(S-w)[1])//6)

    def finite_cover(h=3072):
        constants()
        hull = envelope(h)

        @lru_cache(maxsize=4096)
        def debit(a, b):
            # For m in [a,b], use convexity of the envelope and
            # the tangent of binary entropy at the midpoint.
            t = (a+b)//2
            slope = logs(S-t, t)
            value = -phi(t)[0]-phi(S-t)[0]
            return max(dual(hull, x)+ceildiv(value+ceildiv((x-t)*s, S), 2)
                       for x, s in ((a, slope[0]), (b, slope[1])))

        require(debit(S//16, S//16) < 0, "small m")
        # All endpoints are multiples of 10**(-7); their products are exact.
        grid = 10**7
        def midpoint(a, b):
            return ((a+b)//(2*grid))*grid

        leaves = 0
        depth = 0
        margin = S
        # y=1/2 represents the entire unmarked class, treated separately.
        stack = [(S//16, S, S//2, S//2, 0), (S//16, S, S//2, S, 0)]
        while stack:
            a, b, l, u, level = stack.pop()
            depth = max(depth, level)
            p, P = a*l//S, b*u//S
            A = a*l*l//(S*S)
            marked = not (l == u == S//2)
            if marked and (A > E or A > S-a):
                leaves += 1
                continue
            C = corner_cost(a, u)
            B = max(0, a//2-cap(S-a, ceildiv(S-a+F, 2)))
            R = T = 0
            if marked:
                B = max(B, p-cap(S-a, E))
                Q = ceildiv((J-isqrt(A*S))**2, S)
                H = max(p, S-Q-E+2*p-b)
                v = max(0, P-A)
                R = gain(A, v, ceildiv(P*S, H))
                # In gain(L=delta+v,v,z) the bound increases with delta,
                # and decreases with v at fixed delta.
                T = gain(max(0, S-b-Q)+v, v, S-p)
            credit = C+R+T+34*min(B, (a*(S-u)//S)//2)//100
            gap = credit-debit(a, b)
            if gap > 0:
                leaves += 1
                margin = min(margin, gap)
                continue
            require(level < 50, ("unresolved entropy box", a,b,l,u,gap))
            if b-a >= u-l:
                t = midpoint(a, b)
                require(a < t < b, "mass mesh exhausted")
                stack.extend(((a,t,l,u,level+1), (t,b,l,u,level+1)))
            else:
                t = midpoint(l, u)
                require(l < t < u, "share mesh exhausted")
                stack.extend(((a,b,l,t,level+1), (a,b,t,u,level+1)))
        return {"mesh":h, "hull":len(hull), "leaves":leaves, "depth":depth,
                "minimum_lower_slack_units":margin, "scale":S}

    def upper_exp_neg(x):
        """Ceiling enclosure of S*exp(x/S), x<=0, by reciprocal powers."""
        require(x <= 0, "nonpositive exponential")
        big = S*S
        v = ceildiv(big*S*(1 << 32), S*(1 << 32)-x)
        for _ in range(32):
            v = ceildiv(v*v, big)
        return ceildiv(v, S)

    def top_root(num, den, a, high):
        """Upper grid endpoint for (num/den)^(1/a) times S."""
        lo = 0
        target = num*S**a
        require(high**a*den >= target, "root bracket")
        while lo+1 < high:
            m = (lo+high)//2
            if m**a*den >= target:
                high = m
            else:
                lo = m
        return high

    def packet_bases(a, n, lf):
        fact = factorial(a)
        g = 2*logs(fact, 1)[1]-a*logs(a, 1)[0]
        b = top_root(fact, a**a, a, S)-1
        harm = sum(ceildiv(S, i) for i in range(1, a))
        bases = [0, 0]
        for j in range(2, n+1):
            m = j+1
            ls = logs(1+m, 1)[1]
            common = (lf[a-1]-lf[a*(1+m)-1]+a*m*harm+a*ls+j*g)
            common += j*a*(ls-logs(m*S+b, S)[0])
            # Use v <= a away from the small-degree, short prefixes.
            peak = -logs(1+m*a, 1)[0]
            if a <= 11 and j <= 24:
                require(fact*5**a <= (3*a)**a, "length factor")
                peak = -10**20
                for cell in range(64*(a-1)):
                    w = cell*(S//64)
                    z = w+S//64
                    v = S+z
                    h = 1+isqrt((a-1)*z*S)
                    x = w*LOG2[0]//(2*S)
                    if a % 2 == 0:
                        x = x*a//(a-1)
                    det = a*S*logs(S+m*v, S)[0]//v
                    extra = a*w*logs((1+m)*S+m*h, (1+m)*S)[0]//h
                    peak = max(peak, -det-extra-(5*j-8)*x//5)
            bases.append(common+peak)
        return bases

    def row_upper(a, bases, pressure, transform):
        hull = [(0, 0)]
        ll = logs(pressure, S)[1]
        n = len(bases)-1
        for j in range(1, n+1):
            v = min(0, (j+1)*ll + bases[j])
            if transform:
                u = upper_exp_neg(ceildiv(v, j))
                if transform == 1:
                    t = logs(u, S+a*u)[1]
                else:
                    t = logs(u*(2*S+a*u), 2*(S+a*u)**2)[1]
                v = j*t
            while len(hull) >= 2:
                x, y = hull[-2]
                z, w = hull[-1]
                if (w-y)*(j-z) >= (v-w)*(z-x):
                    break
                hull.pop()
            hull.append((j, v))
        total = 0
        for (x,y),(z,w) in zip(hull,hull[1:]):
            total += (z-x)*upper_exp_neg(ceildiv(w-y, z-x))
        tail = ceildiv(pressure*factorial(a)**2*97**a*n, (a*20*n)**a*(a-1))
        return total+tail

    def packet_price(a, h, f, eta, steps):
        require(h < S, ("discounted radius", a, h))
        cum = 0
        for j in range(steps):
            u = top_root(1, (a+1)**j, steps, S)
            r = ceildiv(h*(a+1)*u, S)
            s = r*r+r*u
            m = ceildiv(S*s, 2*S*S+s)
            factor = ceildiv(101*m, 100)
            for k in range(3, 101, 2):
                factor = max(factor, min(ceildiv(k*m, k-1), ceildiv(k*u, 2),
                                         S if k == 3 else 2*S))
            cum += factor
        rem = eta - ceildiv(2*cum, steps)
        A = ceildiv(2*S*S*(logs(S, S-h)[1]-h), h*h)
        return rem-ceildiv(A*f, a*S)

    def packet_cover(steps=64):
        require(S+sum(ceildiv(S, i) for i in range(1,21))-logs(41,2)[0]
                < logs(97,20)[0], "Euler upper")
        # Large-degree tail constants
        require(27*100**3 > 114*485**2, "stationary constant")
        require(logs(7389,1000)[1] < 2*S < logs(74,10)[0], "e squared")
        require((4*485*72*1000)**72*740*72 < (3*100*71*7389)**72*100,
                "large factorial")
        require((3*54**2)**20*100**(19*72-20)
                < 2**20*114**(19*72-20), "large pressure")
        require(9*72*2*4*7*100**70 < 16*114**70, "small pressure")
        require(114**19*72**40 > 100**19*73**40, "decreasing pressure ratio")
        require(19**10 > 2*16**10 and 2**19 > 3**10, "power comparisons")
        lf = [0]
        for i in range(1, 71*(3*71+2)):
            lf.append(lf[-1]+logs(i, 1)[0])
        rows = []
        for a in range(4, 72):
            num = 95 if a == 4 or a >= 12 else 90
            eta = num*S//50
            n = max(64, 3*a)
            base = packet_bases(a, n, lf)
            L = 16*a*S
            r = top_root(factorial(a)**2*16*a*97**a, (20*(a-1))**a, a, 16*a*S)
            require((S*S+r*r)**50 < (16*a)**num*S**100, "initial pressure")
            for _ in range(12):
                r = row_upper(a, base, L, 0)
                upper = 2*S*S+r*r+r*S
                if upper**50*S**num >= L**num*(2*S*S)**50:
                    break
                L = top_root(upper**50, (2*S*S)**50, num, L)
            h = row_upper(a, base, L, 1)
            f = row_upper(a, base, L, 2)+ceildiv(S, 2*a)
            diff = packet_price(a, h, f, eta, steps)
            rows.append((diff, a, L, h, f))
            require(diff > 0, ("packet integral", rows[-1]))
        return {"degrees":len(rows), "steps":steps, "least":min(rows),
                "four":rows[0], "five_to_eleven":min(rows[1:8]), "scale":S}

    def per(matrix):
        """Subset recursion, valid also for signed entries."""
        n = len(matrix)
        require(all(len(row) == n for row in matrix), "square matrix")
        state = {0: 1}
        for row in matrix:
            dest = {}
            for mask, x in state.items():
                for j, v in enumerate(row):
                    if v and not mask & (1 << j):
                        k = mask | (1 << j)
                        dest[k] = dest.get(k, 0) + x*v
            state = dest
        return state.get((1 << n)-1, 0)

    def gram(vectors):
        return [[sum(a*b for a, b in zip(u, v)) for v in vectors] for u in vectors]

    def power(A, s, absolute=False):
        return [[(abs(a) if absolute else a)**s for a in row] for row in A]

    def mono(A, p):
        return prod(A[i][j] for i, j in enumerate(p))

    def principal(A, indices):
        return [[A[i][j] for j in indices] for i in indices]

    def merge_polynomials(a, b):
        c = {}
        for i, x in a.items():
            for j, y in b.items():
                k = tuple(u+v for u, v in zip(i, j))
                c[k] = c.get(k, 0) + x*y
        return c

    def fock_norm(a):
        return sum(x*x*prod(factorial(j) for j in i) for i, x in a.items())

    def ring_data(rings):
        """Poles plus roots with z^m=sign. Integer coefficients by cycle matchings."""
        A, C, D = {(1, 1): 1}, {(1, 1, 0, 0): 1}, 1
        for m, u, v, sign in rings:
            require(m >= 3 and u*v > 0 and sign in (-1, 1), "ring parameters")
            D *= (u*u+v*v)**m
            sigma = (-1)**(m-1)*sign
            A = merge_polynomials(A, {(m, 0): u**m, (0, m): sigma*v**m})
            b = {(0, 0, m, 0): sigma*(u*v)**m, (0, 0, 0, m): sigma*(u*v)**m}
            for h in range(m//2+1):
                count = comb(m-h, h) + (comb(m-h-1, h-1) if h else 0)
                for j in range(m-2*h+1):
                    k = m-2*h-j
                    b[k, j, h, h] = ((-1)**h*count*comb(m-2*h, j) *
                                      (u*v)**(2*h)*u**(2*k)*v**(2*j))
            C = merge_polynomials(C, b)
        return fock_norm(A), D, fock_norm(C)

    RINGS = ((6, 9, 4, 1), (8, 1, 1, -1), (6, 4, 9, -1))

    EXACT22 = (1535503248298175518577959458379112448000,
               177623644414832128075530496,
               10132866428964360078840456942184080318091681034714898361476685824000)

    def comparison(P, D, Z, numerator, denominator):
        require(0 <= numerator <= 2*denominator and denominator > 0, "power domain")
        require(Z**denominator <= P**(2*denominator-numerator)*D**numerator,
                "square comparison")

    def check_rings():
        require(ring_data([(5, 1, 1, 1)]) == (1440, 32, 49480), "pentagon")
        data = ring_data(RINGS)
        require(data == EXACT22, "three rings")
        comparison(*data, 878, 1000)
        P, D, Z = data
        require(Z**1000 > P**1121*D**879, "strict ring obstruction")
        # An independent Gaussian-integer permutation sum for m=4.
        roots = [(1, 0, 0), (0, 1, 0), (2, 3, 0), (2, 0, 3),
                 (2, -3, 0), (2, 0, -3)]
        A = [[(x*u+y*v+z*w, y*w-z*v) for u, v, w in roots] for x, y, z in roots]
        re = im = sq = 0
        for g in permutations(range(len(A))):
            a, b = 1, 0
            for i, j in enumerate(g):
                r, s = A[i][j]
                a, b = a*r-b*s, a*s+b*r
            re += a
            im += b
            sq += a*a+b*b
        require(im == 0 and (re, 13**4, sq) == ring_data([(4, 2, 3, 1)]),
                "complex permutation check")
        return {"exact_22": data, "upper_exponent_milli": 879}

    def third_power():
        """Lower log for a transportation type vs upper log for the spherical maximum."""
        c = 30
        m = 96*c
        n = 12*m
        var = Fraction(4,125)
        a = Fraction(615,1000)**2-Fraction(1,5)
        b = Fraction(1,5)-Fraction(145,1000)**2
        require(0 < a < b and a*a < var < b*b, "icosahedral entries")
        marks = {m,20*c,12*c,3*c,n+1}
        lf = {}
        lo = hi = 0
        for j in range(1,n+2):
            l,u = logs(j,1)
            lo += l
            hi += u
            if j in marks:
                lf[j] = (lo,hi)
        upper = lf[n+1][1]-n*LOG2[0]+ceildiv(5*n*logs(2,5)[1],18)
        lower = (24*lf[m][0]-12*(lf[20*c][1]+5*lf[12*c][1]+5*lf[3*c][1])
                 +60*c*(12*logs(615,1000)[0]+3*logs(145,1000)[0]))
        margin = lower-ceildiv(101*upper,100)
        require(margin > 68*S, "absolute third power obstruction")
        return {"order":n,"lower_log_gap_units":margin,"scale":S}

    def matrix_cases(n, extra):
        yield [[1]*n for _ in range(n)]
        yield [[int(i == j) for j in range(n)] for i in range(n)]
        yield [[n*int(i == j)-1 for j in range(n)] for i in range(n)]
        yield [[2*int(i == j)+1 for j in range(n)] for i in range(n)]
        yield gram([(2, i-n//2) for i in range(n)])
        yield gram([(i, 1 if i else 0) for i in range(n)])
        for j in range(extra):
            yield gram([(1+(i+j) % 3, (i*i+j*i+3*j) % 9-4, (i*7+j) % 5-2)
                        for i in range(n)])

    def triple_checks(A):
        n = len(A)
        C = power(A, 2)
        Z = per(C)
        require(Z > 0, "triple normalizer")
        margin = [[0]*n for _ in A]
        wedge = {}
        for g in permutations(range(n)):
            y = mono(C, g)
            if not y:
                continue
            for k, i in enumerate(g):
                margin[k][i] += y
                j = g[i]
                if i != j and i != k and k != j:
                    key = (i, j, k)
                    wedge[key] = wedge.get(key, 0)+y
        require(all(sum(row) == Z for row in margin), "marginal row")
        def fixed(vertices):
            keep = [i for i in range(n) if i not in vertices]
            return prod(C[i][i] for i in vertices)*per(principal(C, keep))
        pairs = {p: fixed(p) for p in combinations(range(n), 2)}
        count = 0
        for i in range(n):
            t = margin[i][i]
            j, k = sorted((a for a in range(n) if a != i),
                          key=lambda a: -margin[i][a])[:2]
            ell, q, c = [], [], []
            for r in (j, k):
                q.append(pairs[tuple(sorted((i, r)))])
                c.append(Fraction(C[i][r], A[i][i]*A[r][r]))
                ell.append(q[-1]*c[-1]**2)
                require(margin[i][r]**2 <= ell[-1]*(Z-t), "arrow derivative")
            X = wedge.get((i, j, k), 0)
            T = fixed((i, j, k))
            require(X == wedge.get((i, k, j), 0), "path reversal")
            require(X**2 <= (c[0]*c[1])**2*T*(t-max(q)), "third deletion")
            require(sum(ell) <= t+min(c)**2*T, "weighted union")
            tail = Z-t-margin[i][j]-margin[i][k]
            require(margin[i][j] <= ell[0]+X+tail and Z-t <= sum(ell)+2*X+2*tail,
                    "remaining predecessors")
            count += 1
        return count

    def check_inputs(extra):
        count = paths = 0
        for n in range(2, 8):
            for idx, A in enumerate(matrix_cases(n, extra)):
                P, D, Z = per(A), prod(A[i][i] for i in range(n)), per(power(A, 2))
                require(P >= D >= 0, "diagonal product")
                comparison(P, D, Z, 3, 50)
                if idx in (0, 1) or n <= 3:
                    comparison(P, D, Z, 1, 1)
                if idx < 6:
                    require(sum(mono(A, g) for g in permutations(range(n))) == P,
                            "permutation expansion")
                if n >= 3 and D and (idx < 7 or n <= 5):
                    paths += triple_checks(A)
                for k in range(3, 7):
                    T = per(power(A, k, True))
                    require(0 <= per(power(A, k)) <= T and T <= Z*D**(k-2),
                            "higher powers")
                count += 1
        return {"matrices":count, "paths":paths, "orders":[2,3,4,5,6,7]}

    def compose(g, h):
        return tuple(g[i] for i in h)

    def parity(g):
        return sum(g[i] > g[j] for i, j in combinations(range(len(g)), 2)) % 2

    def graph_law(x, y):
        require(compose(y, x) == compose(x, y), "multiplication graph")

    def plane_factor(m, factor_squared):
        points = [(x, y, (-x-y) % m) for x in range(m) for y in range(m)]
        kernels = [[x for x in points if x[i] == 0] for i in range(3)]
        require(all(len({(x[i], x[j]) for x in points}) == len(points)
                    for i, j in combinations(range(3), 2)), "plane projections")
        L = sum(all((x[i]+y[i]+z[i]) % m == 0 for i in range(3))
                for x, y, z in product(*kernels))
        sizes = [len({x[i] for x in points}) for i in range(3)]
        require(L == m and len(points)**2 == L*prod(sizes), "exact kernel cost")
        require(len(points)**2 <= factor_squared*prod(sizes), "counting constant")

    def check_groups():
        G = list(permutations(range(3)))
        generators = [(x, y, compose(x,y)) for x, y in product(G, repeat=2)]
        reached = set(generators)
        stack = list(generators)
        while stack:
            t = stack.pop()
            for s in generators:
                z = tuple(compose(i,j) for i,j in zip(s,t))
                if z not in reached:
                    reached.add(z)
                    stack.append(z)
        require(reached == {t for t in product(G, repeat=3) if sum(map(parity,t)) % 2 == 0},
                "derived-axis subgroup")
        for m in range(2, 13):
            plane_factor(m, m)
            A = gram([(1, (i*i+2*i) % 5-2) for i in range(m)])
            u = [abs(mono(A, [(i+j) % m for i in range(m)])) for j in range(m)]
            raw = sum(u[x]*u[y]*u[(x+y) % m] for x,y in product(range(m), repeat=2))
            P = per(A)
            require(raw <= sum(u)*sum(z*z for z in u) and sum(u) <= P, "cyclic graph")
            for k in range(2, 7):
                require(sum(z**k for z in u)**50 <= P**97*u[0]**(50*k-97),
                        "twisted diagonal power")
        # A nonabelian triangle, each individual kernel nontrivial.
        functions = [[[(i*i+3*i+j*t+1) % 13 for j in range(6)] for i in range(6)]
                     for t in range(1,4)]
        total = sum(functions[0][i][j]*functions[1][j][k]*functions[2][k][i]
                    for i,j,k in product(range(len(G)),repeat=3))
        require(total**2 <= prod(sum(x*x for row in f for x in row) for f in functions),
                "three projections")
        return {"product_graph":len(generators), "generated":len(reached), "cyclic":11}

    def pot():
        z = [(0,0),(1,0),(0,1),(-1,0),(0,-1)]
        def det(i,j):
            return 6*sum((u-v)**2 for u,v in zip(z[i],z[j]))
        s = 0
        for t in combinations(range(5),4):
            i = t[0]
            for j in t[1:]:
                k,l = [x for x in t if x != i and x != j]
                s += 2*det(i,j)*det(k,l)
        P = 2*(16*factorial(5)+81*factorial(4))
        require((P,s) == (7728,4032) and 2*s > P and (2*s)**17 > 2*P**17,
                "frame certificate")
        return {"permanent":P, "norm_lower":2*s}

    def check_packets(repeats):
        # Matched orthogonal directions, exact reciprocal weight by projection
        # and the matching mixed permanent lower bound.
        rows = 0
        for a in range(4, 72):
            num = 18 if 5 <= a <= 11 else 19
            for p, q in ((0,1),(3,5),(5,13),(8,17),(1,1)):
                c = Fraction(p*p, q*q)
                require((1+c**(2*a))**10 <= (1+c)**(a*num), "matched packets")
                rows += 1
        minors = 0
        for n in range(2, 8):
            for b in range(1, repeats+1):
                V = [[int(i == j) or ((i+j+1)*b+i*j+3) % 8 for j in range(n)]
                     for i in range(n)]
                Z = per(V)
                for i,j in combinations(range(n),2):
                    W = [[v for k,v in enumerate(row) if k != j]
                         for l,row in enumerate(V) if l != i]
                    require(2*per(W) <= Z, "open path minor")
                    minors += 1
                for i in range(n):
                    r = sum(V[i])-1
                    e = sum(x*x for x in V[i])-1
                    sub = principal(V, [j for j in range(n) if j != i])
                    require(2*Z <= (2+r*r+e)*per(sub), "deletion ratio")
        # Two four-point packets. Sum the entire S_4 x S_4 base directly
        # for both signs and both top elements. The simultaneous translations
        # form a proper subgroup of the full translation kernel.
        N = list(permutations(range(4)))
        count = 0
        for b in range(1, repeats+1):
            A = gram([(2, (i+b) % 5-2, (i*i+b*i) % 7-3, int(i < 4)) for i in range(8)])
            P = per(A)
            C = prod(per(principal(A, range(i, i+4))) for i in (0,4))
            tau = [tuple((i+4*t) % 8 for i in range(8)) for t in range(2)]
            def block(p,q):
                return tuple(p)+tuple(4+i for i in q)
            values = [[0,0],[0,0]]
            for t, g in enumerate(tau):
                for p,q in product(N,repeat=2):
                    f = mono(A, compose(block(p,q), g))
                    values[0][t] += f
                    values[1][t] += (-1)**(parity(p)+parity(q))*f
                cross = [[A[i][g[j]] for j in range(4)] for i in range(4)]
                require(values[0][t] == (per(cross)**2 if t else C), "packet Gram")
            require(P >= C, "packet cut")
            for row in values:
                require((row[0]**2+row[1]**2)**10 <= P**19*C, "base coset energy")
            table = [[0]*4 for _ in range(4)]
            for g in tau:
                for d in range(4):
                    vals = [mono(A, compose(block([i ^ u for i in range(4)],
                                                   [i ^ u ^ d for i in range(4)]),g))
                            for u in range(4)]
                    for psi in range(4):
                        fourier = sum((-1)**bin(psi & u).count("1")*vals[u] for u in range(4))
                        table[psi][d] += fourier**2
            for row in table:
                require(sum(row)**10 <= P**19*C, "proper subgroup packet energy")
                count += 1
        return {"matched":rows, "minors":minors, "Fourier":count, "base_sums":4*repeats}

    def walsh_upper_test(k):
        """Necessary numerical condition for the raw comparison in the Walsh family."""
        n = 1 << (2*k)
        # If the raw bound holds then (sqrt(n)/243)^n < 4.
        # Bernoulli supplies a smaller rational lower bound without large powers.
        require(243+n*((1 << k)-243) < 4*243, "raw graph Walsh")

    def negative_controls():
        rejected = {}
        def reject(label, reason, func, *args):
            try:
                func(*args)
            except Failure as exc:
                require(exc.args == (reason,), ("wrong rejection", label, str(exc)))
                rejected.setdefault(reason, []).append(label)
            else:
                raise Failure(("accepted false claim",label))
        for m in range(5,25):
            data = ring_data([(m,1,1,1)])
            comparison(*data,3,50)
            reject("poles-"+str(m), "square comparison", comparison, *data,1,1)
        for t in range(1,10):
            data = ring_data([(6,9,t,1),(8,1,1,-1),(6,t,9,-1)])
            comparison(*data,3,50)
            reject("latitude-"+str(t), "square comparison", comparison, *data,99,100)
        reject("sharp-879", "square comparison", comparison, *ring_data(RINGS),879,1000)
        for n in range(3,18):
            x, y = tuple((i+1) % n for i in range(n)), tuple(-i % n for i in range(n))
            reject("dihedral-"+str(n), "multiplication graph", graph_law, x, y)
        for n in range(2,16):
            reject("cyclic-"+str(n), "counting constant", plane_factor, n, n-1)
        for k in range(8,14):
            reject("Sylvester-"+str(2*k), "raw graph Walsh", walsh_upper_test, k)
        for n in range(3,13):
            A = [[(n if i == j else 0)-1 for j in range(n)] for i in range(n)]
            reject("simplex-"+str(n), "absolute dominance", require,
                   per(power(A,1,True)) <= per(A), "absolute dominance")
        witness = pot()
        reject("S5-frame", "POT", require, witness["norm_lower"] <= witness["permanent"], "POT")
        count = sum(len(v) for v in rejected.values())
        require(count >= 50 and len({label for r in rejected.values() for label in r}) == count,
                "control inventory")
        return {"rejected":count, "instances":rejected}

    out = {}
    out['entropy'] = finite_cover(3072)
    out['packet'] = packet_cover(64)
    out['inputs'] = check_inputs(5)
    out['packet_examples'] = check_packets(5)
    out['groups'] = check_groups()
    out['rings'] = check_rings()
    out['third_power'] = third_power()
    out['frame'] = pot()
    neg = negative_controls()
    return out, neg


def run_wave2_f2():
    class Rejected(ValueError):
        """A proposed datum violated a checked identity or inequality."""

    def check(ok, reason):
        if not ok:
            raise Rejected(reason)

    def identity(n):
        return tuple(range(n))

    def mul(a, b):
        return tuple(a[i] for i in b)

    def inv(a):
        answer = [0] * len(a)
        for i, j in enumerate(a):
            answer[j] = i
        return tuple(answer)

    def cycle(n, *indices):
        p = list(range(n))
        for i, j in zip(indices, indices[1:] + indices[:1]):
            p[i] = j
        return tuple(p)

    def even(p):
        return sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2 == 0

    def closure(generators):
        base = identity(len(generators[0]))
        todo = [base]
        seen = {base}
        for p in todo:
            for g in generators:
                q = mul(p, g)
                if q not in seen:
                    todo.append(q)
                    seen.add(q)
        return seen

    def derived(gens):
        # Normal closure of pair commutators, by closing a generating list
        # under conjugation rather than enumerating all |G|^2 pairs.
        seeds = [mul(mul(a, b), inv(mul(b, a))) for a in gens for b in gens]
        size = len(seeds[0])
        selected = [identity(size)]
        subgroup = set(selected)
        for s in seeds:
            if s not in subgroup:
                selected.append(s)
                subgroup = closure(selected)
                for g in gens:
                    seeds.append(mul(mul(g, s), inv(g)))
        # The new conjugates of every selected generator have been processed.
        for g in gens:
            for s in selected:
                check(mul(mul(g, s), inv(g)) in subgroup, "normal closure")
        return selected, subgroup

    def gf8(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >= 8:
                a ^= 11
        return r

    def exceptions():
        p5 = [tuple((i + 1) % 5 for i in range(5)) + (5,),
              tuple(2*i % 5 for i in range(5)) + (5,),
              (5, 1, 3, 2, 4, 0)]
        asl = [tuple(x ^ 1 for x in range(8))]
        for i, j in itertools.permutations(range(3), 2):
            asl.append(tuple(x ^ (((x >> i) & 1) << j) for x in range(8)))
        pg = [tuple(x ^ 1 for x in range(8)) + (8,),
              tuple(gf8(2, x) for x in range(8)) + (8,),
              (8,) + tuple(next(y for y in range(1, 8) if gf8(x, y) == 1)
                           for x in range(1, 8)) + (0,),
              tuple(gf8(x, x) for x in range(8)) + (8,)]
        out = []
        for gens, target in ((p5, (120, 60)), (asl, (1344, 1344)), (pg, (1512, 504))):
            group = closure(gens)
            dgens, sub = derived(gens)
            _, stable = derived(dgens)
            check(stable == sub and stable <= group, "perfect residual")
            check((len(group), len(stable)) == target, "exception orders")
            n = len(gens[0])
            check(len({(g[0], g[1]) for g in sub}) == n*(n-1), "double transitivity")
            out.append([n, len(group), len(sub), len(group)//len(sub)])
        return out

    def matchings(points):
        if not points:
            yield ()
            return
        for j in range(1, len(points)):
            for tail in matchings(points[1:j] + points[j+1:]):
                yield ((points[0], points[j]),) + tail

    def rank2(rows):
        pivots = {}
        for x in rows:
            while x:
                k = x.bit_length()
                if k in pivots:
                    x ^= pivots[k]
                else:
                    pivots[k] = x
                    break
        return len(pivots)

    def action_checks(upper):
        # The six factorizations of the edge set furnish the other action.
        pairings = [frozenset(x) for x in matchings(tuple(range(6)))]
        factors = [frozenset(x) for x in itertools.combinations(pairings, 5)
                   if len(set().union(*x)) == 15]
        check((len(pairings), len(factors)) == (15, 6), "six-point models")

        def outer(g):
            def push(m):
                return frozenset(tuple(sorted((g[i], g[j]))) for i, j in m)
            return tuple(factors.index(frozenset(push(m) for m in f)) for f in factors)

        tri = cycle(6, 0, 1, 2)
        other = outer(tri)
        for g, want in ((tri, 2), (other, 4)):
            rows = [(1 << i) ^ 1 ^ (1 << g[i]) ^ (1 << g[0]) for i in range(1, 6)]
            check(rank2(rows + [63]) - 1 == want, "heart rank")
        check(len(closure([outer(cycle(6, 0, 1, i)) for i in range(2, 6)])) == 360,
              "faithful second six-point action")
        proofs = []
        for n in range(5, upper+1):
            gens = [cycle(n, 0, 1, i) for i in range(2, n)]
            unit = identity(n)
            check(all(mul(g, mul(g, g)) == unit for g in gens), "cubic relations")
            check(all(mul(mul(g, h), mul(g, h)) == unit
                      for g, h in itertools.combinations(gens, 2)), "pair relations")
            # Translation unknowns have one variable per generator per slot.
            # Evaluate the linear part of relators modulo constants.
            rels = [(j, j, j) for j in range(len(gens))]
            rels += [(j, k, j, k) for j, k in itertools.combinations(range(len(gens)), 2)]
            constraints = []
            for rel in rels:
                p = unit
                word = [0]*n
                for j in rel:
                    for a in range(n):
                        word[p[a]] ^= 1 << (n*j+a)
                    p = mul(p, gens[j])
                constraints.extend(x ^ word[0] for x in word[1:])
            dim = (n-1)*len(gens) - rank2(constraints)
            check(dim == n-1, "binary crossed maps modulo constants")
            proofs.append([n, dim])
        return proofs

    def finite_modules():
        # Put the first four coefficients in low bits and add 0, 1 or 2 binary ones.
        out = []
        for cyclic in (False, True):
            for extra in range(3):
                n = 4 << extra

                def add(x, y):
                    if cyclic:
                        return ((x ^ y) & ~3) | ((x+y) & 3)
                    return x ^ y

                def invol(x):
                    if cyclic:
                        return (x & ~3) | ((-x) & 3)
                    return x ^ ((x & 1) << 1)

                def neg(x):
                    return invol(x) if cyclic else x

                subs = [frozenset([0])]
                seen = set(subs)
                for f in subs:
                    for x in range(1, n):
                        if x in f:
                            continue
                        powers = [0, x, add(x, x), add(add(x, x), x)]
                        h = frozenset(add(y, z) for y in f for z in powers)
                        if h not in seen:
                            subs.append(h)
                            seen.add(h)
                cases = 0
                for f in subs:
                    if any(invol(x) not in f for x in f):
                        continue
                    for b in (5, 6, 7, 8):
                        # A class in J is determined by a residue and the total sum.
                        def times_b(x):
                            y = 0
                            for _ in range(b):
                                y = add(y, x)
                            return y

                        def residue(x):
                            return min(add(x, y) for y in f)

                        elems = {(residue(x), add(times_b(x), z)) for x in range(n) for z in f}
                        check(len(elems) == n, "order of J")
                        comm, doubles = {(0, 0)}, {(0, 0)}
                        for x, y in elems:
                            check((residue(invol(x)), invol(y)) in elems, "invariance of J")
                            comm.add((residue(add(invol(x), neg(x))), add(invol(y), neg(y))))
                            doubles.add((residue(add(x, x)), add(y, y)))
                            doubles.add((residue(add(x, invol(x))), add(y, invol(y))))
                        check(len(comm | doubles) <= 2, "square and commutator bound")
                        cases += 1
                out.append([int(cyclic), extra, len(subs), cases])
        return out

    def permanent(a):
        # Subset expansion by used columns, also valid for signed integer entries.
        n = len(a)
        row = {0: 1}
        for v in a:
            new = {}
            for mask, coeff in row.items():
                for j, x in enumerate(v):
                    if x and not mask & (1 << j):
                        s = mask | (1 << j)
                        new[s] = new.get(s, 0) + x*coeff
            row = new
        return row.get((1 << n)-1, 0)

    def diagonal_ones(n, c):
        # Permanent of c I + J by selecting fixed slots.
        return sum(math.comb(n, k)*c**k*math.factorial(n-k) for k in range(n+1))

    def signed5():
        parts = [0, 0]
        standard = [0, 0]
        split = [0, 0]
        a = [[5 if i == j else int((i-j) % 5 in (1, 4)) for j in range(5)] for i in range(5)]
        dbl = 0
        for g in itertools.permutations(range(5)):
            w = math.prod(a[i][g[i]] for i in range(5))
            bit = int(not even(g))
            parts[bit] += w
            fixed = sum(i == j for i, j in enumerate(g))
            standard[bit] += (fixed-1)*w
            if not bit and fixed == 1:
                dbl += w
            if not bit and fixed == 0:
                path = [0]
                for _ in range(4):
                    path.append(g[path[-1]])
                check(len(set(path)) == 5, "five-cycle split")
                split[int(not even(path))] += w
        p = permanent(a)
        det = parts[0]-parts[1]
        check(p == sum(parts) and p >= det >= 0, "sign sums")
        # 6 times the normalized split traces are q plus or minus r sqrt(5).
        q = 6*5**5-2*dbl+sum(split)
        r = split[0]-split[1]
        check(r != 0 and 0 <= q <= 6*p and 5*r*r <= min(q, 6*p-q)**2,
              "individual split estimates")
        check(0 <= standard[0]+standard[1] <= 4*p and
              0 <= standard[0]-standard[1] <= 4*p, "standard and transpose")
        return parts, standard, [q, r, p, det]

    def signs(ranks):
        trivial, standard, split = signed5()
        counts = 0
        for rank in ranks:
            for pair, denom in ((trivial, 1), (standard, 4)):
                m = rank+1
                data = {w: pair[1]**w * pair[0]**(m-w) for w in range(m+1)}
                for t in (0, 1, (1 << (rank//2))-1, (1 << rank)-1):
                    direct = 0
                    for s in range(1 << rank):
                        w = bin(s).count("1")
                        term = data[w+(w & 1)]
                        direct += term * (-1)**bin(s & t).count("1")
                    k = bin(t).count("1")
                    u, v = sum(pair), pair[0]-pair[1]
                    check(2*direct == u**(m-k)*v**k + v**(m-k)*u**k,
                          "annihilator average")
                    check(0 <= direct <= (split[2]*denom)**m, "code bound")
                    counts += 1
        return {"checked": counts, "split_6I": split[:2], "sign_sums": trivial,
                "standard_sums": standard}

    LINEAR = tuple((0,)+p for p in itertools.permutations((1, 2, 3)))

    def xor_conv(x, y):
        return [sum(x[v]*y[t ^ v] for v in range(4)) for t in range(4)]

    def walsh(x, k):
        return sum(c*(-1)**bin(i & k).count("1") for i, c in enumerate(x))

    def affine_costs(a, p, balanced, direct):
        # a is the entrywise modulus of a Gram. The physical permanent p
        # is evaluated separately, before discarding phases.
        n = len(a)
        b = n//4
        check(4*b == n and b > 0 and p > 0, "packet sizes")
        g = [[sum(a[4*i+x][4*j+y]**4 for x in range(4) for y in range(4))
              for j in range(b)] for i in range(b)]
        u = [[[[math.prod(a[4*i+x][4*j+(h[x] ^ v)] for x in range(4))
                for v in range(4)] for j in range(b)] for i in range(b)] for h in LINEAR]
        zsq = [[0]*b for _ in range(b)]
        for i in range(b):
            for j in range(b):
                zsq[i][j] = sum(x*x for mat in u for x in mat[i][j])
                sq = [[a[4*i+x][4*j+y]**2 for y in range(4)] for x in range(4)]
                check(zsq[i][j] == permanent(sq), "all 24 affine maps")
                check(32*zsq[i][j] <= 3*g[i][j]**2, "four-row permanent bound")
                check(all(4*sum(mat[i][j]) <= g[i][j] for mat in u), "regular row bound")
        table = []
        for mat in u:
            coeff = [permanent([[walsh(row[j], k) for j in range(b)] for row in mat])
                     for k in range(4)]
            check(all(walsh(coeff, v) % 4 == 0 for v in range(4)), "Walsh integral")
            costs = [walsh(coeff, v)//4 for v in range(4)]
            check(min(costs) >= 0 and sum(costs) <= p, "linear map slice")
            if direct:
                # Independent convolution in the group algebra over used columns.
                row = {0: [1, 0, 0, 0]}
                for arrows in mat:
                    new = {}
                    for mask, c in row.items():
                        for j, ar in enumerate(arrows):
                            if mask & (1 << j):
                                continue
                            nxt = mask | (1 << j)
                            inc = xor_conv(c, ar)
                            old = new.setdefault(nxt, [0]*4)
                            for k in range(4):
                                old[k] += inc[k]
                    row = new
                check(row[(1 << b)-1] == costs, "direct convolution vs Walsh")
            table.append(costs)
        energy = sum(x*x for row in table for x in row)
        check(energy <= p*p, "affine square")
        if balanced:
            s = sum(x**4 for x in a[0])
            check(all(sum(x**4 for x in row) == s for row in a), "fourth row sums")
            scale = 4*s
            check(all(sum(row) == scale for row in g), "balanced block rows")
            check(p >= s**b, "capacity")
            pg = permanent(g)
            loss = b*scale-sum(g[i][i] for i in range(b))
            check(pg*(2*b)**b <= (2*b*scale-loss)**b, "entropy exponent")
            check(2*energy*16**b <= 3*pg*pg, "Young bound")
            for i in range(b):
                d = scale-g[i][i]
                sub = permanent([row[:i]+row[i+1:] for k, row in enumerate(g) if k != i])
                check(sub <= math.prod(scale-g[k][i] for k in range(b) if k != i),
                      "survival of fixed column")
                check(pg-g[i][i]*sub <= d*d*scale**(b-2) if b >= 2 else pg == g[i][i],
                      "incoming and outgoing cost")
                if energy > s**(2*b):
                    check(2*loss < scale and zsq[i][i]*s**(2*b) >= energy*s*s,
                          "superunit forces all diagonal bounds")
        return table, p

    def complex_fixture(b, seed):
        # z=(1, i^k), root z tensor z.  Three orthogonal coordinates
        # (1, sqrt(2)*i^k, i^(2k)) give an exact physical norm.
        indices = [i % 4 for i in range(4*b)]
        for t in range(len(indices)-1, 0, -1):
            seed = (1664525*seed+1013904223) % (1 << 32)
            j = seed % (t+1)
            indices[t], indices[j] = indices[j], indices[t]
        a = [[(4, 2, 0, 2)[(x-y) % 4] for y in indices] for x in indices]
        # Formal powers of i encoded by an integer pair.
        def rotate(x, k):
            r, s = x
            return ((r, s), (-s, r), (-r, -s), (s, -r))[k % 4]

        poly = {(0, 0): (1, 0)}
        for j in indices:
            nxt = {}
            for (u, v), val in poly.items():
                for d, e, power in ((0, 0, 0), (1, 0, j), (0, 1, 2*j)):
                    key = (u+d, v+e)
                    x, y = rotate(val, power)
                    r, s = nxt.get(key, (0, 0))
                    nxt[key] = (r+x, s+y)
            poly = nxt
        fac = math.factorial
        p = sum((x*x+y*y)*2**u*fac(u)*fac(v)*fac(4*b-u-v)
                for (u, v), (x, y) in poly.items())
        return a, p

    def fixtures(b, kind, seed):
        n = 4*b
        if kind == 0:
            return complex_fixture(b, seed)
        if kind == 1:
            return [[int(i//4 == j//4) for j in range(n)] for i in range(n)], 24**b
        if kind == 2:
            c = 3+seed % 17
            return [[1+c*int(i == j) for j in range(n)] for i in range(n)], diagonal_ones(n, c)
        if kind == 3:
            return [[int(i == j) for j in range(n)] for i in range(n)], 1
        # Real signed plane vectors. No assumption of prebalanced rows.
        roots = [(1+(i+seed) % 3, (i*i+2*seed*i+7) % 11-5) for i in range(n)]
        a = [[abs(x*u+y*v) for u, v in roots] for x, y in roots]
        coeff = [1]
        for x, y in roots:
            prev = coeff
            coeff = [x*t+y*s for t, s in zip(prev+[0], [0]+prev)]
        p = sum(x*x*math.factorial(j)*math.factorial(n-j) for j, x in enumerate(coeff))
        return a, p

    def relations(tables, sizes):
        # Affine relation with an h-dependent offset and different coordinates.
        done = 0
        for m in sizes:
            for shift in range(4):
                cost = 0
                prod_p = math.prod(tables[j % len(tables)][1] for j in range(m))
                for i, h in enumerate(LINEAR):
                    values = [1, 0, 0, 0]
                    for j in range(m):
                        chart = LINEAR[(j+shift) % 6]
                        h_j = mul(mul(inv(chart), h), chart)
                        raw = tables[j % len(tables)][0][LINEAR.index(h_j)]
                        values = xor_conv(values, [raw[inv(chart)[x]] for x in range(4)])
                    cost += values[h[shift] ^ shift]
                check(0 < cost <= prod_p, "translation relation")
                done += 1
        return done

    def packet_tests(level):
        sizes = ([1, 2, 5], [1, 2, 3, 5, 6], [1, 2, 3, 4, 5, 6, 7, 8])[level]
        rounds = (1, 2, 5)[level]
        digest = hashlib.sha256()
        totals = []
        count = 0
        for b in sizes:
            for kind in range(5):
                for rep in range(rounds if kind in (0, 2, 4) else 1):
                    a, p = fixtures(b, kind, 19*b+rep)
                    data = affine_costs(a, p, kind != 4, True)
                    digest.update(repr(data).encode())
                    count += 1
                    if b in (2, 5) and rep == 0:
                        totals.append(data)
        return [count, relations(totals, [2, 3, 4, 6, 9]), digest.hexdigest()]

    def visible_models():
        # Nonregular action on b two-point cells, plus an invariant five-set.
        # A common flip of the pairs is tied to the reflection on the five-set.
        # The pointwise kernel on the pairs is C5, properly inside D10.
        rows = []
        for name, top in (
                ("D22", [tuple((s*x+t) % 11 for x in range(11))
                         for t in range(11) for s in (1, -1)]),
                ("A4", [g for g in itertools.permutations(range(4)) if even(g)]),
                ("S4", list(itertools.permutations(range(4))))):
            b = len(top[0])
            check(len({p[0] for p in top}) == b and len(top) > b, "nonregular top")
            check(all(mul(p, q) in top for p in top for q in top), "visible group")
            hidden = set()
            fixed = set()
            rhs = lhs = trace = 0
            a = [[3*int(x == y)+1 for y in range(5)] for x in range(5)]
            for p, flip, t in itertools.product(top, range(2), range(5)):
                q = tuple(2*p[x//2]+((x % 2) ^ flip) for x in range(2*b))
                r = tuple((t+(-1)**flip*x) % 5 for x in range(5))
                # Complement of constants in the five-point permutation module.
                chi = sum(i == j for i, j in enumerate(r))-1
                w = chi*math.prod(a[x][r[x]] for x in range(5))
                trace += w*3**sum(i == j for i, j in enumerate(q))
                if p == identity(b):
                    hidden.add((q, r))
                    lhs += w*math.prod(int(i == j) for i, j in enumerate(q))
                if q == identity(2*b):
                    fixed.add((q, r))
                    rhs += w
            check(fixed < hidden and (len(fixed), len(hidden)) == (5, 10), "two kernels")
            check(lhs == rhs == 4*(4**5-1), "identity Gram restriction")
            check(0 < trace <= 4*diagonal_ones(2*b, 2)*permanent(a), "visible trace")
            rows.append([name, b, len(top)//b, len(hidden), len(fixed), lhs])
        # Both a pointwise and a setwise constraint inside the same S6.
        # A fixed slot has unit Gram, followed by independent 2- and 3-sets.
        colors = (0, 1, 1, 2, 2, 2)
        gram = [[int(x == y)*(1+(x+1)*int(i == j and i != 0))
                 for j, y in enumerate(colors)] for i, x in enumerate(colors)]
        all_sum = sub_sum = count = 0
        for p in itertools.permutations(range(6)):
            chi = sum(i == j for i, j in enumerate(p))-1
            w = math.prod(gram[i][p[i]] for i in range(6))
            all_sum += w*chi
            if p[0] == 0 and set(p[1:3]) == {1, 2}:
                count += 1
                sub_sum += chi*math.prod(1+(colors[i]+1)*int(i == p[i]) for i in range(1, 6))
            else:
                check(w == 0, "orthogonal cut")
        check(count == 12 and sub_sum == all_sum, "record kernel via orthogonality")
        check(0 < all_sum <= 5*permanent(gram), "record trace")
        return [rows, count, all_sum]

    def invisible_models():
        out = []
        for title, r, law, actions in (
                ("C3^2", 9, "ternary", [identity(9)]),
                ("C4^2", 16, "quaternary", [identity(16)]),
                ("C2^6", 64, "binary", [identity(64)]),
                ("D22", 11, "cyclic", [identity(11), tuple((-i) % 11 for i in range(11))]),
                ("A4", 4, "binary", [h for h in LINEAR if even(h)]),
                ("S4", 4, "binary", LINEAR)):

            def plus(x, y):
                if law == "binary":
                    return x ^ y
                if law == "cyclic":
                    return (x+y) % r
                d = 3 if law == "ternary" else 4
                return d*((x//d+y//d) % d)+(x % d+y % d) % d

            def conv(x, y):
                z = [0]*r
                for i, a in enumerate(x):
                    for j, b in enumerate(y):
                        z[plus(i, j)] += a*b
                return z

            check(all(h[plus(i, j)] == plus(h[i], h[j]) for h in actions
                      for i in range(r) for j in range(r)), "linear action")
            check(all(mul(g, h) in actions for g in actions for h in actions), "linear closure")
            check(len({tuple(plus(h[x], t) for x in range(r))
                       for h in actions for t in range(r)}) == len(actions)*r, "quotient order")
            gram_sums = []
            budgets = []
            for b, c in ((5, 2), (6, 3)):
                counts = Counter(sum(i == j for i, j in enumerate(p))
                                 for p in itertools.permutations(range(b)) if even(p))
                check(sum(counts.values()) == math.factorial(b)//2, "alternating top")
                # Every nonidentity top has a moved cell, whose translation is free.
                flat = []
                for h in actions:
                    weights = [(1+c)**sum(plus(h[x], v) == x for x in range(r))
                               for v in range(r)]
                    cur = [1]+[0]*(r-1)
                    for _ in range(b):
                        cur = conv(cur, weights)
                    residual = sum(m*r**(b-k-1)*sum(weights)**k
                                   for k, m in counts.items() if k < b)
                    row = [v+residual for v in cur]
                    check(sum(row) == sum(m*r**(b-k)*sum(weights)**k for k, m in counts.items()),
                          "total translation accounting")
                    flat.extend(row)
                p = diagonal_ones(b*r, c)
                check(sum(v*v for v in flat) <= p*p, "invisible self-pair")
                if r == 4:
                    exact = affine_costs_for_even_top(b, c, actions)
                    check(exact == flat, "independent affine top sum")
                gram_sums.append(flat)
                budgets.append(p)
            product = [x*y for x, y in zip(*gram_sums)]
            trace = sum(product)
            # Inflation of the nonconstant summand of the natural affine action.
            signed = sum(v*(sum(plus(actions[j//r][x], j % r) == x for x in range(r))-1)
                         for j, v in enumerate(product))
            check(0 <= signed <= (r-1)*trace and trace <= math.prod(budgets),
                  "unequal invisible fiber")
            out.append([title, r*len(actions), str(trace % 1000000007), str(signed % 1000000007)])
        return out

    def affine_costs_for_even_top(b, c, actions):
        answer = []
        for h in actions:
            costs = [0]*4
            for pi in itertools.permutations(range(b)):
                if not even(pi):
                    continue
                row = [1, 0, 0, 0]
                for i, j in enumerate(pi):
                    weights = [math.prod(1+c*int(i == j and (h[x] ^ v) == x)
                                         for x in range(4)) for v in range(4)]
                    row = xor_conv(row, weights)
                costs = [x+y for x, y in zip(costs, row)]
            answer.extend(costs)
        return answer

    def obstructions():
        # Arithmetic of the supplied abstract data only.
        b = (0, 3, -3, 3, 3, 3, -3, -3, -3, 3, -3)
        corr = [sum(x*b[(j+t) % 11] for j, x in enumerate(b)) for t in range(11)]
        check(corr == [90]+[-9]*10 and sum(b) == 0 and 99 < 100, "D22 correlation")
        words = []
        for j in range(3):
            for y in (0, 1):
                words.append((1 << j, (1 << j)-1 + (y << j)))
        words.append((0, 7))
        for (a, z), (b1, w) in itertools.combinations(words, 2):
            check((bin(a & w).count("1")+bin(b1 & z).count("1")) % 2 == 1,
                  "binary anticommutation")
        check(8*8 > 9*len(words), "binary positivity")
        for a, k in itertools.product(range(4), repeat=2):
            if not (a % 2 or k % 2):
                continue
            for x, t in itertools.product(range(2), repeat=2):
                y, u = (x+a) % 2, (t+k) % 2
                r = 2*k*x+4*u*((x+a)//2)
                s = 2*k*y+4*t*((y+a)//2)
                check(((r-s)//2-(x ^ t)+(y ^ u)) % 2 == 1, "quaternary phase")
        ratios = [Fraction(4, 3), Fraction(64, 49), Fraction(64+9*len(words), 121),
                  Fraction(100+corr[0], 169)]
        check(min(ratios) > 1, "abstract witnesses")
        return [str(x) for x in ratios]

    def verify_relation(chart, proposed):
        # Kernels of a coupled sum must be invariant under the prescribed action.
        for h in LINEAR:
            action = mul(mul(inv(chart), h), chart)
            check(mul(h, proposed) == mul(proposed, action), "linear transport")

    def verify_offset(table):
        for h in LINEAR:
            for k in LINEAR:
                check(table[mul(h, k)] == (table[h] ^ h[table[k]]), "affine offset")

    def negative_controls():
        rejected = []

        def reject(name, reason, test, *args):
            try:
                test(*args)
            except Rejected as error:
                check(str(error) == reason, "unintended rejection "+name)
                rejected.append(name)
            else:
                raise Rejected("accepted mutation "+name)

        for i, a in enumerate(LINEAR):
            verify_relation(a, a)
            for j, b in enumerate(LINEAR):
                if i != j:
                    reject("bad_chart_%d_%d" % (i, j), "linear transport", verify_relation, a, b)
        for v in range(4):
            good = {h: v ^ h[v] for h in LINEAR}
            verify_offset(good)
            for i, h in enumerate(LINEAR[1:], 1):
                bad = dict(good)
                bad[h] ^= 1+(i % 3)
                reject("broken_offset_%d_%d" % (v, i), "affine offset", verify_offset, bad)

        def entropy(g):
            b = len(g)
            scale = sum(g[0])
            numer = b*scale+sum(g[i][i] for i in range(b))
            check(permanent(g)*(2*b)**b <= numer**b, "collision entropy")

        for b in range(2, 11):
            entropy([[1]*b for _ in range(b)])
            reject("omit_psd_%02d" % b, "collision entropy", entropy,
                   [[int(j == (i+1) % b) for j in range(b)] for i in range(b)])

        def code_check(m, frequency, value):
            e, o = signed5()[0]
            count = 0
            for s in range(1 << (m-1)):
                w = bin(s).count("1")
                w += w % 2
                count += (-1)**bin(frequency & s).count("1") * e**(m-w) * o**w
            check(count == value, "code frequency")

        e, o = signed5()[0]
        for m in range(3, 11):
            naive = (e+o)**(m-1)*(e-o)
            other = (e-o)**(m-1)*(e+o)
            code_check(m, 1, (naive+other)//2)
            reject("one_extension_%02d" % m, "code frequency", code_check, m, 1, naive)

        def split_equal():
            check(signed5()[2][1] == 0, "different split values")

        reject("equal_split_claim", "different split values", split_equal)

        def energy_claim(ratio):
            check(ratio <= 1, "abstract square")

        for name, ratio in zip(("C3x3", "C4x4", "C2six", "D22"), obstructions()):
            reject("abstract_"+name, "abstract square", energy_claim, Fraction(ratio))

        def wrong_bound(matrix, bound):
            check(permanent(matrix) <= bound, "unit row constant")

        reject("unit_cll_in_four", "unit row constant", wrong_bound, [[1]*4 for _ in range(4)], 16)

        # Corrupt a Walsh frequency in an actual nonuniform packet computation.
        for kind in (0, 2, 4):
            a, p = fixtures(3, kind, 6)
            table, _ = affine_costs(a, p, kind != 4, True)
            for h, vals in enumerate(table):
                coeffs = [walsh(vals, i) for i in range(4)]
                coeffs[1+(h % 3)] += 4

                def reconstruction(c, row):
                    check(all(walsh(c, j) == 4*row[j] for j in range(4)), "Walsh recovery")

                reject("wrong_total_%d_%d" % (kind, h), "Walsh recovery",
                       reconstruction, coeffs, vals)
        check(len(rejected) == len(set(rejected)) and len(rejected) >= 50, "control coverage")
        return rejected

    info = {}
    info['primitive'] = exceptions()
    info['cocycle_dimensions'] = action_checks(10)
    info['modules'] = finite_modules()
    info['signs'] = signs([6, 8, 10])
    info['packet_checks'] = packet_tests(1)
    info['visible_quotients'] = visible_models()
    info['invisible_quotients'] = invisible_models()
    info['abstract_only'] = obstructions()
    neg = negative_controls()
    return info, neg


def run_wave2_f3():
    it = itertools
    class Rejection(ValueError):
        """A failed certificate condition."""

    def need(ok, reason):
        if not ok:
            raise Rejection(reason)

    S = 10**12

    L2 = 693147180559

    def up(x, y):
        return -(-x//y)

    def sqrtup(t):
        return math.isqrt(t*S)+1

    def basic_log(x, y):
        # 1 <= x/y <= 2
        a=(x-y)*S//(x+y)
        b=a*a//S
        p=a
        v=0
        for k in range(1,28,2):
            v+=p//k
            p=p*b//S
        return 2*v

    def loglo(x,y=S):
        need(x>0 and y>0,'nonpositive logarithm')
        k=x.bit_length()-y.bit_length()
        if (x<<max(0,-k)) < (y<<max(0,k)):
            k-=1
        return k*(L2+(k<0))+basic_log(x<<max(0,-k),y<<max(0,k))

    def loghi(x,y=S):
        return -loglo(y,x)

    def expup(x):
        if x < -30*S:
            return 1
        k=x//L2
        t=x-k*(L2+(k<0))
        need(0<=t<=7*S//10,'exponential range')
        a=S
        for v in range(15,0,-1):
            a=S+up(a*t,v*S)
        return up((a+1)<<max(k,0),1<<max(-k,0))

    def log_tests():
        # Exact rational series bounds for log(2) and the exponential remainders.
        from fractions import Fraction as F
        value=sum(F(2,j*3**j) for j in range(1,40,2))
        need(L2<=S*value and S*(value+F(3,3**41))<L2+1,'log two')
        need(2*S*7**16 < 10**16*math.factorial(16),'exp remainder')
        need(30*S>40*(L2+1) and 2**40>S,'small exp')
        for j in range(1,401):
            x=(j**4*12345678901)//111
            lo,hi=loglo(x),loghi(x)
            need(lo<=hi and hi-lo<400,'log width')
            need(expup(hi)>=x,'exp cover')
        harm=sum(up(S,j) for j in range(1,1001))
        gamma=harm-loglo(1000,1)
        need(2*L2-2*gamma-up(S,36)>S//5,'pair constant')
        need(S+gamma<loglo(5,1),'rank base')
        need(200**2*3**50<4**50,'small infinite-range cutoff')
        need(2*loghi(50,1)+loghi(4,1)<10*S,'infinite range')
        need(2*((S+loghi(50,1))//50+1-S)+loghi(5,1)<0,'factorial tail')

    def hbound(j):
        # tau = j+3/2
        tau=(2*j+3)*S//2
        if j==1:
            return tau
        a,b=S,32*S
        need(loglo(tau)>=S,'tau too small')
        for _ in range(21):
            m=(a+b)//2
            if loglo(tau*m,S*S)>=m:
                a=m
            else:
                b=m
        return min(tau,a+S+S*S//a)

    def stars(n,N):
        # Lower logarithms.  The second field in the pair case is the
        # endpoint x=1 correction on the center.
        f=math.factorial(n)**2
        c=loghi(f,n**n)
        H=sum(up(S,i) for i in range(1,n))
        # cumulative lower log of the rising factorial
        acc=sum(loglo(i,1) for i in range(n,2*n))
        result=[]
        for j in range(1,N+1):
            s=j+1
            acc+=sum(loglo(i,1) for i in range(n*s,n*(s+1)))
            L=acc-n*s*H
            if n==2:
                m=2*j+3
                E=loglo((2*m-1)**3,2*m**4)
                result.append((L,E))
            else:
                tau=(2*j+3)*S//2
                a=L-j*c+n*(hbound(j)+j*loglo(tau)-(s+1)*loghi(s+1,1)+s*S-tau)
                b=L+loglo(1+2*n,1)-n*loghi(3,1)
                result.append((a,b))
        return result

    def rows(bounds):
        # upper concave hull of the prefix logs
        stack=[]
        prev=0
        for y in bounds:
            a,b=y-prev,1
            prev=y
            while stack and a*stack[-1][1]>b*stack[-1][0]:
                c,d=stack.pop()
                a+=c
                b+=d
            stack.append((a,b))
        r=e=0
        for a,b in stack:
            v=expup(up(a,b))
            r+=v*b
            e+=v*v*b
        return r,up(e,S)

    def quad_ok(a,b,c,z):
        # quadratic a*u^2+b*u+c on [0,z/S]
        return c>=0 and a*z*z+b*z*S+c*S*S>=0 and (
            b>=0 or 2*a*z+b*S<=0 or 4*a*c>=b*b)

    def discount(p,z,e):
        delta=up(max(0,p-2*S)*e,2*p)
        if delta>=S//2:
            return S//2
        # Compare the two endpoints after the diagonal correction.
        lo,hi=0,S//2
        for _ in range(19):
            g=(lo+hi)//2
            a=(S+g)*S
            good=True
            for w in (0,p-S+delta):
                b=(2*g+S)*w-S*S
                c=g*(S+2*w-2*delta)-S*w
                good=good and quad_ok(a,b,c,z)
            if good:
                hi=g
            else:
                lo=g
        return hi

    def price(r,e,g):
        return S+up(g*r*r+(S-g)*e*S,S*S)

    def residual(r,e,g,x):
        return price(r-x,e-x*x//S,g)

    def pairbound(r,e,z,lo):
        # Every deletion submatrix, full price and price after losing the edge
        a=price(r,e,S//2)
        b=residual(r,e,S//2,lo)
        v=up((b+z)**2,S)-2*z
        return min(up(a*b,S),v)

    def general_step(n,z,r,e,N):
        data=stars(n,N)
        p=price(r,e,S//2)
        lp=loghi(p)
        lz=loghi(z)
        bounds=[]
        for j,(a,b) in enumerate(data,1):
            # Any trial t splits the possible geometric means at t.
            def image(t):
                Q=max(S,p-r*t//S)
                h=lp+j*loghi(Q)
                return min(j*lz,up(h-2*a,2),up(h-2*b,2*n))
            ub=image(0)
            if j<=22 and ub<j*lz:
                te=min(z,expup(up(ub,j)))
                v=expup(up(image(te),j))
                ub=min(ub,max(image(v),j*loghi(v)))
            elif j<=22:
                ub=min(ub,max(image(z*9//10),j*loghi(z*9//10)))
            bounds.append(ub)
        rr,ee=rows(bounds)
        F=math.factorial(n)**2
        tail=up(sqrtup(p)*F*5**n,n**n*(n-1)*N**(n-1))
        return min(r,rr+tail), min(e,ee+up(tail*z,S),up((rr+tail)*z,S))

    def binary_step(z,r,e,g,N):
        data=stars(2,N)
        p=price(r,e,g)
        lp=loghi(p)
        lz=loghi(z)
        half=math.isqrt(S*S//2)
        bounds=[]
        for j,(a,F) in enumerate(data,1):
            # log upper bound on the product of the first j edges
            if j==N:
                bounds.append(up((j+1)*lp,2)-a)
                break
            m=2*j+3
            def image(t):
                q=max(S,residual(r,e,g,t))
                d=p
                if g==S//2 and r>=2*S and residual(r,e,g,t)>=S:
                    # smooth upper prices q(t)=p-rt on the feasible range
                    q=p-r*t//S
                    d=min(d,q+2*t-(2*S*t-t*t)//q)
                h=loghi(d)+j*loghi(q)-2*a
                cap=min(j*lz,up(h,2))
                v0=max(1,up(m*expup(up(h,4*j))-half,m-1))
                v1=max(1,up(m*expup(up(h-2*F,4*j))-half,m-1))
                return min(cap,j*loghi(max(v0*v0,up(v1*v1,2)),S*S))
            ub=image(0)
            if j<=36:
                low=1
                high=min(z,expup(up(ub,j)))
                for _ in range(12 if j<=6 else 4):
                    t=(high+low)//2
                    cut=image(t)
                    if cut>j*loghi(t):
                        low=t
                        ub=min(cut,ub)
                    else:
                        high=t
                        ub=min(ub,j*loghi(t))
            bounds.append(ub)
        rr,ee=rows(bounds)
        tail=up(2*sqrtup(p),N)
        return min(r,rr+tail), min(e,ee+up(tail*2*sqrtup(p),S*N*N),up((rr+tail)*z,S))

    def try_box(n,l,z,N):
        r=e=(110 if n==2 else 10**4)*S
        g=S//2
        jval=0 if n==2 else S*S//expup(-n*S//5)
        target=max(S+n*l,jval*l//S)
        for itn in range(80):
            p=price(r,e,g)
            if n==2:
                nr,ne=binary_step(z,r,e,g,N)
            else:
                nr,ne=general_step(n,z,r,e,N)
            r,e=nr,ne
            if r<l or e*S<l*l:
                return itn+1
            if n==2 and z<=72*S//100:
                g=discount(price(r,e,g),z,e)
            a=price(r,e,g)
            b=residual(r,e,g,l)
            val=min(pairbound(r,e,z,l),up(a*b,S))
            if val*S<=target**2:
                return itn+1
            if p<=a+10:
                return -itn-1
        return -80

    def check_cover(n,m,boxes):
        need(2<=n<50 and m==(20000 if n==3 else 10000),'degree or cutoff')
        x=S//m
        for l,z,k in boxes:
            need(x==l and l<z<=S and 1<=k<=80,'invalid interval cover')
            x=z
        need(x==S,'incomplete interval cover')

    def verify_degree(n,extra=False):
        m=20000 if n==3 else 10000
        if n>=3:
            need((5*n)**(2*n)*math.factorial(n)**4*(n+m)
                 <= n**(3*n)*(n-1)**(2*n)*m**(n-1),'small cap')
        N={2:136,3:140}.get(n,80)
        # Some cuts avoid retrying larger intervals. Success is tested afresh.
        if n==2:
            cuts=[S//m]+[S//2**i for i in range(9,0,-1)]+[
                S*i//32 for i in range(20,33)]
        else:
            cuts=[S//m,S//1000,S//100,S//10,S//4,S//2,S]
        if extra:
            cuts=sorted(set(cuts+[S//137,3*S//23,7*S//13,99*S//100]))
        todo=list(zip(cuts,cuts[1:]))[::-1]
        boxes=[]
        while todo:
            l,z=todo.pop()
            k=try_box(n,l,z,N)
            if k>0:
                boxes.append((l,z,k))
            else:
                need(z-l>10**5,'unproved interval '+str((n,l,z)))
                mid=(l+z)//2
                todo.extend([(mid,z),(l,mid)])
        check_cover(n,m,boxes)
        return boxes

    def compose(g,h):
        return tuple(g[t] for t in h)

    def inverse(g):
        return tuple(g.index(i) for i in range(len(g)))

    def generated(gs):
        e=tuple(range(len(gs[0])))
        found={e}
        todo=[e]
        while todo:
            x=todo.pop()
            for g in gs:
                y=compose(x,g)
                if y not in found:
                    found.add(y)
                    todo.append(y)
        return found

    def normal_orders(gs,order):
        G=generated(gs)
        need(len(G)==order,'wrong generated order')
        E=tuple(range(len(gs[0])))
        def orbit(x):
            return {compose(compose(g,x),inverse(g)) for g in G}
        # Normal closure by adding conjugates outside the current subgroup.
        rem=G-{E}
        closures={frozenset((E,))}
        classes=1
        while rem:
            cls=orbit(min(rem))
            classes+=1
            rem.difference_update(cls)
            basis=[]
            C={E}
            for x in sorted(cls):
                if x not in C:
                    basis.append(x)
                    C=generated(basis)
                    if len(C)==order:
                        break
            closures.add(frozenset(C))
        # In a chain every union of normal closures is another member.
        arr=sorted(closures,key=len)
        need(all(a<b for a,b in zip(arr,arr[1:])),'closures not a chain')
        return classes,[len(h) for h in arr]

    def affine_gens():
        return [tuple(x^1 for x in range(8)),
                tuple((x>>1)+4*(x%2) for x in range(8)),
                tuple(x^((x>>1)&1) for x in range(8))]

    def projective_gens(q):
        if q==5:
            return [(1,2,3,4,0,5),(0,2,4,1,3,5),(5,1,3,2,4,0)]
        def prod(a,b):
            c=0
            for _ in range(3):
                if b&1:c^=a
                a=(a<<1)^(11 if a&4 else 0)
                b>>=1
            return c
        return [tuple([v(x) for x in range(8)]+[8]) for v in (
               lambda x:x^1,lambda x:prod(2,x),lambda x:prod(x,x))]+[
               (8,)+tuple(next(y for y in range(1,8) if prod(x,y)==1)
                          for x in range(1,8))+(0,)]

    def group_checks():
        out=[]
        for gs,order,lattice in [(projective_gens(5),120,[1,60,120]),
                                 (affine_gens(),1344,[1,8,1344]),
                                 (projective_gens(8),1512,[1,504,1512])]:
            c,v=normal_orders(gs,order)
            need(v==lattice,'exceptional lattice')
            out.append((c,v))
        c,v=normal_orders(affine_gens()[1:],168)
        need(v==[1,168],'linear quotient')
        # All generator pairs for the affine fiber act on two parallel planes.
        for g in generated(affine_gens()[1:]):
            for u,v in it.product(range(8),repeat=2):
                h=tuple((g[x%8]^(u if x<8 else v))+(x//8)*8 for x in range(16))
                need(len(set(h))==16 and all(h[x]==((x&8) ^ g[x&7] ^ u ^
                     ((v^u) if x&8 else 0)) for x in range(16)),'affine embedding')
        return out

    def permanent(A):
        dp={0:1}
        for row in A:
            nx={}
            for m,t in dp.items():
                for j,x in enumerate(row):
                    if x and not m&(1<<j):
                        k=m|(1<<j)
                        nx[k]=nx.get(k,0)+x*t
            dp=nx
        return dp.get((1<<len(A))-1,0)

    def plane():
        # Gaussian integers as pairs. No conversion to binary floating point.
        def times(z,w):
            a,b=z;c,d=w
            return a*c-b*d,a*d+b*c
        def gauss(z):
            return z[0],-z[1]
        def add(z,w):
            return z[0]+w[0],z[1]+w[1]
        def alpha(j):
            return ((0,0),(1,0),(0,1),(-1,0),(0,-1))[j]
        characters=[(0,0)]*7
        charrows=[]
        for g in it.permutations(range(5)):
            f=(1,0)
            for i,j in enumerate(g):
                f=times(f,add((2,0),times((3,0),times(gauss(alpha(i)),alpha(j)))))
            m=sum(i==j for i,j in enumerate(g))-1
            q=sum(g[g[i]]==i for i in range(5))-1
            sign=(-1)**sum(x>y for i,x in enumerate(g) for y in g[i+1:])
            d=(m*m+q)//2-1-m
            row=[1,sign,m,m*sign,d,d*sign,(m*m-q)//2]
            charrows.append(row)
            characters=[add(a,times((t,0),f)) for a,t in zip(characters,row)]
        for i,j in it.product(range(7),repeat=2):
            need(sum(r[i]*r[j] for r in charrows)==120*int(i==j),'S5 orthogonality')
        need(9**10<2**10*5**5*6**4,'degree six bound')
        need(characters==[(x,0) for x in (7728,0,16848,0,14976,0,0)],'S5 traces')
        r=0
        for e in range(5):
            i,*v=[j for j in range(5) if j!=e]
            for j in v:
                h,k=[l for l in v if l!=j]
                def sq(x,y):
                    return 6*sum((u-vv)**2 for u,vv in zip(alpha(x),alpha(y)))
                r+=2*sq(i,j)*sq(h,k)
        need(2*r==8064>7728,'S5 operator')
        # Recovery of the two-square matching form by independent matchings.
        def match(indices):
            if not indices:
                yield ()
            else:
                i=indices[0]
                for a,j in enumerate(indices[1:],1):
                    for m in match(indices[1:a]+indices[a+1:]):
                        yield ((i,j),)+m
        coeff=[0]*9
        y=[alpha(i) for i in range(1,5)]
        y+= [times(z,(1,1)) for z in y]
        for pairing in match(list(range(8))):
            poly=[1]
            for i,j in pairing:
                f=[0]*3
                f[2*(i//4)]+=sum(t*t for t in y[i])
                f[2*(j//4)]+=sum(t*t for t in y[j])
                f[i//4+j//4]-=2*sum(a*b for a,b in zip(y[i],y[j]))
                pol=[0]*(len(poly)+2)
                for k,x in enumerate(poly):
                    for l,w in enumerate(f):pol[k+l]+=x*w
                poly=pol
            coeff=[x+y0 for x,y0 in zip(coeff,poly)]
        need(coeff==[24,0,1280,0,8128,0,5120,0,384],'A8 polynomial')
        need(80**2<4*3*568,'A8 quadratic')
        return {'S5':[2*r,7728],'A8':coeff}

    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))

    def gram(X):
        return [[dot(x,y) for y in X] for x in X]

    def packet_checks(count):
        total=0
        for n in range(2,6):
            for t in range(count):
                def root(i):
                    return tuple(((j+1)**2*(i+2)+i*i+5*t*j+7*t*t+3**(j+1))%11-5
                                 for j in range(3))+(1+int(i==t),)
                X=[root(i) for i in range(3*n)]
                P=permanent(gram(X))
                # Trial metric bound W_ij^2 <= min(P_i P_j, F_i * product(loads)).
                Z=[[0]*3 for _ in range(3)]
                B=[X[i*n:(i+1)*n] for i in range(3)]
                Ps=[permanent(gram(U)) for U in B]
                for i,U in enumerate(B):
                    for j,V in enumerate(B):
                        if n==2:
                            Z[i][j]=n**n*permanent([[abs(dot(x,y)) for y in V]
                                                  for x in U])**2
                        else:
                            Z[i][j]=min(n**n*Ps[i]*Ps[j],math.factorial(n)**2*
                                      math.prod(sum(dot(x,y)**2 for x in U) for y in V))
                need(0<permanent(Z)<=P**2*n**(3*n),'packet instance')
                total+=1
        return total

    def minors(V):
        return [[permanent([row[:j]+row[j+1:] for k,row in enumerate(V) if k!=i])
                 for j in range(len(V))] for i in range(len(V))]

    def deletions(count):
        for t in range(count):
            n=4+t%3
            a=11
            V=[[a if i==j else (t*(i+j+2)+2*i*j+3*i+3*j+1)%12
                for j in range(n)] for i in range(n)]
            M=minors(V)
            Z=permanent(V)
            for i,j in it.combinations(range(n),2):
                need(2*a*M[i][j]<=Z,'half cofactor')
                W=[row[2:] for row in V] if (i,j)==(0,1) else [
                    [x for k,x in enumerate(row) if k not in (i,j)] for row in V]
                B=permanent([row for k,row in enumerate(W) if k not in (i,j)])
                r=max(sum(W[k]) for k in (i,j))
                e=max(sum(v*v for v in W[k]) for k in (i,j))
                d=2*a*a+r*r+e
                need(4*a*a*Z<=B*((d+2*a*V[i][j])**2-8*a**3*V[i][j]),
                     'joint deletion')
        return count

    def fiber_checks():
        # S3 x S3 over S3, with extra nontrivial independent S3 kernels.
        # Each projection is S3 x S3 on a 3-by-3 grid.
        G=list(it.permutations(range(3)))
        def sg(g):
            return (-1)**sum(x>y for i,x in enumerate(g) for y in g[i+1:])
        def char(g):
            return sum(i==j for i,j in enumerate(g))-1
        def mono(A,g,k):
            return math.prod(A[3*i+j][3*g[i]+k[j]] for i in range(3) for j in range(3))
        A,B=[gram([((i+1)%5-2,(i*i+c*i)%7-2,1,c-2) for i in range(9)]) for c in (1,3)]
        P,Q=permanent(A),permanent(B)
        for f,h,d in [(char,char,4),(char,sg,2),(sg,sg,1)]:
            total=0
            for g in G:
                left=sum(mono(A,g,k)*f(k) for k in G)
                right=sum(mono(B,g,k)*h(k) for k in G)
                joint=sum(mono(A,g,k)*mono(B,g,k2)*f(k)*h(k2)*char(g)
                          for k in G for k2 in G)
                need(joint==left*right*char(g),'nontrivial kernel factorization')
                total+=joint
            need(0<=total<=2*d*P*Q,'grid trace')
        # A quotient with no homomorphic section: C4 -> C2, times S3.
        def add4(i,j):return (i+j)%4
        need(all(add4(i,i)!=0 for i in (1,3)),'nonsplit square')
        for a,b in it.product(range(4),repeat=2):
            need(add4(a,b)%2==(a+b)%2,'quotient')
        # C4 x S3 on 4 x 3 letters, matching parity and the S3 factor.
        # Character i^(x+y) times the standard character on S3. Both axes
        # act nontrivially. The parity-one lift always has order divisible by 4.
        def mon(D,x,g):
            return math.prod(D[3*i+j][3*((i+x)%4)+g[j]]
                             for i in range(4) for j in range(3))
        def weight(D,x,g):
            prod=1
            for r in range(2):
                for j in range(3):
                    C=[[abs(D[3*i+j][3*h+g[j]]) for h in range((r+x)%2,4,2)]
                       for i in range(r,4,2)]
                    prod*=permanent(C)
            return prod
        M,L=[gram([((i+3*c)%7-2,(i*i+2*c)%11-4,c+i%3,2) for i in range(12)])
             for c in (1,2)]
        p,r=permanent(M),permanent(L)
        v=w=cost=trace=0
        active=0
        for g,x in it.product(G,range(2)):
            a,b=weight(M,x,g),weight(L,x,g)
            c=(mon(M,x,g)-mon(M,x+2,g))*(mon(L,x,g)-mon(L,x+2,g))
            u=sum((-1)**((h+j)//2)*mon(M,h,g)*mon(L,j,g)
                  for h in range(x,4,2) for j in range(x,4,2))
            need(u==(-1)**x*c and abs(u)<=a*b,'nonsplit operator')
            active+=int(u!=0 and x==1)
            trace+=char(g)*u
            cost+=abs(u)
            v+=a*a
            w+=b*b
        need(active>0 and 0<=trace<=2*cost and cost**2<=v*w and
             v<=p*p and w<=r*r,'nonsplit price')
        return {'split':18,'nonsplit':12,'odd_nonzero':active}

    def polygon_traces(n):
        """Projected subset norms at the two extreme values of cos(m theta)."""
        from fractions import Fraction
        from math import comb, factorial
        m=n//2
        d=2*m
        def add(q,key,value):
            q[key]=q.get(key,0)+value
            if q[key]==0:
                del q[key]
        factor=[]
        for k in range(m+1):
            dim=comb(n,k)-(comb(n,k-1) if k else 0)
            need(factorial(n)%dim==0,'subset dimension')
            factor.append(factorial(n)//dim)
        result=[{},{}]
        for j in range(d+1):
            # Subsets involving the optional pole have zero coefficient.
            nums=[(sum(x<m for x in u),sum(x%m for x in u),sum(1<<x for x in u))
                  for u in it.combinations(range(d),j)]
            total={}
            for a,h,i in nums:
                for b,g,l in nums:
                    add(total,(a,b,(i&l).bit_count(),(h-g)%m),1)
            weights=[]
            for k in range(min(j,n-j)+1):
                E=[]
                for l in range(j+1):
                    x=comb(l,k)-sum(comb(j-u,k-u)*comb(n-u-k,j-k)*weights[u][l]
                                    for u in range(k))
                    E.append(Fraction(x,comb(n-2*k,j-k)))
                weights.append(E)
                R={}
                for (a,b,l,u),v in total.items():
                    add(R,(a,b,u),factor[k]*v*E[l])
                for a in range(m+1):
                    for b in range(m+1):
                        coeff=[R.get((a,b,u),0) for u in range(m)]
                        need(coeff[1]==coeff[-1],'imaginary residue')
                        re=coeff[0]-coeff[m//2]
                        need((a-b)%m==0 or re==0,'phase support')
                        need(re==int(re),'nonintegral trace')
                        if not re:
                            continue
                        for t in range(2):
                            p=result[t].setdefault((k,j%m),{})
                            add(p,(a+b,2*j-a-b),int(re)*(-1 if a!=b and t else 1))
        return result

    def bern_check(poly,d):
        # integer-scaled tensor Bernstein coefficients after compactification
        need(all(0<=i<=d and 0<=j<=d for i,j in poly),'polynomial degrees')
        mat=[[poly.get((i,j),0)*math.factorial(i)*math.factorial(j)*
              math.factorial(d-i)*math.factorial(d-j) for j in range(d+1)]
             for i in range(d+1)]
        todo=[(mat,0)]
        leaves=0
        while todo:
            mat,depth=todo.pop()
            if all(min(row)>=0 for row in mat):
                leaves+=1
                continue
            need(depth<24,'unresolved Bernstein box')
            left=[];right=[]
            for row in mat:
                a=[];b=[]
                for k in range(d+1):
                    a.append(row[0]<<(d-k))
                    b.append(row[-1]<<(d-k))
                    row=[s+t for s,t in zip(row,row[1:])]
                left.append(a)
                right.append(b[::-1])
            todo.append((list(zip(*left)),depth+1))
            todo.append((list(zip(*right)),depth+1))
        return leaves

    def family():
        out={}
        for n in (7,8):
            d=n//2*2
            leaves=0;tests=0
            for polynomials in polygon_traces(n):
                P=polynomials[0,0]
                for k in range(n//2+1):
                    for j in range(n//2):
                        vals=[polynomials.get((k,j),{})]
                        if n==8 and (k,j)==(2,2):
                            D={(4,0):10752,(0,4):10752,(2,2):32256}
                            F={(i+4,h+4):v for (i,h),v in D.items()}
                            need((D|F)==vals[0],'middle traces')
                            D[4,4]=F[4,4]=10752
                            vals=[D,F]
                        for v in vals:
                            p={key:2*P.get(key,0)-v.get(key,0) for key in P.keys()|v.keys()}
                            leaves+=bern_check(p,d);tests+=1
            need(tests==(24 if n==7 else 42),'missing polygon test')
            out[n]=(tests,leaves)
        return out

    def negative():
        rejected=[]
        def refuse(name,check,*args):
            try:
                check(*args)
            except Rejection:
                rejected.append(name)
            else:
                raise Rejection('accepted mutation '+name)
        def compare_lattice(ans,actual):
            need(sorted(ans)==actual,'spurious normal subgroup')
        def check_mon(V,i,j,bound):
            need(permanent(V)*bound>=2*V[i][i]*minors(V)[i][j],'cofactor certificate')
        def check_q(g,h,hom):
            need(hom[compose(g,h)]==compose(hom[g],hom[h]),'not a homomorphism')
        def cover_log(x,a,b):
            need(a<=loglo(x)<=loghi(x)<=b,'false logarithm')
        def check_gain(X,Y,claimed):
            cross=[[abs(dot(x,y)) for y in Y] for x in X]
            actual=permanent(gram(X+Y))
            need(actual>=permanent(gram(X))*permanent(gram(Y))
                 +claimed*permanent(cross)**2,'excess pair constant')
        # Each identity matrix plus one isolated transposition block has a
        # sharp half-cofactor. The proposed factors are strictly smaller.
        from fractions import Fraction
        for k in range(1,13):
            V=[[k,k,0],[k,k,0],[0,0,k+1]]
            refuse('minor'+str(k),check_mon,V,0,1,Fraction(k,k+1))
            x=(k+4)*S
            refuse('log'+str(k),cover_log,x,0,loglo(x)-k)
            # The proposed cover loses one of twelve distinct positive intervals.
            cut=k*S//16
            refuse('cover'+str(k),check_cover,2,10000,
                   [(S//10000,cut,2),(cut+1,S,4)])
            # Orthogonal pairs at pi/4 give equality in the exchange bound.
            X=[(1,k),(-k,1)]
            Y=[(1-k,1+k),(1+k,k-1)]
            refuse('pair'+str(k),check_gain,X,Y,Fraction(2*k+1,k))
        G=list(it.permutations(range(3)))
        for x,y in it.combinations(G,2):
            p={g:g for g in G}
            p[x],p[y]=p[y],p[x]
            bad=next(((g,h) for g in G for h in G if
                      p[compose(g,h)]!=compose(p[g],p[h])),None)
            if bad is not None:
                refuse('quotient'+str(x)+str(y),check_q,bad[0],bad[1],p)
        actual=normal_orders(affine_gens(),1344)[1]
        for k in (2,3,4,5,6,7,12,14,16,21,24,28):
            refuse('affine'+str(k),compare_lattice,[1,8,k,1344],actual)
        need(len(set(rejected))==len(rejected)>=50,'negative count')
        return rejected

    log_tests()
    report = {}
    neg = negative()
    report['groups'] = group_checks()
    report['spectral'] = plane()
    report['polygon_families'] = family()
    report['cosets'] = fiber_checks()
    report['deletions'] = deletions(30)
    report['instances'] = packet_checks(4)
    data = {}
    for deg in range(2, 50):
        data[deg] = verify_degree(deg, False)
    report['intervals'] = sum(map(len, data.values()))
    report['iterations'] = sum(k for boxes in data.values() for _, _, k in boxes)
    report['two'] = len(data[2])
    report['cover_sha256'] = hashlib.sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return report, neg


def main():
    audit = ast_audit()
    cat, details = catalogue()
    orders = order_tests(details)
    p, t, o = parity_test(), tower_tests(), orientation_test()
    f, s, c = folding(), small_structure(), s3_cubes()
    ext = layer_checks()
    det = determinant_packets()
    curves = colour_range()
    check(sum(x["distinct_nonscalar_pairs"] for x in curves[8:]) == 885, "new pairs")
    check(sum(x[y]["leaves"] for x in curves[8:] for y in ("point", "other")) == 255,
          "new radius cover")
    mutations(cat, orders, p, t, o, f, curves, s, c)
    two_orbit = run_two_orbit_suite()
    korbit, korbit_neg = run_korbit_suite()
    w2_chollet, w2_f1_neg = run_wave2_f1()
    w2_solvable, w2_f2_neg = run_wave2_f2()
    w2_recip, w2_f3_neg = run_wave2_f3()
    need(len(set(rejected)) == len(rejected) == 100, "two_orbit control count")
    check(len(controls) == 70, "reduction control count")
    check(len(korbit_neg) == 87, "korbit control count")
    f1_names = sorted(label for grp in w2_f1_neg["instances"].values() for label in grp)
    f2_names = sorted(w2_f2_neg)
    f3_names = sorted(w2_f3_neg)
    check(len(f1_names) == 76, ("f1 control count", len(f1_names)))
    check(len(f2_names) == 91, ("f2 control count", len(f2_names)))
    check(len(f3_names) == 75, ("f3 control count", len(f3_names)))
    all_controls = dict(controls)
    for k in sorted(rejected):
        check(k not in all_controls, ("duplicate merged negative", k))
        all_controls[k] = "rejected"
    for k in sorted(korbit_neg):
        check(k not in all_controls, ("duplicate korbit negative", k))
        all_controls[k] = "rejected"
    for prefix, names in (("chollet_", f1_names), ("solvable_", f2_names), ("recip_", f3_names)):
        for k in names:
            key = k if k not in all_controls else (prefix + str(k))
            check(key not in all_controls, ("duplicate wave2 negative", key))
            all_controls[key] = "rejected"
    check(len(all_controls) == 499, ("merged control count", len(all_controls)))
    out = dict(
        ast=audit,
        catalogue=cat,
        orders=orders,
        parity=p,
        tower=t,
        orientations=o,
        folding=f,
        structures=s,
        S3_boxes=c,
        colour=curves,
        layers=ext,
        four_letters=four_letter_checks(),
        determinant=det,
        routes=branch_checks(),
        diagonal=chollet(),
        two_orbit=two_orbit,
        korbit=korbit,
        wave2_chollet=w2_chollet,
        wave2_solvable=w2_solvable,
        wave2_reciprocal=w2_recip,
        negative_controls=all_controls,
        negatives=len(all_controls),
        result="all_finite_checks_passed",
    )
    print(canonical(out))


if __name__ == "__main__":
    main()
