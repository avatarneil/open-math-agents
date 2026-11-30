"""Exact arithmetic certificates for random third-seed capture.

Run with no arguments to verify. Pass --search to reproduce the LP candidate.
"""
from base64 import b85decode
from collections import defaultdict
from struct import iter_unpack
from zlib import decompress
from fractions import Fraction as F
from math import comb, factorial, prod

L, U = F(15, 16), F(17, 16)


def indices(orders, width):
    if not orders:
        yield ()
        return
    for count in range(width // orders[0] + 1):
        for tail in indices(orders[1:], width - orders[0] * count):
            yield (count, *tail)


def coefficients(roots):
    p = [prod(x - r for r in roots) for x in range(len(roots) + 1)]
    return [sum((-1)**(j-i)*comb(j, i)*p[i] for i in range(j+1)) // factorial(j)
            for j in range(len(p))]


LOAD = F(303, 100)
ROOTS = (2, 3, 5, 6, 10, 11)
ORDERS = (4, 5, 6)
SCALE = 10**10


def reference(load):
    return 16200*load-F(17820), (
        6300*load**2 + 232*load**4,
        1500*load**3 + 22*load**5,
        load**6,
    )


def lp():
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, eye, hstack, vstack

    terms = list(indices(ORDERS, 94))
    target = list(indices(ORDERS, 100))
    lookup = {p: i for i, p in enumerate(target)}
    h, (a, o, t) = reference(LOAD)
    delta = [float(x/h) for x in (-a, o, -t)]
    rows, columns, values = [], [], []
    for i, term in enumerate(terms):
        for shift, value in [(term, 1)] + [
            (increment(term, j), d) for j, d in enumerate(delta)
        ]:
            rows.append(lookup[shift])
            columns.append(i)
            values.append(value)
    matrix = coo_matrix((values, (rows, columns)),
                        shape=(len(target), len(terms))).tocsc()
    penalty = np.full(len(target), 1/16)
    penalty[0] = 0
    objective = np.r_[np.full(len(terms), -1-sum(delta)), penalty]
    identity = eye(len(target))
    inequality = vstack((hstack((matrix, -identity)), hstack((-matrix, -identity))))
    eq = coo_matrix((np.ones(len(terms)), (np.zeros(len(terms)), np.arange(len(terms)))),
                    shape=(1, len(objective)))
    result = linprog(objective, A_ub=inequality, b_ub=np.zeros(2*len(target)),
                     A_eq=eq, b_eq=[1], method="highs")
    assert result.success
    values = (F(max(0, round(SCALE*x)), SCALE) for x in result.x[:len(terms)])
    return dict(zip(terms, values))


# Unsigned little-endian 32-bit coefficients in weighted-simplex order,
# divided by SCALE. The compression is solely to keep the witness compact.
CERTIFICATE = (
    'c-qBRd0dWJ8@|r-JnxcT?Wt6wg|U`O*(ziyBq9@~8m1c4WGAvFq%tIwGK44<SrXY(vdfy7ELnyTMzVf<7~h@e'
    '^?4;R^ZoIi-|zjszw?~yZ1;WL*L@%0|KD2tgE{v!fH%U2zQI?{>m3TXeG6DJpx#%`xz>||Q63O40s2tC9sRgE'
    '@WCh55R<~;jW&=>{R?&A7e6q^kaQU)TLFiuA4%tu)`ENBH53sN9h~(AbP02h)xPGE@|zev#RBT_zyiX=*Rq~w'
    'P(Djv?0~H8WCL0xtj75Knb*1TR^1Rvcebpt$^D71_(M0kV%`#9JQKh1^y@xig`la|1|5RP#?&WMVYl&Up~+@r'
    'SUCfFN^E}b8GQHzIeZ(5{q%!&oSB(8=#i~psi6!z?s)&toNBN9pZE{vdhs9k-IaIzQv03m)VTiN+p~8W;OGf7'
    '6hvNCH(4F{y#WHA1u+C^0cWcDQwMfQx;9o63ox|<rjm&}(NF6$SiV~aMC#T@)FdF4d|p9Vp%$Fu-XsLZo1pkQ'
    'tw(@ogsWc@bjF=M^svLtz6{%m2<q%(`z@d2%l+WvhV*$1RyD}EZf6|d;g~1RjAZ|f?`jG*8W%3ip6`a`a)tyI'
    'PX6&YP1rxDHKrs0)0E$Q0w3|^3-r;vv)I?Q*~qQvEI~U>;K`Ig_OCTObc$vmzlA}qcl_EG^$+KbBL~|m4I=%@'
    'Ihoyn08`RRmAf0&fe+1Ps7NFKkjNER+vE%D|LH7;(IyVhngM6YUsd$Y_%phd+=hsrEXTA7z)8AC;b*k;^o#%`'
    '<mls1FnmLI?!<k{?WD*GxU6W2oqHJaXpx<?RwI>oGj=UyuMAz$+K0n2g{Z&pTjNp%|LC|6#!uytsV;sa6G2YD'
    '^G{m~DKWmdEpV8jvgxX<T|)5F9+>6GP^P@xIrl-rUAv~Rm<RNwzRuy+{Grww&}srKJ6Oyv+~p8%pNFuOz|rz1'
    'P;LeGcQr|60{4~klPF+4<zf!eey<r{nClw{tRe1ipx8^KzV#ROa0%dH<H2yEA#i{ePNi>_pTU}XXriE=1PA;8'
    '3ksfa!W-72kMp$J;^<2a6g>u-sR4tzPxWMYJ<5*9EKo#ZQ%12F#EG1H&!rR(AGYOOXRQ7=hai2RIqlU-W&X-N'
    'Gr01NewdfcL%o6c?ftoDr5xgil!PF<KaU8d=n;Le$t6Q*@9mF?l+)#M@q4GS>x8^s&TuthxKDc=wcf@{bBs|z'
    'X=ubOH_mOf4B>>`{2WXn<*@6H^Sg86EAxVCyG(bCU}AofeC7Q7#)Q`e9B6K9>g#<0zqc7fVKnJ3)kw2xFMs;>'
    '&1bNRL@92Qp#DrbI*|@z$V9%#Yv58VjA7PI4IV|nTJmQ*?$fjPSu_O8`x#*&3CJ=!??X=HhHBH_`T$L{9B{o4'
    'kBM|BC&E~%j1M?n$y{F!hDCya5_0BHmHLpK?#wsrF&+)h3Am!XP<2d<PXAd54IB@rLp<IpgJgBqd7<TfZ<HEv'
    '_?-+LW^5;{$hHQz7nojMYb2iGDsnY(j|8KAhhfb3B9A?`!RV^oOa3=}noS~pjf{~5F~5FE(|@CUzq2K2I-P4K'
    '^;_0~HKCw*L%i%_PC1-xwT-^@uLWn5tw4?-!6Zsbp>+7mpUL01Z`r~kUJGus7&Z`*Z0Ot#YGBS9CqeLRjxNqT'
    '@<{_p9^UcpeG6GQoK0@o4{jYK@NGk9qP^^uWBYtFxhmT*yc!_IUv?jA^G$~YVa&iNyvdM&R|e^(+rJ6<W5!|M'
    'G9H69#JK;?c%^XO)D8C28Qkf<#ruQ!ErU&=Ponp>`FWNlNZ}Bg4oYqB?x(Mep)YCaeA1Uk#M?wB@=dd@x@ij#'
    'JB<8DXBt5GfI6_Jt_fJ%hr?Pb66t90W@22|Z0wBzw#KNT3l+i(bpSP9JiBUhwH^eoohB$b&7qv~um@exR%KjI'
    '{upD6x<K%kAj$<8OKZ5i=WDDwH~h*dL@$t`kj`?WIzLuxr1w-_t5-ZOACuv-(}%TsUC0)yS}s6Dt^{eySkmlw'
    'Uns~9Lg*n5>*+4e)~|TmGd4)u3Z$8T&n+#ekM1)c;>8JTBvt#Ieoo3*`I3(5(_uCe5xy0~__M47J7ETc;v&@*'
    '#Cd;O_y}sZ=_-0>#b*h~NC)mv5gN{YYSX(htq_=|jY2aHL+RbOTlm1$>K5srfMp6B_&pHdN*w!+Hu6x8#f_WD'
    'UY;EaleTi~4+fso`pS|L8TWqUw96Jj_nI31`u;<1-kQ``h)r6H{=?)L)=~Us|4bpdvnvV{_6Qh3z`g^ch2S6E'
    ';kl4O%k3?<CCv!OUk_x%*YW5S(FYId&bsu=fT*8!y$6PP5$`COtf%1dB7c1M8DC7b=W(ipYHBKQT*+angw?5m'
    'IU1r16Bjk;`!mcXP6XGm)s~B%_%X8)#=PbsC0ku5j`*pJZ@lmn-kKip(U#-p6sp0<mV=dJr53F?&3!Q#G(#P~'
    'Ql0gXi5xJuKEV4O$wBW?>Sz|EtVi5m2!D3Wz`?~boToT=dH1ET%X1{+pKzGFDVtv%*a~q(qU3XzSQaNoeZ_R_'
    'rP#hihB{5__EhG`+BD(U{p9o6^nRvVXD%7)xUw$zNS}+PsJhD|J{MR@d2B!p{i|-}g-sB0PaE3`IRp?XM$q0r'
    'tBn6p6^GJ8Z81b4LnZB}P!oAy-L9{QV#mja!Pj1a-Sh_UC=ugm@j4ye$Y2|~jMRYVD$?QVI%@7Zq3qm2=nPOt'
    '2>C82v8%+{DG_#kB>00wY>un1U~1D7oDRcJHj&(z(UgHgieX5^Q6nR~6vTDfq4s=mayx@y$B<2l&q7Vi8x}P%'
    'T{~%jbChG_FAQU;0GmyI4^<hL+;+pGEOW5_5_FjgETjT?qjK!x)2A@m;EU&L)v>jdw3m1~hQ9ZU=+Esn%S1-L'
    '7Q8C}H?ncS97CZ=lQQJ*)`V@GSi45F?<ZL=D?rIpIiiR#a@i~4vDGM8xpDX<+>yWGWronkec4(^iW$m9i%AFk'
    'I58L3)cD~ycoY<HsH6h79%)ez;p2DF>|v%@T&abqUOXOCOiPIvr<7v@Cr4q_Urw;hQG>%((pOrXp6)1eN?^fy'
    'aafR{jdELtopRC6M_v!+pE#AHLpwdFRf*Wj-P#g2qq{g^pn(%4GP$9XB)Uj};SK>OB=rTIOeZ)$yvm*g4#(;x'
    '#Nk=QXVT3=sTi-Sb^NqFa$M;u#le{j11bJzlJCyFufrl85q`%UPPtNK9sul!2c4B~@H4%tuxe=t{KK@MA56K3'
    '^k`jmPCqz}b6j*9qwX1?ax{YxUBbO#lu$87&ME`+(11Xu&9_O;=AK7@hZ<s^-x6-kABM1u6wU{_=*(qdB)!?y'
    '+!^`?lAkGVB593<DrfF7K^JQ!8n`os$M`wKO~Pza2I-IsVc53Z1>>p|=o-qf&xCkKWBvVBGXt+|ObRhVStWxl'
    '`Q+i=9A2xN9-A6x42dVba~mZ~^m8=X!B9>7a420;dVMLfe&UhbE}mbs#1dsa^jLfhj}r20W<3V&w!jQpCr7!r'
    '{izl(IsOfn70d8bQ-+IF^F$Me3d?W8G<Y(cI~af;L^+YpG{<l=H#eVWUM(!()qq1vf}Ui{_O2{-q9HPJfbol('
    'N)KNu$L=&KQXggtlVe?Ano`8f_RHZsL=NE?hiOF44HRSwiu((BelWc3f~z~UaQJ%;ZONArHtEdCt_0_Tn_yTY'
    '9;*mf%9;x9VgBsJ(#H5}5QERQUef5P4y^o?0u`}&k_fv=IPP?lOJAptg!cLv9V)}?bcSw2#XC0HaS(0=(a@M>'
    'jv@yE^@$VR^C~zlqaWL4X@?(^>3yAYO_KC7mR$=rMET|oQuV?Tm<_EbT+om(&145yUv_{rR~Lbc1gvxbUK~wi'
    'N227cW0oWIUJ01`v{*QjSIl%;Ss~_aciE0L-B_?9Qj+t$J9P8cGxPOxa49(kryAR1zyvi+Uu?<GJzv5&4^L=y'
    'H<#sDU1h^%92REU$p%?W!>NQ_+^<1BnYW8C(@2knoND#xvJy$>w3S?gDk&63CGs9|S5eV#g3#|)D_*<fNZ$H@'
    'HVW>hsNG%@!^X*a%1*brB0HIy%Y|#*dG~A|Q%NLLY5xKG>Tq)'
)


def increment(term, position):
    return term[:position] + (term[position]+1,) + term[position+1:]


def read_certificate():
    terms = list(indices(ORDERS, 94))
    values = [F(value, SCALE) for value, in iter_unpack("<I", decompress(b85decode(CERTIFICATE)))]
    assert len(terms) == len(values)
    return dict(zip(terms, values))


def verify_capture(multiplier):
    assert coefficients(ROOTS) == [19800, -16200, 6300, -1500, 232, -22, 1]
    assert all(ROOTS[j+1] == ROOTS[j]+1 for j in (0, 2, 4))
    h, (a, o, t) = reference(LOAD)
    assert h > 0
    q = defaultdict(F)
    for term, value in multiplier.items():
        assert value >= 0 and sum(j*k for j, k in zip(ORDERS, term)) <= 94
        q[term] += value
        for j, d in enumerate((-a, o, -t)):
            q[increment(term, j)] += value*d/h

    # Expand into native monomials in Z_2,...,Z_6 and check every width.
    expanded = defaultdict(F)
    a2, o3 = 6300*LOAD**2/a, 1500*LOAD**3/o
    for (i, j, k), value in q.items():
        for p in range(i+1):
            even = comb(i, p)*a2**p*(1-a2)**(i-p)
            for r in range(j+1):
                odd = comb(j, r)*o3**r*(1-o3)**(j-r)
                expanded[p, r, i-p, j-r, k] += value*even*odd
    gap = F(0)
    for term, value in expanded.items():
        assert sum(j*k for j, k in zip(range(2, 7), term)) <= 100
        gap += value * (1 if not any(term) else L if value >= 0 else U)
    assert gap > F(1, 20000)

    # Pointwise envelopes on A, O and T6, in terms of x and P(x).
    def falling(x, order):
        return prod(x-i for i in range(order))

    for x in range(1000):
        p = prod(x-r for r in ROOTS)
        assert 6300*falling(x, 2)+232*falling(x, 4) <= 240000*x+94*p
        assert 1500*falling(x, 3)+22*falling(x, 5) <= 250000*x+142*p
        assert falling(x, 6) <= 31000*x+64*p
    assert 1000 >= 2*max(ROOTS)
    # For x >= 1000, P(x) >= x**6/64.
    assert 94*1000**2 >= 64*(6300+232)
    assert 142*1000 >= 64*(1500+22)
    caps = ((240000*LOAD+94*1980)/a,
            (250000*LOAD+142*1980)/o,
            (31000*LOAD+64*1980)/t)
    bound = 1980/h * sum(value * prod(cap**j for cap, j in zip(caps, term))
                          for term, value in multiplier.items() if value)
    assert gap > F(7, 10**28)*bound > 0
    print(f"{len(expanded)} native mixed-moment coefficients, gap {float(gap):.9g}, "
          f"capture lower bound {float(gap/bound):.9g}")


def root_bracket(x, order):
    lo, hi = F(0), F(2)
    for _ in range(48):
        mid = (lo+hi)/2
        if mid**order <= x:
            lo = mid
        else:
            hi = mid
    return lo, hi


def verify_local_exclusion():
    load = F(1247, 500)
    roots = (1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14)
    assert all(roots[j+1] == roots[j]+1 for j in range(0, 12, 2))
    c = [F(coefficient, prod(roots)) for coefficient in coefficients(roots)]
    cap, variance = F(101, 100), F(1, 10**8)
    missed_bound = c[0]+load*c[1]
    for j in range(2, 13):
        power = 100//j
        if c[j] < 0:
            assert j in (3, 5, 7, 9, 11)
            value = L-comb(power, 2)*cap**(power-2)*variance
            endpoint = root_bracket(value, power)[0]
        else:
            endpoint = root_bracket(U, power)[1]
        missed_bound += c[j]*load**j*endpoint
    assert missed_bound < F(99997, 10**6)
    print(f"Local expected empty-mass upper bound {float(missed_bound):.12f}")


MIXTURE_LOAD = F(499, 200)
WEIGHT = F(3852416337, 10**10)
SHRINK = F(199, 200)
DEVIATIONS = (
    (-97962348, -277560487, -201804590, -229734546, -307818579,
     -238385707, -418861340, -422493716, -456643574, -1028218638, -733881055),
    (59374070, 78787895, 121091525, 65018279, 184114631,
     67494592, 249311049, 121123369, 292997949, 309215345, 406404171),
)


def rational_histogram(deviations):
    load = MIXTURE_LOAD
    exp_lower = sum((-load)**j/factorial(j) for j in range(36))
    poisson_terms = [load**x/factorial(x) for x in range(201)]
    mass = [exp_lower*t for t in poisson_terms]
    for j, value in enumerate(deviations, 2):
        stencil = SHRINK*F(value, SCALE)*load**j/factorial(j)
        for x in range(j+1):
            mass[x] += (-1)**(j-x)*comb(j, x)*stencil
    mass[1] = load-sum(x*mass[x] for x in range(2, len(mass)))
    mass[0] = 1-sum(mass[1:])
    assert sum(mass) == 1 and sum(x*m for x, m in enumerate(mass)) == load
    assert min(mass) > 0 and mass[0] > F(101, 1000)
    partial_sums = [poisson_terms[0]]
    for term in poisson_terms[1:]:
        partial_sums.append(partial_sums[-1]+term)
    ratios = [F(1), F(1)]
    for j in range(2, 101):
        shift = SHRINK*F(deviations[j-2], SCALE) if j <= 12 else F(0)
        ratios.append(exp_lower*partial_sums[200-j]+shift)
    for j in (2, 3, 5, 7, 9, 11, 12, 13, 100):
        direct = sum(mass[x]*comb(x,j)*factorial(j) for x in range(j, 201))
        assert direct == ratios[j]*load**j
    return mass, ratios


def verify_mixture():
    assert 0 < WEIGHT < 1 and MIXTURE_LOAD > F(1247, 500)
    weights = (WEIGHT, 1-WEIGHT)
    histograms = [rational_histogram(state) for state in DEVIATIONS]
    assert histograms[0] != histograms[1]
    scale = 10**12
    low, high = [], []
    for _, ratios in histograms:
        assert ratios[:2] == [1, 1]
        assert all(abs(r-1) <= F(1, scale) for r in ratios[13:])
        low.append([int(scale*r) for r in ratios])
        high.append([-(-scale*r//1) for r in ratios])

    def down(x, y):
        return x*y//scale

    def up(x, y):
        return (x*y+scale-1)//scale

    def extrema(ratios, select, multiply):
        # Entry [j][w] bounds every product of parts 2..j of total weight <= w.
        table = [[scale]*101 for _ in range(2)]
        for j in range(2, 13):
            row = table[-1].copy()
            for w in range(j, 101):
                row[w] = select(row[w], multiply(row[w-j], ratios[j]))
            table.append(row)
        return table

    lo = [extrema(row, min, down) for row in low]
    hi = [extrema(row, max, up) for row in high]
    # Parts 13..100 contribute at most seven factors. Parts zero and one
    # contribute exactly one. Both can be dropped from the recursion.
    lower_tail, upper_tail = (scale-1)**7, (scale+1)**7
    margin = F(1, 10**6)
    den = WEIGHT.denominator
    lower = (L+margin)*den*scale**8
    upper = (U-margin)*den*scale**8
    lower_cutoff = (lower.numerator+lower.denominator-1)//lower.denominator
    upper_cutoff = upper.numerator//upper.denominator
    a, b = WEIGHT.numerator, den-WEIGHT.numerator
    nodes = 0

    def branch(j, w, x, y, xx, yy):
        nonlocal nodes
        nodes += 1
        lower_product = a*down(x, lo[0][j][w])+b*down(y, lo[1][j][w])
        upper_product = a*up(xx, hi[0][j][w])+b*up(yy, hi[1][j][w])
        if (lower_product*lower_tail > lower_cutoff and
                upper_product*upper_tail < upper_cutoff):
            return
        assert j >= 2, (j, w, x, y, xx, yy)
        for remaining in range(w, -1, -j):
            branch(j-1, remaining, x, y, xx, yy)
            x, y = down(x, low[0][j]), down(y, low[1][j])
            xx, yy = up(xx, high[0][j]), up(yy, high[1][j])

    branch(12, 100, scale, scale, scale, scale)
    print("Mixture at", MIXTURE_LOAD, "empty masses",
          [float(m[0]) for m, _ in histograms], "certified branch nodes", nodes)
    for j in (3, 5, 7, 9, 11):
        r = [ratios[j] for _, ratios in histograms]
        print(f"  Z{j} {[round(float(x), 9) for x in r]}, "
              f"variance {float(weights[0]*weights[1]*(r[0]-r[1])**2):.8g}")


if __name__ == "__main__":
    import sys

    verify_mixture()
    verify_capture(lp() if "--search" in sys.argv else read_certificate())
    verify_local_exclusion()
