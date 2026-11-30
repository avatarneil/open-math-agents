#!/usr/bin/env python3
"""Rational certificates for unequal odd counts at tuple width 100."""
import argparse
import json
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, lcm
from pathlib import Path

from HelfgottTwoImageOddWindow import block_selections, connected

CAP = Q(17, 16)
FLOOR = 2*CAP - CAP**2


@cache
def selections(n, q, size):
    return block_selections((n-3*q)//2, q, size)


@cache
def counts(n, q):
    return tuple(sum(c for _, _, c in selections(n, q, s))
                 for s in range(n//2+1))


@cache
def cut_weights(n):
    fractions = tuple(
        min(Q(1), Q(10*s, n)) * Q(
            comb(n-100, s-100) if s > 100 else 1, comb(n, s))
        for s in range(2, n//2 + 1)
    )
    denominator = lcm(*(value.denominator for value in fractions))
    return tuple(int(value * denominator) for value in fractions), denominator


def cut(n, a, b, cap):
    weights, denominator = cut_weights(n)
    numerator = sum(k*x*y for k, x, y in zip(weights, counts(n,a)[2:], counts(n,b)[2:]))
    return 1 - cap * Q(numerator, denominator)


@cache
def local(n, a, b, w, sizes):
    from HelfgottNewFiniteGeneralWindow import _residual
    p, q = (n-3*a)//2, (n-3*b)//2
    assert w+sum(sizes) <= 100
    return sum(c*d*_residual(p-i, a-j, q-k, b-l, sizes)
               for i, j, c in selections(n, a, w)
               for k, l, d in selections(n, b, w)) / Q(comb(n, w))


def component_bound(n, a, b, cap):
    return 1-cap*sum(min(Q(1), Q(10*s, n))*local(n, a, b, 0, (s,))
                     for s in range(2, min(100, n//2)+1))


def residual_limit(a):
    # All-pair shores forbid odd incidence components. A one-triple shore
    # allows at most one, so 101+101 is impossible in that case as well.
    return 203 if a == 0 else 202 if a == 1 else 201


def marked(n, a, b, w, lower, upper, subsets=False, predecessors=False):
    """Take one specified type of component as a witness, using factorial moments."""
    assert w % 2 == 0 and n-w <= residual_limit(a) and w*10<n
    from HelfgottNewFiniteGeneralWindow import _residual
    p, q = (n-3*a)//2, (n-3*b)//2
    j = w//2
    moments = [Q(1)]
    for r in range(1, min(8, 100//w)+1):
        size = n-(r-1)*w
        x, y = p-(r-1)*j, q-(r-1)*j
        moments.append(moments[-1]*Q(comb(x, j)*comb(y, j)*connected(j,0,j,0),
                       r*comb(size,w)*factorial(w)) if min(x,y)>=j else Q(0))
    @cache
    def restricted(sizes, *, above):
        limit = min(len(moments)-1,(100-sum(sizes))//w)
        total = Q(0)
        best = upper*local(n,a,b,0,sizes) if above else Q(0)
        for r in range(1,limit+1):
            factor = upper if bool(r%2) == above else lower
            if moments[r]:
                total += (1 if r%2 else -1)*factor*moments[r]*_residual(
                    p-r*j,a,q-r*j,b,sizes)
            if bool(r%2) == above:
                best = min(best,total) if above else max(best,total)
        return best

    hit = restricted((),above=False)
    if not hit:
        return -Q(1)
    if subsets:
        from HelfgottNewFiniteGeneralWindow import minimal_sets
        threshold = (n+9)//10-w
        choices = [(s,) for s in range(threshold,101)]
        choices.extend(minimal_sets(threshold))
        lower_bound = hit-sum(restricted(sizes,above=True) for sizes in choices)
        if lower_bound <= 0:
            medium = tuple(s for s in range(threshold,31) if s != w)
            lower_bound += sum(restricted(sizes,above=False)
                               for sizes in combinations_with_replacement(medium,2))
            lower_bound -= sum(restricted(sizes,above=True)
                               for sizes in combinations_with_replacement(medium,3))
        if lower_bound <= 0 and predecessors:
            singletons = tuple(s for s in range(threshold,101) if s != w)
            stronger = hit-sum(restricted(sizes,above=True) for sizes in choices)
            for s in singletons:
                usable = tuple(t for t in singletons if t <= min(s,(100-s)//2,36))
                credit = best = Q(0)
                for idx,t in enumerate(usable):
                    credit += restricted((t,s),above=False)
                    credit -= sum(restricted((u,t,s),above=True) for u in usable[:idx+1])
                    best = max(best,credit)
                stronger += best
            for sizes in choices[101-threshold:]:
                credit = best = Q(0)
                usable = tuple(t for t in singletons if t <= min(30,(100-sum(sizes))//2))
                for idx,t in enumerate(usable):
                    credit += restricted((*sizes,t),above=False)
                    credit -= sum(restricted((*sizes,u,t),above=True) for u in usable[:idx+1])
                    best = max(best,credit)
                stronger += best
            lower_bound = max(lower_bound,stronger)
        return lower_bound
    charge = Q(0)
    for s in range(2,101):
        bound = upper*local(n,a,b,0,(s,))-hit if s == w else restricted((s,),above=True)
        charge += min(Q(1),Q(10*s,n-10*w))*bound
    return hit-charge


def closed_witness(n, a, b, lower, upper, corrections=0, use_parity=True):
    """Closed-union witness from BranchWindow220, with different shores."""
    limit = residual_limit(a) if use_parity else 201
    widths = range(max(2,n-limit),(n+9)//10)
    if not widths:
        return Q(-1)
    t = 101-widths.stop
    charge = upper*sum(local(n,a,b,0,(s,)) for s in range(t+1,101))
    result = -charge
    for w in widths:
        result += lower*local(n,a,b,w,())
        for s in range(2,t+1):
            correction = best = Q(0)
            for d in range(2,min(s,corrections,(100-w-s)//2)+1):
                correction -= lower*local(n,a,b,w,(d,s))
                correction += upper*sum(local(n,a,b,w,(u,d,s)) for u in range(2,d+1))
                best = min(best,correction)
            result -= upper*local(n,a,b,w,(s,))+best
    return result


def spectrum_cover(record, exact, pins=None):
    from HelfgottTwoOdd222 import spectrum, tighter_energy
    from HelfgottFractionalProjectors import diagrams, downward, energy_limit, pairings
    budget = tighter_energy if record.get("improve") else energy_limit
    m, extra = record["m"], record["extra"]
    pins = record["pins"] if pins is None else pins
    weights = {tuple(s): Q(w) for s,w in record["weights"]}
    assert len(weights) == len(record["weights"]) and all(w > 0 for w in weights.values())
    assert all(0 < sum(s) <= m and s in diagrams(sum(s),extra) for s in weights)
    profile = tuple(map(Q,record["profiles"]))
    assert 0 < len(profile) <= len(spectrum((m,),extra)) and max(profile) > 0
    eps = CAP-1
    scale = 1 << (20*m)
    old, pin_row = {}, {}
    for k in range(min(m-pins,min(map(sum,weights))),m+1):
        current, next_pin_row = {}, {}
        for shape in diagrams(k,extra):
            value = sum(old.get(s,0)*p.numerator//p.denominator for s,p in downward(shape))
            if not exact:
                if k == m-pins and shape == (k,):
                    next_pin_row[shape] = scale
                else:
                    next_pin_row[shape] = sum(pin_row.get(s,0)*p.numerator//p.denominator
                                              for s,p in downward(shape))
            if shape in weights and not (shape == (k,) and m-k <= pins):
                options = (m,pins,k,shape)
                flips = record.get("paired_flips",0)
                # Both capped energies are at most CAP times the
                # exact-input budget; their geometric mean costs sqrt(CAP).
                energy = budget(*options,Q(0),flips)*(Q(33,32) if exact else CAP)
                value += int(scale*weights[shape]/energy)
            current[shape] = value
        old,pin_row = current,next_pin_row
    ratio = low_charge = Q(0)
    for shape,value in old.items():
        if shape == (m,) or (exact and m-shape[0] <= pins):
            continue
        demand = abs(sum(x*y for x,y in zip(profile,spectrum(shape,extra))))
        if demand and m-shape[0] <= pins:
            assert pin_row[shape] > 0
            low_charge = max(low_charge,eps*scale*demand/pin_row[shape])
            continue
        if demand and not value:
            return Q(-1)
        if demand:
            ratio = max(ratio,scale*demand/value)
    mean = sum(x*y for x,y in zip(profile,spectrum((m,),extra)))
    return Q(2**(m-1)*factorial(m-1),pairings(m))*(
        (1 if exact else FLOOR)*mean-ratio*sum(weights.values())-low_charge)


def archive_margin(record, exact):
    """Transfer a verified archived cover using its rational lower floor."""
    from HelfgottTwoOdd222 import spectrum
    from HelfgottFractionalProjectors import diagrams, downward, pairings

    m,pins,extra = record["m"],record["pins"],record["extra"]
    profile = tuple(map(Q,record["profiles"]))
    scale = 1 << (20*m)
    baseline = Q(2**(m-1)*factorial(m-1),pairings(m))
    mean = sum(x*y for x,y in zip(profile,spectrum((m,),extra)))
    old_margin = Q(record["archive_nano"],10**9)*max(profile)/baseline
    assert 0 < old_margin <= mean
    factor = Q(33,32) if exact else CAP
    low = Q(0)
    if not exact:
        width = m-pins
        old = {(width,):scale}
        for k in range(width+1,m+1):
            old = {
                shape:sum(old.get(s,0)*p.numerator//p.denominator
                          for s,p in downward(shape))
                for shape in diagrams(k,extra) if shape[0]>=width
            }
        for shape, value in old.items():
            if shape != (m,):
                assert value>0
                demand = abs(sum(x*y for x,y in zip(profile,spectrum(shape,extra))))
                low = max(low,(CAP-1)*scale*demand/value)
    return baseline*((1 if exact else FLOOR)*mean-factor*(mean-old_margin)-low)


def records(archive):
    data = json.loads(Path(__file__).with_name(archive).read_text())
    for item in data if isinstance(data,list) else [data]:
        record = item.get("certificate",item)
        record.setdefault("extra",(3 if len(record["profiles"]) == 7 else min(2,len(record["profiles"])-1)))
        record.setdefault("paired_flips",0)
        if "averaged_nano" in item:
            record["archive_nano"] = item["averaged_nano"]
        elif "floor_nano" in record:
            record["archive_nano"] = record["floor_nano"]
        yield record


def compact_record(m, pins, hamilton_weight, seeds):
    return dict(m=m, pins=pins, extra=2,
                profiles=[hamilton_weight,"1","1","1"],
                weights=[(shape+(1,)*ones,charge) for shape,ones,charge in seeds])


def new_records():
    yield compact_record(104,49,"4349/6266",[
        ((55,),0,"3.05872089738071e-06"),
        ((),55,"0.0549757880504587"),
        ((20,),35,"0.00169100478299017"),
        ((21,),34,"0.000115265926303504"),
        ((28,27),0,"0.0642974969430091"),
        ((30,25),0,"0.00393819572877054"),
        ((32,),23,"0.03326391861"),
        ((34,21),0,"0.0330685082316453"),
        ((35,20),0,"0.0370121773280843"),
    ])
    yield compact_record(105,49,"3972/6173",[
        ((56,),0,"1.49141527810915e-08"),
        ((),56,"0.124193955760517"),
        ((21,),35,"0.00286835485205593"),
        ((22,),34,"0.00452078112069851"),
        ((28,28),0,"0.0571439550118904"),
        ((29,27),0,"0.0765675404188133"),
        ((32,),24,"0.025077557935552"),
        ((35,21),0,"0.11658445308384"),
        ((36,20),0,"0.0185601510551528"),
        ((37,19),0,"6.00462961142995e-07"),
        ((38,18),0,"3.47894149580558e-07"),
        ((39,17),0,"1.79725104734136e-08"),
        ((57,),0,"2.09495537343527e-07"),
        ((58,),0,"1.77862564940425e-07"),
        ((59,),0,"6.49847788641201e-07"),
        ((60,),0,"1.63732773039757e-06"),
        ((95,),0,"3.30548648497707e-07"),
    ])

    yield compact_record(103,48,"3463/5352",[
        ((55,),0,"3.81350073041781e-07"),
        ((),55,"0.126362005491765"),
        ((21,),34,"0.0104107571975387"),
        ((28,27),0,"0.134766842004955"),
        ((29,26),0,"7.36343912357632e-05"),
        ((31,),24,"0.0313575860976227"),
        ((34,21),0,"0.0707251825827347"),
        ((35,20),0,"0.0718843421682038"),
        ((36,19),0,"5.27021589059953e-07"),
        ((37,18),0,"4.53642773673281e-07"),
        ((57,),0,"5.81582424017913e-07"),
        ((58,),0,"1.72991159813603e-06"),
        ((93,),0,"3.30023672027216e-07"),
    ])
    yield compact_record(104,48,"1278/1975",[
        ((56,),0,"2.57594461125352e-06"),
        ((),56,"0.245981145271947"),
        ((22,),34,"0.0434016997401521"),
        ((28,28),0,"0.116784174798167"),
        ((29,27),0,"0.141039345917082"),
        ((31,),25,"0.12919074392095"),
        ((34,22),0,"0.148900521205393"),
        ((35,21),0,"0.0250482560504746"),
        ((36,20),0,"0.117439583816151"),
        ((42,14),0,"4.33452335982139e-07"),
        ((54,2),0,"1.88721588270513e-07"),
        ((55,1),0,"8.0711306331717e-09"),
        ((94,),0,"4.47e-07"),
    ])
    yield compact_record(106,49,'2/3',[
        ((57,),0,'1.66862188208811e-06'),
        ((),57,'0.226560176831884'),
        ((22,),35,'0.04554747385702'),
        ((29, 28),0,'0.188641455209722'),
        ((32,),25,'0.343448639190032'),
        ((34, 23),0,'0.196164454689818'),
        ((35, 22),0,'0.133376411185435'),
        ((40, 17),0,'0.0166367125364558'),
        ((41, 16),0,'0.00200376337246894'),
    ])


def frontier_records():
    for record in records("HelfgottFractionalProjectors.json"):
        if record["m"] in (103,104) and record["pins"] == 50:
            yield dict(record,m=record["m"]-1,pins=49,archive_nano=None)
        elif record["pins"] == 49:
            yield record
    yield from new_records()
    from HelfgottMarkedProjectorAudit import CERTIFICATES
    for line in CERTIFICATES.splitlines():
        record = json.loads(line)
        n,q = record["n"],record["q"]
        if q >= 5:
            yield dict(record, m=(n-q+2)//2, pins=(101-q)//2,
                       extra=3 if len(record["profiles"]) == 7 else 2,
                       archive_nano=record["floor_nano"])
    yield from records("HelfgottTwoOdd222.json")


def verify_transfers(exact):
    from MatchingAssociationBounds import partitions

    certificates = []
    for record in frontier_records():
        lower = archive_margin(record,exact) if record.get("archive_nano") else Q(-1)
        if lower <= 0:
            lower = spectrum_cover(record,exact)
        m,pins = record["m"],record["pins"]
        print("kernel",m,pins,float(lower),flush=True)
        if lower <= 0:
            continue
        offsets = [j for j in range(record["extra"]+1) for _ in partitions(j)]
        assert len(record["profiles"]) <= len(offsets)
        positive = [(j,Q(p)) for j,p in zip(offsets,record["profiles"]) if Q(p)>0]
        complement = max(j for j,_ in positive)
        probability = lower/max(p for _,p in positive)
        certificates.append((m,pins,complement,probability))
    return certificates


def transfer(n, larger, certificates):
    best = Q(0)
    for dummy in range(n % 2 + 1):
        deletion = larger - dummy
        m = (n - deletion + dummy) // 2
        pins = (100 - deletion) // 2
        for width, budget, j, lower in certificates:
            if (m, pins) == (width, budget) and 10 * (2*j + min(deletion, j)) < n:
                best = max(best, lower / comb(n, deletion))
    return best


def branch():
    from HelfgottIrregularBranchTrace import interval_probability
    from HelfgottBranchBlockMiddle import C

    assert CAP/C*Q(201,1000)<1
    assert CAP/C*Q(1859,1000)<2
    assert CAP/C*Q(1759,1000)<2
    bands = ((10**6,2*10**6,20),(2*10**6,10**7,22),(10**7,10**8,26),
             (10**8,10**10,32),(10**10,10**13,42),(10**13,47*10**14,50))
    assert min(interval_probability(lo,hi,d,cap=CAP) for lo,hi,d in bands)>Q(98,10000)
    assert interval_probability(10**13,5*10**15,50,cap=Q(1))>0


def sieve(start,end,exact,certificates=(),only_smaller=None):
    remaining = {}
    low, high = (Q(1),Q(1)) if exact else (FLOOR,CAP)
    for n in range(start,end+1):
        misses = []
        smaller = range(n%2,n//3+1,2) if only_smaller is None else (only_smaller,)
        for a in smaller:
            for b in range(a+2,n//3+1,2):
                if transfer(n,b,certificates):
                    continue
                if cut(n,a,b,high)>0:
                    continue
                if n<=201 and component_bound(n,a,b,high)>0:
                    continue
                if n>201:
                    w = max(2,2*((n-residual_limit(a)+1)//2))
                    if 10*w<n and marked(n,a,b,w,low,high)>0:
                        continue
                    if 10*w<n and marked(n,a,b,w,low,high,subsets=True)>0:
                        continue
                    if closed_witness(n,a,b,low,high)>0:
                        continue
                    if n>=216 and closed_witness(n,a,b,low,high,corrections=16)>0:
                        continue
                    if 214<=n<=223 and 10*w<n and marked(
                            n,a,b,w,low,high,subsets=True,predecessors=True)>0:
                        continue
                    if a == 0:
                        previous = n-200
                        if previous != w and 10*previous<n and (
                            marked(n,a,b,previous,low,high)>0
                            or marked(n,a,b,previous,low,high,subsets=True)>0
                        ):
                            continue
                    if a <= 1 and n>=216 and closed_witness(
                            n,a,b,low,high,corrections=16,use_parity=False)>0:
                        continue
                misses.append((a,b))
        local.cache_clear()
        if misses:
            remaining[n] = misses
        if misses or n>=202:
            if n<224:
                print(n,misses,flush=True)
            else:
                group = {a: [b for x,b in misses if x==a] for a in sorted({x for x,_ in misses})}
                print(n,len(misses),"remaining",group,flush=True)
    return remaining


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sieve",nargs=2,type=int)
    parser.add_argument("--exact",action="store_true")
    parser.add_argument("--frontier",action="store_true")
    parser.add_argument("--branch",action="store_true")
    args = parser.parse_args()
    if args.sieve:
        sieve(*args.sieve,args.exact)
    if args.branch:
        branch()
    if args.frontier:
        branch()
        certificates = verify_transfers(args.exact)
        expected = {
            220: [(0,4),(2,4)], 222: [(0,4),(2,4)], 223: [(1,5)],
        } if args.exact else {
            219: [(1,5)],
            220: [(0,4),(0,6),(2,4),(2,6)],
            221: [(1,5)],
            222: [(0,4),(0,6),(2,4),(2,6)],
            223: [(1,5),(1,7),(3,5)],
        }
        actual = sieve(2,223,args.exact,certificates)
        assert actual == expected, actual
        expected_224 = [(0,4),(0,6),(0,74)] if args.exact else [(0,4),(0,6),(0,8),(0,74)]
        actual = sieve(224,224,args.exact,certificates,only_smaller=0)
        assert actual == {224:expected_224}, actual
