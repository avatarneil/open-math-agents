"""Build and verify probability bounds for long cycles of two independent matchings.

With no flags, verify the adjacent JSON certificates using just integer arithmetic.
To search, use --search m (SciPy). Each search prints a self-contained JSON record.
"""

import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import groupby
from math import comb, factorial, prod
from pathlib import Path


def tail_types(budget, largest):
    yield ()
    for x in range(1,min(budget,largest)+1):
        for tail in tail_types(budget-x,x):
            yield (1+x,) + tail


@lru_cache(None)
def diagrams(n,extra=0):
    if n == 0:
        return ((),)
    shapes = [(n,)]
    for a in range(1, n):
        for b in range(1, min(a, n - a) + 1):
            for tail in tail_types(extra,b-1):
                ones = n-a-b-sum(tail)
                if ones >= 0:
                    shapes.append((a,b) + tail + (1,) * ones)
    return tuple(shapes)


@lru_cache(22000)
def downward(shape):
    """Normalized one-box derivative of integral Jack J at alpha=2."""
    k = sum(shape)
    runs = []
    stop = 0
    for width, items in groupby(shape):
        start = stop
        stop += sum(1 for _ in items)
        runs.append((width,start,stop-1))
    transitions = []
    for width, _, i in runs:
        j = width - 1
        numerator, denominator = 1, k
        leftmost = 0
        for length, _, end in reversed(runs):
            rightmost = min(length-1,j-1)
            if leftmost <= rightmost:
                numerator *= 2*(j-leftmost) + end-i + 2
                denominator *= 2*(j-rightmost) + end-i
            leftmost = length
        for length, first, last in runs:
            if first >= i:
                break
            arm = length-j-1
            numerator *= 2*arm + i-first + 1
            denominator *= 2*arm + i-min(last,i-1)
        small = shape[:i] + ((j,) if j else ()) + shape[i + 1:]
        transitions.append((small, F(numerator, denominator)))
    assert sum(p for _, p in transitions) == 1
    return tuple(transitions)


@lru_cache(None)
def dimension(shape):
    widths = [2 * v for v in shape]
    heights = [sum(x > j for x in widths) for j in range(widths[0])] if widths else []
    hooks = prod(width - j + heights[j] - i - 1
                 for i, width in enumerate(widths) for j in range(width))
    return factorial(sum(widths)) // hooks


def removed_content(big, small):
    row = next(i for i in range(len(big)) if i == len(small) or big[i] != small[i])
    return 2 * (big[row] - 1) - row


@lru_cache(50000)
def h_relative(shape,j=0):
    m = sum(shape)
    if j == 3:
        return F(m,8*(m-2))*sum(
            p*q*(removed_content(shape,sm)-removed_content(sm,tiny))*h_relative(tiny)
            for sm,p in downward(shape) for tiny,q in downward(sm))
    if j:
        return F(m,2*j*(m-1))*sum(p*h_relative(sm,j-1) for sm,p in downward(shape))
    return F(prod(2*c-i for i,width in enumerate(shape) for c in range(width) if i or c),
             2**(m-1)*factorial(m-1))


def pairings(k):
    return prod(range(1, 2*k, 2))


@lru_cache(None)
def switch_spherical(shape, switches):
    """Spherical value on disjoint two-edge switches, by differentiating in p2."""
    if switches == 0:
        return F(1)
    return sum(
        p*q*(removed_content(shape, middle)-removed_content(middle, small))
        * switch_spherical(small, switches-1)
        for middle,p in downward(shape) for small,q in downward(middle)
    ) / 2


@lru_cache(None)
def energy_limit(m, b, k, shape, eps, paired_flips=0):
    if m-k <= b and shape == (k,):
        return eps**2
    excess = F(pairings(m-b), pairings(k)) if m-k > b else 1
    cap = 1+eps**2 if m-k <= b else 1+eps
    if paired_flips and m-k < b:
        previous = F(1)
        for count in range(1, min(paired_flips, k//4)+1):
            # Bounds for nested commuting projections decrease with count.
            average = sum(comb(count,j)*switch_spherical(shape,j)
                          for j in range(count+1)) / 2**count
            assert 0 <= average <= previous
            threshold = k-4*count+1
            tail = min((1+eps)*comb(k,t)*F(pairings(k-t),pairings(k))/comb(threshold,t)
                       for t in range(1,min(threshold,b-(m-k))+1))
            cap -= (previous-average)*max(0, 1+eps**2-tail)
            previous = average
    return cap * excess * dimension(shape)


def crosscheck_small():
    """Compare every target and switch class with an independent zonal expansion."""
    from MatchingAssociationBounds import zee, zonal_spherical

    for m in range(5, 9):
        shapes, spherical = zonal_spherical(m)
        profiles = ((m,), (m-1, 1), (m-2, 1, 1), (m-2, 2))
        for shape in shapes:
            for j in range(m//2+1):
                profile = (2,)*j + (1,)*(m-2*j)
                assert switch_spherical(shape,j) == spherical[shape][profile]
            for j, profile in enumerate(profiles):
                valency = F(2**m*factorial(m), 2**len(profile)*zee(profile))
                expected = valency * spherical[shape][profile]
                assert expected == 2**(m-1)*factorial(m-1)*h_relative(shape,j)
                assert shape in diagrams(m,min(2,j)) or expected == 0
    print("Checked the four target spectra, all switch classes, and omitted shapes through width 8.")


def verify(record, verbose=True):
    m, b = record["m"], record["pins"]
    eps = F(record["eps"])
    profile_weights = list(map(F,record.get("profiles",["1"])))
    extra = min(2,len(profile_weights)-1)
    assert len(profile_weights) <= 4
    assert all(x >= 0 for x in profile_weights) and 10*extra < m
    scale = 1 << (20*m)
    weights = {tuple(shape): F(w) for shape,w in record["weights"]}
    assert len(weights) == len(record["weights"]) and all(w > 0 for w in weights.values())
    assert all(0 < sum(shape) <= m and shape in diagrams(sum(shape),extra) for shape in weights)
    old = {}
    for k in range(min(map(sum, weights)), m+1):
        current = {}
        for shape in diagrams(k,extra):
            value = sum(old[sm]*p.numerator//p.denominator
                        for sm,p in downward(shape)) if old else 0
            if shape in weights:
                seed = weights[shape]/energy_limit(m,b,k,shape,eps,record.get("paired_flips",0))
                value += scale*seed.numerator//seed.denominator
            current[shape] = value
        old = current
    # A common scaling also absorbs any LP tolerance and dyadic rounding.
    ratio = F(0)
    for shape,value in old.items():
        demand = abs(sum(x*h_relative(shape,j) for j,x in enumerate(profile_weights)))
        if shape == (m,) or not demand:
            continue
        assert value > 0
        ratio = max(ratio,scale*demand/value)
    cost = ratio*sum(weights.values())
    baseline = F(2**(m-1)*factorial(m-1),pairings(m))
    mean = sum(x*h_relative((m,),j) for j,x in enumerate(profile_weights))
    lower = baseline*(mean-cost)/max(profile_weights)
    if verbose:
        print(f"N={2*m}, pins={b}, eps={eps}, kernels={len(weights)}, "
              f"probability >= {lower.numerator*10**9//lower.denominator}/10^9")
    return lower


def search(m, pins, eps, anchors, profile_weights, optimize=False, paired_flips=0):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack

    extra = min(2,len(profile_weights)-1)
    targets = diagrams(m,extra)[1:]
    modes = np.array([[float(h_relative(lam,j)) for j in range(len(profile_weights))]
                      for lam in targets]) if optimize else None
    hr = np.max(abs(modes),axis=1) if optimize else np.array([
        float(abs(sum(x*h_relative(lam,j) for j,x in enumerate(profile_weights))))
        for lam in targets])
    active = hr > 0
    hr = hr[active]
    transitions = {}
    for k in range(min(anchors)+1,m+1):
        index = {lam:i for i,lam in enumerate(diagrams(k-1,extra))}
        rows, cols, values = [], [], []
        for i,lam in enumerate(diagrams(k,extra)):
            for sm,p in downward(lam):
                rows.append(i)
                cols.append(index[sm])
                values.append(float(p))
        transitions[k] = coo_matrix((values,(rows,cols)),
                                    shape=(len(diagrams(k,extra)),len(index))).tocsr()
    matrices, names = [], []
    for k in sorted(set(anchors)):
        all_shapes = diagrams(k,extra)
        indices = [i for i,nu in enumerate(all_shapes) if len(nu)<=2 or nu[1]==1]
        lev = [all_shapes[i] for i in indices]
        d = np.array([float(energy_limit(m,pins,k,nu,eps,paired_flips)) for nu in lev])
        mat = np.zeros((len(all_shapes),len(lev)))
        mat[indices,np.arange(len(lev))] = 1.
        for kk in range(k+1,m+1):
            mat = transitions[kk] @ mat
        mat = mat[1:,:][active] / d[None,:] / hr[:,None]
        np.minimum(mat,1e6,out=mat)
        mat[mat < 1e-5] = 0
        useful = mat.max(axis=0) >= 1.
        matrices.append(csr_matrix(mat[:,useful]))
        names.extend(nu for nu,take in zip(lev,useful) if take)
    cov = hstack(matrices,format="csr")
    if optimize:
        scaled = csr_matrix(modes[active]/hr[:,None])
        matrix = vstack([hstack([-cov,scaled]),hstack([-cov,-scaled])],format="csr")
        mean = np.array([float(h_relative((m,),j)) for j in range(len(profile_weights))])
        lp = linprog(np.r_[np.ones(len(names)),-mean],A_ub=matrix,b_ub=np.zeros(2*len(hr)),
                     bounds=[(0,None)]*len(names)+[(0,1)]*len(mean),method="highs-ipm")
    else:
        lp = linprog(np.ones(len(names)),A_ub=-cov,b_ub=-np.ones(len(hr)),method="highs-ipm")
    if not lp.success:
        raise ValueError(lp.message)
    if optimize:
        profile_weights = [F(x).limit_denominator(10000) for x in lp.x[len(names):]]
        if not any(profile_weights):
            raise ValueError("Search gave no positive target")
    weights = [[nu,format(x+1e-13,'.15g')] for nu,x in zip(names,lp.x) if x > 0.]
    record = {"m":m,"pins":pins,"eps":str(eps),"profiles":list(map(str,profile_weights)),
              "weights":weights}
    if paired_flips:
        record["paired_flips"] = paired_flips
    lower = verify(record,False)
    record["floor_nano"] = lower.numerator*10**9//lower.denominator
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search",type=int,metavar="M")
    parser.add_argument("--small", action="store_true",
                        help="compare with the generic zonal expansion (requires NumPy and SciPy)")
    parser.add_argument("--pins",type=int,default=50)
    parser.add_argument("--eps",type=F,default=F(1,16))
    parser.add_argument("--target",type=F,nargs="+",default=[F(1)])
    parser.add_argument("--optimize",action="store_true")
    parser.add_argument("--paired-flips", type=int, default=0)
    parser.add_argument("--levels",type=int,nargs="+",
                        help="residual matching widths for the numerical search")
    args = parser.parse_args()
    if args.small:
        crosscheck_small()
        return
    if args.search:
        m = args.search
        levels = args.levels or [m-args.pins-1,m-args.pins,m-args.pins+1,m-10,m]
        print(json.dumps(search(m,args.pins,args.eps,levels,args.target,args.optimize,args.paired_flips),
                         separators=(",",":")))
        return
    records = json.loads(Path(__file__).with_suffix(".json").read_text())
    for record in records:
        low = verify(record)
        assert low.numerator * 10**9 // low.denominator == record["floor_nano"]
    # Every remaining exceptional row of the two graph sieves needs either
    # no marks, just a dummy, or two common real marks with optional dummy.
    available = {(r["m"], r["pins"], F(r["eps"])): F(r["floor_nano"],10**9)
                 for r in records}
    for n in range(206, 223, 2):
        assert available[n//2, 50, F(1,16)] > 0
    for n, odd, marks, dummy in [(211,1,0,1), (213,1,0,1), (215,1,0,1),
                                  (216,2,2,0), (217,1,0,1), (218,2,2,0),
                                  (219,1,0,1), (219,3,2,1), (220,2,2,0), (221,1,0,1)]:
        assert odd-marks == dummy
        m = (n-marks+dummy)//2
        eps = F(2,15) if marks else F(1,16)
        rate = available[m, (100-marks)//2, eps]
        mass = (1-F(1,256))/comb(n,marks) if marks else 1
        assert 10*(n-6) > 9*n and mass*rate > 0
        print(f"N={n}, odd components={odd}: strict giant probability >= {int(10**9*mass*rate)}/10^9")


if __name__ == "__main__":
    main()
