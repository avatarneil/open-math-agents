"""Three-edge complement spectra and exact fractional-cover verification."""

import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path

from HelfgottFractionalProjectors import diagrams, downward, energy_limit, h_relative


def removed_content(big, small):
    row = next(i for i, width in enumerate(big) if i == len(small) or width != small[i])
    return 2 * (big[row] - 1) - row


@lru_cache(None)
def spectrum(shape):
    """Shell adjacency eigenvalues in units of the Hamiltonian valency."""
    m = sum(shape)
    base = tuple(h_relative(shape, j) for j in range(4))
    totals = [F(0), F(0), F(0)]
    for first, p in downward(shape):
        x = removed_content(shape, first)
        for second, q in downward(first):
            y = removed_content(first, second)
            for third, r in downward(second):
                raw = h_relative(third)
                if raw:
                    z = removed_content(second, third)
                    term = p * q * r * raw
                    totals[0] += term
                    totals[1] += (x-y)*term
                    totals[2] += (x*x-2*y*y+z*z)*term
    scale = F(m, 48*(m-3))
    return base + tuple(scale * v for v in (totals[0], 3*totals[1], totals[2]))


@lru_cache(None)
def equal_twos(shape, j):
    """Spherical value of j switches, padded by fixed edges."""
    if j==0:
        return F(1)
    n=sum(shape)
    if n>2*j:
        return sum(p*equal_twos(s,j) for s,p in downward(shape))
    assert n==2*j
    # divide by row's coefficient, where the content difference is two
    return sum(p*q*(removed_content(shape,s)-removed_content(s,t))*equal_twos(t,j-1)
               for s, p in downward(shape) for t, q in downward(s)) / 2


@lru_cache(None)
def improved_budget(shape, eps, degree=7):
    from HelfgottResidualPinEnergy import polynomial_bound, small_profile_spherical

    r=sum(shape)
    u=equal_twos(shape,1)
    v=small_profile_spherical(shape,(3,))
    w=equal_twos(shape,2)
    all_moments=tuple(equal_twos(shape,j) for j in range(2*degree+1))
    zero={n:polynomial_bound(n,all_moments) for n in range(1,r//2+1)}
    scale=10**6
    intercept=F(0)
    for d in range(2,r+1):
        mean=d*(1-u)/2
        worst=F(0)
        for t in range(d//2+1):
            adjacent=d-2*t
            separate=comb(d,2)-t-adjacent
            if separate<0 or adjacent in (1,2):
                continue
            var=d*(1-u*u)/4+(t*(1-u*u)+adjacent*(v-u*u)+separate*(w-u*u))/2
            squared=min(var/(var+mean**2),zero[t+(adjacent+2)//3])
            assert 0<=squared<=1
            size=squared*scale**2
            worst=max(worst,F(isqrt(size.numerator//size.denominator)+1,scale))
        intercept=max(intercept,worst-F(r-d,r))
    return intercept * (1 + eps**2) + (1 + eps) / (2*r-1)


@lru_cache(None)
def projector_energy(m, pins, k, shape, eps):
    cap = energy_limit(m,pins,k,shape,eps)
    if m-k in (pins-1,pins-2) and len(shape) > 1 and (len(shape) == 2 or shape[1] <= 4):
        factor = improved_budget(shape,eps)
        return cap * min(F(1), factor/(1+eps**2))
    return cap


def verify(record):
    m, pins, eps = record["m"], record["pins"], F(record["eps"])
    weights = {tuple(s): F(w) for s,w in record["weights"]}
    assert len(weights) == len(record["weights"])
    assert all(w > 0 and s in diagrams(sum(s), 3) and sum(s) <= m for s,w in weights.items())
    profiles = tuple(map(F, record["profiles"]))
    assert len(profiles) == 7 and all(0 <= p <= 1 for p in profiles) and max(profiles) == 1
    assert 0 < pins < m and 0 < eps < 1
    assert m > 30 and any(profiles[4:])
    scale = 1 << (20*m)
    old = {}
    for k in range(min(map(sum, weights)), m+1):
        current = {}
        for shape in diagrams(k, 3):
            value = sum(old[s]*p.numerator//p.denominator for s,p in downward(shape)) if old else 0
            if shape in weights:
                seed = weights[shape]/projector_energy(m,pins,k,shape,eps)
                value += scale*seed.numerator//seed.denominator
            current[shape] = value
        old = current
    ratio = F(0)
    for shape,value in old.items():
        if shape == (m,):
            continue
        demand = abs(sum(x*y for x,y in zip(profiles,spectrum(shape))))
        if demand:
            assert value > 0
            ratio = max(ratio, scale*demand/value)
    mean = sum(x*y for x,y in zip(profiles,spectrum((m,))))
    baseline = F(1)
    for k in range(2,m+1):
        baseline *= F(2*(k-1),2*k-1)
    return baseline*(mean-ratio*sum(weights.values()))


def search(m, pins, eps, levels):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack

    targets = diagrams(m,3)[1:]
    modes = np.array([[float(v) for v in spectrum(shape)] for shape in targets])
    magnitude = np.max(abs(modes),axis=1)
    active = magnitude > 0
    magnitude = magnitude[active]
    transitions = {}
    for k in range(min(levels)+1,m+1):
        previous = {s:i for i,s in enumerate(diagrams(k-1,3))}
        rows, cols, values = [], [], []
        for i,shape in enumerate(diagrams(k,3)):
            for small,p in downward(shape):
                rows.append(i)
                cols.append(previous[small])
                values.append(float(p))
        transitions[k] = coo_matrix((values,(rows,cols)),
                                    shape=(len(diagrams(k,3)),len(previous))).tocsr()
    matrices, names = [], []
    for k in sorted(set(levels)):
        shapes = diagrams(k,3)
        indices = [i for i,s in enumerate(shapes) if len(s)<=2 or s[1]<=4 or (k<=m-pins+2 and s[2]==1)]
        selected = [shapes[i] for i in indices]
        charges = np.array([float(projector_energy(m,pins,k,s,eps)) for s in selected])
        mat = np.zeros((len(shapes),len(selected)))
        mat[indices,np.arange(len(selected))] = 1
        for width in range(k+1,m+1):
            mat = transitions[width] @ mat
        mat = mat[1:][active] / charges / magnitude[:,None]
        np.minimum(mat,1e6,out=mat)
        mat[mat<1e-6] = 0
        useful = mat.max(axis=0) >= 0.02
        matrices.append(csr_matrix(mat[:,useful]))
        names.extend(s for s,take in zip(selected,useful) if take)
    print("Cover has", len(names), "candidate projectors", flush=True)
    cover = hstack(matrices,format="csr")
    signed = csr_matrix(modes[active]/magnitude[:,None])
    constraints = vstack([hstack([-cover,signed]),hstack([-cover,-signed])],format="csr")
    mean = np.array([float(v) for v in spectrum((m,))])
    active_targets = [s for s,take in zip(targets,active) if take]
    return solve(m,pins,eps,constraints,names,mean,active_targets)


def solve(m,pins,eps,constraints,names,mean,shapes):
    import numpy as np
    from scipy.optimize import linprog

    objective = np.r_[np.ones(len(names)),-mean]
    bounds = [(0,None)]*len(names)+[(0,1)]*7
    selected = np.empty(0,dtype=int)
    for iteration in range(100):
        result = linprog(objective,A_ub=constraints[selected],b_ub=np.zeros(len(selected)),
                         bounds=bounds,method="highs-ds",
                         options={"primal_feasibility_tolerance":1e-9,
                                  "dual_feasibility_tolerance":1e-9})
        if not result.success:
            raise ValueError(result.message)
        violations = constraints @ result.x
        violations[selected] = 0
        new = np.flatnonzero(violations > 1e-8)
        if not len(new):
            break
        worst = new[np.argsort(violations[new])[-80:]]
        selected = np.r_[selected,worst]
    print("LP constraints used", len(selected), flush=True)
    if result.fun >= 0:
        from scipy.sparse import vstack
        force = np.r_[np.zeros(len(names)), -np.ones(7)]
        diagnostic = linprog(objective, A_ub=vstack([constraints[selected],force[None,:]]),
                             b_ub=np.r_[np.zeros(len(selected)),-1],bounds=bounds,
                             method="highs-ds")
        if diagnostic.success:
            print("Forced objective",diagnostic.fun, "profiles", diagnostic.x[-7:], flush=True)
            for k in np.argsort(diagnostic.ineqlin.marginals[:-1])[:12]:
                s = shapes[selected[k] % len(shapes)]
                print(s[:4], len(s), selected[k]//len(shapes), diagnostic.ineqlin.marginals[k])
    profiles = [F(float(x)).limit_denominator(10**8) for x in result.x[len(names):]]
    weights = [[s,format(x+1e-16,'.17g')] for s,x in zip(names,result.x) if x > 0]
    print("LP objective", result.fun, "profiles", profiles, "cover size", len(weights), flush=True)
    if result.fun >= 0:
        return None
    record = {"m":m,"pins":pins,"eps":str(eps),"profiles":list(map(str,profiles)),"weights":weights}
    lower = verify(record)
    record["floor_nano"] = lower.numerator*10**9//lower.denominator
    print("Exact floor", record["floor_nano"], flush=True)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search",type=int)
    parser.add_argument("--check-spectrum",action="store_true")
    parser.add_argument("--pins",type=int,default=50)
    parser.add_argument("--levels",type=int,nargs="+")
    args = parser.parse_args()
    data = Path(__file__).with_suffix(".json")
    if args.check_spectrum:
        from MatchingAssociationBounds import zee, zonal_spherical

        for m in range(2, 10):
            shapes, spherical = zonal_spherical(m)
            for shape in shapes:
                for j in range(1, m//2+1):
                    assert equal_twos(shape, j) == spherical[shape][(2,)*j+(1,)*(m-2*j)]
            if m < 7:
                continue
            profiles = ((m,), (m-1,1), (m-2,1,1), (m-2,2),
                        (m-3,1,1,1), (m-3,2,1), (m-3,3))
            for shape in shapes:
                expected = tuple(F(2*m, 2**len(p)*zee(p))*spherical[shape][p]
                                 for p in profiles)
                assert spectrum(shape) == expected
        print("Exact zonal checks passed for all seven shells at widths 7–9 and switch moments at widths 2–9")
    elif args.search:
        m, b = args.search, args.pins
        levels = args.levels or [m-b-2,m-b-1,m-b,m-b+1,m-b+2,m-10,m]
        record = search(m,b,F(1,16),levels)
        if record is not None and record["floor_nano"] > 0:
            data.write_text(json.dumps(record,separators=(",",":"))+"\n")
    else:
        record = json.loads(data.read_text())
        lower = verify(record)
        floor = lower.numerator*10**9//lower.denominator
        assert floor == record["floor_nano"] and floor > 0
        print(f'N={2*record["m"]}, probability >= {floor}/10^9')
