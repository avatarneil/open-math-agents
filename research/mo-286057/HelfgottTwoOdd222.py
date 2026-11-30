"""Search and check all-mark matching certificates for MO 286057(b)."""
import json
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, prod
from pathlib import Path

import HelfgottThreeComplementGiant as shell
from HelfgottFractionalProjectors import diagrams, downward, energy_limit as base_energy, h_relative, pairings
from MatchingAssociationBounds import partitions

EPS = F(1, 16)


@cache
def tighter_energy(m, pins, k, shape, eps, paired_flips=0):
    cap = base_energy(m, pins, k, shape, eps, paired_flips)
    if m-k in (pins-1, pins-2) and len(shape) > 1 and (
        len(shape) == 2 or shape[1] <= 2
    ):
        return min(cap, shell.projector_energy(m, pins, k, shape, eps))
    return cap


def degrees(extra):
    return [j for j in range(extra+1) for _ in partitions(j)]


@cache
def derivative_numerator(contents):
    if len(contents) == 1:
        return 1
    head, tail = contents[:-1], contents[1:]
    return sum(head)*derivative_numerator(head)-sum(tail)*derivative_numerator(tail)


def path_prefix(shape, depth):
    if depth == 0:
        yield shape, (), F(1)
    else:
        for child, probability in downward(shape):
            c = shell.removed_content(shape, child)
            for end, contents, value in path_prefix(child, depth-1):
                yield end, (c, *contents), probability*value


@cache
def coefficient(shape, profile):
    if not profile:
        return h_relative(shape)
    r, *tail = profile
    tail = tuple(tail)
    if r == 1:
        return sum(probability*coefficient(child, tail)
                   for child, probability in downward(shape))
    result = F(0)
    for end, contents, value in path_prefix(shape, r):
        endpoint = coefficient(end, tail)
        if endpoint:
            result += derivative_numerator(contents)*value*endpoint
    return result


@cache
def spectrum(shape, extra):
    result = list(shell.spectrum(shape))
    m = sum(shape)
    for j in range(4, extra+1):
        for profile in partitions(j):
            divisor = prod(factorial(r) for r in profile)
            divisor *= prod(factorial(profile.count(r)) for r in set(profile))
            result.append(F(m, 2**j*(m-j)*divisor)*coefficient(shape, profile))
    return tuple(result)


def verify(record):
    m, pins, extra = record["m"], record["pins"], record["extra"]
    profiles = tuple(map(F, record["profiles"]))
    assert 3 <= extra <= 5 and 0 < pins < m and m > 2*extra
    assert max(profiles) == 1
    energy = tighter_energy if record["improve"] else base_energy
    eigen = lambda shape: spectrum(shape, extra)
    assert len(profiles) == len(eigen((m,)))
    seeds = {tuple(s): F(w) for s,w in record["weights"]}
    assert seeds and len(seeds) == len(record["weights"])
    assert all(w > 0 and 1 <= sum(s) <= m and s in diagrams(sum(s), extra)
               for s,w in seeds.items())
    scale = 1 << (20*m)
    old = {}
    for k in range(min(map(sum, seeds)), m+1):
        current = {}
        for shape in diagrams(k, extra):
            value = sum(old[s]*p.numerator//p.denominator
                        for s,p in downward(shape)) if old else 0
            if shape in seeds:
                charge = scale * seeds[shape] / energy(m,pins,k,shape,EPS,record['paired_flips'])
                value += charge.numerator // charge.denominator
            current[shape] = value
        old = current
    ratio = F(0)
    for shape, value in old.items():
        if shape == (m,):
            continue
        demand = abs(sum(p*h for p,h in zip(profiles, eigen(shape))))
        if demand:
            assert value > 0, shape
            ratio = max(ratio, scale*demand/value)
    mean = sum(p*h for p,h in zip(profiles, eigen((m,))))
    assert mean > 0
    baseline = F(2**(m-1)*factorial(m-1), pairings(m))
    return baseline*((1-EPS**2)*mean-ratio*sum(seeds.values()))


def search(m, pins, extra, paired_flips, improve, levels=None, signed_weights=False):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack

    levels = levels or sorted({m-pins-1, m-pins, m-pins+1, m-pins+2, m-10, m})
    eigen = lambda shape: spectrum(shape, extra)
    energy = tighter_energy if improve else base_energy
    modes = np.array([eigen(s) for s in diagrams(m, extra)[1:]], dtype=float)
    print("Computed target spectrum", len(modes), flush=True)
    magnitude = np.max(abs(modes), axis=1)
    active = magnitude > 0
    transitions = {}
    for k in range(min(levels)+1, m+1):
        previous = {s:i for i,s in enumerate(diagrams(k-1, extra))}
        rows, cols, values = [], [], []
        for i,shape in enumerate(diagrams(k, extra)):
            for child,p in downward(shape):
                rows.append(i)
                cols.append(previous[child])
                values.append(float(p))
        transitions[k] = coo_matrix((values, (rows,cols)),
                                    shape=(len(diagrams(k,extra)),len(previous))).tocsr()
    matrices, names = [], []
    for k in levels:
        shapes = diagrams(k, extra)
        indices = [i for i,s in enumerate(shapes) if len(s) <= 2 or s[1] <= 2]
        selected = [shapes[i] for i in indices]
        print("Building residual width", k, flush=True)
        charges = np.array([float(energy(m,pins,k,s,EPS,paired_flips)) for s in selected])
        mat = np.zeros((len(shapes), len(selected)))
        mat[indices, np.arange(len(selected))] = 1
        for width in range(k+1, m+1):
            mat = transitions[width] @ mat
        mat = mat[1:][active]/charges/magnitude[active,None]
        np.minimum(mat, 1e6, out=mat)
        mat[mat < 1e-7] = 0
        useful = mat.max(axis=0) >= 0.001
        matrices.append(csr_matrix(mat[:,useful]))
        names.extend(s for s,take in zip(selected,useful) if take)
    print('Candidate projectors', len(names), flush=True)
    cover = hstack(matrices, format="csr")
    signed = csr_matrix(modes[active]/magnitude[active,None])
    constraints = vstack([hstack([-cover,signed]), hstack([-cover,-signed])], format="csr")
    mean = np.asarray(eigen((m,)),dtype=float)*float(1-EPS**2)
    objective = np.r_[np.ones(len(names)), -mean]
    bounds = [(0,None)]*len(names) + [(-1 if signed_weights else 0,1)]*len(mean)
    chosen = np.empty(0,dtype=int)
    for _ in range(100):
        result = linprog(objective, A_ub=constraints[chosen], b_ub=np.zeros(len(chosen)),
                         bounds=bounds, method="highs-ipm",
                         options={"primal_feasibility_tolerance":1e-9,
                                  "dual_feasibility_tolerance":1e-9})
        if not result.success:
            raise ValueError(result.message)
        violations = constraints @ result.x
        violations[chosen] = 0
        new = np.flatnonzero(violations > 1e-8)
        if not len(new):
            break
        chosen = np.r_[chosen, new[np.argsort(violations[new])[-80:]]]
    print('LP objective', result.fun, 'rows', len(chosen), flush=True)
    if result.fun >= 0:
        force = np.r_[np.zeros(len(names)), -np.ones(len(mean))]
        diagnostic = linprog(objective,
                             A_ub=vstack([constraints[chosen], force[None, :]]),
                             b_ub=np.r_[np.zeros(len(chosen)), -1], bounds=bounds,
                             method="highs-ds")
        if diagnostic.success:
            print("Forced lower-bound charge:", diagnostic.fun, flush=True)
            active_shapes = [s for s, take in zip(diagrams(m, extra)[1:], active) if take]
            dual = diagnostic.ineqlin.marginals[:-1]
            for i in np.argsort(dual)[:8]:
                shape = active_shapes[chosen[i] % len(active_shapes)]
                print(shape[:5], len(shape), dual[i], flush=True)
        return None
    profiles = [F(float(x)).limit_denominator(10**8) for x in result.x[len(names):]]
    profiles = [x/max(profiles) for x in profiles]
    weights = [[s,format(x+1e-16,'.17g')] for s,x in zip(names,result.x) if x > 0]
    record = dict(m=m,pins=pins,extra=extra,improve=improve,
                  profiles=list(map(str,profiles)),weights=weights,paired_flips=paired_flips)
    print('Exact averaged floor', verify(record)*10**9//1, flush=True)
    return record


def check_spectrum():
    from MatchingAssociationBounds import zee, zonal_spherical

    for m in (9, 11):
        extra = (m-1)//2
        shapes, spherical = zonal_spherical(m)
        profiles = [(m,), (m-1, 1), (m-2, 1, 1), (m-2, 2),
                    (m-3, 1, 1, 1), (m-3, 2, 1), (m-3, 3)]
        profiles.extend((m-j, *p) for j in range(4, extra+1) for p in partitions(j))
        for shape in shapes:
            expected = tuple(F(2*m, 2**len(p)*zee(p))*spherical[shape][p] for p in profiles)
            assert spectrum(shape, extra) == expected, shape
            assert shape in diagrams(m, extra) or not any(expected), shape
        print(f"Exact shell and support checks passed at width {m}.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", nargs=3, type=int, metavar=("M", "B", "EXTRA"))
    parser.add_argument("--check-spectrum", action="store_true")
    parser.add_argument("--improve", action="store_true")
    parser.add_argument("--signed", action="store_true")
    parser.add_argument("--levels", nargs="+", type=int)
    parser.add_argument("--flips", type=int, default=15)
    args = parser.parse_args()
    if args.search:
        m, pins, extra = args.search
        if not (3 <= extra <= 5 and 0 < pins < m and m > 2*extra):
            parser.error("need 3 <= EXTRA <= 5, 0 < B < M, and M > 2*EXTRA")
        print(json.dumps(search(m, pins, extra, args.flips, args.improve, args.levels, args.signed)))
    elif args.check_spectrum:
        check_spectrum()
    else:
        for entry in json.loads(Path(__file__).with_suffix(".json").read_text()):
            record = entry["certificate"]
            averaged = verify(record)
            assert averaged * 10**9 // 1 == entry["averaged_nano"] > 0
            for n, q, marks, floor in entry["targets"]:
                assert n >= 100 and n % 2 == q % 2 and 1 <= q <= n//3
                assert marks in (q-1, q)
                dummy = q - marks
                assert 2*record["m"] == n-marks+dummy
                assert record["pins"] <= (100-marks)//2
                assert all(2*j+min(marks,j) < F(n,10)
                           for j,w in zip(degrees(record["extra"]), record["profiles"]) if F(w))
                lower = averaged/comb(n,marks)
                assert lower*10**15//1 >= floor > 0
                print(f"N={n}, q={q}, marks={marks}: probability >= {floor}/10^15")
