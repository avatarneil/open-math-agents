"""Exact marked-matching bounds, with optional SciPy cover search."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
from math import comb, factorial, isqrt
from pathlib import Path

import HelfgottThreeComplementGiant as shell
from HelfgottFractionalProjectors import verify as verify_lead
from HelfgottFractionalProjectors import (
    diagrams, dimension, downward, energy_limit, h_relative, pairings,
)

EPS = F(1, 16)
COMPLEMENTS = (0, 1, 2, 2, 3, 3, 3)


@lru_cache(None)
def switch_bound(shape):
    """Exact upper bound on omega minus the fraction of shared edges."""
    from HelfgottResidualPinEnergy import small_profile_spherical

    k = sum(shape)
    u = small_profile_spherical(shape, (2,))
    v = small_profile_spherical(shape, (3,))
    w = small_profile_spherical(shape, (2, 2))
    assert u < 1
    unit = 10**6
    upper = F(0)
    for d in range(2, k + 1):
        # Nonnegative coefficient cases are bounded by their larger endpoint.
        # The formula is affine in the number of width-two cycles.
        min_t = 1 if d == 2 else 0
        max_t = d // 2 if d % 2 == 0 else (d - 3) // 2
        variances = []
        for t in (min_t, max_t):
            adjacent = d - 2*t
            separate = comb(d, 2) - t - adjacent
            variances.append(d*(1-u*u)/4 + (
                t*(1-u*u) + adjacent*(v-u*u) + separate*(w-u*u)
            )/2)
        variance = max(variances)
        assert variance >= 0
        squared = variance / (variance + (d*(1-u)/2)**2)
        scaled = squared * unit**2
        root_upper = F(isqrt(scaled.numerator // scaled.denominator) + 1, unit)
        upper = max(upper, root_upper - F(k-d, k))
    return upper


@lru_cache(None)
def marked_energy(m, pins, k, shape, eps):
    cap = energy_limit(m, pins, k, shape, eps)
    if m-k == pins-1 and len(shape) > 1 and k >= 4:
        tighter = switch_bound(shape)*(1+eps**2) + (1+eps)/(2*k-1)
        return min(cap, tighter*dimension(shape))
    return cap


def verify(record):
    n, q = record["n"], record["q"]
    assert n % 2 == q % 2 and 1 <= q <= n//3
    m, pins = (n-q+2)//2, (101-q)//2
    profiles = tuple(map(F, record["profiles"]))
    assert len(profiles) in (4, 7) and max(profiles) == 1 and min(profiles) >= 0
    assert m > 30 and all(30*j < n for j,p in zip(COMPLEMENTS, profiles) if p)
    extra = 2 if len(profiles) == 4 else 3
    eigen = base_spectrum if extra == 2 else shell.spectrum
    if record.get("switch"):
        energy = marked_energy
    else:
        def energy(m, pins, k, shape, eps):
            return energy_limit(m, pins, k, shape, eps, record.get("paired_flips", 0))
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
                charge = scale * seeds[shape] / energy(m,pins,k,shape,EPS)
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
    baseline = F(2**(m-1)*factorial(m-1), pairings(m))
    return baseline*((1-EPS**2)*mean-ratio*sum(seeds.values()))


@lru_cache(None)
def base_spectrum(shape):
    return tuple(h_relative(shape, j) for j in range(4))


def validate_small():
    from Helfgott206GiantCross import generic_coef
    from HelfgottFractionalProjectors import switch_spherical
    from MatchingAssociationBounds import partitions, zee, zonal_spherical

    for m in range(1, 12):
        for shape in partitions(m):
            for child, p in downward(shape):
                assert p == generic_coef(shape, child)/m, (shape, child)
    for m in (7, 8, 9):
        shapes, spherical = zonal_spherical(m)
        profiles = ((m,), (m-1,1), (m-2,1,1), (m-2,2))
        for shape in shapes:
            expected = tuple(F(2*m, 2**len(p)*zee(p))*spherical[shape][p]
                             for p in profiles)
            assert base_spectrum(shape) == expected
            if any(expected):
                assert shape in diagrams(m, 2)
            for switches in range(1, m//2+1):
                profile = (2,)*switches + (1,)*(m-2*switches)
                assert switch_spherical(shape, switches) == spherical[shape][profile]


def verify_rows():
    for line in CERTIFICATES.splitlines():
        record = json.loads(line)
        n, q = record["n"], record["q"]
        value = verify(record)
        assert value*10**9//1 == record["floor_nano"] > 0
        if q == 1:
            # The two mark masses are exactly one for the empty mark.
            m = (n+1)//2
            profiles = tuple(map(F, record["profiles"]))
            spectrum = base_spectrum if len(profiles) == 4 else shell.spectrum
            mean = sum(p*h for p,h in zip(profiles, spectrum((m,))))
            value += F(2**(m-1)*factorial(m-1),pairings(m))*EPS**2*mean
        absolute = value/comb(n,q-1)
        print(f"N={n}, q={q}: averaged >= {value*10**9//1}/10^9, "
              f"unconditional >= {absolute*10**15//1}/10^15")


def verify_lead_rows():
    path = Path(__file__).with_name("HelfgottFractionalProjectors.json")
    for record in json.loads(path.read_text()):
        m, pins = record["m"], record["pins"]
        if m < 107 or pins not in (49, 50) or F(record["eps"]) < EPS:
            continue
        profiles = tuple(map(F, record["profiles"]))
        assert m > 30 and min(profiles) >= 0
        lower = verify_lead(record, verbose=False)
        assert lower*10**9//1 == record["floor_nano"]
        baseline = F(2**(m-1)*factorial(m-1),pairings(m))
        mean = sum(p*h for p,h in zip(profiles, base_spectrum((m,))))/max(profiles)
        for q in ((1,) if pins == 50 else (2,3)):
            n = 2*m+q-2
            value = lower if q == 1 else lower-EPS**2*baseline*mean
            absolute = value/comb(n,q-1)
            if value > 0:
                print(f"Lead cover N={n}, q={q}: averaged >= {value*10**9//1}/10^9, "
                      f"unconditional >= {absolute*10**15//1}/10^15")


def search(n, q, use_switch, triple=False, paired_flips=0):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack

    m, pins = (n-q+2)//2, (101-q)//2
    levels = sorted({m-pins-1, m-pins, m-pins+1, m-pins+2, m-10, m})
    extra = 3 if triple else 2
    eigen = shell.spectrum if triple else base_spectrum
    if use_switch:
        energy = marked_energy
    else:
        def energy(m, pins, k, shape, eps):
            return energy_limit(m, pins, k, shape, eps, paired_flips)
    modes = np.array([eigen(s) for s in diagrams(m, extra)[1:]], dtype=float)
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
        charges = np.array([float(energy(m,pins,k,s,EPS)) for s in selected])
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
    cover = hstack(matrices, format="csr")
    signed = csr_matrix(modes[active]/magnitude[active,None])
    constraints = vstack([hstack([-cover,signed]), hstack([-cover,-signed])], format="csr")
    mean = np.asarray(eigen((m,)),dtype=float)*float(1-EPS**2)
    objective = np.r_[np.ones(len(names)), -mean]
    bounds = [(0,None)]*len(names) + [(0,1)]*len(mean)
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
    if result.fun >= 0:
        return None
    profiles = [F(float(x)).limit_denominator(10**8) for x in result.x[len(names):]]
    weights = [[s,format(x+1e-16,'.17g')] for s,x in zip(names,result.x) if x > 0]
    record = dict(n=n,q=q,switch=use_switch,profiles=list(map(str,profiles)),
                  weights=weights,paired_flips=paired_flips)
    lower = verify(record)
    record["floor_nano"] = lower.numerator*10**9//lower.denominator
    return record


CERTIFICATES = """{"n":215,"q":3,"switch":false,"profiles":["2072885/7837313","32268718/57314389","1","8331387/19718845"],"weights":[[[54,3],"1.6766528940576118e-07"],[[58],"1.1578657268053231e-05"],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.012350931369929357"],[[23,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.029276154359070043"],[[24,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.053973272040222509"],[[29,29],"0.089210054293110561"],[[30,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.064557793122349133"],[[33,25],"0.24005214301635694"],[[34,24],"0.21057433025527669"],[[38,20],"0.015421370840134669"],[[39,19],"0.060903276774095551"],[[40,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"3.8356793925008984e-07"],[[40,18],"1.6126809966171428e-08"],[[41,17],"8.9959526938815751e-08"],[[42,16],"4.7252594273957e-08"],[[48,2,1,1,1,1,1,1,1,1],"1.4534370816853806e-09"],[[55,3],"2.137819468902457e-07"],[[50,1,1,1,1,1,1,1,1,1,1],"4.3317149030743489e-10"]],"floor_nano":366970}
{"n":217,"q":1,"switch":true,"profiles":["9698635/36645073","36832061/65861368","1","9898685/22958756"],"weights":[[[55,3],"2.4039065969240698e-07"],[[59],"1.1176788150571074e-05"],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.012569622720978325"],[[23,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0031371529145427387"],[[24,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.086912643481989307"],[[30,29],"0.071630498180625821"],[[31,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.047477432077881937"],[[33,26],"0.076158727756085967"],[[34,25],"0.36826965363347414"],[[39,20],"0.064258906859497353"],[[40,19],"0.018414219814360016"],[[41,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"2.1707422431572631e-07"],[[41,18],"1.1593135058357793e-07"],[[42,17],"8.963719648031532e-08"],[[56,3],"1.3881034038548369e-07"],[[57,2],"1.072119414560497e-07"]],"floor_nano":2728502}
{"n":215,"q":1,"switch":false,"profiles":["23762725/37067896","1","1","1"],"weights":[[[58],"3.0179983837145328e-06"],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.23717659129623306"],[[22,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.012413415866747301"],[[23,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.018454817656918754"],[[29,29],"0.11039547708148756"],[[30,28],"0.14675651857146643"],[[33,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.082292959883715072"],[[36,22],"0.18916734160939028"],[[37,21],"0.070133541326080059"]],"floor_nano":55925207}
{"n":215,"q":5,"switch":false,"profiles":["43876717/55625996","1","0","1"],"weights":[[[55,2],"6.4489441197777707e-08"],[[58],"2.222258391849692e-05"],[[56,2],"6.7913185186342077e-08"],[[30,29],"0.11105127129526961"],[[32,27],"0.00055487865213252525"],[[37,22],"0.12406929924482676"],[[40,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"3.7148658199591094e-07"],[[42,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"6.0795506540925476e-07"],[[46,1,1,1,1,1,1,1,1,1,1,1,1,1],"2.6962571647189072e-07"],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0025533966946897197"],[[24,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.13542064241151702"],[[25,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0068903636616803824"],[[32,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0086539744752205695"]],"floor_nano":99372304,"paired_flips":15}
{"n":217,"q":5,"switch":false,"profiles":["51854941/80173441","1","1","1"],"weights":[[[59],"3.022429204858258e-06"],[[30,30],"0.10333931052731267"],[[31,29],"0.14319905754586287"],[[33,27],"0.00015545678516932552"],[[37,23],"0.084454749344035934"],[[38,22],"0.16823693078430255"],[[40,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0011732464295444139"],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0023855167855611576"],[[15,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.00094126903903804396"],[[25,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.47048535858801216"]],"floor_nano":47457526,"paired_flips":15}
{"n":215,"q":7,"switch":false,"profiles":["51005639/84969610","1","1","1"],"weights":[[[58],"2.9870192758845735e-06"],[[30,29],"0.23914286592606945"],[[31,28],"0.0047519621782610814"],[[34,25],"0.00014662273194445953"],[[36,23],"0.07303400057024588"],[[37,22],"0.23277472701275478"],[[39,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0022071292431268038"],[[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.0028621377147937154"],[[14,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.00029923227699200656"],[[24,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],"0.77764741063978005"]],"floor_nano":12875148,"paired_flips":15}"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", nargs=2, type=int, metavar=("N", "Q"))
    parser.add_argument("--switch", action="store_true")
    parser.add_argument("--triple", action="store_true")
    parser.add_argument("--paired-flips", type=int, default=0)
    parser.add_argument("--lead", action="store_true")
    args = parser.parse_args()
    if args.search:
        print(json.dumps(search(*args.search, args.switch, args.triple, args.paired_flips),
                         separators=(",",":")))
    else:
        validate_small()
        print("Exact one-box and shell checks passed")
        verify_rows()
        if args.lead:
            verify_lead_rows()
