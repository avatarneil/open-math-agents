#!/usr/bin/env python3
"""Eliminate pair types using simultaneous cylinder constraints around two anchors.

For an s-edge design every prescribed s-edge partial matching F has
inclusion probability p = 1 / [(2m-1)(2m-3)...(2m-2s+1)]. If an IID
design has pair types in A and X,Y are supported anchors of relative type
rho, its entire support must lie in the intersection of the A-neighborhoods
of X and Y. We enumerate that intersection for a representative anchor pair.
The anchors can be canonicalized since pair type classifies ordered pairs
up to relabeling. No symmetry of the law is required.

For a set of cylinders O, let h_O(Z) count those contained in Z. Then
E[h_O] = p |O|. We group cylinders using explicit symmetries of the anchor
pair and search for separating integer coefficients y_O. The check is exact:

    sum_O y_O |O| / denominator(p) > max_allowed Z sum_O y_O h_O(Z).

Floating point is used only to propose the coefficients. Every allowed Z
is checked through its exact integer count vector. Each verified separation
eliminates rho. Eliminating the identity type refutes the original allowed
type set since any positive-weight sample is paired with itself positively.
At a fixed point, the surviving local tests do not construct an IID design.

With relative error epsilon on each cylinder, the same certificate applies
if its gap exceeds epsilon * sum_O |y_O| |O| / denominator(p).
Dividing that effective gap by the maximum excess score of any matching
gives a lower bound eta on the probability that a fresh sample leaves
the common neighborhood of anchors of type rho. Hence the probability
of type rho is at most 2/eta times the mass outside the current allowed
types, by a union bound on the two anchor-to-sample pairs. We propagate
this estimate through the rounds to give a bound on the original cap
violation probability.

The optional final spectral check combines the remaining types with the
positive spherical coefficients of an IID inner distribution. It also
uses the cylinder-orbit averages about one anchor, allowing a relative
error bound in those constraints. Its proposed dual and every positive
semidefinite kernel used by the dual are rechecked exactly.

The default run (m=6, strength=2, cap=5) certifies that some pair has
an alternating Hamiltonian cycle. The same certificate works for
relative error below 25/3376. On 14 vertices, the method rules out cap 4
but has no certificate at cap 6.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, prod

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, eye, hstack, vstack

from MatchingAssociationBounds import verify, zonal_spherical
from MatchingDesignCheck import perfect_matchings


def alternating_blocks(red, blue):
    """Return the oriented starting endpoint of each red edge, by block."""
    unseen = set(range(len(red)))
    blocks = []
    while unseen:
        start = min(unseen)
        point = start
        block = []
        while True:
            block.append(point)
            unseen.remove(point)
            unseen.remove(red[point])
            point = blue[red[point]]
            if point == start:
                break
        blocks.append(tuple(block))
    return blocks


def pair_type(left, right):
    n = len(left)
    seen = 0
    parts = []
    for start in range(n):
        if seen & (1 << start):
            continue
        point = start
        size = 0
        while True:
            partner = left[point]
            seen |= (1 << point) | (1 << partner)
            size += 1
            point = right[partner]
            if point == start:
                break
        parts.append(size)
    return tuple(sorted(parts, reverse=True))


def anchor_generators(red, blue):
    n = len(red)
    by_length = defaultdict(list)
    generators = []
    for block in alternating_blocks(red, blue):
        by_length[len(block)].append(block)
        rotation = list(range(n))
        reflection = list(range(n))
        for j, point in enumerate(block):
            shifted = block[(j + 1) % len(block)]
            reflected = block[-j]
            rotation[point] = shifted
            rotation[red[point]] = red[shifted]
            reflection[point] = red[reflected]
            reflection[red[point]] = reflected
        if len(block) > 1:
            generators.append(tuple(rotation))
        generators.append(tuple(reflection))
    for group in by_length.values():
        for left, right in zip(group, group[1:]):
            swap = list(range(n))
            for a, b in zip(left, right):
                swap[a], swap[b] = b, a
                swap[red[a]], swap[red[b]] = red[b], red[a]
            generators.append(tuple(swap))
    for g in generators:
        assert sorted(g) == list(range(n))
        assert all(g[red[i]] == red[g[i]] for i in range(n))
        assert all(g[blue[i]] == blue[g[i]] for i in range(n))
    return generators


def orbit_labels(cylinders, red, blue):
    n = len(red)
    edge_maps = []
    for generator in anchor_generators(red, blue):
        edge_map = {}
        for i, j in combinations(range(n), 2):
            u, v = sorted((generator[i], generator[j]))
            edge_map[i * n + j] = u * n + v
        edge_maps.append(edge_map)
    orbit = [-1] * len(cylinders)
    sizes = []
    for cylinder, idx in cylinders.items():
        if orbit[idx] != -1:
            continue
        label = len(sizes)
        orbit[idx] = label
        queue = [cylinder]
        for item in queue:
            for edge_map in edge_maps:
                image = tuple(sorted(edge_map[edge] for edge in item))
                image_idx = cylinders[image]
                if orbit[image_idx] == -1:
                    orbit[image_idx] = label
                    queue.append(image)
                else:
                    assert orbit[image_idx] == label
        sizes.append(len(queue))
    return orbit, sizes


class PairConstraints:
    def __init__(self, m, strength):
        self.m = m
        self.n = 2 * m
        self.strength = strength
        self.denominator = prod(2 * m - 2 * j - 1 for j in range(strength))
        self.matchings = list(perfect_matchings(self.n))
        self.red = self.matchings[0]
        self.cylinders = {}
        self.matching_cylinders = []
        self.profiles = []
        self.representative = {}
        for matching in self.matchings:
            shape = pair_type(self.red, matching)
            self.profiles.append(shape)
            self.representative.setdefault(shape, matching)
            edges = [i * self.n + j for i, j in enumerate(matching) if i < j]
            row = tuple(self.cylinders.setdefault(c, len(self.cylinders))
                        for c in combinations(edges, strength))
            self.matching_cylinders.append(row)
        assert len(self.matchings) == prod(range(1, self.n, 2))
        assert len(self.cylinders) == comb(m, strength) * self.denominator
        self._anchor_cache = {}
        self._types_cache = {}

    def types_against(self, anchor):
        if anchor not in self._types_cache:
            blue = self.representative[anchor]
            self._types_cache[anchor] = [pair_type(blue, candidate)
                                         for candidate in self.matchings]
        return self._types_cache[anchor]

    def anchor_data(self, shape):
        if shape not in self._anchor_cache:
            blue = self.representative[shape]
            orbit, sizes = orbit_labels(self.cylinders, self.red, blue)
            self._anchor_cache[shape] = (
                sizes,
                self.types_against(shape),
                [tuple(sorted(Counter(orbit[i] for i in row).items()))
                 for row in self.matching_cylinders],
            )
        return self._anchor_cache[shape]

    def separation(self, anchor, allowed):
        sizes, types, columns = self.anchor_data(anchor)
        vectors = set()
        allowed_count = 0
        for left_type, right_type, counts in zip(self.profiles, types, columns):
            if left_type in allowed and right_type in allowed:
                vectors.add(counts)
                allowed_count += 1
        assert vectors, "the anchor pair itself should be allowed"
        vectors = sorted(vectors)
        rows = len(sizes)
        data, indices, col_ends = [], [], [0]
        for vector in vectors:
            for row, count in vector:
                indices.append(row)
                data.append(count)
            col_ends.append(len(data))
        observed = csc_matrix((data, indices, col_ends), shape=(rows, len(vectors)))
        # Projection on the simplex with L1 residual on the cylinder equations.
        system = vstack((hstack((observed, eye(rows), -eye(rows))),
                         csc_matrix([[1.0] * len(vectors) + [0.0] * (2 * rows)])))
        target = [x / self.denominator for x in sizes] + [1.0]
        result = linprog([0.0] * len(vectors) + [1.0] * (2 * rows), A_eq=system,
                         b_eq=target, bounds=(0, None), method="highs")
        if not result.success:
            raise RuntimeError(result.message)
        if result.fun <= 1e-9:
            return allowed_count, len(vectors), None
        dual = result.eqlin.marginals[:rows]
        for scale in (1, 2, 3, 6, 12, 24, 100, 1000, 1_000_000):
            coefficients = [round(scale * x) for x in dual]
            uniform = sum(y * size for y, size in zip(coefficients, sizes))
            maximum = max(sum(coefficients[i] * count for i, count in vector)
                          for vector in vectors)
            gap = uniform - self.denominator * maximum
            if gap > 0:
                norm = sum(abs(y) * size for y, size in zip(coefficients, sizes))
                ambient_max = max(sum(coefficients[i] * count for i, count in vector)
                                  for vector in set(columns))
                excess = self.denominator * (ambient_max - maximum)
                assert excess > 0
                return allowed_count, len(vectors), {
                    "gap": Fraction(gap, scale * self.denominator),
                    "epsilon_limit": Fraction(gap, norm),
                    "escape_zero": Fraction(gap, excess),
                    "escape_error": Fraction(norm, excess),
                }
        return allowed_count, len(vectors), None


def eliminate(problem, allowed, epsilon, rounds):
    identity = (1,) * problem.m
    allowed = set(allowed)
    iteration = 0
    mass_multiplier = Fraction(1)
    cap_bound = None
    while identity in allowed and (rounds is None or iteration < rounds):
        iteration += 1
        print(f"Round {iteration}, {len(allowed)} types", flush=True)
        remove = set()
        round_multiplier = Fraction(1)
        for shape in sorted(allowed):
            count, vectors, proof = problem.separation(shape, allowed)
            if proof is None:
                status = "no certificate"
            elif epsilon < proof["epsilon_limit"]:
                remove.add(shape)
                eta = proof["escape_zero"] - epsilon * proof["escape_error"]
                if shape == identity:
                    # Use the very same X as both anchors, so only one bad event is counted.
                    cap_bound = eta / mass_multiplier
                else:
                    round_multiplier += 2 / eta
                status = (f'eliminate, gap={proof["gap"]}, '
                          f'valid for epsilon<{proof["epsilon_limit"]}')
            else:
                status = f'certificate requires epsilon<{proof["epsilon_limit"]}'
            print(f"  {shape}: {count} allowed matchings, {vectors} vectors, {status}", flush=True)
        if not remove:
            break
        mass_multiplier *= round_multiplier
        allowed -= remove
    if identity not in allowed:
        print("Original cap is impossible for an IID design.")
    else:
        print(f"Remaining types: {sorted(allowed)}")
    return allowed, mass_multiplier, cap_bound


def verify_psd_kernels(problem, kernels):
    """Verify K^2 = lambda K, lambda > 0, by exact intersection counts."""
    identity = (1,) * problem.m
    census = Counter(problem.profiles)
    lambdas = [sum(n * f[shape] ** 2 for shape, n in census.items()) for f in kernels]
    assert all(lam > 0 for lam in lambdas)
    assert all(f[identity] == 1 for f in kernels)
    for shape in problem.representative:
        intersections = Counter(zip(problem.profiles, problem.types_against(shape)))
        for f, lam in zip(kernels, lambdas):
            product = sum(n * f[a] * f[b] for (a, b), n in intersections.items())
            assert product == lam * f[shape]


def spectral_separation(problem, allowed, epsilon):
    """Lower-bound the mass outside allowed types by a checked rational dual."""
    m = problem.m
    parts, omega = zonal_spherical(m)
    verify(m, parts, omega)
    nontrivial = [nu for nu in parts if nu != (m,)]
    sizes, _, columns = problem.anchor_data((1,) * m)
    radial = {}
    for shape, column in zip(problem.profiles, columns):
        assert radial.setdefault(shape, column) == column
    radial = {
        shape: [dict(column).get(i, 0) for i in range(len(sizes))]
        for shape, column in radial.items()
    }
    moment = np.array([radial[shape] for shape in parts], dtype=float).T
    target = [Fraction(size, problem.denominator) for size in sizes]
    spectral = np.array([[float(omega[nu][shape]) for shape in parts]
                         for nu in nontrivial])
    cost = [int(shape not in allowed) for shape in parts]
    upper = [float((1 + epsilon) * q) for q in target]
    lower = [float((1 - epsilon) * q) for q in target]
    result = linprog(cost, A_ub=np.vstack((-spectral, moment, -moment)),
                     b_ub=[0.0] * len(nontrivial) + upper + [-x for x in lower],
                     A_eq=[np.ones(len(parts))], b_eq=[1.0], bounds=(0, None), method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    dual = result.ineqlin.marginals
    spectral_dual, rest = dual[:len(nontrivial)], dual[len(nontrivial):]
    moment_dual = rest[:len(sizes)] - rest[len(sizes):]
    for scale in (1, 2, 3, 6, 12, 24, 100, 1000, 1_000_000):
        zs = [max(0, round(-z * scale)) for z in spectral_dual]
        ys = [round(y * scale) for y in moment_dual]
        residual = min(
            scale * c - sum(z * omega[nu][shape] for z, nu in zip(zs, nontrivial) if z)
            - sum(y * count for y, count in zip(ys, radial[shape]))
            for shape, c in zip(parts, cost)
        )
        intercept = residual + sum(y * q for y, q in zip(ys, target))
        error_scale = sum(abs(y) * q for y, q in zip(ys, target))
        bound = (intercept - epsilon * error_scale) / scale
        if bound > 0:
            verify_psd_kernels(problem, [omega[nu] for z, nu in zip(zs, nontrivial) if z])
            threshold = intercept / error_scale if error_scale else None
            return bound, threshold
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--m", type=int, default=6)
    parser.add_argument("--strength", type=int, default=2, help="number of prescribed edges")
    parser.add_argument("--cap", type=int, default=5, help="largest allowed half-length")
    parser.add_argument("--epsilon", type=Fraction, default=Fraction(0))
    parser.add_argument("--rounds", type=int)
    parser.add_argument("--no-spectral", action="store_true", help="skip the final spectral test")
    args = parser.parse_args()
    if not 1 <= args.strength <= args.m or not 1 <= args.cap <= args.m:
        parser.error("strength and cap must be between 1 and m")
    if not 0 <= args.epsilon < 1:
        parser.error("epsilon must be between 0 (inclusive) and 1")
    problem = PairConstraints(args.m, args.strength)
    allowed = {shape for shape in problem.representative if shape[0] <= args.cap}
    remaining, multiplier, cap_bound = eliminate(problem, allowed, args.epsilon, args.rounds)
    if (1,) * args.m in remaining and not args.no_spectral:
        certificate = spectral_separation(problem, remaining, args.epsilon)
        if certificate is None:
            print("No combined spectral certificate.")
        else:
            bound, threshold = certificate
            print(f"Combined spectral certificate: mass outside remaining types >= {bound}")
            if threshold is not None:
                print(f"Spectral step valid for epsilon<{threshold}")
            print("Original cap is impossible for an IID design.")
            cap_bound = bound / multiplier
    if cap_bound is not None:
        print(f"P(original cap exceeded) >= {cap_bound} ({float(cap_bound):.6g})")


if __name__ == "__main__":
    main()
