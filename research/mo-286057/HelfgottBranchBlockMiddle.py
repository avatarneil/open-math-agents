"""Uniform rational certificates for two independent weak block images."""
from fractions import Fraction as Q

C = Q(257, 256)
SCALE = 10**12


def root(u, v, cutoff):
    """Upper bound on capped root weight, rounded up to units of 1/SCALE."""
    stop = [0] + [(SCALE + b - 1) // b for b in range(1, cutoff + 1)]
    rows = [[0] * (cutoff + 6) for _ in range(101)]
    for a in range(min(100, cutoff), -1, -1):
        row = rows[a]
        row[a] = stop[a]
        if a > 95:
            row[a + 1:cutoff + 1] = stop[a + 1:cutoff + 1]
        for degree in (3, 4, 5):
            if a + degree > 100:
                continue
            after = rows[a + degree]
            for j in range(degree - 1, 0, -1):
                before = [0] * (cutoff + 6)
                for b in range(a + j, cutoff + 1):
                    fresh = max(after[b + 3:b + 6])
                    old = after[b]
                    den = (u if old >= fresh else v) - a - j
                    stay = b - a - j
                    before[b] = (stay * old + (den - stay) * fresh + den - 1) // den
                after = before
            for b in range(a + 1, cutoff + 1):
                row[b] = max(row[b], after[b])
    return Q(max(rows[0][3:6]), SCALE)


def path_scores(u, v, size, upper, lower):
    """Uniform bounds for the kernel scores over a rectangle of profile means."""
    weight = Q(1)
    weighted_loss = Q(0)
    diag = [Q(1), Q(1)]
    loss = [Q(0), Q(0)]
    for d in range(1, min(49, (u - 1) // 2, 2 * v.bit_length()) + 1):
        for start in range(2):
            diag[start] *= upper[(start + d - 1) % 2] * Q(u, u - d + 1)
            side = (start + d) % 2
            excess = 5 - 8 * lower[side]
            loss[start] += (Q(u, u - d + 1) * excess * ((d + 1) // 2) + d % 2) / (u - d)
            weight += 1 / diag[start]
            weighted_loss += loss[start] / diag[start]
        yield C * (Q(u, u - 2 * d) + v / weight + 2 * v * weighted_loss / (weight * size))


def select_lengths(u, v, size, charge, target, cells):
    """Pick a verified length for each box using an exact running score."""
    worst = Q(0)
    lengths = set()
    for i in range(cells):
        for j in range(i, cells):
            lower = (Q(1, 4) + Q(i, 4 * cells), Q(1, 4) + Q(j, 4 * cells))
            upper = tuple(x + Q(1, 4 * cells) for x in lower)
            best, length = min((score + charge, d) for d, score in enumerate(
                path_scores(u, v, size, upper, lower), 1))
            if best >= target:
                return None
            worst = max(worst, best)
            lengths.add(length)
    return worst, min(lengths), max(lengths)


def main():
    small = Q(0)
    for n in range(6, 301):
        p = C * n * root(n, n, n // 2)
        assert p < Q(201, 1000), (n, float(p))
        small = max(small, p)
    print("3–300 full connectivity; disconnection bound", float(small), flush=True)

    u = 301
    while u <= 10**7:
        v = min(10**7, u + max(1, u // 8))
        # Choose the large-cut certificate or the full connectivity certificate.
        size = (u + 9) // 10
        mode = "giant"
        target = Q(1759, 1000)
        charge = Q(0)
        if u < 1900:
            size = min(168, 141 + (u - 300) // 18)
            mode = "connected"
            target = Q(1859, 1000)
            charge = 2 * C * v * root(u, v, size - 1)
        result = select_lengths(u, v, size, charge, target, 8)
        assert result is not None, (u, v, size, float(charge))
        best, d_min, d_max = result
        print(u, v, mode, size, d_min, d_max, float(best), flush=True)
        u = v + 1


if __name__ == "__main__":
    main()
