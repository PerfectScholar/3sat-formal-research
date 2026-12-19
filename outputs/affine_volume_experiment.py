"""Count a union using canonical affine intersections, without listing its points."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from affine_boundary_experiment import Basis
from affine_contraction_experiment import quotient_row
from affine_hall_experiment import reduce_row, row_basis
from affine_union_experiment import Flat, parity


def canonical(equations):
    """Canonical reduced equations for a nonempty affine space, or None."""
    echelon = {}
    for row, bit in equations:
        row, bit = quotient_row(row, bit, echelon)
        if row:
            echelon[row.bit_length() - 1] = (row, bit)
        elif bit:
            return None
    pivots = sorted(echelon)
    for i, pivot in enumerate(pivots):
        row, bit = echelon[pivot]
        for later in pivots[i + 1:]:
            other, value = echelon[later]
            if other & (1 << pivot):
                echelon[later] = other ^ row, value ^ bit
    return tuple(echelon[pivot] for pivot in pivots)


def count_union(pieces, width):
    state = {}
    peak = 0
    checks = 0
    for piece in pieces:
        if piece is None:
            continue
        update = defaultdict(int, state)
        update[piece] += 1
        for prev, coeff in state.items():
            meet = canonical(piece + prev)
            if meet is not None:
                update[meet] -= coeff
            checks += 1
        state = {key: coeff for key, coeff in update.items() if coeff}
        peak = max(peak, len(state))
    return sum(coef * (1 << (width - len(key))) for key, coef in state.items()), state, peak, checks


def factored_complement(pieces, width):
    """Split the equation normals into independent groups before counting."""
    nonempty = [piece for piece in pieces if piece is not None]
    if () in nonempty:
        return 0, 0, 1
    source_rows = [row for piece in nonempty for row, _ in piece]
    echelon = row_basis(source_rows)
    # Every stored provenance has its newest independent source as its top bit.
    selected = sorted(mask.bit_length() - 1 for _, mask in echelon.values())
    basis = row_basis(source_rows[i] for i in selected)
    parent = dict(enumerate(range(len(basis))))

    def root(pivot):
        while parent[pivot] != pivot:
            parent[pivot] = parent[parent[pivot]]
            pivot = parent[pivot]
        return pivot

    converted = []
    for piece in nonempty:
        encoded = tuple((reduce_row(row, basis)[1], bit) for row, bit in piece)
        used = 0
        for row, _ in encoded:
            used |= row
        pivots = [i for i in parent if (1 << i) & used]
        for pivot in pivots[1:]:
            parent[root(pivot)] = root(pivots[0])
        converted.append((pivots[0], encoded))

    coordinates = defaultdict(list)
    for pivot in parent:
        coordinates[root(pivot)].append(pivot)
    groups = defaultdict(list)
    for pivot, equations in converted:
        group = root(pivot)
        encoded = tuple((
            sum(((row >> i) & 1) << j for j, i in enumerate(coordinates[group])), bit
        ) for row, bit in equations)
        groups[group].append(canonical(encoded))

    remaining = 1 << (width - len(basis))
    peak = 0
    for group, component in groups.items():
        rank = len(coordinates[group])
        covered, _, local_size, _ = count_union(component, rank)
        remaining *= (1 << rank) - covered
        peak = max(peak, local_size)
    return remaining, len(groups), peak


def fits(piece, point):
    return piece is not None and all(parity(row, point) == bit for row, bit in piece)


def random_checks(count):
    rng = Random(531418)
    for _ in range(count):
        width = rng.randrange(1, 9)
        raw = [
            [(rng.randrange(1 << width), rng.randrange(2)) for _ in range(rng.randrange(width + 2))]
            for _ in range(rng.randrange(12))
        ]
        pieces = [canonical(eq) for eq in raw]
        values = range(1 << width)
        assert all(fits(piece, p) == all(parity(r, p) == b for r, b in eq)
                   for p in values for eq, piece in zip(raw, pieces))
        expected = sum(any(fits(piece, p) for piece in pieces) for p in values)
        measured, state, _, _ = count_union(pieces, width)
        assert measured == expected
        assert all(canonical(reversed(key)) == key for key in state)
    print(f"arbitrary affine unions compared against exhaustive points={count}")


def cnf_checks(count):
    rng = Random(24051)
    for _ in range(count):
        width = rng.randrange(1, 9)
        clauses = [
            [(1 << rng.randrange(width), rng.randrange(2)) for _ in range(rng.randrange(4))]
            for _ in range(rng.randrange(12))
        ]
        excluded = [canonical((row, 1 ^ bit) for row, bit in clause) for clause in clauses]
        rejected, _, _, _ = count_union(excluded, width)
        expected = sum(
            all(any(parity(row, point) == bit for row, bit in clause) for clause in clauses)
            for point in range(1 << width)
        )
        assert (1 << width) - rejected == expected
        assert factored_complement(excluded, width)[0] == expected
    print(f"arbitrary small 3-CNF model counts checked={count}")


def disjoint_partition():
    matching = [(0, 1), (2, 6), (3, 5), (4, 7)]
    for blocks in (1, 2, 3, 4):
        width = 3 * blocks
        pieces = []
        for case in product(matching, repeat=blocks):
            center = sum(a << (3 * i) for i, (a, _) in enumerate(case))
            directions = Basis((a ^ b) << (3 * i) for i, (a, b) in enumerate(case))
            pieces.append(canonical(Flat(width, center, directions).equations()))
        # The extra dimensions are entirely free and have no explicit points.
        width += 96
        total, state, peak, _ = count_union(pieces, width)
        assert total == 1 << width and len(state) == peak == 4**blocks
        assert set(state.values()) == {1}
        print(f"disjoint partition rank={width}, flats={peak}, exact whole space")


def sparse_path():
    for m in (8, 32, 128):
        width = m.bit_length()
        pieces = [
            canonical(Flat(width, i, Basis([i ^ (i + 1)])).equations())
            for i in range(m)
        ]
        assert all((canonical(a + b) is not None) == (j == i + 1)
                   for (i, a), (j, b) in combinations(enumerate(pieces), 2))
        total, state, peak, _ = count_union(pieces, width + 64)
        assert total == (m + 1) * (1 << 64)
        assert len(state) == peak == 2 * m - 1
        print(f"path pieces={m}, earlier-neighbor bound=1, signed keys={peak}")


def dense_examples():
    for n in (4, 8, 12):
        pieces = [((1 << i, 0),) for i in range(n)]
        total, state, peak, _ = count_union(pieces, n)
        assert total == peak == len(state) == (1 << n) - 1
        assert all(coef == (-1) ** (len(key) + 1) for key, coef in state.items())
        print(f"independent hyperplanes={n}, nonzero intersection keys={peak}")
    pieces = [tuple((1 << i, 0) for i in range(depth)) for depth in range(1, 49)]
    total, state, peak, _ = count_union(pieces, 128)
    assert total == 1 << 127 and len(state) == peak == 1
    print("nested pieces=48, complete overlap graph, signed keys=1")
    n = 256
    tilted = [((1, 0),)] + [
        (((1 << i) ^ (1 << (i - 1)), i % 2),) for i in range(1, n)
    ]
    residual, components, peak = factored_complement(tilted, n)
    assert (residual, components, peak) == (1, n, 1)
    print(f"independent affine normals={n}, components={components}, peak local signed keys={peak}")


def connected_hard_state():
    for n in (3, 4, 5):
        x = tuple(1 << (2 * i) for i in range(n))
        y = tuple(1 << (2 * i + 1) for i in range(n))
        guard = 1 << (2 * n)
        pairs = [((a, 0), (b, 0)) for a, b in zip(x, y)]
        links = [
            canonical(((guard, 0), (x[i], 1), (x[i + 1], 1))) for i in range(n - 1)
        ] + [
            canonical(((guard, 1), (y[i], 1), (y[i + 1], 1))) for i in range(n - 1)
        ]
        pieces = pairs + links
        covered, state, _, _ = count_union(pieces, 2 * n + 1)
        for k in range(1, n + 1):
            for selection in combinations(pairs, k):
                key = canonical(eq for piece in selection for eq in piece)
                assert state[key] == (-1) ** (k + 1)
        models, groups, _ = factored_complement(pieces, 2 * n + 1)
        assert models == (1 << (2 * n + 1)) - covered and models > 0 and groups == 1
        print(f"connected width-three family pairs={n}, surviving pure intersection keys={2**n - 1}")


def main():
    random_checks(600)
    cnf_checks(400)
    disjoint_partition()
    sparse_path()
    dense_examples()
    connected_hard_state()


if __name__ == "__main__":
    main()
