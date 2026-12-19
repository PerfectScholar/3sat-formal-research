"""Replay affine-cover joins, exact pair fusion, and small representation gaps."""

from dataclasses import dataclass
from itertools import combinations, product
from random import Random

from affine_boundary_experiment import Basis
from affine_contraction_experiment import quotient_row
from affine_overlap_experiment import linear_image


def parity(row, point):
    return (row & point).bit_count() % 2


def evaluate(rows, point):
    return sum(parity(row, point) << i for i, row in enumerate(rows))


@dataclass(frozen=True)
class Flat:
    width: int
    center: int
    directions: Basis

    def has(self, point):
        return not self.directions.reduce(self.center ^ point)[0]

    def image(self, rows):
        return Flat(
            len(rows), evaluate(rows, self.center),
            Basis(evaluate(rows, vector) for vector in self.directions.pivots.values()),
        )

    def equations(self):
        orthogonal = solve(self.width, ((row, 0) for row in self.directions.pivots.values()))
        return tuple(
            (row, parity(row, self.center)) for row in orthogonal.directions.pivots.values()
        )


def solve(width, equations):
    echelon = {}
    for row, bit in equations:
        row, bit = quotient_row(row, bit, echelon)
        if row:
            echelon[row.bit_length() - 1] = row, bit
        elif bit:
            return None
    ascending = sorted(echelon.items())

    def assign(free, homogeneous):
        point = free
        for pivot, (row, value) in ascending:
            desired = 0 if homogeneous else value
            if parity(row, point) != desired:
                point |= 1 << pivot
        return point

    center = assign(0, False)
    return Flat(
        width, center,
        Basis(assign(1 << index, True) for index in range(width) if index not in echelon),
    )


def pulled_reads(flat, test):
    return [(linear_image(test, row), bit) for row, bit in flat.equations()]


def join_project(input_width, left, right, ports_left, ports_right, outputs):
    left_reads = [pulled_reads(flat, ports_left) for flat in left]
    right_reads = [pulled_reads(flat, ports_right) for flat in right]
    result = []
    for a, b in product(left_reads, right_reads):
        meet = solve(input_width, a + b)
        if meet is not None:
            result.append(meet.image(outputs))
    return result


def contains_flat(outer, inner):
    return outer.has(inner.center) and all(
        not outer.directions.reduce(row)[0] for row in inner.directions.pivots.values()
    )


def fuse(left, right):
    if contains_flat(left, right):
        return left
    if contains_flat(right, left):
        return right
    if len(left.directions) == len(right.directions) and all(
        not left.directions.reduce(row)[0] for row in right.directions.pivots.values()
    ):
        return Flat(left.width, left.center, left.directions + Basis([left.center ^ right.center]))
    return None


def normalize(pieces):
    pieces = list(pieces)
    while True:
        for i, j in combinations(range(len(pieces)), 2):
            merged = fuse(pieces[i], pieces[j])
            if merged is not None:
                pieces[i] = merged
                pieces.pop(j)
                break
        else:
            return pieces


def random_cover(width, rng):
    return [
        Flat(width, rng.randrange(1 << width), Basis(
            rng.randrange(1 << width) for _ in range(rng.randrange(width + 1))
        ))
        for _ in range(rng.randrange(5))
    ]


def brute_checks(count):
    rng = Random(911412)
    for _ in range(count):
        n, l, r, t = (rng.randrange(1, 7) for _ in range(4))
        left, right = random_cover(l, rng), random_cover(r, rng)
        ports_l, ports_r, targets = (
            tuple(rng.randrange(1 << n) for _ in range(arity)) for arity in (l, r, t)
        )
        exact = {
            evaluate(targets, x) for x in range(1 << n)
            if any(a.has(evaluate(ports_l, x)) for a in left)
            and any(b.has(evaluate(ports_r, x)) for b in right)
        }
        projection = join_project(n, left, right, ports_l, ports_r, targets)
        assert len(projection) <= len(left) * len(right)
        result = normalize(projection)
        assert exact == {y for y in range(1 << t) if any(flat.has(y) for flat in result)}
    print(f"merge/projection cases against exhaustive search={count}")


def fusion_checks():
    points = range(8)
    flats = {}
    for size in range(8):
        for rows in combinations(range(1, 8), size):
            span = Basis(rows)
            for c in points:
                flat = Flat(3, c, span)
                flats[frozenset(w for w in points if flat.has(w))] = flat
    assert len(flats) == 51
    for a, b in product(flats, repeat=2):
        merged = fuse(flats[a], flats[b])
        assert (merged is not None) == (a | b in flats)
        if merged is not None:
            assert frozenset(x for x in points if merged.has(x)) == a | b
    print(f"exhaustive two-flat fusion cases={len(flats) ** 2}")


def high_rank():
    for n in (16, 64, 255):
        identity = tuple(1 << i for i in range(n))
        indices = set(range(n))
        first = set(range(n // 2))
        second = indices - first
        moved = (first - {0}) | {n // 2}
        other = indices - moved
        left = [Flat(n, 0, Basis(identity[i] for i in group)) for group in (first, second)]
        right = [Flat(n, 0, Basis(identity[i] for i in group)) for group in (moved, other)]
        projected = normalize(join_project(n, left, right, identity, identity, identity))
        blocks = [a & b for a, b in product((first, second), (moved, other))]
        assert len(projected) == len(blocks) == 4 and all(blocks)
        for expected in blocks:
            assert any(
                f.center == 0 and set(f.directions.pivots.values()) == {identity[i] for i in expected}
                for f in projected
            )
        assert len(Basis(v for f in projected for v in f.directions.pivots.values())) == n
        print(f"boundary rank={n}, pairs inspected=4, affine output pieces=4")


def fusion_fixed_point():
    matching = [(0, 1), (2, 6), (3, 5), (4, 7)]
    for blocks in (1, 2, 3):
        pieces = []
        for pick in product(matching, repeat=blocks):
            center = sum(a << (3 * i) for i, (a, _) in enumerate(pick))
            direction = Basis((a ^ b) << (3 * i) for i, (a, b) in enumerate(pick))
            pieces.append(Flat(3 * blocks, center, direction))
        assert all(sum(f.has(x) for f in pieces) == 1 for x in range(1 << (3 * blocks)))
        assert len(normalize(pieces)) == len(pieces) == 4**blocks
        print(f"full space rank={3 * blocks}, greedy fixed point pieces={len(pieces)}, optimum=1")


def main():
    brute_checks(500)
    fusion_checks()
    high_rank()
    fusion_fixed_point()


if __name__ == "__main__":
    main()
