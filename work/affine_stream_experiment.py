"""Stream exact signed affine model counts through shrinking suffix scopes."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from random import Random

from affine_boundary_experiment import Basis, restrict, satisfied
from affine_contraction_experiment import quotient_row
from affine_hall_experiment import reduce_row, row_basis, set_bits
from affine_volume_experiment import canonical, fits


def add_rows(space, rows):
    updated = Basis()
    updated.pivots = space.pivots.copy()
    for row in rows:
        remainder, _ = updated.reduce(row)
        if remainder:
            updated.pivots[remainder.bit_length() - 1] = remainder
    return updated


def suffix_spaces(formula):
    result = [Basis()]
    for clause in reversed(formula):
        result.append(add_rows(result[-1], (row for row, _ in clause)))
    return list(reversed(result))


@dataclass(frozen=True)
class Projection:
    forgotten: int
    normals: Basis
    tracking: dict
    output_pivots: tuple
    identity: bool

    @classmethod
    def from_spaces(cls, here, future):
        pivots = tuple(future.pivots)
        if here.pivots == future.pivots:
            return cls(0, Basis(), {}, pivots, True)
        rows = []
        for pivot in pivots:
            remainder, encoded = here.reduce(future.pivots[pivot])
            assert not remainder
            rows.append(encoded)
        return cls(len(here) - len(future), Basis(rows), row_basis(rows), pivots, False)

    def transfer(self, key):
        if self.identity:
            return key, 1
        old_normals = Basis(row for row, _ in key)
        intersection = old_normals.intersection(self.normals)
        old_value = {row.bit_length() - 1: (row, bit) for row, bit in key}
        equations = []
        for row in intersection.pivots.values():
            remainder, coefficients = reduce_row(row, self.tracking)
            absent, bit = quotient_row(row, 0, old_value)
            assert not remainder and not absent
            output = sum(1 << self.output_pivots[j] for j in set_bits(coefficients))
            equations.append((output, bit))
        image = canonical(equations)
        assert image is not None
        fibre_dimension = self.forgotten - len(key) + len(image)
        assert 0 <= fibre_dimension <= self.forgotten
        return image, 1 << fibre_dimension


def state_value(state, point):
    return sum(weight for equations, weight in state.items() if fits(equations, point))


def signature(space, point):
    return sum(((row & point).bit_count() % 2) << pos for pos, row in space.pivots.items())


def count_models(formula, dimensions, audit=False):
    spaces = suffix_spaces(formula)
    whole = len(spaces[0])
    state = {(): 1 << (dimensions - whole)}
    past = Basis()
    peak, max_frontier, tested = 1, 0, 0
    if audit:
        surviving = list(range(1 << dimensions))
    for i, clause in enumerate(formula):
        here, future = spaces[i:i + 2]
        rejection = []
        for row, bit in clause:
            unobserved, normal = here.reduce(row)
            assert not unobserved
            rejection.append((normal, bit ^ 1))
        reject = canonical(rejection)
        projection = Projection.from_spaces(here, future)
        assert projection.forgotten <= len(clause)
        output = defaultdict(int)
        for key, w in state.items():
            image, fibre = projection.transfer(key)
            output[image] += w * fibre
            if reject is not None:
                meet = canonical(key + reject)
                if meet is not None:
                    image, fibre = projection.transfer(meet)
                    output[image] -= w * fibre
        state = {key: value for key, value in output.items() if value}
        peak = max(peak, len(state))
        past = add_rows(past, (row for row, _ in clause))
        frontier = len(past) + len(future) - whole
        max_frontier = max(max_frontier, frontier)
        assert all(len(key) <= frontier for key in state)
        if audit:
            surviving = [x for x in surviving
                         if satisfied((clause,), lambda row: (row & x).bit_count() % 2)]
            expected = Counter(signature(future, x) for x in surviving)
            for y in future.signatures():
                assert state_value(state, y) == expected[y]
                tested += 1
    assert not set(state) - {()}
    return state.get((), 0), peak, max_frontier, tested


def dense_frontier(formula, dimensions):
    spaces = suffix_spaces(formula)
    frontier = Basis()
    counts = {0: 1 << (dimensions - len(spaces[0]))}
    visited = 0
    for i, clause in enumerate(formula):
        joint = add_rows(frontier, (row for row, _ in clause))
        next_frontier = joint.intersection(spaces[i + 1])
        to_current = joint.restriction_to(frontier)
        to_next = joint.restriction_to(next_frontier)
        result = defaultdict(int)
        visited += 1 << len(joint)
        assert len(joint) <= len(frontier) + len(clause)
        for assignment in joint.signatures():
            previous = counts.get(restrict(assignment, to_current), 0)
            if previous and any(joint.evaluation(row, assignment) == bit for row, bit in clause):
                result[restrict(assignment, to_next)] += previous
        frontier = next_frontier
        counts = result
    assert not len(frontier)
    return counts.get(0, 0), visited


def random_checks(count):
    rng = Random(112358)
    tested = 0
    for _ in range(count):
        dim = rng.randrange(1, 9)
        formula = [
            tuple((rng.randrange(1 << dim), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(11))
        ]
        volume, _, _, comparisons = count_models(formula, dim, audit=True)
        assert volume == sum(
            satisfied(formula, lambda row: (row & x).bit_count() % 2)
            for x in range(1 << dim)
        )
        assert dense_frontier(formula, dim)[0] == volume
        tested += comparisons
    print(f"random affine formulas={count}, exhaustive intermediate weights={tested}")


def connected_chain(n, interleaved):
    x = tuple(1 << (2 * i) for i in range(n))
    y = tuple(1 << (2 * i + 1) for i in range(n))
    z = 1 << (2 * n)
    pairs = [((a, 1), (b, 1)) for a, b in zip(x, y)]
    first = [((z, 1), (x[i], 0), (x[i + 1], 0)) for i in range(n - 1)]
    second = [((z, 0), (y[i], 0), (y[i + 1], 0)) for i in range(n - 1)]
    if not interleaved:
        return pairs + first + second
    return [clause for triple in zip(pairs, first, second) for clause in triple] + [pairs[-1]]


def reference_chain(n):
    zero, one = 1, 0
    for _ in range(n):
        zero, one = zero + one, 2 * zero
    return 2 * (zero + one)


def chain_checks():
    for n in (4, 6, 8):
        early, early_peak, early_frontier, _ = count_models(connected_chain(n, True), 2 * n + 1)
        late, late_peak, late_frontier, _ = count_models(connected_chain(n, False), 2 * n + 1)
        assert early == late == reference_chain(n)
        assert late_peak >= 1 << n
        print(f"pairs={n}, interleaved keys={early_peak} at rank={early_frontier}, "
              f"grouped keys={late_peak} at rank={late_frontier}")
    for n in (16, 32, 64, 128):
        formula = connected_chain(n, True)
        result, peak, frontier, _ = count_models(formula, 2 * n + 1)
        dense, candidates = dense_frontier(formula, 2 * n + 1)
        assert result == dense
        assert result == reference_chain(n)
        assert frontier <= 4
        assert candidates <= len(formula) * (1 << (frontier + 3))
        print(f"pairs={n}, rank={frontier}, interleaved keys={peak}, dense visits={candidates}")


def main():
    random_checks(400)
    chain_checks()


if __name__ == "__main__":
    main()
