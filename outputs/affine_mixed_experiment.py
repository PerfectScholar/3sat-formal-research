"""Check projection on mixed directions without enumerating pure signatures."""

from dataclasses import dataclass
from itertools import product
from random import Random

from affine_boundary_experiment import Basis
from affine_contraction_experiment import quotient_row, row_from_coordinates


def evaluate(row, assignment):
    return (row & assignment).bit_count() % 2


def signature(scope, assignment):
    return sum(evaluate(row, assignment) << pivot for pivot, row in scope.pivots.items())


@dataclass(frozen=True)
class Projection:
    retained: Basis
    pure_left: Basis
    pure_right: Basis
    mixed: Basis
    left_mask: int

    @classmethod
    def from_rows(cls, left_dim, right_dim, rows):
        left_mask = (1 << left_dim) - 1
        left = Basis(1 << index for index in range(left_dim))
        right = Basis(1 << index for index in range(left_dim, left_dim + right_dim))
        retained = Basis(rows)
        pure_left = retained.intersection(left)
        pure_right = retained.intersection(right)
        current = pure_left + pure_right
        complement = []
        for row in retained.pivots.values():
            if current.reduce(row)[0]:
                complement.append(row)
                current = current + Basis([row])
        mixed = Basis(complement)
        assert len(pure_left) + len(pure_right) + len(mixed) == len(retained)
        assert len(Basis(row & left_mask for row in retained.pivots.values())) == len(pure_left) + len(mixed)
        assert len(Basis(row & ~left_mask for row in retained.pivots.values())) == len(pure_right) + len(mixed)
        return cls(retained, pure_left, pure_right, mixed, left_mask)

    def branches(self, target):
        pure_left = tuple(
            (row, self.retained.evaluation(row, target)) for row in self.pure_left.pivots.values()
        )
        pure_right = tuple(
            (row, self.retained.evaluation(row, target)) for row in self.pure_right.pivots.values()
        )
        mixed = tuple(
            (pivot, row, self.retained.evaluation(row, target)) for pivot, row in self.mixed.pivots.items()
        )
        for port in self.mixed.signatures():
            reads_left = tuple((row & self.left_mask, (port >> pivot) & 1) for pivot, row, _ in mixed)
            reads_right = tuple(
                (row & ~self.left_mask, bit ^ ((port >> pivot) & 1)) for pivot, row, bit in mixed
            )
            yield pure_left + reads_left, pure_right + reads_right


def some_model(models, reads):
    return any(all(evaluate(row, w) == value for row, value in reads) for w in models)


def finite_checks(rng, count):
    accepted = 0
    tested = 0
    observed = set()
    for _ in range(count):
        left_dim, right_dim = rng.randrange(1, 5), rng.randrange(1, 5)
        rows = [
            rng.randrange(1 << (left_dim + right_dim))
            for _ in range(rng.randrange(left_dim + right_dim + 1))
        ]
        rewriter = Projection.from_rows(left_dim, right_dim, rows)
        observed.add(len(rewriter.mixed))
        left_models = [w for w in range(1 << left_dim) if rng.randrange(3) == 0]
        right_models = [w << left_dim for w in range(1 << right_dim) if rng.randrange(3) == 0]
        expected = {
            signature(rewriter.retained, x | y) for x, y in product(left_models, right_models)
        }
        for target in rewriter.retained.signatures():
            cases = tuple(rewriter.branches(target))
            actual = any(
                some_model(left_models, left) and some_model(right_models, right)
                for left, right in cases
            )
            assert len(cases) == 1 << len(rewriter.mixed)
            assert actual == (target in expected)
            tested += 1
            accepted += actual
    assert 0 < accepted < tested
    assert min(observed) == 0 and max(observed) >= 2
    print(f"projection groups={count}, boundary signatures={tested}, accepted={accepted}")


def consistent(equations):
    basis = {}
    for row, value in equations:
        row, value = quotient_row(row, value, basis)
        if row:
            basis[row.bit_length() - 1] = (row, value)
        elif value:
            return False
    return True


def large_family():
    for n in (4, 16, 64, 128):
        rows = [1 << i for i in range(1, n)] + [1 << i for i in range(n + 1, 2 * n)]
        rows.append(1 ^ (1 << n))
        rewriter = Projection.from_rows(n, n, rows)
        left_equations = ((3, 0),)
        right_equations = ((3 << n, 0),)
        assert len(rewriter.retained) == 2 * n - 1 and len(rewriter.mixed) == 1
        for assignment, expected in ((0, True), (1, False)):
            target = signature(rewriter.retained, assignment)
            cases = tuple(rewriter.branches(target))
            assert len(cases) == 2
            assert any(
                consistent(left_equations + left) and consistent(right_equations + right)
                for left, right in cases
            ) == expected
        print(f"retained rank={len(rewriter.retained)}, mixed cases=2")


def rectangle_checks():
    for rank in range(4):
        domain = 1 << rank
        whole = (1 << domain) - 1
        positives = [(1 << index, 1 << index) for index in range(domain)]
        negatives = [(subset, whole ^ subset) for subset in range(whole + 1)]
        assert all(a & b for a, b in positives)
        assert all(not (a & b) for a, b in negatives)
        assert all(
            not ((a & d) and (c & b))
            for i, (a, b) in enumerate(positives)
            for c, d in positives[i + 1:]
        )
        assert all(
            (a & d) or (c & b)
            for i, (a, b) in enumerate(negatives)
            for c, d in negatives[i + 1:]
        )
    print("rectangle lower-bound examples checked at mixed ranks zero through three")


def expand_periodically(starts, period):
    shifts = [row_from_coordinates(period, code) for code in period.signatures()]
    return {start ^ shift for start, shift in product(starts, shifts)}


def periodic_checks():
    rng = Random(94016)
    for _ in range(180):
        dimension = rng.randrange(1, 7)
        ambient = range(1 << dimension)
        left_period = Basis(rng.choice(ambient) for _ in range(rng.randrange(dimension + 1)))
        right_period = Basis(rng.choice(ambient) for _ in range(rng.randrange(dimension + 1)))
        left = expand_periodically([rng.choice(ambient) for _ in range(rng.randrange(5))], left_period)
        right = expand_periodically([rng.choice(ambient) for _ in range(rng.randrange(5))], right_period)
        exact = {a ^ b for a, b in product(left, right)}
        quotient = left_period + right_period
        images_left = {quotient.reduce(x)[0] for x in left}
        images_right = {quotient.reduce(x)[0] for x in right}
        quotient_sum = {a ^ b for a, b in product(images_left, images_right)}
        assert exact == {target for target in ambient if quotient.reduce(target)[0] in quotient_sum}
        assert len({quotient.reduce(target)[0] for target in ambient}) == 1 << (dimension - len(quotient))
    triangle = {0, 1, 2}
    periods = {shift for shift in range(4) if {x ^ shift for x in triangle} == triangle}
    assert periods == {0}
    assert {a ^ b for a, b in product(triangle, triangle)} == set(range(4))
    print("period quotient checked for 180 pairs; two aperiodic fibers can sum to the full space")


def main():
    finite_checks(Random(225018), 500)
    large_family()
    rectangle_checks()
    periodic_checks()


if __name__ == "__main__":
    main()
