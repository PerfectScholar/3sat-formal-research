"""Replay recursive fixed-signature queries on overlapping affine scopes."""

from dataclasses import dataclass
from random import Random

from affine_boundary_experiment import Basis, Leaf, Split, random_tree, satisfied, scope_tree
from affine_contraction_experiment import quotient_row, row_from_coordinates
from affine_mixed_experiment import Projection, signature


def linear_image(rows, coefficients):
    value = 0
    while coefficients:
        bit = coefficients & -coefficients
        value ^= rows[bit.bit_length() - 1]
        coefficients ^= bit
    return value


def pullback(rows, boundary):
    """Return kernel generators for the map from source coordinates modulo boundary."""
    pivots = {}
    kernel = []
    for index, row in enumerate(rows):
        remainder, _ = boundary.reduce(row)
        coefficients = 1 << index
        while remainder:
            position = remainder.bit_length() - 1
            if position not in pivots:
                pivots[position] = (remainder, coefficients)
                break
            previous, origin = pivots[position]
            remainder ^= previous
            coefficients ^= origin
        else:
            kernel.append(coefficients)
    return kernel


def signature_from_reads(boundary, reads):
    echelon = {}
    for row, bit in reads:
        row, bit = quotient_row(row, bit, echelon)
        if row:
            echelon[row.bit_length() - 1] = row, bit
        else:
            assert not bit
    assert len(echelon) == len(boundary)
    result = 0
    for pivot, row in boundary.pivots.items():
        remainder, bit = quotient_row(row, 0, echelon)
        assert not remainder
        result |= bit << pivot
    return result


@dataclass(frozen=True)
class Join:
    parent: Basis
    source_left: tuple
    source_right: tuple
    projection: Projection
    left: Basis
    right: Basis

    @classmethod
    def build(cls, inside_left, inside_right, parent):
        source_left = tuple(inside_left.pivots.values())
        source_right = tuple(inside_right.pivots.values())
        acquired = pullback(source_left + source_right, parent)
        projection = Projection.from_rows(len(source_left), len(source_right), acquired)
        mask = projection.left_mask
        left = Basis(linear_image(source_left, row & mask) for row in acquired)
        right = Basis(linear_image(source_right, row >> len(source_left)) for row in acquired)
        overlap = len(inside_left.intersection(inside_right))
        assert len(projection.retained) == len(parent) + overlap
        joined = len(inside_left + inside_right)
        free_left, free_right = len(inside_left) - len(left), len(inside_right) - len(right)
        assert joined - len(parent) == free_left + free_right + len(projection.mixed)
        assert max(len(left), len(right)) <= len(parent) + len(projection.mixed)
        return cls(parent, source_left, source_right, projection, left, right)

    def cases(self, target):
        acquired = self.projection.retained
        rows = self.source_left + self.source_right
        pulled = sum(
            self.parent.evaluation(linear_image(rows, row), target) << pivot
            for pivot, row in acquired.pivots.items()
        )
        for left_reads, right_reads in self.projection.branches(pulled):
            left = [
                (linear_image(self.source_left, row), value)
                for row, value in left_reads
            ]
            right = [
                (linear_image(self.source_right, row >> len(self.source_left)), value)
                for row, value in right_reads
            ]
            yield signature_from_reads(self.left, left), signature_from_reads(self.right, right)


@dataclass(frozen=True)
class Plan:
    scope: Basis
    boundary: Basis
    clauses: tuple
    split: "tuple[Join, Plan, Plan] | None"
    nodes: int
    path_rank: int
    paid: int
    free_leaves: int


def prepare(tree, scopes, boundary):
    scope, children = scopes
    if isinstance(tree, Leaf):
        return Plan(scope, boundary, tree.clauses, None, 1, 0, 0, len(scope) - len(boundary))
    info = Join.build(children[0][0], children[1][0], boundary)
    left = prepare(tree.left, children[0], info.left)
    right = prepare(tree.right, children[1], info.right)
    rank = len(info.projection.mixed)
    paid = rank + left.paid + right.paid
    leaves = left.free_leaves + right.free_leaves
    assert paid + leaves == len(scope) - len(boundary)
    return Plan(
        scope, boundary, (), (info, left, right), 1 + left.nodes + right.nodes,
        rank + max(left.path_rank, right.path_rank), paid, leaves,
    )


def query(plan, target):
    if plan.split is None:
        accepted = any(
            sum(plan.scope.evaluation(row, w) << i for i, row in plan.boundary.pivots.items()) == target
            and satisfied(plan.clauses, lambda row: plan.scope.evaluation(row, w))
            for w in plan.scope.signatures()
        )
        return accepted, 1
    info, left, right = plan.split
    calls = 1
    for left_sig, right_sig in info.cases(target):
        left_fits, work = query(left, left_sig)
        calls += work
        if left_fits:
            right_fits, work = query(right, right_sig)
            calls += work
            if right_fits:
                return True, calls
    return False, calls


def exhaustive_checks(count):
    rng = Random(819923)
    tested, successes = 0, 0
    for _ in range(count):
        n = rng.randrange(1, 8)
        clauses = [
            tuple((rng.randrange(1 << n), rng.randrange(2)) for _ in range(rng.randrange(1, 4)))
            for _ in range(rng.randrange(1, 11))
        ]
        tree = random_tree([Leaf((clause,)) for clause in clauses], rng)
        scopes = scope_tree(tree)
        parent = Basis(
            row_from_coordinates(scopes[0], coordinates)
            for coordinates in scopes[0].signatures()
            if rng.randrange(8) == 0
        )
        plan = prepare(tree, scopes, parent)
        exact = {
            signature(parent, x)
            for x in range(1 << n)
            if satisfied(clauses, lambda row: (row & x).bit_count() % 2)
        }
        for target in parent.signatures():
            actual, visits = query(plan, target)
            assert actual == (target in exact)
            assert visits <= plan.nodes * (1 << plan.path_rank)
            successes += actual
            tested += 1
    assert 0 < successes < tested
    print(f"recursive cases={count}, boundary signatures={tested}, accepted={successes}")


def shared_large():
    for n in (8, 32, 96):
        same = Basis(1 << i for i in range(n))
        parent = Basis(1 << i for i in range(1, n))
        info = Join.build(same, same, parent)
        choices = tuple(info.cases(0))
        assert len(choices) == 2 and all(l == r for l, r in choices)
        assert len(info.left) == len(info.right) == n
        print(f"overlap rank={n}, given rank={n - 1}, checks={len(choices)}")


def balanced(leaves):
    if len(leaves) == 1:
        return leaves[0]
    mid = len(leaves) // 2
    return Split(balanced(leaves[:mid]), balanced(leaves[mid:]))


def chain_checks():
    for n in (4, 8, 16, 32, 64):
        leaves = [Leaf((((1 << i, 0), (1 << (i + 1), 1)),)) for i in range(n)]
        linear = leaves[0]
        for leaf in leaves[1:]:
            linear = Split(linear, leaf)
        shallow = balanced(leaves)
        deep = prepare(linear, scope_tree(linear), Basis())
        short = prepare(shallow, scope_tree(shallow), Basis())
        assert deep.paid == short.paid == n - 1
        assert deep.free_leaves == short.free_leaves == 2
        assert deep.path_rank == n - 1
        assert short.path_rank == n.bit_length() - 1
        print(f"chain leaves={n}, paid rank={deep.paid}, path rank={deep.path_rank} or {short.path_rank}")


def main():
    exhaustive_checks(350)
    shared_large()
    chain_checks()


if __name__ == "__main__":
    main()
