"""Replay the affine scope recursion and compare it with exhaustive assignments."""

from dataclasses import dataclass
from random import Random


class Basis:
    """Echelon basis with coordinates indexed by ambient pivot positions."""

    def __init__(self, rows=()):
        self.pivots = {}
        for row in rows:
            remainder, _ = self.reduce(row)
            if remainder:
                self.pivots[remainder.bit_length() - 1] = remainder

    def reduce(self, row):
        coordinates = 0
        for pivot in sorted(self.pivots, reverse=True):
            if row & (1 << pivot):
                row ^= self.pivots[pivot]
                coordinates |= 1 << pivot
        return row, coordinates

    def __len__(self):
        return len(self.pivots)

    def __add__(self, other):
        return Basis((*self.pivots.values(), *other.pivots.values()))

    def intersection(self, other):
        """Find the kernel of reduction modulo self on the other basis."""
        projected_pivots = {}
        common_rows = []
        for original in other.pivots.values():
            remainder, _ = self.reduce(original)
            while remainder:
                pivot = remainder.bit_length() - 1
                if pivot not in projected_pivots:
                    projected_pivots[pivot] = (remainder, original)
                    break
                prior, combination = projected_pivots[pivot]
                remainder ^= prior
                original ^= combination
            else:
                common_rows.append(original)
        return Basis(common_rows)

    def evaluation(self, ambient_row, signature):
        remainder, coordinates = self.reduce(ambient_row)
        assert not remainder
        return (coordinates & signature).bit_count() % 2

    def signatures(self):
        pivots = tuple(self.pivots)
        for dense in range(1 << len(pivots)):
            yield sum(((dense >> index) & 1) << pivot for index, pivot in enumerate(pivots))

    def restriction_to(self, smaller):
        coordinates = []
        for pivot, row in smaller.pivots.items():
            remainder, combination = self.reduce(row)
            assert not remainder
            coordinates.append((pivot, combination))
        return tuple(coordinates)


def restrict(signature, coordinates):
    return sum(((signature & row).bit_count() % 2) << pivot for pivot, row in coordinates)


@dataclass(frozen=True)
class Leaf:
    clauses: tuple


@dataclass(frozen=True)
class Split:
    left: "Leaf | Split"
    right: "Leaf | Split"


def scope_tree(tree):
    if isinstance(tree, Leaf):
        return Basis(row for clause in tree.clauses for row, _ in clause), None
    left, right = scope_tree(tree.left), scope_tree(tree.right)
    return left[0] + right[0], (left, right)


def satisfied(clauses, evaluate):
    return all(any(evaluate(row) == bit for row, bit in clause) for clause in clauses)


@dataclass(frozen=True)
class Table:
    scope: Basis
    accepted: set
    candidates: int
    boundary_rank: int
    join_rank: int


def build_table(tree, scopes, outside):
    current, children = scopes
    boundary = current.intersection(outside)
    if isinstance(tree, Leaf):
        projection = current.restriction_to(boundary)
        accepted = {
            restrict(sig, projection)
            for sig in current.signatures()
            if satisfied(tree.clauses, lambda row: current.evaluation(row, sig))
        }
        return Table(boundary, accepted, 1 << len(current), len(boundary), 0)

    left_scope, right_scope = children
    left = build_table(tree.left, left_scope, right_scope[0] + outside)
    right = build_table(tree.right, right_scope, left_scope[0] + outside)
    joint = left.scope + right.scope
    to_left = joint.restriction_to(left.scope)
    to_right = joint.restriction_to(right.scope)
    to_boundary = joint.restriction_to(boundary)
    accepted = {
        restrict(sig, to_boundary)
        for sig in joint.signatures()
        if restrict(sig, to_left) in left.accepted and restrict(sig, to_right) in right.accepted
    }
    return Table(
        boundary,
        accepted,
        (1 << len(joint)) + left.candidates + right.candidates,
        max(len(boundary), left.boundary_rank, right.boundary_rank),
        max(len(joint), left.join_rank, right.join_rank),
    )


def decide(tree):
    table = build_table(tree, scope_tree(tree), Basis())
    assert table.accepted <= {0}
    return bool(table.accepted), table


def brute(clauses, ambient_rank):
    return any(
        satisfied(clauses, lambda row: (row & witness).bit_count() % 2)
        for witness in range(1 << ambient_rank)
    )


def random_tree(leaves, rng):
    if len(leaves) == 1:
        return leaves[0]
    split = rng.randrange(1, len(leaves))
    return Split(random_tree(leaves[:split], rng), random_tree(leaves[split:], rng))


def trial_generic(rng, count):
    sat_count = 0
    for _ in range(count):
        ambient_rank = rng.randrange(1, 9)
        clauses = [
            tuple((rng.randrange(1 << ambient_rank), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(1, 15))
        ]
        tree = random_tree([Leaf((clause,)) for clause in clauses], rng)
        actual, _ = decide(tree)
        assert actual == brute(clauses, ambient_rank)
        sat_count += actual
    assert 0 < sat_count < count
    return sat_count


def chain(blocks, rng):
    leaves = []
    clauses = []
    for index in range(blocks):
        left = 1 << (2 * index)
        private = 1 << (2 * index + 1)
        right = 1 << (2 * index + 2)
        block = (
            tuple((row, rng.randrange(2)) for row in (left, private, right)),
            tuple((row, rng.randrange(2)) for row in (left ^ private, right)),
        )
        leaves.append(Leaf(block))
        clauses.extend(block)
    tree = leaves[0]
    for leaf in leaves[1:]:
        tree = Split(tree, leaf)
    return tree, clauses


def trial_chain(rng):
    for blocks in [*range(2, 8), 16, 32, 64, 128]:
        tree, clauses = chain(blocks, rng)
        decision, table = decide(tree)
        if blocks < 8:
            assert decision == brute(clauses, 2 * blocks + 1)
        rows = {row for clause in clauses for row, _ in clause}
        assert len(rows) == 3 * blocks + 1
        assert len(rows) - len(Basis(rows)) == blocks
        assert table.boundary_rank == min(2, blocks - 1)
        assert table.join_rank == min(2, blocks - 1)
        assert table.candidates == 12 * blocks - 6
        print(f"chain blocks={blocks}, defect={blocks}, candidates={table.candidates}")


def main():
    rng = Random(120126)
    total = 500
    sat = trial_generic(rng, total)
    conflict = [((1, 0),), ((2, 0),), ((3, 1),)]
    conflict_tree = Split(Split(Leaf((conflict[0],)), Leaf((conflict[1],))), Leaf((conflict[2],)))
    assert decide(conflict_tree)[0] is False
    print(f"generic cases={total}, SAT={sat}, UNSAT={total - sat}")
    trial_chain(rng)


if __name__ == "__main__":
    main()
