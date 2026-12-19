"""Verify existential projection on opposing signed occurrences in Boolean formulas."""

from dataclasses import dataclass
from functools import cache
from random import Random


@dataclass(frozen=True)
class Node:
    operation: str
    args: tuple[int, ...]
    positive: int
    negative: int

    @property
    def scope(self):
        return self.positive | self.negative


class Formula:
    def __init__(self):
        self.nodes = []

    def append(self, operation, args, positive=0, negative=0):
        self.nodes.append(Node(operation, args, positive, negative))
        return len(self.nodes) - 1

    def constant(self, value):
        return self.append("const", (value,))

    def literal(self, variable, sign):
        bit = 1 << variable
        return self.append("lit", (variable, sign), bit if sign else 0, 0 if sign else bit)

    def connect(self, operation, l_id, r_id):
        left, right = self.nodes[l_id], self.nodes[r_id]
        return self.append(operation, (l_id, r_id),
                           left.positive | right.positive, left.negative | right.negative)

    def cnf(self, clauses):
        rest = self.constant(True)
        for clause in reversed(clauses):
            joined = self.constant(False)
            for variable, sign in reversed(clause):
                joined = self.connect("or", self.literal(variable, sign), joined)
            rest = self.connect("and", joined, rest)
        return rest

    def clashes(self, left, right):
        l_node, r_node = self.nodes[left], self.nodes[right]
        return (l_node.positive & r_node.negative) | (l_node.negative & r_node.positive)

    def evaluate(self, root, values):
        node = self.nodes[root]
        if node.operation == "const":
            return node.args[0]
        if node.operation == "lit":
            variable, sign = node.args
            return bool(values & (1 << variable)) == sign
        left, right = node.args
        if node.operation == "and":
            return self.evaluate(left, values) and self.evaluate(right, values)
        return self.evaluate(left, values) or self.evaluate(right, values)

    def make_solver(self, on_miss=None):
        @cache
        def solve(root, fixed, ones):
            if on_miss is not None:
                on_miss(root, fixed, ones)
            node = self.nodes[root]
            if node.operation == "const":
                return node.args[0]
            if node.operation == "lit":
                variable, sign = node.args
                bit = 1 << variable
                return not fixed & bit or bool(ones & bit) == sign
            left, right = node.args
            clashes = self.clashes(left, right) if node.operation == "and" else 0
            extended = fixed | clashes
            l_fixed = self.nodes[left].scope & extended
            r_fixed = self.nodes[right].scope & extended
            if node.operation == "or":
                return solve(left, l_fixed, ones & l_fixed) or solve(right, r_fixed, ones & r_fixed)
            for chosen in subsets(clashes & ~fixed):
                candidate = ones | chosen
                if (solve(left, l_fixed, candidate & l_fixed)
                        and solve(right, r_fixed, candidate & r_fixed)):
                    return True
            return False

        return solve

    def table_profile(self, root, fixed):
        """Return tree occurrence count, maximum local width, live width, and all checks."""
        node = self.nodes[root]
        if node.operation in ("lit", "const"):
            return 1, 0, fixed.bit_count(), 1 << fixed.bit_count()
        left, right = node.args
        clashes = self.clashes(left, right) if node.operation == "and" else 0
        boundary = fixed | clashes
        l_count, l_local, l_width, l_cost = self.table_profile(
            left, boundary & self.nodes[left].scope)
        r_count, r_local, r_width, r_cost = self.table_profile(
            right, boundary & self.nodes[right].scope)
        return (1 + l_count + r_count,
                max(clashes.bit_count(), l_local, r_local),
                max(boundary.bit_count(), l_width, r_width),
                (1 << boundary.bit_count()) + l_cost + r_cost)


def subsets(mask):
    current = mask
    while True:
        yield current
        if not current:
            return
        current = (current - 1) & mask


def check_against_truth(formula, root, width):
    solve = formula.make_solver()
    mask = (1 << width) - 1
    truth = {x for x in subsets(mask) if formula.evaluate(root, x)}
    checked = 0
    for fixed in subsets(mask):
        domain = fixed & formula.nodes[root].scope
        for values in subsets(fixed):
            actual = solve(root, domain, values & domain)
            assert actual == any(x & fixed == values for x in truth)
            checked += 1
    return checked


def random_tree(formula, rng, width, depth):
    if depth == 0 or rng.randrange(4) == 0:
        if rng.randrange(4) == 0:
            return formula.constant(rng.choice((True, False)))
        return formula.literal(rng.randrange(width), rng.choice((True, False)))
    left = random_tree(formula, rng, width, depth - 1)
    right = random_tree(formula, rng, width, depth - 1)
    return formula.connect(rng.choice(("and", "or")), left, right)


def random_checks():
    rng = Random(89294)
    partial = 0
    for _ in range(320):
        width = rng.randrange(1, 6)
        formula = Formula()
        root = random_tree(formula, rng, width, 4)
        partial += check_against_truth(formula, root, width)
        nodes, _, live, cost = formula.table_profile(root, 0)
        assert cost <= nodes << live
    for _ in range(160):
        width = rng.randrange(1, 6)
        clauses = [[(rng.randrange(width), rng.choice((True, False)))
                    for _ in range(rng.randrange(4))]
                   for _ in range(rng.randrange(10))]
        formula = Formula()
        root = formula.cnf(clauses)
        nodes, local, live, cost = formula.table_profile(root, 0)
        assert local <= 3 and cost <= nodes << live
        partial += check_against_truth(formula, root, width)
    print(f"random NNF trees=320; random 3-CNFs=160; partial assignments checked={partial}")


def same_sign_checks():
    for width in (8, 32, 96):
        formula = Formula()
        clauses = [[(i, True)] for i in range(width)]
        shared = formula.cnf(clauses)
        root = formula.connect("and", shared, shared)
        solve = formula.make_solver()
        assert solve(root, 0, 0)
        assert solve.cache_info().hits >= 1
        nodes, local, live, cost = formula.table_profile(root, 0)
        assert local == live == 0 and nodes == cost
        print(f"same-sign shared variables={width}; live width={live}; "
              f"checks in unfolded table={cost}; distinct cached queries={solve.cache_info().misses}")


def growing_interface_checks():
    for width in (1, 4, 8, 12, 24, 48):
        formula = Formula()
        clauses = [[(i, sign)] for sign in (True, False) for i in range(width)]
        root = formula.cnf(clauses)
        nodes, local, live, cost = formula.table_profile(root, 0)
        assert local == 1 and live == width
        assert 1 << width <= cost <= nodes << width
        solve = formula.make_solver()
        assert not solve(root, 0, 0)
        print(f"opposed-unit pairs={width}; local width={local}; live width={live}; "
              f"checks in complete table={cost}; short-circuit queries={solve.cache_info().misses}")


def exhaustive_suffix_checks():
    for width in (1, 4, 8, 12):
        formula = Formula()
        terminal = 3 * width
        negative = [[(i, False), (2 * width + i, True)] for i in range(width)]
        suffix = formula.cnf(negative + [[(terminal, True)], [(terminal, False)]])
        root = suffix
        for i in reversed(range(width)):
            positive = formula.connect("or", formula.literal(i, True),
                                       formula.literal(width + i, True))
            root = formula.connect("and", positive, root)

        seen = set()

        def track(node, fixed, ones):
            if node == suffix:
                assert fixed == (1 << width) - 1
                seen.add(ones)

        solve = formula.make_solver(track)
        assert not solve(root, 0, 0)
        assert len(seen) == 1 << width
        _, local, _, _ = formula.table_profile(root, 0)
        assert local == 1
        print(f"contradictory-suffix variables={width}; local width={local}; "
              f"distinct suffix queries={len(seen)}; all cached queries={solve.cache_info().misses}")


if __name__ == "__main__":
    random_checks()
    same_sign_checks()
    growing_interface_checks()
    exhaustive_suffix_checks()
