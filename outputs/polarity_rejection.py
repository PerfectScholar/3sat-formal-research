"""Cache proof-carrying partial conflicts during polarity projection."""

from dataclasses import dataclass
from random import Random

from polarity_projection import Formula, random_tree, subsets


@dataclass(frozen=True)
class Cube:
    fixed: int
    ones: int

    def fits(self, fixed, ones):
        return self.fixed & fixed == self.fixed and ones & self.fixed == self.ones

    def merge(self, other):
        assert not ((self.ones ^ other.ones) & self.fixed & other.fixed)
        return Cube(self.fixed | other.fixed, self.ones | other.ones)

    def without(self, bit):
        return Cube(self.fixed & ~bit, self.ones & ~bit)


@dataclass(frozen=True, eq=False)
class Proof:
    node: int
    cube: Cube
    rule: str
    children: tuple["Proof", ...] = ()
    pivot: int = 0


class Learner:
    def __init__(self, formula):
        self.formula = formula
        self.rejections = [[] for _ in formula.nodes]
        self.successes = set()
        self.computed = [0] * len(formula.nodes)
        self.reused = 0
        self.inspected = 0

    def solve(self, root, fixed, ones):
        node = self.formula.nodes[root]
        fixed &= node.scope
        ones &= fixed
        state = root, fixed, ones
        for known in self.rejections[root]:
            self.inspected += 1
            if known.cube.fits(fixed, ones):
                self.reused += 1
                return known
        if state in self.successes:
            return None
        self.computed[root] += 1
        result = self._derive(root, fixed, ones)
        if result is None:
            self.successes.add(state)
        else:
            assert result.cube.fits(fixed, ones)
            self.rejections[root].append(result)
        return result

    def _derive(self, root, fixed, ones):
        node = self.formula.nodes[root]
        if node.operation == "const":
            return None if node.args[0] else Proof(root, Cube(0, 0), "false")
        if node.operation == "lit":
            variable, sign = node.args
            bit = 1 << variable
            if not fixed & bit or bool(ones & bit) == sign:
                return None
            return Proof(root, Cube(bit, ones & bit), "literal")
        left, right = node.args
        if node.operation == "or":
            l_bad = self.solve(left, fixed, ones)
            if l_bad is None:
                return None
            r_bad = self.solve(right, fixed, ones)
            if r_bad is None:
                return None
            return Proof(root, l_bad.cube.merge(r_bad.cube), "or", (l_bad, r_bad))
        fresh = self.formula.clashes(left, right) & ~fixed
        return self._split(root, left, right, fixed, ones, fresh)

    def _split(self, root, left, right, fixed, ones, fresh):
        if not fresh:
            l_bad = self.solve(left, fixed, ones)
            if l_bad is not None:
                return Proof(root, l_bad.cube, "and-left", (l_bad,))
            r_bad = self.solve(right, fixed, ones)
            if r_bad is not None:
                return Proof(root, r_bad.cube, "and-right", (r_bad,))
            return None
        bit = fresh & -fresh
        remaining = fresh ^ bit
        zero = self._split(root, left, right, fixed | bit, ones, remaining)
        if zero is None or not zero.cube.fixed & bit:
            return zero
        one = self._split(root, left, right, fixed | bit, ones | bit, remaining)
        if one is None or not one.cube.fixed & bit:
            return one
        return Proof(root, zero.cube.without(bit).merge(one.cube.without(bit)),
                     "split", (zero, one), bit)


def audit_proofs(formula, covers):
    pending = [proof for bucket in covers for proof in bucket]
    done = set()
    while pending:
        proof = pending.pop()
        if proof in done:
            continue
        done.add(proof)
        pending.extend(proof.children)
        node = formula.nodes[proof.node]
        assert not proof.cube.ones & ~proof.cube.fixed
        if proof.rule == "false":
            assert node.operation == "const" and node.args == (False,) and proof.cube == Cube(0, 0)
        elif proof.rule == "literal":
            variable, sign = node.args
            bit = 1 << variable
            assert node.operation == "lit" and proof.cube == Cube(bit, 0 if sign else bit)
        elif proof.rule in ("and-left", "and-right"):
            (child,) = proof.children
            assert node.operation == "and"
            assert child.node == node.args[int(proof.rule == "and-right")] and proof.cube == child.cube
        elif proof.rule == "or":
            left, right = proof.children
            assert node.operation == "or" and (left.node, right.node) == node.args
            assert proof.cube == left.cube.merge(right.cube)
        else:
            zero, one = proof.children
            bit = proof.pivot
            assert proof.rule == "split" and zero.node == one.node == proof.node
            assert bit > 0 and bit.bit_count() == 1
            assert not zero.cube.ones & bit and one.cube.ones & bit
            assert proof.cube == zero.cube.without(bit).merge(one.cube.without(bit))
    return len(done)


def exact_random_checks():
    rng = Random(322884)
    queries = proofs = 0
    for _ in range(240):
        width = rng.randrange(1, 6)
        formula = Formula()
        root = random_tree(formula, rng, width, 4)
        learner = Learner(formula)
        universe = (1 << width) - 1
        truth = [x for x in subsets(universe) if formula.evaluate(root, x)]
        for fixed in subsets(universe):
            for ones in subsets(fixed):
                result = learner.solve(root, fixed, ones)
                assert (result is None) == any(x & fixed == ones for x in truth)
                if result is not None:
                    assert result.cube.fits(fixed, ones)
                    assert not any(result.cube.fits(universe, x) for x in truth)
                queries += 1
        for node, entries in enumerate(learner.rejections):
            for proof in entries:
                for outside in subsets(universe & ~proof.cube.fixed):
                    assert not formula.evaluate(node, outside | proof.cube.ones)
        proofs += audit_proofs(formula, learner.rejections)
    print(f"random trees=240; partial queries={queries}; proof nodes checked={proofs}")


def contradictory_suffix(width):
    formula = Formula()
    terminal = 3 * width
    negative = [[(i, False), (2 * width + i, True)] for i in range(width)]
    suffix = formula.cnf(negative + [[(terminal, True)], [(terminal, False)]])
    root = suffix
    for i in reversed(range(width)):
        positive = formula.connect("or", formula.literal(i, True), formula.literal(width + i, True))
        root = formula.connect("and", positive, root)
    return formula, root, suffix


def suffix_checks():
    for width in (1, 4, 8, 12):
        formula, root, suffix = contradictory_suffix(width)
        seen = set()

        def count(node, fixed, ones):
            if node == suffix:
                seen.add((fixed, ones))

        baseline = formula.make_solver(count)
        assert not baseline(root, 0, 0)
        assert len(seen) == 1 << width
        learner = Learner(formula)
        reject = learner.solve(root, 0, 0)
        assert reject is not None and reject.cube == Cube(0, 0)
        assert learner.computed[suffix] == 1
        audit_proofs(formula, learner.rejections)
        fixed = (1 << width) - 1
        for ones in subsets(fixed):
            cached = learner.solve(suffix, fixed, ones)
            assert cached is not None and cached.cube == Cube(0, 0)
        assert learner.computed[suffix] == 1
        print(f"suffix incoming variables={width}; baseline queries={len(seen)}; "
              f"new suffix derivations={learner.computed[suffix]}; "
              f"all newly computed queries={sum(learner.computed)}")


def parity_circuit(width):
    formula = Formula()
    even, odd = formula.constant(True), formula.constant(False)
    for i in range(width):
        one, zero = formula.literal(i, True), formula.literal(i, False)
        even, odd = (
            formula.connect("or", formula.connect("and", even, zero),
                            formula.connect("and", odd, one)),
            formula.connect("or", formula.connect("and", even, one),
                            formula.connect("and", odd, zero)),
        )
    return formula, even


def parity_checks():
    for width in (1, 4, 8, 10):
        formula, root = parity_circuit(width)
        learner = Learner(formula)
        fixed = (1 << width) - 1
        for ones in subsets(fixed):
            reject = learner.solve(root, fixed, ones)
            assert (reject is not None) == bool(ones.bit_count() & 1)
            if reject is not None:
                assert reject.cube == Cube(fixed, ones)
        assert len(learner.rejections[root]) == 1 << (width - 1)
        audit_proofs(formula, learner.rejections)
        print(f"parity variables={width}; DAG nodes={len(formula.nodes)}; "
              f"literal rejection cubes={len(learner.rejections[root])}; affine rows=1")


def parity_cnf_checks():
    inputs_checked = 0
    for width in range(7):
        clauses = [[(width, False)], [(2 * width, False)]]
        for i in range(width):
            a, b, c = width + i, i, width + i + 1
            clauses.extend((
                [(a, True), (b, True), (c, False)],
                [(a, True), (b, False), (c, True)],
                [(a, False), (b, True), (c, True)],
                [(a, False), (b, False), (c, False)],
            ))
        assert len(clauses) == 4 * width + 2
        assert max(map(len, clauses)) <= 3

        def accepts(assignment):
            return all(any(bool(assignment & (1 << label)) == sign for label, sign in clause)
                       for clause in clauses)

        for inputs in range(1 << width):
            extensions = sum(accepts(inputs | (auxiliary << width))
                             for auxiliary in range(1 << (width + 1)))
            assert extensions == (inputs.bit_count() % 2 == 0)
            inputs_checked += 1
    print(f"parity 3-CNF projected inputs checked exhaustively={inputs_checked}")


if __name__ == "__main__":
    exact_random_checks()
    suffix_checks()
    parity_checks()
    parity_cnf_checks()
