"""Replay the closure and the two independent limits on its iteration."""

from functools import cache
from itertools import combinations, product

from residual_affine_certificate_experiment import contradiction
from residual_affine_scope_experiment import forbidden


def restrict(formula, var, bit):
    return frozenset(
        tuple(literal for literal in row if literal != (var, not bit))
        for row in formula
        if (var, bit) not in row
    )


def restrict_path(formula, path):
    for var, bit in path:
        formula = restrict(formula, var, bit)
    return formula


def propagate(formula):
    while () not in formula:
        unit = next((row for row in formula if len(row) == 1), None)
        if unit is None:
            break
        formula = restrict(formula, *unit[0])
    return formula


@cache
def probe(formula, depth):
    formula = propagate(formula)
    if () in formula:
        return True
    parents = {v for row in formula for v, _ in row}
    return depth > 0 and any(
        probe(restrict(formula, v, False), depth - 1)
        and probe(restrict(formula, v, True), depth - 1)
        for v in sorted(parents)
    )


def certifies(formula, row):
    return probe(formula | {((v, not b),) for v, b in row}, 2)


def words(alphabet):
    return [word for width in range(4) for word in product(alphabet, repeat=width)]


def affine_entails(equations, row):
    return contradiction(equations + [((v,), not b) for v, b in row])


def complete_round(formula, rows, equations, prior):
    context = formula | prior
    checked = [
        (scope, bit)
        for scope, bit in equations
        if all(certifies(context, row) for row in forbidden(scope, bit))
    ]
    return frozenset(
        r for r in rows if r in prior or certifies(context, r) or affine_entails(checked, r)
    )


def hidden_boundary():
    formula = frozenset({
        ((0, False), (2, True), (3, True)), ((2, False), (1, True)), ((3, False), (1, True)),
        ((1, False), (4, True), (5, True)), ((4, False), (0, True)), ((5, False), (0, True)),
    })
    names = range(6)
    rows = words(list(product(names, (False, True))))
    equations = list(product(words(names), (False, True)))
    assert len(rows) == 1 + 12 + 12**2 + 12**3
    learned = frozenset()
    sizes = [0]
    while True:
        result = complete_round(formula, rows, equations, learned)
        assert learned <= result
        if learned == result:
            break
        learned = result
        sizes.append(len(learned))
        probe.cache_clear()
    assert ((0, False), (1, True)) in learned
    assert ((0, True), (1, False)) in learned
    print(f"Six-clause hidden equality: {len(rows)} ordered candidates, round sizes {sizes}.",
          flush=True)


def twin_equations(lane=0):
    shift = 10 * lane
    supports = [(0, 7, 1), (1, 8, 2), (2, 9, 3), (0, 7, 4), (4, 8, 5), (5, 9, 6)]
    return [(tuple(shift + v for v in support), False) for support in supports]


def lanes_boundary():
    parity = []
    selectors = []
    guards = []
    equalities = []
    for lane in range(4):
        eqs = twin_equations(lane)
        parity.append(frozenset(r for scope, bit in eqs for r in forbidden(scope, bit)))
        flag = 42 + lane
        b, c = bool(lane & 2), bool(lane & 1)
        selectors.extend([
            ((flag, False), (40, b)),
            ((flag, False), (41, c)),
            ((40, not b), (41, not c), (flag, True)),
        ])
        u, v = 10 * lane + 3, 10 * lane + 6
        guards.extend([((flag, False), (46, True), (u, True)),
                       ((flag, False), (46, True), (v, False))])
        terminal = ((u, False), (v, True))
        assert all(certifies(parity[-1], r) for scope, bit in eqs for r in forbidden(scope, bit))
        assert not certifies(parity[-1], terminal)
        assert affine_entails(eqs, terminal)
        equalities.append(terminal)
    formula = frozenset(selectors + guards).union(*parity)

    replayed = 0
    for lane, scope in enumerate(parity):
        # The chosen selector pattern activates one network. Every other name is assigned.
        model = {v: v in {42 + lane, 46} for v in range(47)}
        model[40], model[41] = bool(lane & 2), bool(lane & 1)
        assert all(any(model[v] == bit for v, bit in r) for r in formula)
        alternate = model | {46: False}
        path = [(v, bit) for v, bit in alternate.items() if v // 10 != lane]
        u, v = 10 * lane + 3, 10 * lane + 6
        reduced = scope | {((u, True),), ((v, False),)}
        assert restrict_path(formula, path) == reduced
        assert not probe(reduced, 2)
        for arity in range(3):
            for rest in combinations(range(46), arity):
                if any(v // 10 == lane for v in rest):
                    continue
                row = tuple((v, not alternate[v]) for v in (46, *rest))
                blocked = formula | {((v, not b),) for v, b in row}
                assert restrict_path(blocked, path) == reduced
                replayed += 1

    small = frozenset(selectors + guards + equalities) | {((46, False),)}
    for b, c in product((False, True), repeat=2):
        assert () in propagate(restrict_path(small, [(40, b), (41, c)]))
    print(f"Four networks: {len(formula)} clauses on 47 names. "
          f"{replayed} projections retain a depth-two obstruction. "
          "All four selector phases close after adding the learned endpoint clauses.",
          flush=True)
    probe.cache_clear()


def branch_count():
    def models(formula, assignment):
        return all(any(assignment.get(v, True) == b for v, b in row) for row in formula)

    counts = []
    for size in range(1, 9):
        formula = frozenset(tuple((3 * i + j, True) for j in range(3)) for i in range(size))
        leaves = {
            tuple(models(restrict_path(formula, [(3 * i, bit) for i, bit in enumerate(bits)]),
                         {3 * j + 1: False, 3 * j + 2: False}) for j in range(size))
            for bits in product((False, True), repeat=size)
        }
        assert len(leaves) == 2**size
        counts.append(len(leaves))
    print(f"Distinct semantic residual signatures: {counts}.", flush=True)


if __name__ == "__main__":
    hidden_boundary()
    lanes_boundary()
    branch_count()
