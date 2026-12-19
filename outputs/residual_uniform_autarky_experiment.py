"""Independent replay of uniform autarkies, padding removal and sign changes."""

from itertools import combinations, product
from random import Random

from residual_binary_lookahead_experiment import look, protect
from residual_binary_saturation_experiment import names
from residual_pure_sweep_experiment import autarky_pad, is_autarky, relabel
from residual_semantic_binary_experiment import assignments, evaluate
from support_blind_reduction import encode


def greatest(formula, policy):
    active = set(names(formula))
    while True:
        blocked = {
            v for row in formula if not any(w in active and policy(w) == bit for w, bit in row)
            for v, _ in row
        }
        keep = active - blocked
        if keep == active:
            return active
        active = keep


def restrict(formula, active):
    return [row for row in formula if all(v not in active for v, _ in row)]


def prepare(formula):
    trail = []
    rounds = 0
    while True:
        earlier = formula
        for bit in (True, False):
            active = greatest(formula, lambda _: bit)
            if active:
                selected = dict.fromkeys(active, bit)
                assert is_autarky(formula, selected)
                trail.append(selected)
                formula = restrict(formula, active)
        if formula == earlier:
            return formula, trail, rounds
        rounds += 1


def subsets(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def normalized(formula):
    n = max(names(formula), default=-1) + 1
    start = n + 3 * len(formula)

    def translate(v):
        if v < n:
            return 8 + 2 * v
        if v < start:
            return 9 + 2 * (v - n)
        return v - start

    return [tuple((translate(v), bool(bit)) for v, bit in row) for row in encode(formula, n)]


def changed(formula, k):
    flags = {j * k + 2 for j in range(8)}
    return [tuple((v, bit ^ (v in flags)) for v, bit in row) for row in formula], flags


def monochromatic(formula):
    covered = {v: set() for v in names(formula)}
    for row in formula:
        signs = {b for _, b in row}
        if len(signs) == 1:
            for v, b in row:
                covered[v].add(b)
    return all(signs == {False, True} for signs in covered.values())


if __name__ == "__main__":
    rng = Random(83)
    literals = list(product(range(5), (False, True)))
    scanned = reconstructed = 0
    for _ in range(160):
        formula = [tuple(rng.choices(literals, k=rng.randrange(4))) for _ in range(rng.randrange(9))]
        for b in (False, True):
            safe = [set(choice) for choice in subsets(names(formula))
                    if is_autarky(formula, dict.fromkeys(choice, b))]
            expected = set().union(*safe)
            assert greatest(formula, lambda _: b) == expected
            scanned += 1
        result, trail, rounds = prepare(formula)
        assert rounds <= len(formula)
        assert bool([a for a in assignments(names(result)) if evaluate(result, a)]) == any(
            evaluate(formula, a) for a in assignments(names(formula))
        )
        for assignment in assignments(names(result)):
            if evaluate(result, assignment):
                lifted = dict(assignment)
                for bindings in reversed(trail):
                    lifted.update(bindings)
                assert evaluate(formula, lifted)
                assert all(lifted[v] == x for v, x in assignment.items())
                reconstructed += 1

    samples = [
        [],
        [()],
        [((0, True),)],
        [((0, False),), ((0, True),)],
        [((0, True), (1, False), (2, True)), ((0, False), (1, True), (2, False))],
    ]
    reached = []
    for raw in samples:
        source = normalized(raw)
        seeded = protect(source)
        k = 2
        padded = autarky_pad(seeded, k)
        full, _, _ = prepare(padded)
        assert set(full) <= set(relabel(source, 8 * k + 16))
        reached.append((len(padded), len(full), look(full)))
        for k in (2, 3, 4):
            padded = autarky_pad(seeded, k)
            twisted, selected = changed(padded, k)
            assert monochromatic(twisted)
            assert prepare(twisted)[0] == twisted
            assert greatest(twisted, lambda v: v not in selected) == greatest(padded, lambda _: True)

    lengths = (8, 16, 32, 64)
    cascade = []
    for size in lengths:
        path = [((i, i % 2 == 0), (i + 1, i % 2 == 0)) for i in range(size)]
        leaves, _, rounds = prepare(path)
        assert not leaves
        cascade.append(rounds)

    print(f"Compared {scanned} greatest domains against subset enumeration; reconstructed {reconstructed} models.")
    print(f"After seed removal (input rows, residual rows, lookahead): {reached}.")
    print("Eight sign changes block both uniform searches in fifteen padded controls.")
    print(f"Alternating path rounds for {lengths} clauses: {cascade}.")
