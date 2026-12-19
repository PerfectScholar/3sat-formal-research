"""Replay local binary certificates, including dependencies across sweeps."""

from itertools import combinations_with_replacement, product
from random import Random

from residual_semantic_binary_experiment import assignments, evaluate, guarded


def names(formula):
    return sorted({v for row in formula for v, _ in row})


def flip(literal):
    return literal[0], not literal[1]


def probe(base, a, b, c):
    pins = [flip(a), flip(b), c]
    fixed = dict(pins)
    if any(fixed[name] != bit for name, bit in pins):
        return False
    free = [name for name in names(base) if name not in fixed]
    return any(evaluate(base, candidate | fixed) for candidate in assignments(free))


def shorten(base, row):
    if len(row) != 3:
        return None
    a, b, c = row
    for x, y, omitted in ((a, b, c), (a, c, b), (b, c, a)):
        if not probe(base, x, y, omitted):
            return (x, y)
    return None


def sweep(base, pending):
    base = list(base)
    held = []
    for row in pending:
        replacement = shorten(base, row)
        if replacement is None:
            held.append(row)
        else:
            base.insert(0, replacement)
    return base, held


def saturate(formula):
    state = ([row for row in formula if len(row) <= 2],
             [row for row in formula if len(row) > 2])
    history = [len(state[1])]
    for _ in range(len(formula) + 1):
        state = sweep(*state)
        history.append(len(state[1]))
    assert sweep(*state) == state
    return state, history


def majority_closed(formula):
    labels = names(formula)
    accepted = set()
    for word in range(1 << len(labels)):
        a = {v: bool(word & (1 << i)) for i, v in enumerate(labels)}
        if evaluate(formula, a):
            accepted.add(word)
    return all(((x & y) | (y & z) | (x & z)) in accepted
               for x, y, z in combinations_with_replacement(accepted, 3))


if __name__ == "__main__":
    rng = Random(77)
    literals = [(v, bit) for v in range(4) for bit in (False, True)]
    assignments_checked = 0
    for _ in range(160):
        base = [tuple(rng.choices(literals, k=rng.randrange(3))) for _ in range(rng.randrange(5))]
        row = tuple(rng.choices(literals, k=3))
        candidate = shorten(base, row)
        assert (candidate is not None) == majority_closed(base + [row])
        formula = base + [row] + [tuple(rng.choices(literals, k=3)) for _ in range(rng.randrange(5))]
        state, _ = saturate(formula)
        for a in assignments(names(formula)):
            assert evaluate(formula, a) == evaluate(state[0] + state[1], a)
            assignments_checked += 1

    cascade = [((3, False),), ((0, True), (1, True), (2, True)), ((0, True), (1, True), (3, True))]
    (base, pending), history = saturate(cascade)
    assert history[:3] == [2, 1, 0] and (not pending) and evaluate(base, {0: True})

    impossible = [tuple(zip(range(3), bits)) for bits in product((False, True), repeat=3)]
    masked = guarded(impossible)
    (base, pending), history = saturate(masked)
    assert (len(base), len(pending)) == (8, 17) and history == [17] * (len(masked) + 2)
    print(f"Checked 160 exact local classifications and {assignments_checked} saturation assignments.")
    print("The cascade needs two sweeps. The guarded fixture retains all 17 ternary rows.")
