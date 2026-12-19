"""Replay pure sweeps and protected phases in connected, signed formulas."""

from itertools import combinations, product
from random import Random

from residual_binary_lookahead_experiment import protect
from residual_binary_saturation_experiment import flip, names
from residual_semantic_binary_experiment import assignments, evaluate


def sweep(formula):
    literals = {literal for row in formula for literal in row}
    return [row for row in formula if all(flip(literal) in literals for literal in row)]


def prepare(formula):
    trail = []
    while (after := sweep(formula)) != formula:
        assert len(after) < len(formula)
        trail.append(formula)
        formula = after
    return formula, trail


def repair(formula, model):
    literals = {literal for row in formula for literal in row}
    result = dict(model)
    for v in names(formula):
        if (v, False) not in literals:
            result[v] = True
        elif (v, True) not in literals:
            result[v] = False
    return result


def relabel(formula, offset):
    return [tuple((v + offset, bit) for v, bit in row) for row in formula]


def signed_pad(formula):
    source = relabel(formula, 10)
    links = [((0, True), (a, True), (v, True)) for v in names(source) for a in range(1, 10)]
    fence = [((0, b != 2 or a != 1), (a, True), (b, True))
             for a, b in combinations(range(1, 10), 2)]
    negatives = [
        ((v, False), (3, True), (4, True)) if v <= 2 else ((v, False), (1, True), (2, True))
        for v in range(1, 10)
    ]
    negatives.extend(((v, False), (1, True), (2, True)) for v in names(source))
    return source + links + fence + negatives


def autarky_pad(formula, k):
    width = 8 * k + 10
    source = relabel(formula, width)
    links = [((0, a > k), (a, True), (v, True))
             for v in names(source) for a in range(1, width)]
    fence = [((0, a > k), (a, True), (b, True))
             for a, b in combinations(range(1, width), 2)]
    tests = []
    for v in [*range(1, width), *names(source)]:
        base = 4 * k if v <= 4 * k else 0
        for i in range(2 * k):
            tests.append(((v, i >= k), (base + i + 1, True), (base + 2 * k + i + 1, True)))
    return source + links + fence + tests


def is_autarky(formula, selected):
    for row in formula:
        if any(v in selected for v, _ in row):
            if not any(selected.get(v) == bit for v, bit in row):
                return False
    return True


def verify_protected_phases(formula):
    source = protect(formula)
    k = 2
    width = 8 * k + 10
    target = autarky_pad(source, k)
    assert sweep(target) == target
    assert len({frozenset(v for v, _ in row) for row in target}) == len(target)
    assert all(any({0, v} <= {w for w, _ in row} for row in target) for v in names(target))
    assert is_autarky(target, dict.fromkeys(range(width), True))
    for size in (1, 2):
        for chosen in combinations(names(target), size):
            for values in product((False, True), repeat=size):
                assert not is_autarky(target, dict(zip(chosen, values)))
    models = [a for a in assignments(names(source)) if evaluate(source, a)]
    tested = 0
    for v, b in product(names(target), (False, True)):
        compatible = [a for a in models if v < width or a[v - width] == b]
        if not compatible:
            continue
        first = 3 if max(0, v - width) < 3 else 0
        witnesses = []
        for selected in range(first, first + 3):
            a = {**compatible[0], **{u: u == selected for u in range(first, first + 3)}}
            lifted = {**dict.fromkeys(range(width), True), **{w + width: bit for w, bit in a.items()}}
            if 0 < v <= k and not b:
                lifted[0] = False
            lifted[v] = b
            assert evaluate(target, lifted) and lifted[v] == b
            witnesses.append(lifted)
        majority = {u: sum(a[u] for a in witnesses) >= 2 for u in witnesses[0]}
        assert majority[v] == b and not evaluate(target, majority)
        tested += 1
    return tested


if __name__ == "__main__":
    rng = Random(82)
    literals = list(product(range(5), (False, True)))
    reconstructed = 0
    for _ in range(180):
        source = [tuple(rng.choices(literals, k=rng.randrange(4))) for _ in range(rng.randrange(8))]
        clean, trail = prepare(source)
        original_sat = any(evaluate(source, a) for a in assignments(names(source)))
        cleaned_models = [a for a in assignments(names(clean)) if evaluate(clean, a)]
        assert bool(cleaned_models) == original_sat and sweep(clean) == clean
        assert sweep(protect(source)) == sweep(relabel(source, 6))
        for a in cleaned_models:
            result = a
            for old in reversed(trail):
                result = repair(old, result)
                assert evaluate(old, result)
            assert all(result[v] == bit for v, bit in a.items())
            reconstructed += 1

    satisfiable_sources = [
        [],
        [((0, True),)],
        [((0, True), (1, False), (2, True)), ((0, False), (1, True), (3, True))],
        [((0, True), (1, False)), ((1, True), (2, True)), ((2, False),)],
    ]
    phases = sum(verify_protected_phases(source) for source in satisfiable_sources)
    assert verify_protected_phases([()]) == 0
    simple = protect([])
    signed = signed_pad(simple)
    selected = {1: True, 3: True}
    assert sweep(signed) == signed and is_autarky(signed, selected)
    after = [row for row in signed if not any(v in selected for v, _ in row)]
    assert all((0, False) not in row for row in after)
    assert [row for row in after if (0, True) not in row] == relabel(simple, 10)
    print(f"Checked 180 pure-sweep inputs and reconstructed {reconstructed} retained models.")
    print(f"Found explicit majority counterexamples in {phases} satisfiable connected phases.")
    print("A two-name autarky removes the first signed mask after a pure hub deletion.")
    print("Five strengthened fixtures have no one- or two-name autarky.")
