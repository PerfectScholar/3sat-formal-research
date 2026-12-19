"""Factored replay of the duplicate-free polarity obstruction."""

from collections import Counter
from itertools import product

from residual_binary_lookahead_experiment import protect
from residual_binary_saturation_experiment import names
from residual_pure_sweep_experiment import autarky_pad
from residual_semantic_binary_experiment import evaluate
from residual_uniform_autarky_experiment import greatest, normalized


def parity(v):
    return v % 2 == 0


def parity_image(f):
    return [tuple((v, b ^ parity(v)) for v, b in row) for row in autarky_pad(f, 8)]


def tag(i, v):
    if i < v:
        return v * v + i
    return i * i + i + v


def targets(formula):
    return set(names(formula)) - {2, 4}


def vote(i, v, j):
    return ((tag(i, v), False), (tag(j, 2), False), (tag(j, 4), False))


def signed_counts(formula):
    return Counter(lit for row in set(formula) for lit in set(row))


def check_block(core, size, incoming):
    count = signed_counts(core)
    base = {}
    for v in names(core):
        extra = incoming if v in {2, 4} else size
        base[v] = count[v, False] + extra < count[v, True]
        if v not in {2, 4}:
            assert not base[v]
    for override in (None, *base):
        assert not greatest(core, lambda v: base[v] ^ (v == override))
    return len(base) + 1


def check_image(source, guard):
    main = parity_image(source)
    size = max(len(main), len(guard)) + 1
    mt = targets(main)
    gt = targets(guard)
    numbers = range(size + 2)
    total_targets = len(mt) + (size + 1) * len(gt)
    for i in (0, 1, 2, size + 1):
        voters = [j + 1 if j + 1 < i else j + 2 for j in range(size)]
        assert len(set(voters)) == size
        assert all(j in numbers and j not in {0, i} for j in voters)
    trials = check_block(main, size, 0)
    trials += check_block(guard, size, total_targets - len(gt) - len(mt))
    trials += check_block(guard, size, total_targets - len(gt))

    # Avoid allocating the full quadratic output. Inspect sampled incident rows
    # from each block type and verify the distinguishing information in their labels.
    checked = set()
    for i, core in ((0, main), (1, guard), (2, guard), (size + 1, guard)):
        core_supports = {frozenset(v for v, _ in row) for row in core}
        assert len(core_supports) == len(set(core))
        for v in sorted(targets(core))[:4]:
            for t in (0, 1, size // 2, size - 1):
                j = t + 1 if t + 1 < i else t + 2
                r = vote(i, v, j)
                assert len({name for name, _ in r}) == 3
                support = frozenset(name for name, _ in r)
                assert support not in checked
                checked.add(support)
    rows = len(set(main)) + (size + 1) * len(set(guard)) + total_targets * size
    return trials, len(checked), rows


def check_guard_pins(guard):
    width = 74
    checks = 0
    for pivot, bit in product(names(guard), (False, True)):
        unflipped_bit = bit ^ parity(pivot)

        def lift(v):
            if v >= width or v == pivot:
                original = unflipped_bit
            elif v == 0:
                original = not (0 < pivot <= 8 and not unflipped_bit)
            else:
                original = True
            return original ^ parity(v)

        assert evaluate(guard, {v: lift(v) for v in names(guard)})
        assert lift(pivot) == bit
        assert not lift(2) or not lift(4)
        checks += 1
    return checks


if __name__ == "__main__":
    guard = parity_image([])
    examples = [
        protect([]),
        protect([((0, True), (1, False), (2, True))]),
        protect(normalized([()])),
    ]
    facts = [check_image(source, guard) for source in examples]
    print(f"{sum(x[0] for x in facts)} local candidate tests were empty.")
    print(f"{sum(x[1] for x in facts)} distinct voting supports were materialized.")
    print(f"Computed distinct output row counts without materialization: {[x[2] for x in facts]}.")
    print(f"{check_guard_pins(guard)} pinned guard models preserve at least one false anchor.")
