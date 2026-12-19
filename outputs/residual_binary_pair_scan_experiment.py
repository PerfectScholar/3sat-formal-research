"""Replay ordered pair discovery using an independent binary implication checker."""

from itertools import product
from random import Random

from residual_binary_batch_experiment import allocate
from residual_binary_saturation_experiment import flip, names, saturate as local_saturate
from residual_semantic_binary_experiment import assignments, evaluate, guarded


def binary_sat(formula):
    edges = {literal: set() for literal in product(names(formula), (False, True))}
    for row in formula:
        if not row:
            return False
        a, b = row[0], row[-1]
        assert len(row) <= 2
        edges[flip(a)].add(b)
        edges[flip(b)].add(a)

    def reaches(source, target):
        seen = {source}
        todo = [source]
        while todo:
            for successor in edges[todo.pop()] - seen:
                if successor == target:
                    return True
                seen.add(successor)
                todo.append(successor)
        return False

    return all(
        not (reaches((v, False), (v, True)) and reaches((v, True), (v, False)))
        for v in names(formula)
    )


def paired_summary(base, rows):
    choices = allocate(rows, 9)
    picked = []
    for a, b, c in rows:
        for pair in ((a, b), (a, c), (b, c)):
            pins = [(flip(literal),) for literal in pair]
            if not any(binary_sat(base + pins + [(literal,) for literal in branch])
                       for branch in choices):
                picked.append(pair)
                break
        else:
            return None
    return base + picked


def advance(base, pending):
    tests = 0
    for i, row in enumerate(pending):
        rest = pending[:i] + pending[i + 1:]
        for j, other in enumerate(rest):
            tests += 1
            next_base = paired_summary(base, [row, other])
            if next_base is not None:
                return (next_base, rest[:j] + rest[j + 1:]), tests
    return None, tests


def scan(base, pending):
    state = base, pending
    rounds = 0
    tests = 0
    while True:
        next_state, used = advance(*state)
        rounds += 1
        tests += used
        if next_state is None:
            assert rounds <= len(pending) // 2 + 1
            return state, (rounds, tests)
        assert len(next_state[1]) + 2 == len(state[1])
        state = next_state


def linked_copies(count):
    base, pending = [], []
    for i in range(count):
        a, b, z, w = range(4 * i, 4 * i + 4)
        base.extend([((z, False), (w, True)), ((z, True), (w, False))])
        pending.extend([((a, True), (b, True), (z, True)), ((a, True), (b, True), (w, False))])
    return base, pending


if __name__ == "__main__":
    rng = Random(79)
    literals = list(product(range(4), (False, True)))
    tested_models = tested_pairs = 0
    for _ in range(120):
        base = [tuple(rng.choices(literals, k=rng.randrange(3))) for _ in range(rng.randrange(5))]
        todo = [tuple(rng.choices(literals, k=3)) for _ in range(rng.randrange(7))]
        formula = base + todo
        candidates = list(assignments(names(formula)))
        assert binary_sat(base) == any(evaluate(base, model) for model in candidates)
        state, (_, visits) = scan(base, todo)
        tested_pairs += visits
        for model in candidates:
            assert evaluate(formula, model) == evaluate(state[0] + state[1], model)
            tested_models += 1

    small = linked_copies(1)
    assert local_saturate(small[0] + small[1])[0] == small
    assert not scan(*small)[0][1]

    scalable = linked_copies(32)
    assert 3**len(scalable[1]) > (len(scalable[0]) + len(scalable[1]) + 1)**2
    (base, pending), counts = scan(*scalable)
    assert (len(base), len(pending), counts) == (128, 0, (33, 32))

    impossible = [tuple(zip(range(3), bits)) for bits in product((False, True), repeat=3)]
    masked = guarded(impossible)
    guarded_initial = ([r for r in masked if len(r) <= 2], [r for r in masked if len(r) == 3])
    guarded_state, guard_counts = scan(*guarded_initial)
    assert guarded_state == guarded_initial and guard_counts == (1, 272)

    print(f"Checked {tested_pairs} ordered-pair tests and {tested_models} pointwise comparisons.")
    print("Cleared 64 ternary rows in 32 linked pairs whose whole-batch allocation exceeds its bound.")
    print("The guarded fixture kept all 17 ternary rows after 272 ordered-pair tests.")
