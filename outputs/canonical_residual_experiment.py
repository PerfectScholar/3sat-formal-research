"""Replay canonical CNF keys and the surviving boundary distinctions."""

from itertools import product
from random import Random

from autarky_saturated_projection_experiment import connected_direct_source


def encode(formula):
    return frozenset(frozenset(row) for row in formula
                     if not any((v, 1 - sign) in row for v, sign in row))


def restrict(formula, pivot, bit):
    return frozenset(frozenset(lit for lit in row if lit[0] != pivot)
                     for row in formula if (pivot, bit) not in row)


def covers(keep, drop):
    return all(any(premise <= row for premise in drop) for row in keep)


def step(state, prune=True):
    if not state:
        return True
    if frozenset() in state:
        return False
    units = {next(iter(row)) for row in state if len(row) == 1}
    if units:
        pivot = min(v for v, _ in units)
        return (restrict(state, pivot, int((pivot, 1) in units)),)
    pivot = min(v for row in state for v, _ in row)
    left, right = (restrict(state, pivot, bit) for bit in (0, 1))
    if prune and covers(left, right):
        return (left,)
    if prune and covers(right, left):
        return (right,)
    return left, right


def run(formula, *, prune=True, share=True):
    root = encode(formula)
    pending = [root]
    known = {root}
    trace = []
    while pending:
        state = pending.pop()
        trace.append(state)
        action = step(state, prune)
        if action is True:
            return True, trace
        if action is not False:
            for child in action:
                if not share or child not in known:
                    pending.append(child)
                    known.add(child)
    return False, trace


def boundary_family(n):
    a, b, c = (3 * n + offset for offset in range(3))
    rows = []
    for i in range(n):
        u, v = n + 2 * i, n + 2 * i + 1
        rows.extend((((i, 1), (u, 1), (a, 1)),
                     ((i, 0), (v, 1), (a, 1)),
                     ((u, 0), (v, 0), (b, 1))))
    rows.extend(tuple(zip((a, b, c), bits)) for bits in product((0, 1), repeat=3))
    return tuple(rows)


def verify_boundary(n, confirm_rejection=False):
    formula = boundary_family(n)
    a = 3 * n
    assert len(formula) == 3 * n + 8
    layer = {encode(formula)}
    for pivot in range(n):
        next_layer = set()
        for row_set in layer:
            assert min(v for row in row_set for v, _ in row) == pivot
            assert all(len(row) >= 2 for row in row_set)
            action = step(row_set)
            assert len(action) == 2
            next_layer.update(action)
        layer = next_layer
        assert len(layer) == 2 ** (pivot + 1)
    for row_set in layer:
        for i in range(n):
            left = frozenset(((n + 2 * i, 1), (a, 1)))
            right = frozenset(((n + 2 * i + 1, 1), (a, 1)))
            assert (left in row_set) != (right in row_set)
    if confirm_rejection:
        result, trace = run(formula)
        assert not result and layer <= set(trace)
    return len(layer)


def truth(formula, bits):
    return all(any(bits[v] == s for v, s in row) for row in formula)


def verify():
    rng = Random(0x6E1D)
    for _ in range(520):
        n = rng.randrange(1, 6)
        formula = tuple(tuple((rng.randrange(n), rng.randrange(2))
                              for _ in range(rng.randrange(4)))
                        for _ in range(rng.randrange(10)))
        expected = any(truth(formula, bits) for bits in product((0, 1), repeat=n))
        assert run(formula)[0] == expected
        scrambled = tuple(tuple(reversed(row)) + row[:1] for row in reversed(formula))
        assert encode(scrambled + formula) == encode(formula)
    print("Matched exhaustive truth on 520 formulas and canonicalized reordered duplicates.", flush=True)

    for n in (0, 1, 2, 4, 8, 16, 32, 64):
        formula = connected_direct_source(n)
        answer, trace = run(formula)
        assert not answer and len(trace) == (4 if n == 0 else 5 * n + 3)
        if n <= 8:
            _, plain = run(formula, prune=False)
            _, unshared = run(formula, share=False)
            print(f"Earlier family n={n}: {len(trace)} covered keys, "
                  f"{len(plain)} equality-only keys, {len(unshared)} unshared covered visits.", flush=True)
        else:
            print(f"Earlier family n={n}: {len(trace)} covered keys.", flush=True)

    for n in (1, 2, 3, 4, 6, 8, 10):
        count = verify_boundary(n, confirm_rejection=n <= 3)
        print(f"Distinct-boundary family n={n}: {count} surviving terminal prefix keys.", flush=True)


if __name__ == "__main__":
    verify()
