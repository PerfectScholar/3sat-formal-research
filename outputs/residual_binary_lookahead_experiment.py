"""Replay phased saturation, hidden switches and isolated-row obstructions."""

from itertools import product
from random import Random

from residual_binary_pair_scan_experiment import binary_sat, scan as scan_pairs
from residual_binary_saturation_experiment import flip, majority_closed, names
from residual_common_pivot_experiment import common_name, cycle
from residual_semantic_binary_experiment import assignments, evaluate


def saturate(formula):
    base = [row for row in formula if len(row) <= 2]
    pending = [row for row in formula if len(row) > 2]
    while pending:
        held = []
        for row in pending:
            a, b, c = row
            for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
                if not binary_sat(base + [(flip(x),), (flip(y),), (z,)]):
                    base.insert(0, (x, y))
                    break
            else:
                held.append(row)
        if len(pending) == len(held):
            break
        pending = held
    return base, pending


def pin(formula, pivot, bit):
    return [((pivot, bit),)] + formula


def phase(formula, pivot, bit):
    base, pending = saturate(pin(formula, pivot, bit))
    return None if pending else binary_sat(base)


def combine(a, b):
    if a is True or b is True:
        return True
    if a is False and b is False:
        return False
    return None


def look(formula):
    for v in names(formula):
        result = combine(*(phase(formula, v, bit) for bit in (False, True)))
        if result is not None:
            return result
    return None


def masked(n):
    wires = []
    for i in range(n):
        copy = n + i + 1
        wires.extend([((0, False), (copy, True)), ((0, True), (copy, False))])
    rows = [((n + 1 + j // 2, False),) + row[1:] for j, row in enumerate(cycle(n))]
    return wires, rows


def asymmetric(n):
    wires, rows = [], []
    for i in range(n):
        a, b, c = range(3 * i + 1, 3 * i + 4)
        wires.extend([((0, True), (a, False)), ((0, False), (b, False))])
        rows.append(((a, True), (b, True), (c, True)))
    return wires, rows


def protect(formula):
    return [tuple((v, True) for v in range(k, k + 3)) for k in (0, 3)] + [
        tuple((v + 6, bit) for v, bit in row) for row in formula
    ]


if __name__ == "__main__":
    rng = Random(81)
    literals = list(product(range(5), (False, True)))
    compared = exact_phases = 0
    for _ in range(160):
        formula = [tuple(rng.choices(literals, k=rng.randrange(4))) for _ in range(rng.randrange(1, 9))]
        points = list(assignments(names(formula)))
        original = [evaluate(formula, x) for x in points]
        for v, bit in product(names(formula), (False, True)):
            fixed = pin(formula, v, bit)
            base, pending = saturate(fixed)
            if not pending:
                exact_phases += 1
                assert binary_sat(base) == any(x[v] == bit and ok for x, ok in zip(points, original))
            for x in points:
                assert evaluate(base + pending, x) == evaluate(fixed, x)
                compared += 1
        got = look(formula)
        assert got is None or got == any(original)

    for n in (4, 8, 16, 32):
        binary, ternary = masked(n)
        assert common_name(ternary) is None
        assert saturate(binary + ternary) == (binary, ternary)
        assert (phase(binary + ternary, 0, False), phase(binary + ternary, 0, True)) == (True, False)
        if n <= 8:
            assert scan_pairs(binary, ternary)[0] == (binary, ternary)

    binary, ternary = asymmetric(5)
    assert common_name(ternary) is None and saturate(binary + ternary) == (binary, ternary)
    assert scan_pairs(binary, ternary)[0] == (binary, ternary)
    assert (phase(binary + ternary, 0, False), phase(binary + ternary, 0, True)) == (True, True)
    for row in ternary:
        a, b, c = row
        phase_values = [
            [tuple(binary_sat(pin(binary, 0, bit) + [((v, value),)]) for value in (False, True))
             for v, _ in (a, b, c)] for bit in (False, True)
        ]
        assert phase_values == [
            [(True, False), (True, True), (True, True)],
            [(True, True), (True, False), (True, True)],
        ]

    yes = protect([((0, False), (1, True))])
    no = protect([((0, True),), ((0, False),)])
    assert look(yes) is None and look(no) is False
    for v in names(yes):
        assert any(not majority_closed(pin(yes, v, bit)) for bit in (False, True))
    assert all(majority_closed(pin(no, 0, bit)) for bit in (False, True))
    print(f"Compared {compared} phase assignments and {exact_phases} closed binary phases.")
    print("Two phases resolved 64 masked ternary rows; the old pair scan stalled on the smaller cycles.")
    print("Five disjoint ternary rows need different forced literals in the two phases.")
    print("The isolated-row padding rejected every pivot on the satisfiable control.")
