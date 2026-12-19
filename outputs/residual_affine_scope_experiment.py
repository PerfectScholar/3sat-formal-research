"""Replay unsigned scope recovery and the bounded affine checker."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from canonical_residual_experiment import encode
from residual_affine_certificate_experiment import contradiction, ladder
from residual_probe_experiment import bounded_refutes, refuted_phases
from residual_uniform_autarky_experiment import normalized
from support_blind_recovery import find_pins, recover, variables


def forbidden(scope, rhs):
    return [
        tuple((v, not b) for v, b in zip(scope, bits))
        for bits in product((False, True), repeat=len(scope))
        if sum(bits) % 2 != rhs
    ]


def recovered_scopes(formula):
    pins = variables(find_pins(formula))
    partners = defaultdict(set)
    main = []
    for clause in formula:
        names = tuple(v for v, _ in clause if v not in pins)
        if len(names) == 2:
            a, b = names
            partners[a].add(b)
            partners[b].add(a)
        elif len(names) == 3:
            main.append(clause)
    return [
        tuple(next(iter(partners[v])) for v, _ in clause if len(partners[v]) == 1)
        for clause in main
    ]


def assumptions(row):
    return [((v, not bit),) for v, bit in row]


def certifies(formula, row):
    return bounded_refutes(encode(assumptions(row) + formula), 2)


def extract(formula):
    supports = [()] + [tuple(v for v, _ in row) for row in formula] + recovered_scopes(formula)
    return {
        (scope, rhs)
        for scope in set(supports)
        if len(scope) <= 3
        for rhs in (False, True)
        if all(certifies(formula, row) for row in forbidden(scope, rhs))
    }


def graph_equations(edges):
    vertices = sorted({v for edge in edges for v in edge})
    return [
        (tuple(i for i, edge in enumerate(edges) if v in edge), v == vertices[0])
        for v in vertices
    ]


def replay(equations, rng, trials=4, full_scan=False):
    source = [row for scope, rhs in equations for row in forbidden(scope, rhs)]
    target = normalized(source)
    labels = sorted(variables(target))
    for _ in range(trials):
        names = dict(zip(labels, rng.sample(range(1 << 60, (1 << 60) + 800_000), len(labels))))
        mask = {v for v in labels if rng.getrandbits(1)}
        changed = [tuple((names[v], bit ^ (v in mask)) for v, bit in row) for row in target]
        rng.shuffle(changed)
        for i, row in enumerate(changed):
            changed[i] = tuple(rng.sample(row, len(row)))
        known = Counter(tuple(sorted(row)) for row in recovered_scopes(changed))
        expected = Counter(tuple(sorted(names[8 + 2*v] for v, _ in row)) for row in source)
        assert known == expected
        transported = [
            (tuple(names[8 + 2*v] for v in scope),
             rhs ^ (sum(8 + 2*v in mask for v in scope) % 2))
            for scope, rhs in equations
        ]
        for scope, rhs in transported:
            for row in forbidden(scope, rhs):
                assert refuted_phases(assumptions(row) + changed, (names[6], names[7])) == 4
        assert contradiction(transported)
        if full_scan:
            assert contradiction(extract(changed))
            bounded_refutes.cache_clear()
    print(f"{len(source)} source rows, {len(target)} normalized rows, "
          f"{len(equations)} equations replayed across {trials} signed presentations.", flush=True)


def test_hidden_equality():
    formula = [
        ((0, False), (2, True), (3, True)), ((2, False), (1, True)), ((3, False), (1, True)),
        ((1, False), (4, True), (5, True)), ((4, False), (0, True)), ((5, False), (0, True)),
    ]
    results = extract(formula)
    assert all(not rhs and all(scope.count(v) % 2 == 0 for v in scope) for scope, rhs in results)
    for row in forbidden((0, 1), False):
        assert bounded_refutes(encode(assumptions(row) + formula), 0)
    models = []
    for values in product((False, True), repeat=6):
        if all(any(values[v] == bit for v, bit in row) for row in formula):
            models.append(values)
    assert len(models) == 10
    implied = [
        mask for mask in range(1 << 6)
        if all(sum(v for i, v in enumerate(model) if mask & 1 << i) % 2 == 0 for model in models)
    ]
    assert implied == [0, 3]
    print("Six-clause boundary: both terminals must agree, but extraction returns only tautologies.",
          flush=True)


if __name__ == "__main__":
    rng = Random(91)
    mixed = [((0,), True), ((0, 1), False), ((1,), False)]
    replay(mixed, rng, trials=2, full_scan=True)
    for size in (6, 8, 12):
        replay(graph_equations(ladder(size)), rng)
    target = normalized([r for vs, rhs in graph_equations(ladder(8)) for r in forbidden(vs, rhs)])
    changed = [tuple((v, bit ^ (v == 9)) for v, bit in r) for r in target]
    assert recovered_scopes(changed) == recovered_scopes(target)
    assert recover(changed) != recover(target)
    test_hidden_equality()
