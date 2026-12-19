"""Exhaustive small checks for the guarded majority reduction."""

from itertools import product
from random import Random


def source_name(name):
    return 2 * name + 4


def port_name(index):
    return 2 * index + 5


def evaluate(formula, assignment):
    return all(
        any(assignment.get(name, False) == sign for name, sign in row)
        for row in formula
    )


def guarded(formula):
    rows = [((0, False), (1, True), (2, True))]
    for index, row in enumerate(formula):
        a, b, c = [(source_name(name), sign) for name, sign in row]
        port = port_name(index)
        rows.extend((
            ((0, False), a, (port, True)),
            ((port, False), b, c),
            ((port, False), (0, True)),
        ))
    return rows


def assignments(names):
    for bits in product((False, True), repeat=len(names)):
        yield dict(zip(names, bits))


def activation(formula, source, u, v):
    model = {0: True, 1: u, 2: v}
    model.update((source_name(name), value) for name, value in source.items())
    for index, row in enumerate(formula):
        model[port_name(index)] = any(source[name] == sign for name, sign in row[1:])
    return model


def audit(formula):
    source_names = sorted({name for row in formula for name, _ in row})
    source = next((model for model in assignments(source_names) if evaluate(formula, model)), None)
    encoded = guarded(formula)
    labels = sorted({name for row in encoded for name, _ in row})
    ports = [port_name(index) for index in range(len(formula))]
    assert evaluate(encoded, {})
    assert all(len(row) <= 3 for row in encoded)
    cases = 0
    for model in assignments(labels):
        holds = evaluate(encoded, model)
        cases += 1
        if not model[0]:
            assert holds == (not any(model[port] for port in ports))
        elif holds:
            assert source is not None
            assert evaluate(formula, {name: model[source_name(name)] for name in source_names})
    if source is not None:
        a = activation(formula, source, True, False)
        b = activation(formula, source, False, True)
        assert evaluate(encoded, a) and evaluate(encoded, b)
        median = {name: a[name] and b[name] for name in labels}
        assert not evaluate(encoded, median)
    return source is not None, cases


def fixtures():
    rng = Random(76)
    yield []
    yield [((10**20, True),) * 3]
    yield [((10**20, sign),) * 3 for sign in (False, True)]
    yield [tuple(zip(range(3), bits)) for bits in product((False, True), repeat=3)]
    for size in range(1, 5):
        for sample in range(40):
            rows = [
                tuple((rng.randrange(size), rng.choice((False, True))) for _ in range(3))
                for _ in range(rng.randrange(7))
            ]
            if sample % 4 == 0:
                name = rng.randrange(size)
                rows.extend(((name, sign),) * 3 for sign in (False, True))
            yield rows


if __name__ == "__main__":
    results = [audit(formula) for formula in fixtures()]
    positive = sum(sat for sat, _ in results)
    print(f"Audited {len(results)} guarded width-three reductions "
          f"({positive} satisfiable sources, {len(results) - positive} unsatisfiable).")
    print(f"Checked {sum(cases for _, cases in results)} target assignments "
          "and an explicit majority refutation for every satisfiable source.")
