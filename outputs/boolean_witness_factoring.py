"""Cross-check factored gates, guarded traces, and squarefree expansions."""

from itertools import product
from random import Random


def paired_circuit(pairs, width):
    """Wire indices below width are input wires. Gates supply subsequent wires."""
    gates = [("one", ())]
    for a, b in pairs:
        previous = width + len(gates) - 1
        gates.append(("or", (a, b)))
        gates.append(("and", (previous, previous + 1)))
    return gates


def cnf_circuit(formula, width):
    gates = [("one", ())]
    for clause in reversed(formula):
        prior_formula = width + len(gates) - 1
        gates.append(("zero", ()))
        for label, polarity in reversed(clause):
            prior_clause = width + len(gates) - 1
            gates.append(("literal", (label, polarity)))
            gates.append(("or", (prior_clause + 1, prior_clause)))
        gates.append(("and", (width + len(gates) - 1, prior_formula)))
    return gates


def run(gates, inputs):
    trace = list(inputs)
    for operation, wires in gates:
        if operation in ("one", "zero"):
            trace.append(int(operation == "one"))
        elif operation == "literal":
            label, polarity = wires
            trace.append(int(trace[label] == polarity))
        else:
            a, b = (trace[i] for i in wires)
            trace.append((a | b) if operation == "or" else (a & b))
    return tuple(trace[len(inputs):])


def guarded_trace(gates, inputs, outputs):
    values = tuple(inputs) + tuple(outputs)
    for (operation, wires), result in zip(gates, outputs, strict=True):
        if operation in ("one", "zero"):
            if result != int(operation == "one"):
                return False
            continue
        if operation == "literal":
            label, polarity = wires
            if result ^ values[label] != 1 ^ polarity:
                return False
            continue
        a, b = (values[i] for i in wires)
        if operation == "or":
            if (a == 0 and result != b) or (a == 1 and result != 1):
                return False
        elif (a == 0 and result != 0) or (a == 1 and result != b):
            return False
    return True


def pair_expansion(pairs):
    supports = {0}
    for a, b in pairs:
        left, right = 1 << a, 1 << b
        factor = {left} ^ {right} ^ {left | right}
        next_supports = set()
        for current in supports:
            for term in factor:
                next_supports.symmetric_difference_update((current | term,))
        supports = next_supports
    return supports


def mobius_coefficients(truth, width):
    coefficients = list(truth)
    for i in range(width):
        bit = 1 << i
        for x in range(1 << width):
            if x & bit:
                coefficients[x] ^= coefficients[x ^ bit]
    return {support for support, value in enumerate(coefficients) if value}


def by_input_mask(mask, width):
    return tuple((mask >> i) & 1 for i in range(width))


def disjoint_pairs(count):
    return [(2 * i, 2 * i + 1) for i in range(count)]


def check_mobius(pairs, width):
    gates = paired_circuit(pairs, width)
    truth = []
    for mask in range(1 << width):
        given = by_input_mask(mask, width)
        outputs = run(gates, given)
        assert guarded_trace(gates, given, outputs)
        assert outputs[-1] == int(all(given[a] or given[b] for a, b in pairs))
        truth.append(outputs[-1])
    coefficients = mobius_coefficients(truth, width)
    assert pair_expansion(pairs) == coefficients
    return len(coefficients)


def trace_checks():
    checked = 0
    for count in range(4):
        gates = paired_circuit(disjoint_pairs(count), 2 * count)
        for inputs in product((0, 1), repeat=2 * count):
            correct = run(gates, inputs)
            for candidate in product((0, 1), repeat=len(gates)):
                assert guarded_trace(gates, inputs, candidate) == (candidate == correct)
                checked += 1
    print(f"exhaustive guarded traces checked={checked}")


def cnf_checks(rng):
    checked = unsatisfiable = 0
    for _ in range(400):
        width = rng.randrange(1, 6)
        formula = [[(rng.randrange(width), rng.randrange(2))
                    for _ in range(rng.randrange(4))]
                   for _ in range(rng.randrange(8))]
        gates = cnf_circuit(formula, width)
        rows = sum(2 if operation in ("and", "or") else 1 for operation, _ in gates)
        assert rows == 1 + 3 * (len(formula) + sum(map(len, formula)))
        some = False
        for inputs in product((0, 1), repeat=width):
            trace = run(gates, inputs)
            direct = all(any(inputs[label] == polarity for label, polarity in clause)
                         for clause in formula)
            assert guarded_trace(gates, inputs, trace)
            assert trace[-1] == direct
            some |= trace[-1]
            checked += 1
        unsatisfiable += not some
    print(f"CNF formulas=400; assignments checked={checked}; always-zero outputs={unsatisfiable}")


def main():
    trace_checks()
    for count in range(9):
        supports = check_mobius(disjoint_pairs(count), 2 * count)
        assert supports == 3 ** count
        print(f"disjoint pairs={count}; gates={2 * count + 1}; monomials={supports}")
    rng = Random(57642)
    for _ in range(200):
        width = rng.randrange(1, 8)
        pairs = [(rng.randrange(width), rng.randrange(width)) for _ in range(rng.randrange(8))]
        check_mobius(pairs, width)
    assert check_mobius([(0, 1)] * 8, 2) == 3
    cnf_checks(rng)
    large = 1024
    pairs = disjoint_pairs(large)
    gates = paired_circuit(pairs, 2 * large)
    for _ in range(128):
        inputs = [rng.choice(((1, 0), (0, 1), (1, 1))) for _ in pairs]
        if rng.randrange(2):
            inputs[rng.randrange(large)] = (0, 0)
        given = tuple(bit for pair in inputs for bit in pair)
        outputs = run(gates, given)
        assert guarded_trace(gates, given, outputs)
        assert outputs[-1] == int(all(a or b for a, b in inputs))
    print(f"overlapping systems=200; large circuit gates={len(gates)}; sampled traces=128")


if __name__ == "__main__":
    main()
