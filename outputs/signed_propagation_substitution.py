"""Replay signed quotienting, closure limits, and two exact parity fixtures."""

from itertools import combinations, product
from random import Random

from local_witness_repair import holds
from propagation_repair import close, compile_rules, conflict


def active(formula):
    literals = [v for clause in formula for v, _ in clause]
    return tuple(reversed(dict.fromkeys(reversed(literals))))


def learned(program, variables, pivot):
    low, visits_low = close(program, {(pivot, 0)})
    high, visits_high = close(program, {(pivot, 1)})
    signs = {}
    for var in variables:
        if var == pivot:
            continue
        for flip in (0, 1):
            if (var, flip) in low and (var, 1 - flip) in high:
                signs[var] = (pivot, flip)
                break
    return signs, visits_low + visits_high


def rewrite(formula, substitution):
    result = []
    for clause in formula:
        mapped = []
        for v, bit in clause:
            target, flip = substitution.get(v, (v, 0))
            mapped.append((target, bit ^ flip))
        literal_set = set(mapped)
        if all((v, 1 - bit) not in literal_set for v, bit in mapped):
            result.append(tuple(mapped))
    return tuple(result)


def restore(assignment, substitution):
    result = assignment
    for old, (target, flip) in substitution.items():
        bit = ((assignment >> target) & 1) ^ flip
        result = (result & ~(1 << old)) | (bit << old)
    return result


def quotient(formula):
    history = []
    while True:
        labels = active(formula)
        program = compile_rules(formula)
        selected = False
        visits = 0
        for pivot in labels:
            substitution, cost = learned(program, labels, pivot)
            visits += cost
            if substitution:
                reduced = rewrite(formula, substitution)
                assert set(active(reduced)) <= set(labels) - substitution.keys()
                assert len(reduced) <= len(formula)
                assert max(map(len, reduced), default=0) <= max(map(len, formula), default=0)
                history.append(substitution)
                formula = reduced
                selected = True
                break
        assert visits <= 2 * len(labels) * len(program) ** 2
        if not selected:
            return formula, history


def check_random():
    rng = Random(0x517E)
    accepted = 0
    evaluations = 0
    for _ in range(160):
        size = rng.randrange(1, 8)
        atoms = tuple(product(range(size), (0, 1)))
        formula = tuple(tuple(rng.sample(atoms, rng.randrange(min(3, len(atoms)) + 1)))
                        for _ in range(rng.randrange(14)))
        initial = active(formula)
        models = [a for a in range(1 << size) if holds(formula, a)]
        program = compile_rules(formula)
        for pivot in initial:
            substitution, _ = learned(program, initial, pivot)
            mapped = rewrite(formula, substitution)
            assert all(restore(model, substitution) == model for model in models)
            accepted += len(substitution)
            for a in range(1 << size):
                assert holds(mapped, a) == holds(formula, restore(a, substitution))
                evaluations += 1
        residual, history = quotient(formula)
        assert len(history) + len(active(residual)) <= len(initial)
        assert bool(models) == any(holds(residual, a) for a in range(1 << size))
        for a in range(1 << size):
            model = a
            for substitution in reversed(history):
                model = restore(model, substitution)
            assert holds(residual, a) == holds(formula, model)
    return accepted, evaluations


def consensus(leaves, flip):
    return tuple(row for v in range(1, leaves + 1)
                 for row in (((0, 0), (v, 1 ^ flip)), ((0, 1), (v, flip))))


def xor_rows(a, b, out):
    return (
        ((a, 1), (b, 1), (out, 0)),
        ((a, 1), (b, 0), (out, 1)),
        ((a, 0), (b, 1), (out, 1)),
        ((a, 0), (b, 0), (out, 0)),
    )


def gate_check(formula, left, right, out):
    supplied = tuple(set(clause) for clause in formula)
    return all(any(clause <= set(expected) for clause in supplied)
               for expected in xor_rows(left, right, out))


def check_fixtures():
    for flip in (0, 1):
        formula = consensus(128, flip)
        program = compile_rules(formula)
        substitution, _ = learned(program, active(formula), 0)
        assert substitution == {v: (0, flip) for v in range(1, 129)}
        assert rewrite(formula, substitution) == ()
        residual, trace = quotient(formula)
        assert residual == () and len(trace) == 1

    disagreements = 0
    for outputs in (2, 3, 5, 16, 64):
        formula = tuple(row for v in range(2, outputs + 2) for row in xor_rows(0, 1, v))
        program = compile_rules(formula)
        for pivot in active(formula):
            assert learned(program, active(formula), pivot)[0] == {}
        for left, right in combinations(range(2, outputs + 2), 2):
            for bit in (0, 1):
                seed = frozenset(((left, bit), (right, 1 - bit)))
                after, _ = close(program, seed)
                assert after == seed and not conflict(after)
                disagreements += 1
        shuffled = tuple(tuple(reversed(clause)) for clause in reversed(formula))
        same_output = {v: (2, 0) for v in active(formula) if gate_check(shuffled, 0, 1, v)}
        assert same_output == {v: (2, 0) for v in range(2, outputs + 2)}
        assert tuple(dict.fromkeys(rewrite(formula, same_output))) == xor_rows(0, 1, 2)
        if outputs <= 5:
            for a in range(1 << (outputs + 2)):
                if holds(formula, a):
                    assert restore(a, same_output) == a
    return disagreements


def verify():
    relations, valuations = check_random()
    disagreements = check_fixtures()
    print(f"Verified {relations} discovered relations and {valuations} per-pivot truth evaluations.")
    print("Two closures eliminated all 128 leaves in each equality and complement fixture.")
    print(f"{disagreements} contradictory output pairs remained unrefuted by propagation.")
    print("Recognizing the shared XOR equations collapsed each fixture to one XOR gate.")


if __name__ == "__main__":
    verify()
