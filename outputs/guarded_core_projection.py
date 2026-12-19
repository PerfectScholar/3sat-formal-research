"""Replay the bounded interface audit, including counterexamples to deleting a core."""

from collections import Counter
from itertools import combinations, product
from random import Random

from support_blind_recovery import find_pins, variables
from support_blind_reduction import PINS, encode


def evaluate(formula, values):
    return all(any(values[v] == sign for v, sign in clause) for clause in formula)


def valuations(labels):
    return (dict(zip(labels, row)) for row in product((0, 1), repeat=len(labels)))


def satisfiable(formula):
    return any(evaluate(formula, values) for values in valuations(sorted(variables(formula))))


def restrict(formula, fixed):
    return tuple(
        tuple((v, sign) for v, sign in clause if v not in fixed)
        for clause in formula
        if not any(fixed.get(v) == sign for v, sign in clause)
    )


def audit(shared, models):
    projected = {tuple(values[v] for v in shared) for values in models}
    fixed = {
        v: models[0][v] for v in shared
        if all(values[v] == models[0][v] for values in models)
    }
    for row in product(*((fixed[v],) if v in fixed else (0, 1) for v in shared)):
        if row not in projected:
            return fixed, dict(zip(shared, row))
    return fixed, None


def proposal(limit, core, remainder):
    core_vars = sorted(variables(core))
    if len(core_vars) > limit:
        return None, "limit"
    models = [a for a in valuations(core_vars) if evaluate(core, a)]
    if not models:
        return ((),), "contradiction"
    shared = sorted(set(core_vars) & variables(remainder))
    fixed, missing = audit(shared, models)
    if missing is not None:
        return None, "correlation"
    return restrict(remainder, fixed), "projected"


def attempt(limit, formula):
    core = find_pins(formula)
    selected = set(core)
    remainder = tuple(c for c in formula if c not in selected)
    return proposal(limit, core, remainder)


def verify_interfaces():
    names = sorted(variables(PINS))
    models = [a for a in valuations(names) if evaluate(PINS, a)]
    assert len(models) == 3
    rejected = 0
    for mask in product((0, 1), repeat=len(names)):
        shared = [v for v, included in zip(names, mask) if included]
        fixed, missing = audit(shared, models)
        assert (missing is None) == (len({2, 6, 7} & set(shared)) <= 1)
        if missing is not None:
            context = tuple(((v, sign),) for v, sign in missing.items())
            assert not satisfiable(PINS + context)
            assert satisfiable(restrict(context, fixed))
            rejected += 1
    return 2 ** len(names), rejected


def verify_mixed():
    rng = Random(0xC0E)
    counts = Counter()
    for _ in range(320):
        names = 5

        def rows(count):
            return tuple(
                tuple((rng.randrange(names), rng.randrange(2)) for _ in range(rng.randrange(1, 4)))
                for _ in range(count)
            )

        core = rows(rng.randrange(11))
        remainder = rows(rng.randrange(9))
        result, reason = proposal(rng.randrange(2, 6), core, remainder)
        counts[reason] += 1
        if result is not None:
            assert satisfiable(result) == satisfiable(core + remainder)
    return counts


def verify_padding():
    source = (
        ((0, 1), (1, 1), (2, 1)), ((0, 0), (1, 0), (2, 1)),
        ((0, 1), (1, 0), (2, 0)), ((0, 0), (1, 1), (2, 0)),
    )
    n = 3
    wrapped = encode(source, n)
    result, status = attempt(7, wrapped)
    assert status == "projected" and len(result) == 7 * len(source)
    fresh = max(variables(wrapped)) + 1
    padding = tuple(
        ((copy, 0), (fresh + 2 * i, 1), (fresh + 2 * i + 1, 1))
        for i, copy in enumerate(range(n, n + 3 * len(source)))
    )
    noisy = wrapped + padding
    assert find_pins(noisy) == wrapped
    assert attempt(7, noisy) == (None, "limit")
    planted = wrapped[-13:]
    result, reason = proposal(7, planted, wrapped[:-13] + padding)
    assert reason == "projected" and len(result) == len(wrapped) + len(padding) - 13

    excluded = ((3, 1), (4, 1), (5, 1))
    assert attempt(7, (excluded,) + PINS) == (((),), "contradiction")
    return len(find_pins(wrapped)), len(find_pins(noisy))


def verify_seven_clause_bound():
    small = (
        ((1, 0),), ((3, 0),), ((4, 0),), ((5, 0),),
        ((6, 1), (7, 1)), ((6, 0), (7, 0)), ((7, 0), (2, 1)),
    )
    names = range(8)
    for values in valuations(names):
        assert evaluate(PINS, values) == evaluate(small, values)

    def bits(mask):
        return {v: (mask >> v) & 1 for v in names}

    rejected = [bits(mask) for mask in (66, 72, 80, 96, 128, 4, 196)]
    assert all(not evaluate(PINS, values) for values in rejected)
    for i, j in combinations(range(len(rejected)), 2):
        middle = bits(132 if i >= 4 and j >= 4 else 64)
        assert evaluate(PINS, middle)
        assert all(middle[v] in (rejected[i][v], rejected[j][v]) for v in names)


if __name__ == "__main__":
    interfaces, rejected = verify_interfaces()
    counts = verify_mixed()
    clean, noisy = verify_padding()
    verify_seven_clause_bound()
    print(f"Checked all {interfaces} gadget interfaces; {rejected} have explicit separating unit contexts.")
    print(f"Checked 320 arbitrary cuts: {dict(sorted(counts.items()))}.")
    print(f"Low-degree padding raised the selected rows from {clean} to {noisy}.")
    print("The guarded reducer retained the contradiction in the earlier counterexample.")
    print("The seven-clause form matches all 256 assignments. Seven rejecting witnesses certify its clause bound.")
