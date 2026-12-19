"""Replay disjoint opposite occurrences and the bound on small autarkies."""

from itertools import combinations, product

from guarded_core_projection import evaluate, restrict, valuations
from scope_padding_experiment import check_neighborhoods, fixtures, pad
from support_blind_recovery import find_pins, variables
from support_blind_reduction import encode


def tester(k, variable, index):
    base = 4 * k if 0 < variable <= 4 * k else 0
    first = base + index + 1
    return ((variable, int(k <= index)), (first, 1), (first + 2 * k, 1))


def autarky_pad(k, source):
    original, shifted = pad(8 * k, source)
    recolored = tuple(
        tuple((v, sign if v else 0) for v, sign in row)
        if any(0 < v <= k for v, _ in row)
        else row
        for row in original
    )
    checks = tuple(
        tester(k, v, index)
        for v in sorted(variables(original) - {0})
        for index in range(2 * k)
    )
    return recolored + checks, shifted


def verify_pairs(k, formula):
    rows = set(formula)
    for v in variables(formula):
        for sign in (0, 1):
            partners = set()
            for index in range(sign * k, (sign + 1) * k):
                row = tester(k, v, index)
                assert row in rows
                assert row[0] == (v, sign)
                pair = {name for name, _ in row[1:]}
                assert len(pair) == 2 and v not in pair
                assert partners.isdisjoint(pair)
                partners.update(pair)


def find_narrow_autarky(formula, limit):
    names = sorted(variables(formula))
    incident = {name: [] for name in names}
    for row in formula:
        for v, _ in row:
            incident[v].append(row)
    for size in range(1, limit + 1):
        for subset in combinations(names, size):
            touched = set(row for v in subset for row in incident[v])
            for signs in product((0, 1), repeat=size):
                chosen = dict(zip(subset, signs))
                if all(any(chosen.get(v) == sign for v, sign in row) for row in touched):
                    return chosen
    return None


def greatest_fixed_autarky(formula, value):
    eligible = set(variables(formula))
    budget = len(eligible)
    rounds = 0
    while eligible:
        excluded = set()
        for row in formula:
            if not any(v in eligible and value(v) == sign for v, sign in row):
                excluded.update(v for v, _ in row)
        remaining = eligible - excluded
        rounds += 1
        assert rounds <= budget
        if remaining == eligible:
            break
        eligible = remaining
    return eligible


def verify():
    cases = 0
    assignments = 0
    adaptive_cases = 0
    for fixture, (labels, source) in enumerate(fixtures()):
        wrapped = encode(source, labels)
        sparse = tuple(tuple((2 ** 128 + 17 * v, s) for v, s in row) for row in wrapped)
        for k in (1, 2, 4):
            padded, shifted = autarky_pad(k, sparse)
            verify_pairs(k, padded)
            check_neighborhoods(8 * k + 10, padded)
            assert find_pins(padded) == padded
            assert restrict(padded, dict.fromkeys(range(8 * k + 10), 1)) == shifted
            assert set(range(8 * k + 10)) <= greatest_fixed_autarky(padded, lambda _: 1)
            cases += 1
        if fixture < 3:
            k = len(sparse) + 32
            adaptive, shifted = autarky_pad(k, sparse)
            verify_pairs(k, adaptive)
            assert len(adaptive) <= 140 * k * k
            assert len(adaptive).bit_length() - 1 <= k
            assert restrict(adaptive, dict.fromkeys(range(8 * k + 10), 1)) == shifted
            adaptive_cases += 1
        k = 2
        naked, _ = autarky_pad(k, source)
        q = 8 * k + 10
        for values in valuations(tuple(sorted(variables(source)))):
            extension = {**dict.fromkeys(range(q), 1), **{q + v: s for v, s in values.items()}}
            assert evaluate(naked, extension) == evaluate(source, values)
            assignments += 1

    small, _ = autarky_pad(3, (((0, 1), (1, 0), (2, 1)),))
    assert find_narrow_autarky(small, 3) is None
    opposite = (((0, 1), (1, 1), (2, 1)), ((0, 0), (1, 0), (2, 0)))
    assert not greatest_fixed_autarky(opposite, lambda _: 1)
    assert not greatest_fixed_autarky(opposite, lambda _: 0)
    assert greatest_fixed_autarky(opposite, lambda v: int(v == 0)) == {0, 1, 2}
    print(f"Checked distinct supports, disjoint opposite occurrences and full scopes in {cases} padded cases.")
    print(f"Replayed {adaptive_cases} logarithmic-cap cases with sparse labels and {assignments} assignment lifts.")
    print(f"Exhaustively ruled out autarkies of width at most 3 on the {len(small)}-clause fixture.")
    print(f"Fixed-polarity pruning found every fence name on {cases} cases and verified the uniform-value counterexample.")


if __name__ == "__main__":
    verify()
