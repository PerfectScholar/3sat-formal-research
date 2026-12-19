"""Cross-check joint binary summaries and the preallocation cap on small formulas."""

from itertools import product
from random import Random

from residual_binary_saturation_experiment import majority_closed, names, saturate
from residual_semantic_binary_experiment import assignments, evaluate, guarded


def allocate(rows, limit):
    if limit == 0:
        return None
    pool = [()]
    for row in rows:
        count = len(pool) * len(row)
        if count > limit:
            return None
        pool = [(literal,) + branch for branch in pool for literal in row]
        assert len(pool) == count
    return pool


def choose_pair(base, pool, row, stats):
    a, b, c = row
    for pair in ((a, b), (a, c), (b, c)):
        possible = False
        for branch in pool:
            units = [((v, not bit),) for v, bit in pair] + [(literal,) for literal in branch]
            query = base + units
            stats[0] += 1
            if any(evaluate(query, a) for a in assignments(names(query))):
                possible = True
                break
        if not possible:
            return pair
    return None


def summarize(base, rows, limit):
    pool = allocate(rows, limit)
    if pool is None:
        return None, 0
    stats = [0]
    summary = [choose_pair(base, pool, row, stats) for row in rows]
    assert stats[0] <= 3 * len(rows) * len(pool)
    if any(pair is None for pair in summary):
        return None, stats[0]
    return base + summary, stats[0]


if __name__ == "__main__":
    rng = Random(78)
    literals = list(product(range(4), (False, True)))
    successes = 0
    checks = 0
    queries = 0
    for _ in range(160):
        base = [tuple(rng.choices(literals, k=rng.randrange(3))) for _ in range(rng.randrange(4))]
        rows = [tuple(rng.choices(literals, k=3)) for _ in range(rng.randrange(5))]
        formula = base + rows
        result, calls = summarize(base, rows, 3**len(rows))
        queries += calls
        assert (result is not None) == majority_closed(formula)
        if result is not None:
            successes += 1
            assert all(len(row) <= 2 for row in result)
            for a in assignments(names(formula)):
                assert evaluate(result, a) == evaluate(formula, a)
                checks += 1

    joint = [((0, True), (1, True), (2, sign)) for sign in (True, False)]
    state, _ = saturate(joint)
    assert state == ([], joint)
    result, _ = summarize(*state, (len(joint) + 1)**2)
    assert result == [joint[0][:2], joint[0][:2]]
    assert summarize([], joint, 8) == (None, 0)
    repeated = joint * 3
    assert majority_closed(repeated)
    assert summarize([], repeated, (len(repeated) + 1)**2) == (None, 0)

    impossible = [tuple(zip(range(3), bits)) for bits in product((False, True), repeat=3)]
    masked = guarded(impossible)
    guarded_state, _ = saturate(masked)
    assert tuple(map(len, guarded_state)) == (8, 17)
    assert summarize(*guarded_state, (len(masked) + 1)**2) == (None, 0)

    print(f"Audited 160 batch classifications ({successes} exact summaries), "
          f"{queries} binary queries and {checks} pointwise comparisons.")
    print("The two-row example passes jointly. A small cap, the repeated batch and the guarded batch are refused.")
