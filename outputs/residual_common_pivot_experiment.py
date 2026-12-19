"""Replay shared-variable binary covers and the guarded cycle separation."""

from itertools import combinations, product
from random import Random

from residual_binary_pair_scan_experiment import binary_sat, scan
from residual_binary_saturation_experiment import majority_closed, names, saturate
from residual_semantic_binary_experiment import assignments, evaluate


def common_name(rows):
    first = rows[0] if rows else ()
    return next((v for v, _ in first if all(any(w == v for w, _ in row) for row in rows)), None)


def branch(rows, pivot, bit):
    return [((pivot, bit),)] + [
        tuple(literal for literal in row if literal[0] != pivot)
        for row in rows if (pivot, bit) not in row
    ]


def collect(base, rows, pool):
    result = list(base)
    queries = 0
    for row in rows:
        for pair in combinations(row, 2):
            units = [((v, not bit),) for v, bit in pair]
            possible = False
            for phase in pool:
                queries += 1
                if binary_sat(base + phase + units):
                    possible = True
                    break
            if not possible:
                result.append(pair)
                break
        else:
            return None, queries
    return result, queries


def cycle(n):
    rows = []
    for i in range(1, n):
        rows.extend([
            ((0, False), (i, False), (i + 1, True)),
            ((0, False), (i, True), (i + 1, False)),
        ])
    rows.extend([
        ((0, False), (n, True), (1, True)),
        ((0, False), (n, False), (1, False)),
    ])
    return rows


def verify_small_groups(n):
    rows = cycle(n)
    checked = 0
    for count in range(1, n):
        for indices in combinations(range(len(rows)), count):
            chosen = [rows[i] for i in indices]
            used_edges = {i // 2 for i in indices}
            gap = next(i for i in range(n) if i not in used_edges)
            on = {v: gap < n - 1 and v <= gap + 1 for v in range(1, n + 1)}
            opposite = {v: not bit for v, bit in on.items()}
            on[0] = opposite[0] = True
            off = dict.fromkeys(range(n + 1), False)
            for v, bit in chosen[0][1:]:
                off[v] = not bit
            majority = {**off, 0: True}
            assert all(evaluate(chosen, model) for model in (on, opposite, off))
            assert not evaluate(chosen, majority)
            checked += 1
    return checked


if __name__ == "__main__":
    rng = Random(80)
    literals = list(product(range(5), (False, True)))
    models_checked = summaries = queries = 0
    for _ in range(180):
        pivot = rng.randrange(5)
        base = [tuple(rng.choices(literals, k=rng.randrange(3))) for _ in range(rng.randrange(5))]
        rows = [
            ((pivot, rng.choice((False, True))), *rng.choices(literals, k=2))
            for _ in range(rng.randrange(1, 7))
        ]
        for row in rows:
            assert len(row) == 3
        chosen = common_name(rows)
        assert chosen is not None
        pool = [branch(rows, chosen, bit) for bit in (False, True)]
        formula = base + rows
        points = list(assignments(names(formula)))
        assert any(binary_sat(base + phase) for phase in pool) == any(
            evaluate(formula, model) for model in points
        )
        summary, used = collect(base, rows, pool)
        assert used <= 6 * len(rows)
        assert (summary is not None) == majority_closed(formula)
        summaries += summary is not None
        queries += used
        for model in points:
            assert [evaluate(phase, model) for phase in pool] == [
                model[chosen] == bit and evaluate(rows, model) for bit in (False, True)
            ]
            if summary is not None:
                assert evaluate(summary, model) == evaluate(formula, model)
            models_checked += 1

    small_groups = sum(verify_small_groups(n) for n in range(3, 7))
    for n in (3, 4, 8, 16, 32, 64, 128):
        rows = cycle(n)
        assert common_name(rows) == 0
        assert branch(rows, 0, False) == [((0, False),)]
        assert not binary_sat(branch(rows, 0, True))
        assert 3 ** len(rows) > (len(rows) + 1) ** 2
        if n <= 8:
            assert saturate(rows)[0] == ([], rows)
            assert scan([], rows)[0] == ([], rows)

    assert common_name([((0, True),) * 3, ((1, False),) * 3]) is None
    assert common_name([]) is None
    print(f"Checked {models_checked} assignments, {summaries} exact summaries, and {queries} binary queries.")
    print(f"Verified majority counterexamples for {small_groups} nonempty groups below the cycle threshold.")
    print("The 128-edge cycle was resolved using two binary branches for 256 ternary rows.")
