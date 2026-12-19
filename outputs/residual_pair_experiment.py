"""Replay twin folding and one phase discovered through clause incidences."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from residual_obligation_experiment import RepairSearch
from residual_phase_experiment import (
    PAIRS, boundary_family, candidates, encode, inspect, run_elimination, truth, with_spares,
)
from residual_separator_experiment import (
    balanced_grid, eliminate, find_cut, grid_model, matching_residual, pad_with,
)
from support_blind_reduction import PINS


def active_names(key):
    return {v for row in key for v, _ in row}


def paired_edges(key):
    """Index the two signs of each third variable under each positive pair."""
    names = active_names(key)
    if len(names) < 3:
        return set(combinations(sorted(names), 2))
    signs = defaultdict(set)
    for row in key:
        if len(row) == 3:
            for tail in row:
                left, right = sorted(row - {tail})
                if left[1] == right[1] == 1 and tail[0] not in (left[0], right[0]):
                    signs[(left[0], right[0], tail[1])].add(tail[0])
    return {
        (a, b) for a, b, sign in signs if sign == 1
        and len(signs[(a, b, 1)] & signs.get((a, b, 0), set())) == len(names) - 2
    }


def full_edges(key):
    """Direct reference for the Lean scan of pairs of active names."""
    names = active_names(key)
    return {
        (a, b) for a, b in combinations(sorted(names), 2)
        if all(frozenset(((a, 1), (b, 1), (v, s))) in key
               for v in names - {a, b} for s in (0, 1))
    }


def twin_bodies(key):
    return frozenset(
        row - {(v, s)}
        for row in key for v, s in row
        if ((row - {(v, s)}) | {(v, 1 - s)}) in key
    )


def fold(key):
    augmented = key | twin_bodies(key)
    return frozenset(
        row for row in augmented
        if not any(frozenset(subset) in augmented
                   for size in range(len(row)) for subset in combinations(row, size))
    )


def propose(key, cap):
    edges = paired_edges(key)
    plan = {v: 1 for pair in edges for v in pair}
    return inspect(key, plan, cap) if plan else None


def verify_small():
    rng = Random(0x637D)
    assignments = [dict(enumerate(values)) for values in product((0, 1), repeat=5)]
    for _ in range(300):
        rows = [tuple((v, rng.randrange(2)) for v in rng.sample(range(5), rng.randrange(4)))
                for _ in range(rng.randrange(16))]
        key = encode(tuple(rows))
        assert paired_edges(key) == full_edges(key)
        assert len(twin_bodies(key)) <= 3 * len(key)
        assert active_names(fold(key)) <= active_names(key)
        assert all(truth(fold(key), a) == truth(key, a) for a in assignments)
        proposal = propose(key, 3)
        if proposal is not None:
            assert any(truth(proposal[0], a) for a in assignments) == any(
                truth(key, a) for a in assignments)

        distinct = {}
        for row in rows:
            if len(row) == 3:
                distinct.setdefault(frozenset(v for v, _ in row), row)
        fixed = encode(tuple(distinct.values()))
        assert not paired_edges(fixed) and fold(fixed) == fixed

    # A complete pair gives a disjunction, so assigning both endpoints
    # positively still requires a certificate.
    guarded = encode((((0, 1), (1, 1), (2, 0)),
                      ((0, 1), (1, 1), (2, 1)), ((0, 0),)))
    assert paired_edges(guarded) == {(0, 1)}
    assert any(truth(guarded, a) for a in assignments)
    assert propose(guarded, 3) is None
    print("Checked 300 small formulas, 9,600 assignments, and a rejected unsafe phase.", flush=True)


def verify_spares():
    expected = {(0, 9), *PAIRS}
    for n in (0, 1, 2, 4, 8, 16, 32):
        source = boundary_family(n)
        padded = with_spares(source)
        edges = paired_edges(padded)
        assert edges == expected
        body_rows = {frozenset(((a, 1), (b, 1))) for a, b in edges}
        assert body_rows <= twin_bodies(padded)
        folded = fold(padded)
        assert body_rows <= folded
        remaining, inside, checks = propose(padded, 8)
        shifted = encode(tuple(tuple((9 * (v + 2), s) for v, s in row) for row in source))
        assert remaining == shifted
        assert run_elimination(remaining) == (False, 2 * n + 4, 2 * n + 3, 0)
        print(f"n={n}: {len(padded)} rows, {len(edges)} pairs, {len(folded)} folded rows, "
              f"{checks} checks, {len(inside)} projected names, {len(remaining)} source rows.",
              flush=True)


def split_signs(source):
    """Distribute the two signs over two disjoint sets of three pairs."""
    roots = {2} | {v + 2 for row in source for v, _ in row}
    moved = tuple(tuple((v + 2, s) for v, s in row) for row in source)
    base = encode(pad_with(moved + (((0, 1), (1, 1), (2, 1)),), balanced_grid))
    names = active_names(base)
    groups = {0: ((4, 13), (7, 16), (8, 17)),
              1: ((0, 9), (2, 11), (3, 12))}
    links = (frozenset(((a, 1), (b, 1), (v, s)))
             for s, pairs in groups.items() for a, b in pairs for v in names - {a, b})
    endpoints = {v for pairs in groups.values() for pair in pairs for v in pair}
    guards = (frozenset(((v, 0), (9 * r + 4, 1), (9 * r + 5, 1)))
              for v in endpoints for r in roots)
    return base.union(links, guards), groups, endpoints


def keeps_grid_blocker(key, pivot):
    positive, negative = (pivot, 1), (pivot, 0)
    local = eliminate(encode(balanced_grid(pivot // 9)), pivot)
    positive_tails = [row - {positive} for row in key if positive in row]
    negative_tails = [row - {negative} for row in key if negative in row]
    for blocker in local:
        if len(blocker) != 4:
            continue
        if any(frozenset(three) in key for three in combinations(blocker, 3)):
            continue
        left = [tail for tail in positive_tails if tail <= blocker]
        right = [tail for tail in negative_tails if tail <= blocker]
        if left and right and all(p | q == blocker for p in left for q in right):
            return True
    return False


def verify_split_signs():
    blocked = 0
    for n in (0, 1, 2, 4):
        source = PINS + (((3, 1), (4, 1), (5, 1)),) + tuple(
            ((8 + 3 * i, 1), (9 + 3 * i, 1), (10 + 3 * i, 1)) for i in range(n)
        )
        key, groups, endpoints = split_signs(source)
        names = active_names(key)
        assert all(len(row) == 3 for row in key)
        assert not paired_edges(key) and not twin_bodies(key) and fold(key) == key
        assert all(keeps_grid_blocker(key, v) for v in names)
        remain, matching = matching_residual(key)
        assert not matching and encode(remain) == key
        assert find_cut(key, 8) is None
        assert RepairSearch(key).find((len(names) + 1).bit_length() - 1) is None
        for plan in candidates(key):
            v, sign = next(iter(plan.items()))
            a, b = next(pair for pair in groups[1 - sign] if set(pair).isdisjoint(plan))
            assert frozenset(((a, 1), (b, 1), (v, 1 - sign))) in key
            blocked += 1
        assert inspect(key, {0: 1, 9: 1}, 8) is None
        assert inspect(key, {4: 0}, 8) is None

        # Supply the twelve proposed endpoint values to the certificate checker.
        projected, _, _ = inspect(key, {v: 1 for v in endpoints}, 8)
        assert projected <= encode(tuple(tuple((9 * (v + 2), s) for v, s in row) for row in source))

    rng = Random(0xD312)
    for _ in range(80):
        source = tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(7), 3))
                       for _ in range(rng.randrange(10)))
        values = {v: rng.randrange(2) for v in range(7)}
        rooted = {v + 2: s for v, s in values.items()} | {0: 1, 1: 1}
        key, _, endpoints = split_signs(source)
        model = grid_model(rooted, rooted) | {v: int(v in endpoints) for v in range(18)}
        assert truth(key, model) == truth(source, values)
    print(f"Split signs: four fixtures, {blocked} blocked phase probes, 80 tested model lifts.",
          flush=True)


if __name__ == "__main__":
    verify_small()
    verify_spares()
    verify_split_signs()
