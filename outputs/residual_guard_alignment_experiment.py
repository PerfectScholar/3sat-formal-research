"""Replay signed-incidence recovery under independent variable flips."""

from collections import defaultdict
from random import Random

from residual_autarky_profile_experiment import prepare as frequency_prepare
from residual_binary_lookahead_experiment import protect
from residual_guard_discovery_experiment import build, inspect
from residual_unique_autarky_experiment import tag
from residual_uniform_autarky_experiment import normalized


def regions(formula):
    observed = defaultdict(int)
    names = {}
    for row in formula:
        for v, sign in row:
            names[v] = None
            for w, _ in row:
                observed[v, w] |= 1 << sign
    graph = {v: {v} for v in names}
    for (v, w), mask in observed.items():
        if mask == 3:
            graph[v].add(w)
            graph[w].add(v)
    groups = {}
    for seed in names:
        reachable = {seed}
        for _ in range(4):
            reachable = set().union(*(graph[v] for v in reachable))
        groups[seed] = frozenset(reachable)
    return groups


def candidates(formula):
    groups = regions(formula)
    crosses = [row for row in formula if any(
        any(w not in groups[v] for w, _ in row) for v, _ in row
    )]
    covered = {v for row in crosses for v, _ in row}
    positive = {v for row in crosses for v, bit in row if bit}
    missing = [v for v in groups if v not in covered]
    two = missing[:2]
    return [positive, *(positive | {v} for v in two), positive | set(two)], groups, missing


def change(formula, flip):
    return [tuple((v, bit ^ (v in flip)) for v, bit in row) for row in formula]


def align(formula):
    guesses, groups, missing = candidates(formula)
    kept = set(inspect(formula)[0])
    for g in guesses:
        surviving = inspect(change(formula, g))[0]
        kept.intersection_update(change(surviving, g))
    return [row for row in formula if row in kept], guesses, groups, missing


if __name__ == "__main__":
    rng = Random(87)
    sources = [
        protect([]),
        protect([((0, False), (1, False), (2, False))]),
        protect(normalized([()])),
    ]
    results = []
    main_pass = []
    for source in sources:
        formula, main = build(source, copies=3)
        names = sorted({v for row in formula for v, _ in row})
        rename = dict(zip(names, rng.sample(range(1 << 63, (1 << 63)+30_000_000), len(names))))
        renamed = [tuple((rename[v], b) for v, b in rng.sample(row, len(row))) for row in formula]
        rng.shuffle(renamed)
        all_names = set(rename.values())
        reference = {frozenset((rename[v], b) for v, b in row) for row in main}
        structure = regions(renamed)
        assert len(set(structure.values())) == 4
        counts = []
        for mask in (
            set(), all_names, {rename[v] for v in names if v % 2 == 0},
            {v for v in all_names if rng.getrandbits(1)},
        ):
            altered = change(renamed, mask)
            residual, guesses, groups, missing = align(altered)
            assert groups == structure and len(missing) == 2 and len(guesses) == 4
            assert mask in guesses
            assert {frozenset(row) for row in change(residual, mask)} <= reference
            counts.append(len(residual))
            if not mask:
                simplified, _ = frequency_prepare(residual)
                visible = {rename[tag(0, 74+v)] for row in source for v, _ in row}
                assert all(v in visible for row in simplified for v, _ in row)
                main_pass.append((len(residual), len(simplified)))
        results.append((len(formula), len(main), counts))
    print(f"Signed-incidence regions and polarisations checked on twelve inputs: {results}.")
    print(f"Earlier frequency pass on three recovered, unflipped main blocks: {main_pass}.")

    small = [
        ((0, False), (1, False), (2, True)),
        ((3, False), (4, False), (5, True)),
        ((2, False), (3, False), (4, False)),
        ((5, False), (0, False), (1, False)),
    ]
    altered = change(small, set(range(6)))
    assert not align(small)[0] and not align(altered)[0]
    print("The four-clause orientation counterexample from the prior stage is removed in both orientations.")
    blocker = [
        ((3, False), (5, False), (6, True)), ((0, False), (4, True), (6, True)),
        ((2, True), (4, True), (5, True)), ((1, False), (3, True), (4, True)),
        ((0, True), (2, False), (3, False)), ((1, True), (3, True), (5, True)),
        ((3, True), (4, False), (5, True)),
    ]
    reversed_blocker = change(blocker, set(range(7)))
    assert not align(blocker)[0] and align(reversed_blocker)[0] == reversed_blocker
    print("A seven-clause control is eliminated in one orientation and remains fixed in the other.")
