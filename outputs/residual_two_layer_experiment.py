"""Replay support-only fence proposals and the two-layer reductions."""

from collections import defaultdict
from itertools import combinations
from random import Random

from residual_autarky_profile_experiment import prepare as frequency_prepare
from residual_binary_lookahead_experiment import protect
from residual_guard_alignment_experiment import candidates, change
from residual_guard_discovery_experiment import build, inspect
from residual_unique_autarky_experiment import tag
from residual_uniform_autarky_experiment import normalized
from residual_pure_sweep_experiment import autarky_pad


def incidence(formula):
    incident = defaultdict(set)
    for row in formula:
        for hub in {v for v, _ in row}:
            incident[hub].add(row)
    return incident


def fence_data(incident):
    names = set(incident)
    for hub, rows in incident.items():
        neighbors = defaultdict(set)
        positive = set()
        for row in rows:
            others = {v for v, _ in row if v != hub}
            for v in others:
                neighbors[v].update(others)
            positive.update(v for v, bit in row if bit)
        group = {hub} | {
            v for v, adj in neighbors.items() if names <= adj | {hub, v}
        }
        yield hub, group, positive


def inner(formula):
    selected = set()
    incident = incidence(formula)
    for hub, group, positive in fence_data(incident):
        rows = set().union(*(incident[v] for v in group))
        for phase in (False, True):
            if all(any(v in group and (phase if v == hub else v in positive) == bit
                       for v, bit in row) for row in rows):
                selected.update(group)
    return [row for row in formula if all(v not in selected for v, _ in row)]


def two_layer(formula):
    guesses, _, _ = candidates(formula)
    old = set(formula)
    new = set(formula)
    for flip in (set(), *guesses):
        oriented = change(formula, flip)
        outer = inspect(oriented)[0]
        old.intersection_update(change(outer, flip))
        new.intersection_update(change(inner(outer), flip))
    return ([row for row in formula if row in old], [row for row in formula if row in new])


if __name__ == "__main__":
    rng = Random(88)
    results = []
    tail_counts = []
    for source in (
        protect([]),
        protect([((0, False), (1, False), (2, False))]),
        protect(normalized([()])),
    ):
        formula, main = build(source, copies=3)
        names = sorted({v for row in formula for v, _ in row})
        labels = rng.sample(range(1 << 63, (1 << 63)+30_000_000), len(names))
        rename = dict(zip(names, labels))
        renamed = [tuple((rename[v], b) for v, b in rng.sample(row, len(row))) for row in formula]
        rng.shuffle(renamed)
        renamed_main = [tuple((rename[v], b) for v, b in row) for row in main]
        visible = {rename[tag(0, 74+v)] for row in source for v, _ in row}
        aux = {rename[tag(0, v)] for v in range(74)}
        hub = rename[tag(0, 0)]
        cases = (
            set(),
            set(labels),
            {rename[v] for v in names if v % 2 == 0},
            {v for v in labels if rng.getrandbits(1)},
        )
        counts = []
        for mask in cases:
            main_changed = change(renamed_main, mask)
            main_with_duplicates = main_changed + main_changed[:7]
            domains = {h: scope for h, scope, _ in fence_data(incidence(main_with_duplicates))}
            assert domains[hub] == aux
            inner_main = inner(main_with_duplicates)
            assert all(v in visible for row in inner_main for v, _ in row)
            changed = change(renamed, mask)
            old, new = two_layer(changed)
            assert set(new) <= set(old)
            projected = {frozenset(row) for row in change(new, mask)}
            source_rows = {
                frozenset((rename[tag(0, 74+v)], b ^ ((74+v) % 2 == 0)) for v, b in row)
                for row in source
            }
            assert projected <= source_rows
            counts.append((len(old), len(new)))
            if not mask:
                tail, _ = frequency_prepare(new)
                tail_counts.append((len(new), len(tail)))
        results.append((len(formula), counts))
    print(f"Outer and two-layer row counts under four flips on each source: {results}.")
    print(f"Two-layer and frequency-tail row counts on the unflipped sources: {tail_counts}.")

    source = [((0, False), (1, False), (2, False))]
    pad = autarky_pad(source, 1)
    extra = [((0, True), (v, False), (w, False)) for v, w in combinations(range(18, 21), 2)]
    changed = pad + extra
    domains = {h: scope for h, scope, _ in fence_data(incidence(changed))}
    assert domains[0] == set(range(21))
    assert inner(pad) == [((18, False), (19, False), (20, False))]
    assert inner(changed) == changed
    print(f"A three-row redundant augmentation defeats recovery on a {len(changed)}-row control.")
