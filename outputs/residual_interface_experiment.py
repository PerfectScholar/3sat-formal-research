"""Replay the two local witnesses and the redundant negative-crossing obstruction."""

from itertools import combinations, product
from random import Random

from residual_batch_separators_experiment import THIRD_BRIDGE, make_family
from residual_components_experiment import BRIDGE, SECOND_BRIDGE, active_names, coverage_schedule, relabel
from residual_obligation_experiment import RepairSearch
from residual_phase_experiment import boundary_family, encode, inspect, truth
from residual_separator_experiment import grid_model
from residual_signed_experiment import signed_edges, split_signs
from support_blind_reduction import PINS


def scopes(key):
    return {row: {v for v, _ in row} for row in key}


def plan(key):
    return {(v, 1) for pairs in signed_edges(key).values() for pair in pairs for v in pair}


def trial(key, side, cap, mark_builder=plan):
    names = active_names(key)
    opposite = names - side
    lookup = scopes(key)
    first = frozenset(row for row, used in lookup.items() if used <= side)
    last = frozenset(row for row, used in lookup.items() if used <= opposite)
    left_marks, right_marks = mark_builder(first), mark_builder(last)
    if left_marks is None or right_marks is None:
        return None
    together = left_marks | right_marks
    if any(row.isdisjoint(together) for row in key - first - last):
        return None
    outputs = []
    for local, marked in ((first, left_marks), (last, right_marks)):
        checked = inspect(local, dict(marked), cap)
        if checked is None or len(active_names(checked[0])) >= len(active_names(local)):
            return None
        outputs.append(checked[0])
    assert sum(len(active_names(out)) for out in outputs) + 2 <= len(names)
    return tuple(outputs)


def cone(key, a, b, sign):
    return frozenset({a, b} | {v for v in active_names(key)
                              if frozenset(((a, 1), (b, 1), (v, sign))) in key})


def seed_regions(key):
    ordered = sorted(active_names(key))
    seen = set()
    for sign, a, b in product((0, 1), ordered, ordered):
        side = cone(key, a, b, sign)
        if side not in seen:
            seen.add(side)
            yield side


def mask(key, first=2, second=4):
    return key | {frozenset(((first, 0), (second, 0), (v, 0))) for v in active_names(key)}


def unit_extended_plan(key):
    """Prototype the next candidate generator using unit consequences of a chosen phase."""
    marks = dict(plan(key))
    while True:
        fresh = {}
        for row in key:
            if any(marks.get(v) == sign for v, sign in row):
                continue
            remaining = [(v, sign) for v, sign in row if v not in marks]
            if not remaining:
                return None
            if len(remaining) == 1:
                v, sign = remaining[0]
                if fresh.get(v, sign) != sign:
                    return None
                fresh[v] = sign
        if not fresh:
            return set(marks.items())
        marks.update(fresh)


def verify_small():
    random = Random(0x72A1)
    assignments = [dict(enumerate(bits)) for bits in product((0, 1), repeat=6)]
    tests = accepted = 0
    for _ in range(160):
        key = encode(tuple(tuple((v, random.randrange(2)) for v in random.sample(range(6), random.randrange(4)))
                           for _ in range(random.randrange(12))))
        names = sorted(active_names(key))
        original = any(truth(key, a) for a in assignments)
        for size in range(len(names) + 1):
            for side in combinations(names, size):
                outcome = trial(key, frozenset(side), 4)
                tests += 1
                if outcome is not None:
                    assert original == all(any(truth(g, a) for a in assignments) for g in outcome)
                    accepted += 1
    print(f"Audited {tests} partitions of 160 formulas and checked all {accepted} accepted splits.", flush=True)


def verify_bridges():
    for n in (0, 1, 4, 16, 32):
        double, _ = make_family(n)
        triple = double | {THIRD_BRIDGE}
        side = cone(triple, 0, 18, 1)
        names = active_names(triple)
        assert side == frozenset(v for v in names if v % 2 == 0)
        checked = trial(triple, side, 8)
        assert checked is not None
        source = encode(boundary_family(n))
        assert tuple(map(len, checked)) == (len(source), len(source))
        extra = frozenset(frozenset(((4, 1), (a, 0), (b, 1)))
                          for a, b in list(combinations(sorted(names - side), 2))[:512])
        enlarged = triple | extra
        assert cone(enlarged, 0, 18, 1) == side
        assert trial(enlarged, side, 8) == checked
        augmented = mask(triple)
        assert trial(augmented, side, 8) is None
        assert trial(augmented, side, 8, unit_extended_plan) == checked
        print(f"n={n}: {len(names)} names, two {len(source)}-row outputs with zero phase branches, "
              f"also after adding {len(extra)} signed crossings.", flush=True)

    double, _ = make_family(0)
    triple = double | {THIRD_BRIDGE}
    names = sorted(active_names(triple))
    random = Random(0x720B)
    renamed = random.sample(range(1000, 200000), len(names))
    e = dict(zip(names, renamed))
    permuted = frozenset(frozenset((e[v], sign) for v, sign in row) for row in triple)
    assert trial(permuted, cone(permuted, e[0], e[18], 1), 8) is not None
    accepted = next((i for i, side in enumerate(seed_regions(permuted), 1)
                     if trial(permuted, side, 8) is not None), None)
    assert accepted is not None

    augmented = mask(triple)
    assert active_names(augmented) == set(names)
    assert coverage_schedule(augmented) == coverage_schedule(triple) == (0, 0)
    assert signed_edges(augmented) == signed_edges(triple) == {0: set(), 1: set()}
    both = tuple(seed_regions(augmented))
    assert all(trial(augmented, side, 8) is None for side in both)
    print(f"After an injective relabeling, found a split after {accepted} distinct regions. "
          f"The negative mask rejected all {len(both)} distinct seed regions.", flush=True)
    print("A unit-extended plan recovered the same two outputs on all five masked sizes tested.", flush=True)


def verify_mask_lift():
    model = next(a for a in (dict(enumerate(bits)) for bits in product((0, 1), repeat=8)) if truth(PINS, a))
    rooted = {v + 2: bit for v, bit in model.items()} | {0: 1, 1: 1}
    single, _, endpoints = split_signs(PINS)
    val = grid_model(rooted, rooted) | {v: int(v in endpoints) for v in range(18)}
    triple = relabel(single, 0) | relabel(single, 1) | {BRIDGE, SECOND_BRIDGE, THIRD_BRIDGE}
    augmented = mask(triple)
    witness = {v: val[v // 2] for v in active_names(triple)}
    assert not witness[2] and truth(augmented, witness)
    cap = (len(active_names(augmented)) + 1).bit_length() - 1
    assert RepairSearch(augmented).find(cap) is None
    print(f"Replayed the masked satisfying lift and unchanged entry at cap {cap}.", flush=True)


if __name__ == "__main__":
    verify_small()
    verify_bridges()
    verify_mask_lift()
