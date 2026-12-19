"""Replay the executable closure and its use in the two-side certificate."""

from itertools import combinations, product
from random import Random

from residual_interface_experiment import (
    THIRD_BRIDGE, active_names, cone, encode, inspect, make_family, mask, plan, trial, truth,
)


def rule_program(key):
    return [(frozenset((w, 1 - t) for w, t in row - {head}), head)
            for row in key for head in row]


def close(key, seed):
    rules = rule_program(key)
    facts = set(seed)
    fuel = len({head for _, head in rules} - facts)
    sweeps = 0
    for _ in range(fuel):
        sweeps += 1
        next_facts = facts | {head for body, head in rules if body <= facts}
        if next_facts == facts:
            break
        facts = next_facts
    assert all(head in facts for body, head in rules if body <= facts)
    assert sweeps * len(rules) <= len(rules)**2
    return facts, sweeps, len(rules)


def marks(key):
    facts, _, _ = close(key, plan(key))
    return facts if len({v for v, _ in facts}) == len(facts) else None


def verify_soundness():
    random = Random(0x73A0)
    cubes = [dict(enumerate(bits)) for bits in product((0, 1), repeat=6)]
    cases = witnessed = added = accepted = 0
    for _ in range(160):
        key = encode(tuple(tuple((v, random.randrange(2)) for v in random.sample(range(6), random.randrange(4)))
                           for _ in range(random.randrange(14))))
        models = [values for values in cubes if truth(key, values)]
        names = sorted(active_names(key))
        for _ in range(12):
            seed = {(v, random.randrange(2)) for v in names if random.randrange(3) == 0}
            facts, _, _ = close(key, seed)
            assert seed <= facts
            assert {v for v, _ in facts} <= set(names)
            for model in models:
                if seed <= model.items():
                    assert facts <= model.items()
                    witnessed += 1
            added += len(facts - seed)
            cases += 1
        for r in range(len(names) + 1):
            for side in combinations(names, r):
                outcome = trial(key, frozenset(side), 4, marks)
                if outcome is not None:
                    assert bool(models) == all(any(truth(part, a) for a in cubes) for part in outcome)
                    accepted += 1
    print(f"Checked {cases} closures, {witnessed} matching witnesses, {added} derived signed facts, "
          f"and {accepted} accepted two-side splits against exhaustive assignments.")


def verify_masked():
    for n in (0, 1, 4, 16, 32):
        double, _ = make_family(n)
        before = double | {THIRD_BRIDGE}
        key = mask(before)
        chosen_side = cone(key, 0, 18, 1)
        assert chosen_side == cone(before, 0, 18, 1)
        other_side = active_names(key) - chosen_side
        stats = []
        added_names = {1, 5, 6, 10, 14, 15}
        for parity, side in enumerate((chosen_side, other_side)):
            local = frozenset(row for row in key if {v for v, _ in row} <= side)
            first = plan(local)
            facts, sweeps, rules = close(local, first)
            assert len(first) == 12
            assert facts - first == {(2 * v + parity, 0) for v in added_names}
            stats.append((sweeps, rules))
        old = trial(before, chosen_side, 8)
        assert old is not None and trial(key, chosen_side, 8) is None
        assert trial(key, chosen_side, 8, marks) == old
        print(f"n={n}: six negative marks per side, (sweeps, rules) = {stats}, two {len(old[0])}-row outputs.")


def verify_alternative_phase():
    left = frozenset(((0, 1), (1, 1), (2, 1)))
    right = frozenset(((3, 1), (4, 1), (5, 1)))
    crossing = frozenset(((0, 0), (3, 0), (4, 0)))
    key = frozenset((left, right, crossing))
    side = cone(key, 0, 1, 1)
    assert side == frozenset((0, 1, 2)) and trial(key, side, 0, marks) is None
    part_l = frozenset((left,))
    part_r = frozenset((right,))
    alt_l, alt_r = {0: 0, 1: 1, 2: 1}, {3: 1, 4: 1, 5: 1}
    assert crossing & alt_l.items()
    assert inspect(part_l, alt_l, 0)[0] == inspect(part_r, alt_r, 0)[0] == frozenset()
    print("Closed positive marks miss the six-name crossing; an alternative phase certifies both empty outputs.")


if __name__ == "__main__":
    verify_soundness()
    verify_masked()
    verify_alternative_phase()
