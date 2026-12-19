"""Replay incidence discovery when opposite tails use different pairs."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from residual_pair_experiment import active_names, paired_edges, split_signs, verify_split_signs
from residual_phase_experiment import boundary_family, encode, inspect, run_elimination, truth


def tail_index(key):
    incidence = defaultdict(set)
    for row in key:
        if len(row) == 3:
            for tail in row:
                left, right = sorted(row - {tail})
                if left[1] == right[1] == 1 and tail[0] not in (left[0], right[0]):
                    incidence[left[0], right[0], tail[1]].add(tail[0])
    return incidence


def signed_edges(key):
    names = active_names(key)
    if len(names) < 3:
        pairs = set(combinations(sorted(names), 2))
        return {0: pairs, 1: pairs}
    groups = {0: set(), 1: set()}
    for (left, right, sign), tails in tail_index(key).items():
        if len(tails) == len(names) - 2:
            groups[sign].add((left, right))
    return groups


def reference_edges(key):
    names = active_names(key)
    return {
        sign: {(a, b) for a, b in combinations(sorted(names), 2)
               if all(frozenset(((a, 1), (b, 1), (v, sign))) in key for v in names - {a, b})}
        for sign in (0, 1)
    }


def check_group_disjunction(key, assignments, groups):
    count = 0
    for a in assignments:
        if truth(key, a):
            assert any(all(a[x] or a[y] for x, y in groups[sign]) for sign in (0, 1))
            count += 1
    return count


def signed_fold(key, groups):
    names = active_names(key)
    exceptional = []
    bodies = set()
    for sign, pairs in groups.items():
        for a, b in pairs:
            witness = {v: 0 if v in (a, b) else sign for v in names}
            if truth(key, witness):
                exceptional.append(witness)
            else:
                bodies.add(frozenset(((a, 1), (b, 1))))
    augmented = key | bodies
    reduced = frozenset(
        row for row in augmented
        if not any(frozenset(part) in augmented
                   for size in range(len(row)) for part in combinations(row, size))
    )
    return exceptional, reduced


def coverage_query(key, pair, cap):
    a, b = pair
    names = active_names(key)
    positive = set()
    negative = set()
    for v in names - set(pair):
        if frozenset(((a, 1), (b, 1), (v, 1))) in key:
            positive.add(v)
        if frozenset(((a, 1), (b, 1), (v, 0))) in key:
            negative.add(v)
    missing = sorted(names - positive - negative - set(pair))
    if len(missing) > cap:
        return None
    forced = {v: int(v in positive) for v in names}
    return any(truth(key, forced | dict(zip(missing, values)))
               for values in product((0, 1), repeat=len(missing)))


def verify_small():
    rng = Random(0x6A529)
    assignments = [dict(enumerate(bits)) for bits in product((0, 1), repeat=6)]
    models, checked_queries = 0, 0
    for _ in range(240):
        rows = [tuple((v, rng.randrange(2)) for v in rng.sample(range(6), rng.randrange(4)))
                for _ in range(rng.randrange(16))]
        key = encode(tuple(rows))
        groups = signed_edges(key)
        assert groups == reference_edges(key)
        witnesses, folded = signed_fold(key, groups)
        assert all(truth(key, a) for a in witnesses)
        assert all(truth(key, a) == truth(folded, a) for a in assignments)
        names = active_names(key)
        if len(names) > 4:
            models += check_group_disjunction(key, assignments, groups)
        for x, y in combinations(sorted(names), 2):
            answer = coverage_query(key, (x, y), (len(names) + 1).bit_length() - 1)
            if answer is not None:
                assert answer == any(truth(key, a) and not (a[x] or a[y]) for a in assignments)
                checked_queries += 1
    # An all-positive row prevents the all-zero exception for the negative pair.
    planted = encode(tuple(((a, 1), (b, 1), (v, s))
                           for a, b, s in ((0, 1, 0), (2, 3, 1))
                           for v in set(range(6)) - {a, b}))
    groups = signed_edges(planted)
    assert groups == {0: {(0, 1)}, 1: {(2, 3)}}
    models += check_group_disjunction(planted, assignments, groups)
    assert all(not truth(planted, a) or a[0] or a[1] for a in assignments)
    assert any(truth(planted, a) and not (a[2] or a[3]) for a in assignments)
    witnesses, folded = signed_fold(planted, groups)
    assert witnesses and frozenset(((0, 1), (1, 1))) in folded
    print(f"Matched 240 reference scans, checked 15,360 assignment comparisons, and tested "
          f"the group disjunction on {models} models.", flush=True)
    print(f"Matched {checked_queries} eligible coverage queries with exhaustive models.", flush=True)


def verify_mixed_coverage():
    links = tuple(((0, 1), (1, 1), (v, v % 2)) for v in range(2, 10))
    free_names = (((10, 1), (11, 1), (6, 1)),)
    consistent = encode(links + free_names)
    blocked = encode(links + free_names + (((2, 1), (3, 0), (4, 1)),))
    assert signed_edges(blocked) == {0: set(), 1: set()}
    assert coverage_query(blocked, (0, 1), 1) is None
    assert coverage_query(blocked, (0, 1), 2) is False
    assert coverage_query(consistent, (0, 1), 2) is True
    print("Mixed signs and two free names certified a new binary clause in at most four tests.",
          flush=True)


def verify_discovery():
    for n in (0, 1, 2, 4, 8, 16, 32):
        source = boundary_family(n)
        padded, expected, _ = split_signs(source)
        assert not paired_edges(padded)
        groups = signed_edges(padded)
        assert groups == {s: set(pairs) for s, pairs in expected.items()}
        exceptional, folded = signed_fold(padded, groups)
        assert not exceptional
        bodies = {frozenset(((a, 1), (b, 1))) for pairs in groups.values() for a, b in pairs}
        assert all(not any(body < row for body in bodies) for row in folded)
        phase = {v: 1 for pairs in groups.values() for pair in pairs for v in pair}
        assert len(phase) == 12
        remaining, private, checks = inspect(padded, phase, 8)
        shifted = encode(tuple(tuple((9 * (v + 2), s) for v, s in row) for row in source))
        assert remaining == shifted
        assert run_elimination(remaining) == (False, 2 * n + 4, 2 * n + 3, 0)
        print(f"n={n}: {len(padded)} rows, 6 pairs, {len(folded)} folded rows, 1 proposed phase, "
              f"{checks} checks, {len(private)} projected names, {len(remaining)} source rows.",
              flush=True)

    other, _, _ = split_signs(())
    offset = max(active_names(padded)) + 1
    renamed = frozenset(frozenset((v + offset, s) for v, s in row) for row in other)
    separated = padded | renamed
    assert signed_edges(separated) == {0: set(), 1: set()}
    names = active_names(separated)
    cap = (len(names) + 1).bit_length() - 1
    indexed = tail_index(separated)
    assert len(names) > cap + 2
    assert all(len(indexed.get((a, b, 0), set()) | indexed.get((a, b, 1), set()))
               < len(names) - 2 - cap for a, b, _ in indexed)
    print("Two disjoint copies defeated both global coverage scans.", flush=True)


if __name__ == "__main__":
    verify_small()
    verify_mixed_coverage()
    verify_discovery()
    verify_split_signs()
