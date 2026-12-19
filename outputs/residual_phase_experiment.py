"""Replay shared-phase projection and the intact-pair obstruction."""

from itertools import combinations, product
from random import Random

from residual_obligation_experiment import reinforce
from residual_separator_experiment import (
    boundary_family, components, encode, grid_model, incidence, repairs, run_elimination, truth,
)


def compact(key, cap):
    adjacency, incident = incidence(key)
    combined = set()
    tried = 0
    for fence in [()] + [(v,) for v in sorted(adjacency)]:
        for inside in components(adjacency, fence):
            if len(inside) > cap or inside <= combined:
                continue
            tried += 1
            touched = frozenset().union(*(incident[v] for v in inside))
            if repairs(fence, inside, touched) is not None:
                combined.update(inside)
    return frozenset(row for row in key if not any(v in combined for v, _ in row)), combined, tried


def restrict(key, plan):
    return frozenset(
        frozenset((v, s) for v, s in row if v not in plan)
        for row in key if not any(plan.get(v) == s for v, s in row)
    )


def inspect(key, plan, cap):
    residual = restrict(key, plan)
    keep, inside, checks = compact(residual, cap)
    if all(any(old <= row for old in key) for row in keep):
        old_names = {v for row in key for v, _ in row}
        new_names = {v for row in keep for v, _ in row}
        if len(new_names) < len(old_names):
            return keep, inside, checks
    return None


def candidates(key):
    _, incident = incidence(key)
    names = sorted(incident, key=lambda v: (-len(incident[v]), v))
    for left, right in combinations(names, 2):
        for phases in product((1, 0), repeat=2):
            yield dict(zip((left, right), phases))
    for name in names:
        for phase in (1, 0):
            yield {name: phase}


PAIRS = ((2, 11), (3, 12), (4, 13))


def with_spares(source):
    key, _ = reinforce(source)
    names = {v for row in key for v, _ in row}
    links = (
        frozenset(((left, 1), (right, 1), (v, phase)))
        for left, right in PAIRS for v in names - {left, right}
        for phase in (0, 1)
    )
    return key.union(links)


def exhaustive_conditioning():
    rng = Random(0x5A13)
    accepted_count = 0
    for _ in range(120):
        key = encode(tuple(tuple((rng.randrange(4), rng.randrange(2))
                                 for _ in range(rng.randrange(4)))
                           for _ in range(rng.randrange(10))))
        originals = [dict(enumerate(p)) for p in product((0, 1), repeat=4)]
        for plan in candidates(key):
            g = restrict(key, plan)
            compacted, inside, _ = compact(g, 3)
            for assignment in originals:
                desired = all(not any(v in inside for v, _ in r) for r in compacted)
                assert desired
                extensions = (
                    assignment | dict(zip(sorted(inside), bits))
                    for bits in product((0, 1), repeat=len(inside))
                )
                assert truth(compacted, assignment) == any(truth(g, b) for b in extensions)
            result = inspect(key, plan, 3)
            if result is not None:
                accepted_count += 1
                assert any(truth(result[0], a) for a in originals) == any(truth(key, a) for a in originals)
    print(f"Exhaustive boundary extensions verified across 120 small formulas and {accepted_count} accepted phases.",
          flush=True)


def verify():
    exhaustive_conditioning()
    for n in (0, 1, 2, 4, 8, 16, 32):
        source = boundary_family(n)
        key, _ = reinforce(source)
        for steps, plan in enumerate(candidates(key), 1):
            result = inspect(key, plan, 8)
            if result is not None:
                break
        else:
            raise AssertionError("No shared phase accepted")
        remain, inside, checks = result
        assert plan == {0: 1, 9: 1}
        expected = encode(tuple(tuple((9*(v+2), s) for v, s in row) for row in source))
        assert remain == expected
        assert run_elimination(remain) == (False, 2*n + 4, 2*n + 3, 0)
        print(f"n={n}: {steps} phase probes, {checks} local checks, {len(inside)} projected names, "
              f"{len(remain)} original clauses remain.", flush=True)

    blocked = 0
    for n in (0, 1, 2, 4, 8):
        key = with_spares(boundary_family(n))
        names = {v for row in key for v, _ in row}
        for plan in candidates(key):
            left, right = next(p for p in PAIRS if not (set(p) & plan.keys()))
            pair = frozenset(((left, 1), (right, 1)))
            v, s = next(iter(plan.items()))
            assert pair | {(v, 1-s)} in key
            assert pair not in key and all(r not in key for r in (frozenset(), frozenset(((left, 1),)),
                                                                   frozenset(((right, 1),))))
            assert len(names) - len(plan) > 9
            blocked += 1
        # Evaluate the full routine on two probes per instance as well.
        assert inspect(key, {0: 1, 9: 1}, 8) is None
        assert inspect(key, {2: 1, 3: 1}, 8) is None
    print(f"Checked the intact-pair obstruction for {blocked} probes on 5 instances.", flush=True)

    rng = Random(0xA56)
    for _ in range(80):
        source = tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(7), 3))
                       for _ in range(rng.randrange(10)))
        values = {v: rng.randrange(2) for v in range(7)}
        rooted = {v+2: s for v, s in values.items()} | {0: 1, 1: 1}
        extension = grid_model(rooted, rooted)
        for v in range(18):
            extension[v] = int(v % 9 not in (1, 5, 6))
        assert truth(with_spares(source), extension) == truth(source, values)
    print("Checked 80 lifts through the spare-pair construction.", flush=True)


if __name__ == "__main__":
    verify()
