"""Replay the two-way bounded repair search and the reinforced anchors."""

from itertools import product
from random import Random

from residual_separator_experiment import (
    anchored, boundary_family, clear_cuts, encode, grid_model, run_elimination, truth,
)


def witness_safe(key, plan):
    return all(
        not any(v in plan for v, _ in row) or any(plan.get(v) == s for v, s in row)
        for row in key
    )


class RepairSearch:
    def __init__(self, key):
        self.rows = sorted(tuple(sorted(row)) for row in key)
        self.incident = {}
        self.satisfies = {}
        for i, row in enumerate(self.rows):
            bit = 1 << i
            for v, sign in row:
                self.incident[v] = self.incident.get(v, 0) | bit
                self.satisfies[v, sign] = self.satisfies.get((v, sign), 0) | bit
        self.calls = 0

    def extend(self, plan, touched, satisfied, fuel):
        self.calls += 1
        missing = touched & ~satisfied
        if not missing:
            return plan
        if fuel == 0:
            return None
        missed = self.rows[(missing & -missing).bit_length() - 1]
        choices = [(v, s) for v, s in missed if v not in plan]
        assert len(choices) <= 2
        for v, s in choices:
            value = self.extend(
                plan | {v: s}, touched | self.incident[v],
                satisfied | self.satisfies[v, s], fuel - 1,
            )
            if value is not None:
                return value
        return None

    def find(self, cap):
        if cap == 0:
            return None
        for v in sorted(self.incident):
            for s in (1, 0):
                before = self.calls
                plan = self.extend({v: s}, self.incident[v], self.satisfies.get((v, s), 0), cap - 1)
                assert self.calls - before <= 2**cap - 1
                if plan is not None:
                    return plan
        return None


def erase(key, plan):
    return frozenset(row for row in key if not any(v in plan for v, _ in row))


def reinforce(source):
    key = anchored(source)
    names = {v for row in key for v, _ in row}
    roots = {2} | {v + 2 for row in source for v, _ in row}
    negative = [((0, 1), (9, 1), (v, 0)) for v in names - {0, 9}]
    guards = [((a, 0), (9*r + 4, 1), (9*r + 5, 1)) for a in (0, 9) for r in roots]
    return encode(tuple(key) + tuple(negative + guards)), roots


def verify():
    rng = Random(0xA617)
    comparisons = 0
    for _ in range(300):
        key = encode(tuple(tuple((rng.randrange(5), rng.randrange(2))
                                 for _ in range(rng.randrange(4)))
                           for _ in range(rng.randrange(11))))
        names = sorted({v for row in key for v, _ in row})
        valid = []
        for phases in product((None, 0, 1), repeat=len(names)):
            plan = {v: b for v, b in zip(names, phases) if b is not None}
            if plan and witness_safe(key, plan):
                valid.append(len(plan))
        minimum = min(valid, default=len(names) + 1)
        for cap in range(len(names) + 1):
            search = RepairSearch(key)
            found = search.find(cap)
            assert (found is not None) == (minimum <= cap)
            if found:
                assert len(found) <= cap and witness_safe(key, found)
                remain = erase(key, found)
                for bits in product((0, 1), repeat=len(names)):
                    original = dict(zip(names, bits))
                    assert not truth(key, original) or truth(remain, original)
                    assert not truth(remain, original) or truth(key, original | found)
            comparisons += 1
    print(f"Matched {comparisons} bounded decisions against exhaustive partial assignments.", flush=True)

    six = {0: 1, 2: 0, 3: 0, 4: 1, 7: 0, 8: 1}
    for n in (0, 1, 2, 4, 8, 16, 32):
        source = boundary_family(n)
        linked = anchored(source)
        assert witness_safe(linked, six)
        assert all(0 not in {v for v, _ in row} for row in erase(linked, six))
        finder = RepairSearch(linked)
        plan = finder.find(6)
        assert plan is not None and len(plan) <= 6 and plan.get(0) == 1 and witness_safe(linked, plan)
        remainder, cuts = clear_cuts(erase(linked, plan), 8)
        assert run_elimination(remainder) == (False, 2 * n + 4, 2 * n + 3, 0)
        print(f"n={n}: {finder.calls} repair nodes; then {cuts} cuts leave {len(remainder)} clauses.",
              flush=True)

    for n in (0, 1, 2, 4, 8, 16, 32):
        source = boundary_family(n)
        hard, roots = reinforce(source)
        finder = RepairSearch(hard)
        limit = (len(finder.incident) + 1).bit_length() - 1
        assert limit <= len(roots) or n == 0
        assert finder.find(limit) is None
        print(f"n={n}: reinforced repair cap {limit}, {finder.calls} nodes, no repair.", flush=True)

    for _ in range(80):
        source = tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(7), 3))
                       for _ in range(rng.randrange(10)))
        hard, _ = reinforce(source)
        values = {v: rng.randrange(2) for v in range(7)}
        rooted = {v+2: sign for v, sign in values.items()} | {0: 1, 1: 1}
        assert truth(hard, grid_model(rooted, rooted)) == truth(source, values)
    print("Checked 80 reinforced model lifts.", flush=True)


if __name__ == "__main__":
    verify()
