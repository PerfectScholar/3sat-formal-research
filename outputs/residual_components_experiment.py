"""Compare global, component-local, and one-vertex coverage schedules."""

from itertools import combinations, product
from random import Random

from residual_obligation_experiment import RepairSearch
from residual_phase_experiment import boundary_family, encode, inspect, restrict, run_elimination, truth
from residual_separator_experiment import components, grid_model, incidence
from residual_signed_experiment import active_names, signed_edges, split_signs, tail_index
from support_blind_reduction import PINS


BRIDGE = frozenset(((0, 1), (1, 1), (3, 1)))
SECOND_BRIDGE = frozenset(((4, 1), (5, 1), (7, 1)))


def relabel(key, parity):
    return frozenset(frozenset((2 * v + parity, s) for v, s in row) for row in key)


def parts(key):
    adjacent, incident = incidence(key)
    scopes = list(components(adjacent, ()))
    return [frozenset().union(*(incident[v] for v in scope)) for scope in scopes]


def scope_sizes(key):
    return sorted(len(active_names(block)) for block in parts(key))


def coverage_schedule(key):
    names = active_names(key)
    cap = (len(names) + 1).bit_length() - 1
    index = tail_index(key)
    if len(names) - 2 > cap:
        pairs = {(a, b) for a, b, _ in index}
    else:
        pairs = combinations(sorted(names), 2)
    counts = []
    for a, b in pairs:
        covered = len(index.get((a, b, 0), set()) | index.get((a, b, 1), set()))
        missing = len(names) - 2 - covered
        if missing <= cap:
            counts.append(1 << missing)
    return len(counts), sum(counts)


def balanced_choice(key):
    names = sorted(active_names(key))
    for v in names:
        if all(2 * size <= len(names)
               for bit in (0, 1) for size in scope_sizes(restrict(key, {v: bit}))):
            return v
    return None


def structural_visits(key, fuel):
    pivot = balanced_choice(key) if fuel else None
    if pivot is None:
        return 1
    return 1 + sum(structural_visits(block, fuel - 1)
                   for bit in (0, 1) for block in parts(restrict(key, {pivot: bit})))


def verify_small():
    rng = Random(0x70BC)
    assignments = [dict(enumerate(bits)) for bits in product((0, 1), repeat=6)]
    tested_cuts = 0
    for _ in range(240):
        key = encode(tuple(
            tuple((v, rng.randrange(2)) for v in rng.sample(range(6), rng.randrange(4)))
            for _ in range(rng.randrange(18))
        ))
        blocks = parts(key)
        scopes = [active_names(block) for block in blocks]
        assert sum(map(len, scopes)) == len(active_names(key))
        assert all(scope.isdisjoint(other) for scope, other in combinations(scopes, 2))
        assert frozenset().union(*blocks) == key - {frozenset()}
        for values in assignments:
            assert truth(key, values) == (
                frozenset() not in key and all(truth(block, values) for block in blocks)
            )
        n = len(active_names(key))
        assert sum(structural_visits(block, len(active_names(block))) for block in blocks) <= n * n
        for v in active_names(key):
            children = [restrict(key, {v: bit}) for bit in (0, 1)]
            child_sizes = [size for child in children for size in scope_sizes(child)]
            if all(2 * size <= n for size in child_sizes):
                assert sum(size * size for size in child_sizes) <= n * (n - 1)
                assert any(truth(key, a) for a in assignments) == any(
                    truth(child, a) for child in children for a in assignments
                )
                tested_cuts += 1
    print(f"Checked 15,360 model compositions and {tested_cuts} accepted balanced pivots.",
          flush=True)


def verify_separated_and_joined():
    for n in (0, 1, 4, 16, 32):
        source = boundary_family(n)
        raw, _, _ = split_signs(source)
        disconnected = relabel(raw, 0) | relabel(raw, 1)
        assert coverage_schedule(disconnected) == (0, 0)
        assert signed_edges(disconnected) == {0: set(), 1: set()}
        blocks = parts(disconnected)
        assert len(blocks) == 2
        count = 0
        for block in blocks:
            groups = signed_edges(block)
            plan = {v: 1 for group in groups.values() for pair in group for v in pair}
            assert len(plan) == 12
            assert sum(map(len, groups.values())) == 6
            out, _, _ = inspect(block, plan, 8)
            assert len(out) == len(source)
            assert run_elimination(out) == (False, 2 * n + 4, 2 * n + 3, 0)
            count += coverage_schedule(block)[0]
        assert count >= 12

        joined = disconnected | {BRIDGE}
        assert scope_sizes(joined) == [len(active_names(joined))]
        assert coverage_schedule(joined) == (0, 0)
        assert signed_edges(joined) == {0: set(), 1: set()}
        assert balanced_choice(joined) == 0
        nvars = len(active_names(joined))
        child_stats = []
        mass = 0
        for bit in (0, 1):
            child = restrict(joined, {0: bit})
            scopes = scope_sizes(child)
            assert len(scopes) == 2 and max(scopes) <= nvars // 2
            mass += sum(size * size for size in scopes)
            assert all(coverage_schedule(block)[0] > 0 for block in parts(child))
            child_stats.append(scopes)
        assert mass <= nvars * (nvars - 1)
        print(f"n={n}: {nvars} names, {count} local coverage queries when separated, "
              f"zero when joined, and conditioned sizes {child_stats}.", flush=True)


def verify_lifts_and_repair():
    gadget = PINS
    model = next(a for a in (dict(enumerate(bits)) for bits in product((0, 1), repeat=8))
                 if truth(gadget, a))
    rooted = {v + 2: bit for v, bit in model.items()} | {0: 1, 1: 1}
    raw, _, endpoints = split_signs(gadget)
    values = grid_model(rooted, rooted) | {v: int(v in endpoints) for v in range(18)}
    assert truth(raw, values)
    joined = relabel(raw, 0) | relabel(raw, 1) | {BRIDGE}
    lifted = {v: values[v // 2] for v in active_names(joined)}
    assert truth(joined, lifted)
    assert truth(joined | {SECOND_BRIDGE}, lifted)
    cap = (len(active_names(joined)) + 1).bit_length() - 1
    assert RepairSearch(joined).find(cap) is None
    assert RepairSearch(joined | {SECOND_BRIDGE}).find(cap) is None
    print(f"Tested both model lifts and both repair skips at cap {cap}.", flush=True)


def verify_nested_pivots():
    sizes = (4, 8, 16, 32, 64)
    counts = []
    for size in sizes:
        path = encode(tuple(((v, 1), (v + 1, 1)) for v in range(size - 1)))
        count = structural_visits(path, size)
        assert 1 < count <= size * size
        counts.append(count)
    print(f"Nested structural visits on paths with {sizes} names: {counts}.", flush=True)


def verify_double_bridge():
    probes = 0
    for n in (0, 1, 4):
        raw, _, _ = split_signs(boundary_family(n))
        joined = relabel(raw, 0) | relabel(raw, 1) | {BRIDGE, SECOND_BRIDGE}
        names = active_names(joined)
        assert coverage_schedule(joined) == (0, 0)
        assert signed_edges(joined) == {0: set(), 1: set()}
        assert scope_sizes(joined) == [len(names)]
        for v in names:
            for bit in (0, 1):
                assert scope_sizes(restrict(joined, {v: bit})) == [len(names) - 1]
                probes += 1
    print(f"Two disjoint bridges kept the residual connected on {probes} signed pivot tests.",
          flush=True)


if __name__ == "__main__":
    verify_small()
    verify_separated_and_joined()
    verify_lifts_and_repair()
    verify_nested_pivots()
    verify_double_bridge()
