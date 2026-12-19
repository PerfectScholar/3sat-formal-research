"""Replay the batch schedule, the two-name repair, and the three-crossing fixed point."""

from itertools import combinations, product
from random import Random

from residual_components_experiment import (
    BRIDGE, SECOND_BRIDGE, active_names, balanced_choice, coverage_schedule, parts, relabel,
    scope_sizes,
)
from residual_obligation_experiment import RepairSearch
from residual_phase_experiment import boundary_family, encode, restrict, truth
from residual_separator_experiment import grid_model
from residual_signed_experiment import signed_edges, split_signs
from support_blind_reduction import PINS


THIRD_BRIDGE = frozenset(((6, 1), (9, 1), (11, 1)))


def shadow(key, cut):
    return frozenset(frozenset((v, s) for v, s in row if v not in cut) for row in key)


def cuts(names, cap):
    ordered = sorted(names)
    for size in range(1, cap + 1):
        yield from combinations(ordered, size)


def restrictions(key, cut):
    for bits in product((0, 1), repeat=len(cut)):
        yield restrict(key, dict(zip(cut, bits)))


def choose(key, cap):
    names = active_names(key)
    for cut in cuts(names, cap):
        if all(2 * size <= len(names) for size in scope_sizes(shadow(key, cut))):
            return cut
    return None


def exhaustive_tree(key, cap, fuel):
    cut = choose(key, cap) if fuel else None
    offered = sum(1 for _ in cuts(active_names(key), cap)) if fuel else 0
    if cut is None:
        names = sorted(active_names(key))
        satisfiable = any(truth(key, dict(zip(names, bits)))
                          for bits in product((0, 1), repeat=len(names)))
        return satisfiable, 1, offered

    visits, checks, satisfiable = 1, offered + (1 << len(cut)), False
    for conditioned in restrictions(key, cut):
        branch = frozenset() not in conditioned
        for block in parts(conditioned):
            result, child_visits, child_checks = exhaustive_tree(block, cap, fuel - 1)
            branch &= result
            visits += child_visits
            checks += child_checks
        satisfiable |= branch
    return satisfiable, visits, checks


def verify_small():
    random = Random(0x71BA)
    assignments = [dict(enumerate(bits)) for bits in product((0, 1), repeat=6)]
    accepted, trees = 0, 0
    for _ in range(160):
        key = encode(tuple(
            tuple((v, random.randrange(2)) for v in random.sample(range(6), random.randrange(4)))
            for _ in range(random.randrange(18))
        ))
        names = active_names(key)
        n = len(names)
        satisfiable = any(truth(key, assignment) for assignment in assignments)
        for cap in (1, 2, 3):
            blocks = parts(key)
            summary = [exhaustive_tree(block, cap, len(active_names(block))) for block in blocks]
            assert satisfiable == (frozenset() not in key and all(item[0] for item in summary))
            assert sum(item[1] for item in summary) <= n ** (cap + 1)
            assert sum(item[2] for item in summary) <= (cap * (n + 1)**cap + 2**cap) * n**(cap + 1)
            trees += 1
        for cut in cuts(names, 3):
            erased = shadow(key, cut)
            if any(2 * size > n for size in scope_sizes(erased)):
                continue
            children = list(restrictions(key, cut))
            assert len(children) == 2**len(cut)
            assert all(child <= erased for child in children)
            assert satisfiable == any(truth(child, a) for child in children for a in assignments)
            for cap in range(len(cut), 4):
                mass = sum(size**(cap + 1) for child in children for size in scope_sizes(child))
                assert mass <= n**cap * (n - len(cut))
            accepted += 1
    print(f"Checked {trees} complete small schedules and {accepted} admitted cuts.", flush=True)


def verify_phasewise_gap():
    key = encode((((0, 1), (1, 1), (2, 1)), ((0, 1), (3, 1), (4, 1)),
                  ((0, 0), (2, 1), (3, 1)), ((0, 0), (4, 1), (1, 1))))
    assert [scope_sizes(child) for child in restrictions(key, (0,))] == [[2, 2], [2, 2]]
    assert scope_sizes(shadow(key, (0,))) == [4]
    print("The phasewise pivot has two components of size two under each bit; its shadow has size four.",
          flush=True)


def make_family(n):
    single, _, _ = split_signs(boundary_family(n))
    joined = relabel(single, 0) | relabel(single, 1) | {BRIDGE, SECOND_BRIDGE}
    return joined, len(active_names(single))


def verify_bridges():
    for n in (0, 1, 4, 16, 32):
        double, side = make_family(n)
        triple = double | {THIRD_BRIDGE}
        names = active_names(double)
        assert active_names(triple) == names
        assert scope_sizes(shadow(double, (0, 4))) == [side - 2, side]
        sizes = [scope_sizes(child) for child in restrictions(double, (0, 4))]
        assert sizes == [[side - 2, side]] * 4
        assert scope_sizes(shadow(triple, (0, 4, 6))) == [side - 3, side]
        three_sizes = [scope_sizes(child) for child in restrictions(triple, (0, 4, 6))]
        assert three_sizes == [[side - 3, side]] * 8
        assert coverage_schedule(triple) == (0, 0)
        assert signed_edges(triple) == {0: set(), 1: set()}
        if n == 0:
            assert balanced_choice(double) is None
            assert choose(double, 2) == (0, 4)
        print(f"n={n}: two bridges on {len(names)} names, four residual sizes {sizes}.", flush=True)
        if n == 32:
            print(f"n={n}: a three-name cut gives {three_sizes[0]} under each of eight phases.", flush=True)

    double, _ = make_family(0)
    triple = double | {THIRD_BRIDGE}
    names = active_names(triple)
    candidates, phases = 0, 0
    for cut in cuts(names, 2):
        remaining = names - set(cut)
        for child in restrictions(triple, cut):
            assert active_names(child) == remaining
            assert scope_sizes(child) == [len(remaining)]
            phases += 1
        candidates += 1
    print(f"Three bridges keep every remaining name connected for {phases} phases of {candidates} cuts.",
          flush=True)


def verify_lift_and_entry():
    model = next(a for a in (dict(enumerate(bits)) for bits in product((0, 1), repeat=8)) if truth(PINS, a))
    rooted = {v + 2: bit for v, bit in model.items()} | {0: 1, 1: 1}
    single, _, endpoints = split_signs(PINS)
    values = grid_model(rooted, rooted) | {v: int(v in endpoints) for v in range(18)}
    assert truth(single, values)
    triple = relabel(single, 0) | relabel(single, 1) | {BRIDGE, SECOND_BRIDGE, THIRD_BRIDGE}
    lifted = {v: values[v // 2] for v in active_names(triple)}
    assert truth(triple, lifted)
    cap = (len(active_names(triple)) + 1).bit_length() - 1
    assert RepairSearch(triple).find(cap) is None
    print(f"Three-bridge witness lift and entry repair skip verified at cap {cap}.", flush=True)


if __name__ == "__main__":
    verify_small()
    verify_phasewise_gap()
    verify_bridges()
    verify_lift_and_entry()
