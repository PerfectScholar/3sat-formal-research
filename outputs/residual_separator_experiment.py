"""Replay bounded separator repairs and the shared-anchor obstruction."""

from collections import deque
from itertools import product
from random import Random

from grid_matching_experiment import (
    balanced_grid, boundary_family, eliminate, encode, grid_model, matching_residual,
    pad_with, run_elimination, truth,
)


def components(adjacency, fence):
    invalid = set(fence)
    for start in adjacency:
        if start in invalid:
            continue
        reached, queue = {start}, deque([start])
        invalid.add(start)
        while queue:
            for neighbor in adjacency[queue.popleft()]:
                if neighbor not in invalid:
                    invalid.add(neighbor)
                    reached.add(neighbor)
                    queue.append(neighbor)
        yield reached


def incidence(key):
    adjacency, rows = {}, {}
    for row in key:
        names = {v for v, _ in row}
        for name in names:
            adjacency.setdefault(name, set()).update(names - {name})
            rows.setdefault(name, set()).add(row)
    return adjacency, rows


def repairs(fence, inside, touched):
    lifts = {}
    ordered_inside = sorted(inside)
    for boundary_bits in product((0, 1), repeat=len(fence)):
        boundary = dict(zip(fence, boundary_bits))
        for local_bits in product((0, 1), repeat=len(inside)):
            inside_values = dict(zip(ordered_inside, local_bits))
            if truth(touched, boundary | inside_values):
                lifts[boundary_bits] = inside_values
                break
        else:
            return None
    return lifts


def find_cut(key, cap):
    adjacency, incident = incidence(key)
    for fence in [()] + [(name,) for name in sorted(adjacency)]:
        for inside in components(adjacency, fence):
            if len(inside) > cap:
                continue
            touched = frozenset().union(*(incident[v] for v in inside))
            lifts = repairs(fence, inside, touched)
            if lifts is not None:
                return key - touched, fence, inside, lifts
    return None


def clear_cuts(key, cap):
    count = 0
    while (found := find_cut(key, cap)) is not None:
        key = found[0]
        count += 1
    return key, count


def anchored(source):
    moved = tuple(tuple((v + 2, sign) for v, sign in row) for row in source)
    core = moved + (((0, 1), (1, 1), (2, 1)),)
    base = pad_with(core, balanced_grid)
    names = {v for row in base for v, _ in row}
    links = tuple(((0, 1), (9, 1), (v, 1)) for v in sorted(names))
    return encode(base + links)


def verify():
    rng = Random(0x5E9)
    total_cuts = 0
    for _ in range(300):
        key = encode(tuple(tuple((rng.randrange(5), rng.randrange(2))
                                 for _ in range(rng.randrange(4)))
                           for _ in range(rng.randrange(10))))
        found = find_cut(key, 4)
        if found is None:
            continue
        kept, fence, inside, lifts = found
        total_cuts += 1
        assert all(v not in inside for row in kept for v, _ in row)
        for bits in product((0, 1), repeat=5):
            original = dict(enumerate(bits))
            if truth(key, original):
                assert truth(kept, original)
            if truth(kept, original):
                local = lifts[tuple(original[v] for v in fence)]
                assert truth(key, original | local)
    print(f"Checked both directions on {total_cuts} accepted cuts from 300 CNFs.", flush=True)

    for n in (0, 1, 2, 4, 8, 16, 32):
        source = boundary_family(n)
        doubled = encode(pad_with(source, balanced_grid))
        kept, count = clear_cuts(doubled, 8)
        assert run_elimination(kept) == (False, 2 * n + 4, 2 * n + 3, 0)
        linked = anchored(source)
        assert find_cut(linked, 8) is None
        assert len(kept) == 3 * n + 8
        print(f"n={n}: {count} cuts leave {len(kept)} of {len(doubled)} rows; "
              f"the anchored image has no cut among its {len(linked)} rows.", flush=True)

    pivots = checked_lifts = 0
    for n in (0, 1, 2, 4):
        source = boundary_family(n)
        key = anchored(source)
        kept, chosen = matching_residual(key)
        assert encode(kept) == key and not chosen
        names = {v for row in key for v, _ in row}
        for pivot in names:
            assert any(len(row) == 4 for row in eliminate(key, pivot))
            pivots += 1
        adjacency, _ = incidence(key)
        for v in names:
            assert list(components(adjacency, (v,))) == [names - {v}]

    for _ in range(80):
        source = tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(7), 3))
                       for _ in range(rng.randrange(10)))
        linked = anchored(source)
        source_values = {v: rng.randrange(2) for v in range(7)}
        grid_values = {v + 2: value for v, value in source_values.items()} | {0: 1, 1: 1}
        assert truth(linked, grid_model(grid_values, grid_values)) == truth(source, source_values)
        checked_lifts += 1
    print(f"Checked {pivots} anchored pivots, all one-name removals, and {checked_lifts} lifts.", flush=True)


if __name__ == "__main__":
    verify()
