"""Replay matching repair on the two width-three grid paddings."""

from collections import deque
from itertools import product
from random import Random

from residual_elimination_experiment import (
    boundary_family, eliminate, encode, grid, grid_model, run_elimination, truth,
)


def matching_residual(key):
    rows = sorted(tuple(sorted(row)) for row in key)
    adjacent = [sorted({name for name, _ in row}) for row in rows]
    chosen, owner = {}, {}
    for root in range(len(rows)):
        queue, reached, predecessor = deque([root]), {root}, {}
        while queue:
            row = queue.popleft()
            for variable in adjacent[row]:
                if variable in predecessor:
                    continue
                predecessor[variable] = row
                if variable not in owner:
                    break
                previous = owner[variable]
                if previous not in reached:
                    reached.add(previous)
                    queue.append(previous)
            else:
                continue
            while variable is not None:
                row = predecessor[variable]
                old = chosen.get(row)
                chosen[row], owner[variable] = variable, row
                variable = old
            break

    # Reachability from unmatched rows certifies that no augmentation remains.
    kept = set(range(len(rows))) - chosen.keys()
    queue = deque(kept)
    marked = set()
    while queue:
        for variable in adjacent[queue.popleft()]:
            if variable in marked:
                continue
            marked.add(variable)
            assert variable in owner
            row = owner[variable]
            if row not in kept:
                kept.add(row)
                queue.append(row)

    assigned = {}
    for i, row in enumerate(rows):
        if i not in kept:
            variable = chosen[i]
            assert variable not in marked
            assigned[variable] = next(sign for name, sign in row if name == variable)
    return tuple(rows[i] for i in sorted(kept)), assigned


def balanced_grid(root):
    rows = grid(root)
    return rows + tuple(tuple((name, 1 - sign) for name, sign in row) for row in rows)


def pad_with(formula, gadget):
    names = {name for row in formula for name, _ in row}
    exterior = tuple(tuple((9 * name, sign) for name, sign in row) for row in formula)
    return exterior + tuple(row for name in sorted(names) for row in gadget(name))


def check_repair(key, kept, assigned, values):
    retained = encode(kept)
    assert retained == frozenset(row for row in key if all(v not in assigned for v, _ in row))
    assert all(any(assigned.get(v) == s for v, s in row) for row in key - retained)
    for original in values:
        if truth(kept, original):
            assert truth(key, original | assigned)


def verify():
    cells = tuple(range(9))
    local = encode(balanced_grid(0))
    for size_bits in product((0, 1), repeat=len(cells)):
        selected = {i for i in cells if size_bits[i]}
        if selected:
            touched = sum(any(v in selected for v, _ in row) for row in local)
            assert touched > len(selected)
    print("All 511 nonempty balanced-grid cell subsets touch more clauses than cells.", flush=True)

    rng = Random(0xB3)
    for _ in range(300):
        key = encode(tuple(tuple((rng.randrange(5), rng.randrange(2))
                                 for _ in range(rng.randrange(4)))
                           for _ in range(rng.randrange(10))))
        kept, assigned = matching_residual(key)
        values = (dict(enumerate(bits)) for bits in product((0, 1), repeat=5))
        check_repair(key, kept, assigned, values)
    print("Validated matching repairs against assignments on 300 small CNFs.", flush=True)

    for n in (0, 1, 2, 4, 8, 16, 32):
        source = boundary_family(n)
        original = encode(pad_with(source, grid))
        kept, assigned = matching_residual(original)
        check_repair(original, kept, assigned, ())
        core = boundary_family(0)
        expected = encode(tuple(tuple((9 * (3 * n + v), s) for v, s in row) for row in core))
        assert encode(kept) == expected
        assert run_elimination(kept) == (False, 4, 3, 0)
        doubled = encode(pad_with(source, balanced_grid))
        kept_doubled, assigned_doubled = matching_residual(doubled)
        assert encode(kept_doubled) == doubled and not assigned_doubled
        print(f"n={n}: removed {len(original) - len(kept)} basic rows and no balanced rows; "
              "basic residual uses 4 expansions.", flush=True)

    scanned = 0
    for n in (0, 1, 2, 4, 8):
        source = boundary_family(n)
        names = {v for row in source for v, _ in row}
        doubled = encode(pad_with(source, balanced_grid))
        for pivot in {v for row in doubled for v, _ in row}:
            assert any(len(row) == 4 for row in eliminate(doubled, pivot))
            scanned += 1
        for _ in range(12):
            original = {v: rng.randrange(2) for v in names}
            assert truth(doubled, grid_model(original, names)) == truth(source, original)
    print(f"Checked four-literal blockers at {scanned} padded pivots and 60 model lifts.", flush=True)


if __name__ == "__main__":
    verify()
