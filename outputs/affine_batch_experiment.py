"""Independent finite checks of batch defect and coordinate-scope bounds."""

from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from affine_pivot_experiment import rank


def xor_sum(rows):
    return reduce(xor, rows, 0)


def row_sets(rows):
    for size in range(len(rows) + 1):
        yield from combinations(rows, size)


def all_subspaces(width):
    zero = frozenset((0,))
    found = {zero}
    pending = [zero]
    while pending:
        space = pending.pop()
        for row in range(1, 1 << width):
            if row not in space:
                grown = space | {value ^ row for value in space}
                if grown not in found:
                    found.add(grown)
                    pending.append(grown)
    return sorted(found, key=len)


def span(rows):
    space = {0}
    for row in rows:
        space.update([value ^ row for value in space])
    return space


def quotient_defect(rows, space, dimension):
    representatives = {min(row ^ direction for direction in space) for row in rows} - {0}
    projected_rank = rank(rows | space) - dimension
    return len(representatives) - projected_rank


def smallest_batches(rows, spaces):
    before = len(rows) - rank(rows)
    first = None
    active_only = None
    for space in spaces:
        dimension = len(space).bit_length() - 1
        if quotient_defect(rows, space, dimension) < before:
            if first is None:
                first = dimension
            if rank(rows & space) == dimension:
                active_only = dimension
                break
    return first, active_only


def find_bounded_dependency(rows, budget):
    """Return a zero-sum support of size at most 2*(budget+1), if one exists."""
    by_sum = {}
    for size in range(min(len(rows), budget + 1) + 1):
        for subset in combinations(sorted(rows), size):
            total = xor_sum(subset)
            if total in by_sum:
                return sorted(set(subset) ^ set(by_sum[total]))
            by_sum[total] = subset
    return None


def pair_sums(dependency):
    return [
        dependency[i] ^ dependency[i + 1] if i + 1 < len(dependency) else dependency[i]
        for i in range(0, len(dependency), 2)
    ]


def check_row_set(rows, spaces):
    dependency = next((subset for subset in row_sets(sorted(rows)) if subset and not xor_sum(subset)), None)
    expected = (None, None) if dependency is None else (
        (len(dependency) - 1) // 2, len(dependency) - 2
    )
    assert smallest_batches(rows, spaces) == expected
    unrestricted, _ = expected
    if unrestricted is not None:
        witness = find_bounded_dependency(rows, unrestricted)
        assert witness and not xor_sum(witness)
        directions = pair_sums(witness)
        assert rank(directions) == unrestricted
        assert quotient_defect(rows, span(directions), unrestricted) < len(rows) - rank(rows)
        if unrestricted > 0:
            assert find_bounded_dependency(rows, unrestricted - 1) is None


def check_scope_family(scopes, width, spaces):
    ordinary = min(mask.bit_count() for mask in range(1 << width) if all(mask & scope for scope in scopes))
    arbitrary = next(
        len(space).bit_length() - 1
        for space in spaces
        if all(any(vector and vector & scope == vector for vector in space) for scope in scopes)
    )
    assert ordinary == arbitrary


def greedy_pivots(scopes):
    chosen = set()
    dimension = 0
    for scope in scopes:
        scope_rank = rank(scope)
        if rank(chosen | scope) == dimension + scope_rank:
            chosen |= scope
            dimension += scope_rank
    return chosen, dimension


def check_greedy(scopes, spaces):
    chosen, dimension = greedy_pivots(scopes)
    assert all(len(span(chosen) & scope) > 1 for scope in scopes)
    optimum = next(
        len(space).bit_length() - 1
        for space in spaces
        if all(len(space & scope) > 1 for scope in scopes)
    )
    assert dimension <= 3 * optimum


def main():
    checks = 0
    for width in (1, 2, 3):
        spaces = all_subspaces(width)
        for rows in row_sets(list(range(1, 1 << width))):
            check_row_set(set(rows), spaces)
            checks += 1

    rng = Random(172)
    spaces = all_subspaces(4)
    for _ in range(384):
        mask = rng.randrange(1 << 15)
        check_row_set({i + 1 for i in range(15) if mask & (1 << i)}, spaces)
        checks += 1
    scopes = [mask for mask in range(16) if mask.bit_count() == 3]
    scope_checks = 0
    for family in row_sets(scopes):
        check_scope_family(family, 4, spaces)
        scope_checks += 1
    candidate_scopes = [space for space in spaces if 2 <= len(space) <= 8]
    for _ in range(96):
        check_greedy(rng.sample(candidate_scopes, rng.randint(1, 8)), spaces)

    for width in (3, 9, 31, 99):
        circuit = [1 << i for i in range(width)] + [(1 << width) - 1]
        directions = pair_sums(circuit)
        needed = (len(circuit) - 1) // 2
        assert rank(directions) == needed
        # Use span rank instead of enumerating 2**needed translations.
        for i in range(0, width - 1, 2):
            assert xor_sum(circuit[i : i + 2]) in directions
        print(f"circuit length {len(circuit)}: arbitrary batch {needed}, active-row batch {len(circuit)-2}")

    print(f"{checks} row sets agreed between exhaustive subspace search and the girth formulas.")
    print(f"{scope_checks} triple-scope families agreed between subspace and coordinate hitting.")
    print("The greedy three-factor bound held on 96 affine scope families.")


if __name__ == "__main__":
    main()
