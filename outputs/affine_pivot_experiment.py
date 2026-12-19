"""Exhaustive small checks of the affine pivot defect identity."""

from itertools import combinations


def rank(rows):
    echelon = {}
    for row in rows:
        while row:
            position = row.bit_length() - 1
            if position not in echelon:
                echelon[position] = row
                break
            row ^= echelon[position]
    return len(echelon)


def pivot_projection(rows, pivot):
    leading_bit = 1 << (pivot.bit_length() - 1)
    projected = {row ^ pivot if row & leading_bit else row for row in rows} - {0}
    pairs = sum(
        (row ^ pivot) in rows
        for row in rows
        if not (row & leading_bit)
    )
    return projected, pairs


def check_balance(rows, pivot):
    projected, pairs = pivot_projection(rows, pivot)
    before = len(rows) - rank(rows)
    after = len(projected) - rank(projected)
    rank_drop = rank(rows | {pivot}) == rank(rows)
    assert after + pairs + (pivot in rows) == before + rank_drop
    return after, pairs


def check_all_small_sets():
    checks = 0
    for width in (1, 2, 3):
        nonzero = range(1, 1 << width)
        for size in range(len(nonzero) + 1):
            for rows in combinations(nonzero, size):
                for pivot in nonzero:
                    check_balance(set(rows), pivot)
                    checks += 1
    return checks


def check_long_circuits():
    checks = 0
    for width in range(3, 21):
        basis = {1 << i for i in range(width)}
        rows = basis | {(1 << width) - 1}
        assert len(rows) - rank(rows) == 1
        for pivot in rows:
            after, pairs = check_balance(rows, pivot)
            assert (after, pairs) == (1, 0)
            checks += 1
    return checks


def check_repeated_differences():
    for size in (1, 2, 20, 100):
        basis = {1 << i for i in range(1, size + 1)}
        rows = {1} | basis | {row ^ 1 for row in basis}
        assert len(rows) - rank(rows) == size
        assert check_balance(rows, 1) == (0, size)


if __name__ == "__main__":
    print(f"Exhaustive row sets and pivots through dimension 3: {check_all_small_sets()} checks.")
    print(f"Long-circuit pivots with defect 1 and no collision: {check_long_circuits()} checks.")
    check_repeated_differences()
    print("Repeated differences: one pivot removes 100 dependencies in the largest case.")
    assert check_balance({1, 2, 4}, 7) == (1, 0)
    print("An in-span pivot outside the row set can instead increase the defect from 0 to 1.")
