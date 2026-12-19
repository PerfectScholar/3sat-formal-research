"""Reproduce the finite constructions in BoundaryStates.lean with Python 3.12.

Rows are Boolean assignments encoded as bit masks. This script checks candidate
summaries from their complete truth tables. The Lean proofs cover arbitrary size.
"""
from itertools import combinations, product

VARIABLES = 3
ROW_COUNT = 1 << VARIABLES
UNIVERSE = (1 << ROW_COUNT) - 1

def mask_of_rows(test):
    return sum(1 << row for row in range(ROW_COUNT) if test(row))

POSITIVE_MASKS = tuple(
    mask_of_rows(lambda row: bool(row & (1 << i))) for i in range(VARIABLES)
)
UNIT_MASKS = tuple(mask_of_rows(lambda row: row & units == units) for units in range(ROW_COUNT))

def closure(residual):
    return sum(1 << i for i, mask in enumerate(POSITIVE_MASKS) if residual & mask == residual)

def boundary_search():
    checked = 0
    count_counterexample = None
    for neighborhoods in product(range(ROW_COUNT), repeat=VARIABLES):
        units_by_pattern = []
        for zeros in range(ROW_COUNT):
            units = 0
            for i, neighborhood in enumerate(neighborhoods):
                if zeros & (1 << i):
                    units |= neighborhood
            units_by_pattern.append(units)

        for context in range(UNIVERSE + 1):
            fingerprints = {}
            residuals = {}
            for units in units_by_pattern:
                residual = context & UNIT_MASKS[units]
                signature = closure(residual)
                assert fingerprints.setdefault(signature, residual) == residual
                assert residuals.setdefault(residual, signature) == signature
                checked += 1

            if count_counterexample is None:
                for left, right in combinations(units_by_pattern, 2):
                    if left.bit_count() == right.bit_count() and (
                        context & UNIT_MASKS[left] != context & UNIT_MASKS[right]
                    ):
                        count_counterexample = neighborhoods, context, left, right

    assert count_counterexample is not None
    print(f"Boundary search: {checked:,} residuals; exact closure matched every time.")
    print(
        "Same number of required variables can give different residuals "
        f"(row bit masks): {count_counterexample}."
    )

def majority(x, y, z):
    return (x & y) | (x & z) | (y & z)

def partial_patterns():
    for values in product((None, False, True), repeat=VARIABLES):
        fixed = tuple(i for i, value in enumerate(values) if value is not None)

        def rows_agree(indices):
            return mask_of_rows(
                lambda row: all(bool(row & (1 << i)) == values[i] for i in indices)
            )

        tests = tuple(rows_agree(pair) for pair in combinations(fixed, 2))
        if len(fixed) < 2:
            tests = (rows_agree(fixed),)
        yield rows_agree(fixed), tests

def signed_closure(rows):
    if not rows:
        return None
    true_bits = closure(rows)
    false_bits = sum(1 << i for i, mask in enumerate(POSITIVE_MASKS) if not rows & mask)
    return true_bits, false_bits

def merge(left, right):
    if left is None or right is None:
        return None
    positive = left[0] | right[0]
    negative = left[1] | right[1]
    return None if positive & negative else (positive, negative)

def merge_search(contexts, partials, majority_patterns):
    checked = 0
    passing = 0
    for context in contexts:
        closed = all(context & support != support or context & result
                     for support, result in majority_patterns)
        states = tuple((context & rows, signed_closure(context & rows)) for rows in partials)
        correct = True
        for (left, ls), (right, rs) in product(states, repeat=2):
            matches = merge(ls, rs) == signed_closure(left & right)
            if closed:
                assert matches
            correct &= matches
            checked += 1
        assert correct == closed
        passing += correct
    print(f"Merge search: {checked:,} pairs of partial assignments; {passing} contexts pass.")

    a, b, c = POSITIVE_MASKS
    implication = UNIVERSE ^ (a & b & (UNIVERSE ^ c))
    separate = merge(signed_closure(implication & a), signed_closure(implication & b))
    combined = signed_closure(implication & a & b)
    assert not separate[0] & 4 and combined[0] & 4
    print("Three-literal counterexample: a AND b imply c only after the merge.")
def majority_search():
    majority_patterns = tuple(
        (sum(1 << row for row in rows), 1 << majority(*rows))
        for rows in combinations(range(ROW_COUNT), 3)
    )
    patterns = tuple(partial_patterns())
    majority_closed = 0
    for context in range(UNIVERSE + 1):
        closed = all(context & support != support or context & result
                     for support, result in majority_patterns)
        determined_by_pairs = all(
            context & full or not all(context & test for test in tests)
            for full, tests in patterns
        )
        assert bool(closed) == bool(determined_by_pairs)
        majority_closed += bool(closed)
    print(f"Pair tests: {majority_closed} of 256 contexts pass, exactly the majority-closed ones.")
    merge_search(range(UNIVERSE + 1), tuple(full for full, _ in patterns), majority_patterns)

if __name__ == "__main__":
    boundary_search()
    majority_search()
