"""Compress two affine branches using paired linear tests."""

from functools import cache
from itertools import product
from random import Random

from affine_decision_elimination import eliminate, feasible, split_pivot
from affine_volume_experiment import canonical, fits


def binary_polynomial_remainder(word, modulus):
    while word.bit_length() >= modulus.bit_length():
        word ^= modulus << (word.bit_length() - modulus.bit_length())
    return word


@cache
def irreducible_binary(degree):
    """Try monic candidates and their possible monic divisors."""
    for polynomial in range((1 << degree) | 1, 1 << (degree + 1), 2):
        if all(binary_polynomial_remainder(polynomial, divisor)
               for d in range(1, degree // 2 + 1)
               for divisor in range((1 << d) | 1, 1 << (d + 1), 2)):
            return polynomial
    raise AssertionError("no irreducible polynomial of the requested degree")


def field_multiply(left, right, modulus):
    product_word = 0
    while right:
        if right & 1:
            product_word ^= left
        left <<= 1
        if left.bit_length() == modulus.bit_length():
            left ^= modulus
        right >>= 1
    return product_word


def dot(mask, value):
    return (mask & value).bit_count() & 1


@cache
def inner_pairs(degree):
    """Cover all pairs of nonzero field values with at most 5*degree tests."""
    size = 1 << degree
    row = (1 << size) - 2
    repeat = sum(1 << (size * x) for x in range(size))
    uncovered = row * (repeat - 1)
    left_regions = [sum(row << (size * x) for x in range(1, size) if dot(mask, x))
                    for mask in range(1, size)]
    right_regions = [repeat * sum(1 << y for y in range(1, size) if dot(mask, y))
                     for mask in range(1, size)]
    tests = []
    while uncovered:
        best_count = 0
        for left, left_region in enumerate(left_regions, 1):
            active = uncovered & left_region
            for right, right_region in enumerate(right_regions, 1):
                candidate = active & right_region
                count = candidate.bit_count()
                if count > best_count:
                    best_count = count
                    best = left, right, candidate
        assert 4 * best_count >= uncovered.bit_count()
        left, right, hit_region = best
        tests.append((left, right))
        uncovered ^= hit_region
    assert len(tests) <= 5 * degree
    return tuple(tests)


def evaluation_rows(width, degree, point, modulus):
    """Rows of the binary map from packed syndrome bits to a field evaluation."""
    rows = [0] * degree
    power = 1
    for offset in range(0, width, degree):
        for j in range(min(degree, width - offset)):
            image = field_multiply(1 << j, power, modulus)
            for i, row in enumerate(rows):
                if image & (1 << i):
                    rows[i] = row | (1 << (offset + j))
        power = field_multiply(power, point, modulus)
    return rows


def combine_masks(rows, mask):
    result = 0
    for i, row in enumerate(rows):
        if (mask >> i) & 1:
            result ^= row
    return result


@cache
def evaluation_cover(left_rank, right_rank):
    if not left_rank or not right_rank:
        return (), 0, 0, 0
    width = left_rank + right_rank
    degree = (width - 1).bit_length()
    points = ((left_rank + degree - 1) // degree +
              (right_rank + degree - 1) // degree - 1)
    assert points <= 1 << degree
    modulus = irreducible_binary(degree)
    inner = inner_pairs(degree)
    masks = set()
    for point in range(points):
        left = evaluation_rows(left_rank, degree, point, modulus)
        right = evaluation_rows(right_rank, degree, point, modulus)
        for mask_l, mask_r in inner:
            a, b = combine_masks(left, mask_l), combine_masks(right, mask_r)
            if a and b:
                masks.add((a, b))
    assert len(masks) <= 5 * degree * points <= 5 * (width + degree - 2)
    return tuple(sorted(masks)), points, degree, len(inner)


def weighted_equation(system, weights):
    row, sign = 0, 1
    for i, (source_row, source_sign) in enumerate(system):
        if weights & (1 << i):
            row ^= source_row
            sign ^= source_sign
    return row, sign


def compile_affine_union(left, right):
    """Return the rejecting flats of the union of two affine systems."""
    left, right = canonical(left), canonical(right)
    if left is None and right is None:
        return [()]
    if left is None or right is None:
        surviving = right if left is None else left
        return [((row, sign ^ 1),) for row, sign in surviving]
    if not left or not right:
        return []

    r, s = len(left), len(right)
    cartesian = product((1 << i for i in range(r)), (1 << i for i in range(s)))
    checks = cartesian
    if min(r, s) > 1:
        compressed, _, _, _ = evaluation_cover(r, s)
        if len(compressed) < r * s:
            checks = compressed
    return sorted({flat for a, b in checks if (flat := canonical((
        weighted_equation(left, a), weighted_equation(right, b)))) is not None})


def compress_literal_pivot(formula, pivot):
    """A pivot appearing as a literal in every affected clause of width at most two."""
    passive = []
    required = [[], []]
    for equations in formula:
        if not any(row & pivot for row, _ in equations):
            passive.append(equations)
            continue
        anchor = next((eq for eq in equations if eq[0] == pivot), None)
        if len(equations) > 2 or anchor is None:
            raise ValueError("the pivot must occur as a literal in each affected binary clause")
        remaining = list(equations)
        remaining.remove(anchor)
        _, (guard, (_, value)) = split_pivot((anchor, *remaining), pivot)
        if guard:
            row, sign = guard[0]
            required[value].append((row, sign ^ 1))
        else:
            required[value].append((0, 1))
    return passive + compile_affine_union(*required)


def is_hit(checks, left, right):
    return any(dot(a, left) and dot(b, right) for a, b in checks)


def exhaustive_mask_checks():
    count = 0
    for r, s in product(range(1, 7), repeat=2):
        checks, _, _, _ = evaluation_cover(r, s)
        assert len(checks) >= r + s - 1
        for x, y in product(range(1 << r), range(1 << s)):
            assert is_hit(checks, x, y) == bool(x and y)
            count += 1
    print(f"small independent syndromes: {count} exhaustive pairs")


def random_pivot_checks():
    rng = Random(20261125)
    count = 0
    for _ in range(400):
        n = rng.randrange(1, 9)
        pivot = 1 << n
        passive = [tuple((rng.randrange(pivot), rng.randrange(2))
                         for _ in range(rng.randrange(4)))
                   for _ in range(rng.randrange(5))]
        active = [((pivot, rng.randrange(2)),) +
                  tuple((rng.randrange(2 * pivot), rng.randrange(2))
                        for _ in range(rng.randrange(2)))
                  for _ in range(rng.randrange(16))]
        formula = passive + active
        rng.shuffle(formula)
        reference, _ = eliminate(formula, pivot)
        compressed = compress_literal_pivot(formula, pivot)
        for x in range(pivot):
            extensions = feasible(formula, x) or feasible(formula, pivot | x)
            assert feasible(reference, x) == feasible(compressed, x) == extensions
            count += 1
    print(f"random common-literal pivots: formulas=400, boundary assignments={count}")


def compare_stars():
    rng = Random(18659)
    for rank in (8, 16, 32, 64):
        pivot = 1 << (2 * rank)
        source = [((1 << i, 0), (pivot, int(i >= rank))) for i in range(2 * rank)]
        checks, points, degree, inner = evaluation_cover(rank, rank)
        projected = compress_literal_pivot(source, pivot)
        assert len(checks) >= 2 * rank - 1
        for i in range(600):
            left = 0 if i % 3 == 0 else rng.randrange(1, 1 << rank)
            right = 0 if i % 5 == 0 else rng.randrange(1, 1 << rank)
            assignment = (((1 << rank) - 1) ^ left) | ((((1 << rank) - 1) ^ right) << rank)
            assert feasible(projected, assignment) == (not left or not right)
        print(f"ranks={rank}+{rank}, Cartesian={rank**2}, retained={len(projected)}, "
              f"evaluation cover={len(checks)}, field bits={degree}, "
              f"points={points}, inner tests={inner}, lower bound={2 * rank - 1}")


def main():
    exhaustive_mask_checks()
    random_pivot_checks()
    compare_stars()


if __name__ == "__main__":
    main()
