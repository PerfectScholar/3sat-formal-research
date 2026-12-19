"""Exact shared-row compression of the union of two affine systems."""

from functools import cache
from itertools import product
from random import Random

from affine_paired_cover import compile_affine_union
from affine_volume_experiment import canonical, fits


def xor_selected(items, selection):
    result = 0
    while selection:
        bit = selection & -selection
        result ^= items[bit.bit_length() - 1]
        selection ^= bit
    return result


def intersection(left, right):
    """Return independent common rows with the value assigned by each system."""
    pivots = {}
    common = []
    normals = [row for row, _ in left]
    for side, system in enumerate((left, right)):
        for i, (row, sign) in enumerate(system):
            has_left = 0 if side else 1 << i
            left_value, right_value = (0, sign) if side else (sign, 0)
            while row and row.bit_length() in pivots:
                old, used, a, b = pivots[row.bit_length()]
                row ^= old
                has_left ^= used
                left_value ^= a
                right_value ^= b
            if row:
                pivots[row.bit_length()] = row, has_left, left_value, right_value
            else:
                normal = xor_selected(normals, has_left)
                assert normal and side
                common.append((normal, left_value, right_value))
    return common


def complement_rows(system, common):
    pivots = {}
    private = []
    for index, (row, sign) in enumerate([(row, 0) for row, _, _ in common] + list(system)):
        remainder = row
        while remainder and remainder.bit_length() in pivots:
            remainder ^= pivots[remainder.bit_length()]
        if remainder:
            pivots[remainder.bit_length()] = remainder
            if index >= len(common):
                private.append((row, sign))
    assert len(private) + len(common) == len(system)
    return private


def unit_rejections(system):
    return [((row, value ^ 1),) for row, value in system]


def compile_overlap(left, right):
    left, right = canonical(left), canonical(right)
    if left is None and right is None:
        return [()], None, "empty"
    if left is None or right is None:
        return unit_rejections(right if left is None else left), None, "single"

    common = intersection(left, right)
    private_left = complement_rows(left, common)
    private_right = complement_rows(right, common)
    selector = next((entry for entry in common if entry[1] != entry[2]), None)
    if selector is None:
        mandatory = unit_rejections((row, a) for row, a, _ in common)
        residual = compile_affine_union(private_left, private_right)
        return mandatory + residual, len(common), "agrees"

    pivot, left_bit, right_bit = selector
    mandatory = unit_rejections((row, a) if a == b else (row ^ pivot, a ^ left_bit)
                                for row, a, b in common if row != pivot)
    go_left = [((pivot, left_bit), (row, value ^ 1)) for row, value in private_left]
    go_right = [((pivot, right_bit), (row, value ^ 1)) for row, value in private_right]
    result = mandatory + go_left + go_right
    assert len(result) == len(left) + len(right) - len(common) - 1
    return result, len(common), "disagrees"


def accepted(output, point):
    return not any(fits(rejects, point) for rejects in output)


def in_system(system, point):
    return system is not None and fits(system, point)


def random_checks():
    rng = Random(800174)
    cases = dict.fromkeys(("agrees", "disagrees", "single", "empty"), 0)
    checked = 0
    for _ in range(600):
        width = rng.randrange(1, 9)
        left = [(rng.randrange(1 << width), rng.randrange(2))
                for _ in range(rng.randrange(width + 3))]
        right = [(rng.randrange(1 << width), rng.randrange(2))
                 for _ in range(rng.randrange(width + 3))]
        left.append((1, rng.randrange(2)))
        right.append((1, rng.randrange(2)))
        result, shared_rank, mode = compile_overlap(left, right)
        cases[mode] += 1
        reduced_left, reduced_right = canonical(left), canonical(right)
        if shared_rank is not None:
            both_rows = canonical((row, 0) for row, _ in left + right)
            assert shared_rank + len(both_rows) == len(reduced_left) + len(reduced_right)
        for point in range(1 << width):
            possible = in_system(reduced_left, point) or in_system(reduced_right, point)
            assert accepted(result, point) == possible
            checked += 1
    print(f"random systems: cases={cases}, exhaustive boundary assignments={checked}")


@cache
def affine_flats(width):
    """Enumerate distinct nonempty affine flats for the small exact tests."""
    spaces = {frozenset((0,))}
    for vector in range(1, 1 << width):
        spaces |= {space | frozenset(point ^ vector for point in space)
                   for space in spaces if vector not in space}
    return frozenset(sum(1 << (point ^ center) for point in space)
                     for space in spaces for center in range(1 << width))


def minimum_affine_cover(width, forbidden):
    candidates = [flat for flat in affine_flats(width) if not (flat & ~forbidden)]
    candidates.sort(key=int.bit_count, reverse=True)
    maximal = []
    for candidate in candidates:
        if not any(candidate & ~prior == 0 for prior in maximal):
            maximal.append(candidate)
    at_point = {1 << x: [flat for flat in maximal if flat & (1 << x)]
                for x in range(1 << width) if forbidden & (1 << x)}

    @cache
    def solve(remaining):
        if not remaining:
            return 0
        covering = min((cover for bit, cover in at_point.items() if remaining & bit), key=len)
        return 1 + min(solve(remaining & ~flat) for flat in covering)

    return solve(forbidden)


def exact_small_examples():
    count = 0
    for common, private_left, private_right in product(range(1, 5), range(4), range(4)):
        width = common + private_left + private_right
        if width > 4:
            continue
        left = [(1 << i, 0) for i in range(common + private_left)]
        right = [(1 << i, int(i == 0)) for i in range(common)]
        right += [(1 << i, 0) for i in range(common + private_left, width)]
        result, overlap, mode = compile_overlap(left, right)
        assert overlap == common and mode == "disagrees"
        forbidden = sum(1 << x for x in range(1 << width)
                        if not (fits(left, x) or fits(right, x)))
        minimum = minimum_affine_cover(width, forbidden)
        assert len(result) == minimum == width - 1
        count += 1
    print(f"small normalized selector instances: {count} exact affine set-cover minima")


def overlap_examples():
    rng = Random(64181)
    r = s = 32
    for shared in (0, 8, 16, 24, 31, 32):
        width = r + s - shared
        left = [(1 << i, 0) for i in range(r)]
        right_normals = list(range(shared)) + list(range(r, width))
        agreed = [(1 << i, 0) for i in right_normals]
        right_alternatives = [agreed]
        if shared:
            right_alternatives.append([(row, int(i < min(3, shared)))
                                       for i, (row, _) in enumerate(agreed)])
        for right in right_alternatives:
            plain = compile_affine_union(left, right)
            factored, found, mode = compile_overlap(left, right)
            assert found == shared
            retained_rank = len(canonical((row, 0) for clause in factored for row, _ in clause))
            if mode == "disagrees":
                assert retained_rank == width - int(shared == r == s)
            points = [rng.randrange(1 << width) for _ in range(500)]
            points += [0, sum(row for row, sign in right if sign)]
            points += [1 << i for i in range(width)]
            for point in points:
                reference = fits(left, point) or fits(right, point)
                assert accepted(plain, point) == accepted(factored, point) == reference
            print(f"branch ranks={r}+{s}, shared={found}, mode={mode}, "
                  f"paired clauses={len(plain)}, shared-row clauses={len(factored)}, "
                  f"retained row rank={retained_rank}")


def main():
    random_checks()
    exact_small_examples()
    overlap_examples()


if __name__ == "__main__":
    main()
