"""Check exact existential pivot elimination on small affine CNFs."""

from itertools import combinations, product
from random import Random

from affine_volume_experiment import canonical, fits


def split_pivot(equations, pivot):
    for i, (row, value) in enumerate(equations):
        if row & pivot:
            anchor = row ^ pivot
            guards = tuple((other ^ row, bit ^ value) if other & pivot else (other, bit)
                           for j, (other, bit) in enumerate(equations) if j != i)
            return None, (guards, (anchor, value))
    return equations, None


def pair_conflict(left, right):
    guards_l, (row_l, sign_l) = left
    guards_r, (row_r, sign_r) = right
    return ((row_l ^ row_r, sign_l ^ sign_r ^ 1),) + guards_l + guards_r


def prune(equations):
    pieces = {reduced for system in equations if (reduced := canonical(system)) is not None}
    retained = []
    for flat in sorted(pieces, key=lambda flat: (len(flat), flat)):
        if not any(canonical(flat + bigger) == flat for bigger in retained):
            retained.append(flat)
    return retained


def eliminate(formula, pivot):
    passive = []
    active = []
    for equations in formula:
        untouched, guard = split_pivot(equations, pivot)
        if guard is None:
            passive.append(untouched)
        else:
            active.append(guard)
    output = passive + [pair_conflict(left, right) for left, right in combinations(active, 2)]
    assert len(output) == len(passive) + len(active) * (len(active) - 1) // 2
    assert all(not row & pivot for equations in output for row, _ in equations)
    return output, active


def feasible(formula, point):
    return not any(fits(flat, point) for flat in formula)


def extend(boundary, pivot, active):
    for guard, (row, sign) in active:
        if fits(guard, boundary):
            forbidden = ((row & boundary).bit_count() % 2) ^ sign
            return boundary | (pivot if forbidden == 0 else 0)
    return boundary


def random_checks():
    rng = Random(20261125)
    count = 0
    for _ in range(600):
        n = rng.randrange(1, 9)
        formula = [tuple((rng.randrange(1 << n), rng.randrange(2))
                         for _ in range(rng.randrange(5)))
                   for _ in range(rng.randrange(12))]
        order = [1 << i for i in range(n)]
        rng.shuffle(order)
        current = formula
        remaining = (1 << n) - 1
        history = []
        for pivot in order:
            raw, active = eliminate(current, pivot)
            simplified = prune(raw)
            remaining ^= pivot
            for boundary in range(1 << n):
                if boundary & ~remaining:
                    continue
                expected = feasible(current, boundary) or feasible(current, boundary | pivot)
                assert feasible(raw, boundary) == feasible(simplified, boundary) == expected
                chosen = extend(boundary, pivot, active)
                assert feasible(current, chosen) == expected
                count += 1
            history.append((pivot, active))
            current = simplified
        exists = any(feasible(formula, x) for x in range(1 << n))
        assert feasible(current, 0) == exists
        if exists:
            lifted = 0
            for pivot, active in reversed(history):
                lifted = extend(lifted, pivot, active)
            assert feasible(formula, lifted)
    print(f"random formulas=600, checked intermediate boundary assignments={count}")


def signed_projection_checks():
    pivot = 8
    rows = (1, 2, 4)
    for signs in product((0, 1), repeat=3):
        a, b, c = signs
        neg_flag = 1 ^ c
        formula = [((rows[0], a ^ 1), (pivot, 0)),
                   ((rows[1], b ^ 1), (pivot ^ rows[2], neg_flag ^ 1))]
        output, active = eliminate(formula, pivot)
        assert len(output) == 1
        assert canonical(output[0]) == tuple(sorted(zip(rows, (a ^ 1, b ^ 1, c ^ 1))))
        for point in range(8):
            clause = any(((row & point).bit_count() % 2) == sign
                         for row, sign in zip(rows, signs))
            assert feasible(output, point) == clause
            assert feasible(formula, extend(point, pivot, active)) == clause

    basic = list(product(range(8), (0, 1)))
    flats = {canonical(e) for width in (0, 1, 2) for e in combinations(basic, width)}
    flats.discard(None)
    contains_zero = [flat for flat in flats if fits(flat, 0)]
    assert all(any(fits(flat, point) for point in range(1, 8)) for flat in contains_zero)
    print(f"OR gadget sign/assignment pairs=64, distinct rank-at-most-two flats={len(flats)}")


def star_checks():
    for size in (2, 4, 8, 16, 32):
        pivot = 1 << (2 * size)
        formula = [((1 << i, 0), (pivot, 0)) for i in range(size)]
        formula += [((1 << i, 0), (pivot, 1)) for i in range(size, 2 * size)]
        raw, _ = eliminate(formula, pivot)
        assert len(raw) == (2 * size) * (2 * size - 1) // 2
        satisfiable_conflicts = {result for e in raw if (result := canonical(e)) is not None}
        assert len(satisfiable_conflicts) == size * size
        print(f"pivot star: input={len(formula)}, consistent pair keys={len(satisfiable_conflicts)}")


def main():
    random_checks()
    signed_projection_checks()
    star_checks()


if __name__ == "__main__":
    main()
