"""Compile bounded-degree witnesses for guarded parity equations over F2."""

from collections import defaultdict
from itertools import combinations
from random import Random

from affine_circuit_profile import Equation, certifies, gaussian_profile, indices, parity
from affine_witness_region import GuardedRow, and_output, and_rows


def coefficient_supports(width, degree):
    return tuple(sum(1 << i for i in chosen)
                 for size in range(min(width, degree) + 1)
                 for chosen in combinations(range(width), size))


def affine_terms(row, constant):
    yield from (1 << i for i in indices(row))
    if constant:
        yield 0


def compile_rows(source, supports, hidden_width):
    """Return only coefficient equations whose two sides are not both zero."""
    compiled = []
    for row in source:
        guard_terms = ((0,) if row.guard is None
                       else tuple(affine_terms(row.guard[0], 1 ^ row.guard[1])))
        fixed_terms = tuple(affine_terms(row.visible, row.rhs))
        lhs = defaultdict(int)
        rhs = defaultdict(int)
        for guard in guard_terms:
            if row.hidden:
                for column, support in enumerate(supports):
                    lhs[guard | support] ^= row.hidden << (column * hidden_width)
            for term in fixed_terms:
                rhs[guard | term] ^= 1
        for support in lhs.keys() | rhs.keys():
            mask, bit = lhs.get(support, 0), rhs.get(support, 0)
            if mask or bit:
                compiled.append(Equation(mask, bit))
    return compiled


def evaluate_witness(params, supports, hidden_width, x):
    hidden_mask = (1 << hidden_width) - 1
    y = 0
    for column, support in enumerate(supports):
        if support & x == support:
            y ^= (params >> (column * hidden_width)) & hidden_mask
    return y


def satisfies_compiled(compiled, params):
    return all(parity(row.row & params) == row.target for row in compiled)


def satisfies_source(source, supports, hidden_width, params, points):
    for x in points:
        y = evaluate_witness(params, supports, hidden_width, x)
        if not all(row.holds(x, y) for row in source):
            return False
    return True


def synthesize(source, supports, hidden_width):
    compiled = compile_rows(source, supports, hidden_width)
    params, conflict = gaussian_profile(compiled, 0, 0)
    if params is None:
        certifies(compiled, 0, 0, conflict)
    else:
        assert satisfies_compiled(compiled, params)
    return params, len(compiled)


def random_checks():
    rng = Random(87615)
    parameters_checked = 0
    for _ in range(300):
        width, hidden, degree = rng.randrange(4), rng.randrange(3), rng.randrange(4)
        if width == 3 and hidden == 2:
            degree = min(degree, 1)
        source = [GuardedRow(rng.randrange(1 << width), rng.randrange(1 << hidden),
                             rng.randrange(2), None if rng.randrange(4) == 0 else
                             (rng.randrange(1 << width), rng.randrange(2)))
                  for _ in range(rng.randrange(8))]
        supports = coefficient_supports(width, degree)
        compiled = compile_rows(source, supports, hidden)
        exists = False
        for params in range(1 << (hidden * len(supports))):
            valid = satisfies_compiled(compiled, params)
            assert valid == satisfies_source(source, supports, hidden, params, range(1 << width))
            exists |= valid
            parameters_checked += 1
        found, count = synthesize(source, supports, hidden)
        assert count == len(compiled)
        assert exists == (found is not None)
    print(f"random systems=300; exhaustive parameter checks={parameters_checked}")


def independent_gates():
    for pairs in (1, 2, 4, 8):
        source = and_rows(pairs)
        affine = coefficient_supports(2 * pairs, 1)
        quadratic = coefficient_supports(2 * pairs, 2)
        assert synthesize(source, affine, pairs)[0] is None
        params, count = synthesize(source, quadratic, pairs)
        assert params is not None
        for x in range(1 << (2 * pairs)):
            assert evaluate_witness(params, quadratic, pairs, x) == and_output(x, pairs)
        print(f"independent AND gates={pairs}; min degree=2; "
              f"coefficient unknowns={pairs * len(quadratic)}; sparse equations={count}")


def chain_rows(width):
    rows = [GuardedRow(0, 1, 1)]
    for j in range(width):
        observe, old, new = 1 << j, 1 << j, 1 << (j + 1)
        rows.append(GuardedRow(0, new, 0, (observe, 0)))
        rows.append(GuardedRow(0, new | old, 0, (observe, 1)))
    return rows


def chain_checks():
    for width in range(1, 9):
        source = chain_rows(width)
        assert len(source) == 2 * width + 1
        near = coefficient_supports(width, width - 1)
        full = coefficient_supports(width, width)
        assert synthesize(source, near, width + 1)[0] is None
        params, count = synthesize(source, full, width + 1)
        assert params is not None
        points = range(1 << width)
        assert satisfies_source(source, full, width + 1, params, points)
        for x in points:
            y = evaluate_witness(params, full, width + 1, x)
            assert (y >> width) == int(x == (1 << width) - 1)
        print(f"AND chain inputs={width}; min degree={width}; "
              f"coefficient unknowns={(width + 1) * len(full)}; sparse equations={count}")


if __name__ == "__main__":
    random_checks()
    independent_gates()
    chain_checks()
