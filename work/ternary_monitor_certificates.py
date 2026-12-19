"""Search bounded-degree Boolean polynomial certificates through linear algebra."""

from itertools import combinations, product
from random import Random

from local_affine_recognition import evaluate
from ternary_selector_hull import encode_probe


ONE = frozenset((0,))


def variable(label):
    return frozenset((1 << label,))


def multiply(left, right):
    result = set()
    for a in left:
        for b in right:
            result.symmetric_difference_update((a | b,))
    return frozenset(result)


def multiply_all(*terms):
    result = ONE
    for term in terms:
        result = multiply(result, term)
    return result


def clause_polynomial(clause):
    return multiply_all(*(variable(v) ^ (ONE if sign else frozenset()) for v, sign in clause))


def polynomial_value(poly, assignment):
    return sum(monomial & ~assignment == 0 for monomial in poly) % 2


def clause_columns(polynomials, width, degree):
    for subset in combinations(range(width), degree):
        monomial = frozenset((sum(1 << label for label in subset),))
        for row in polynomials:
            yield multiply(monomial, row)


def min_degree(polynomials, target, width, max_degree):
    pivots = {}

    def reduce(poly):
        while poly:
            highest = max(poly)
            if highest not in pivots:
                return poly
            poly = poly ^ pivots[highest]
        return poly

    for degree in range(max_degree + 1):
        for column in clause_columns(polynomials, width, degree):
            reduced = reduce(column)
            if reduced:
                pivots[max(reduced)] = reduced
        if not reduce(target):
            return degree
    return None


def compare(source, width):
    encoded = encode_probe(source, width)
    gate_rows = tuple(map(clause_polynomial, encoded))
    originals = tuple(map(clause_polynomial, source))
    monitor = multiply(variable(width), variable(width + 1))
    for c, row in enumerate(source):
        t = variable(width + 3 + 2 * c)
        u = variable(width + 4 + 2 * c)
        f0, f1, f2 = map(lambda lit: clause_polynomial((lit,)), row)
        a, b, d = gate_rows[2 + 3 * c:5 + 3 * c]
        assert a == multiply(monitor, ONE ^ t)
        assert b == multiply_all(t, f0, ONE ^ u)
        assert d == multiply_all(u, f1, f2)
        target = multiply(monitor, originals[c])
        identity = (multiply_all(originals[c], ONE ^ u, a) ^
                    multiply_all(monitor, f1, f2, b) ^
                    multiply_all(monitor, f0, d))
        assert identity == target

    for x in range(1 << width):
        active = x | (3 << width)
        for c, clause in enumerate(source):
            t = width + 3 + 2 * c
            active |= 1 << t
            if not evaluate((clause[:1],), x):
                active |= 1 << (t + 1)
        assert polynomial_value(monitor, active) == 1
        reference = (0, 0) + tuple(value for row in originals for value in (0, 0, polynomial_value(row, x)))
        assert tuple(polynomial_value(row, active) for row in gate_rows) == reference

    source_degree = min_degree(originals, ONE, width, width)
    assert (source_degree is None) == any(evaluate(source, x) for x in range(1 << width))
    warm_width = width + 3 + 2 * len(source)
    budget = 2 if source_degree is None else source_degree + 4
    target_degree = min_degree(gate_rows, monitor, warm_width, budget)
    if source_degree is None:
        assert target_degree is None
    else:
        assert target_degree is not None
        assert source_degree <= target_degree <= source_degree + 4
    return source_degree, target_degree


def main():
    positive = ((0, True),) * 3
    negative = ((0, False),) * 3
    chain = (positive, ((0, False), (1, True), (1, True)), ((1, False),) * 3)
    all3 = tuple(tuple(enumerate(signs)) for signs in product((False, True), repeat=3))
    fixtures = [(1, (positive, negative)), (2, chain), (3, all3), (1, (positive,)), (0, ())]
    rng = Random(27853)
    for _ in range(40):
        width, clauses = rng.randint(1, 3), rng.randint(1, 4)
        source = tuple(tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
                       for _ in range(clauses))
        fixtures.append((width, source))
    results = [compare(source, width) for width, source in fixtures]
    print(f"{len(results)} instances checked through exact Boolean coefficient search and substitution.")
    print("Source/monitor degrees on the explicit fixtures:", results[:5])

    single = (((0, False), (1, False), (2, False)),)
    encoded = encode_probe(single, 3)
    gate_rows = tuple(map(clause_polynomial, encoded))
    target = multiply_all(variable(3), variable(4), clause_polynomial(single[0]))
    local_degree = min_degree(gate_rows, target, 8, 4)
    assert local_degree == 4
    print("Minimum local coefficient degree for the single-clause lifted identity:", local_degree)


if __name__ == "__main__":
    main()
