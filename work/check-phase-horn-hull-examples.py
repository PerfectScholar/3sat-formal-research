from itertools import combinations, product


def models(formula, assignments):
    return [
        a for a in assignments
        if all(any(a[v] == sign for v, sign in row) for row in formula)
    ]


def basis(formula, assignments, literals):
    witnesses = models(formula, assignments)
    if not witnesses:
        return {frozenset()}
    units = {lit for lit in literals if all(a[lit[0]] == lit[1] for a in witnesses)}
    pairs = {
        frozenset((left, right))
        for left, right in combinations(literals, 2)
        if left[0] != right[0] and left not in units and right not in units
        and all(a[left[0]] == left[1] or a[right[0]] == right[1] for a in witnesses)
    }
    return pairs | {frozenset((lit,)) for lit in units}


def consistent(row):
    return len(row) == len({name for name, _ in row})


def restrictions(formula, denied):
    forced = {(v, 1 - sign) for v, sign in denied}
    live = {row - denied for row in formula if not row & forced}
    while frozenset() not in live:
        units = {next(iter(row)) for row in live if len(row) == 1}
        if not units:
            break
        opposite = {(v, 1 - sign) for v, sign in units}
        if units & opposite:
            return {frozenset()}
        live = {row - opposite for row in live if not row & units}
    return live


def classify(formula, denied, assignments):
    residual = restrictions(formula, denied)
    binary = {row for row in residual if len(row) <= 2}
    binary_models = models(binary, assignments)
    if not binary_models:
        return False, residual
    kept = binary | {
        row for row in residual
        if any(not any(a[v] == sign for v, sign in row) for a in binary_models)
    }
    orientations = any(
        all(sum(a[v] != sign for v, sign in row) <= 1 for row in kept)
        for a in assignments
    )
    return (bool(models(kept, assignments)) if orientations else None), kept


def instance(n, left, right):
    assignments = list(product((0, 1), repeat=n))
    literals = list(product(range(n), (0, 1)))
    left, right = set(map(frozenset, left)), set(map(frozenset, right))
    hull = {
        r | s for r in basis(left, assignments, literals)
        for s in basis(right, assignments, literals)
        if len(r | s) <= 3 and consistent(r | s)
    }
    pins = {r | s for r in left for s in right if len(r | s) == 4 and consistent(r | s)}
    return assignments, hull, pins


def verdict(results):
    if any(result is True for result in results):
        return False
    if all(result is False for result in results):
        return True
    return None


def main():
    accepted = instance(
        4, [[(1, 1), (2, 1)], [(1, 0), (0, 0)], [(2, 0), (3, 0)]],
        [[(1, 0), (3, 1)], [(0, 1), (3, 0)]],
    )
    rejected = instance(
        5, [[(0, 1), (2, 1)], [(2, 0), (0, 0)], [(1, 0), (4, 1)]],
        [[(3, 0), (0, 0)], [(0, 1), (3, 1)]],
    )
    for expected, (assignments, hull, pins) in [(True, accepted), (False, rejected)]:
        assert classify(hull, frozenset(), assignments)[0] is None
        assert verdict([classify(hull, row, assignments)[0] for row in pins]) is expected
    assignments, hull, pins = instance(
        9, [[(1, 1), (7, 1)], [(5, 1), (3, 0)], [(7, 0), (8, 0)]],
        [[(1, 0), (7, 0)], [(2, 0), (8, 1)], [(6, 1), (0, 0)], [(7, 1), (2, 1)]],
    )
    target = frozenset([(5, 1), (3, 0), (6, 1), (0, 0)])
    assert target in pins
    result, residual = classify(hull, target, assignments)
    assert result is None
    assert all(frozenset((v, b) for v in (1, 7, 8)) in residual for b in (0, 1))
    print("Verified both local outcomes and the complementary-triple residual.")


if __name__ == "__main__":
    main()
