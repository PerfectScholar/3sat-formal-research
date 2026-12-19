"""Replay local-extension and affine checks for the NAE closure boundary."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product

from residual_affine_scope_experiment import forbidden
from residual_consequence_closure_experiment import certifies, complete_round, probe, words


def nae_formula(edges):
    return frozenset(tuple((v, bit) for v in sorted(e)) for e in edges for bit in (False, True))


def small_sets(items, limit):
    items = sorted(items)
    for width in range(limit + 1):
        yield from map(frozenset, combinations(items, width))


def expansion_failures(edges):
    return [
        (len(group), len(frozenset().union(*group)))
        for width in range(1, 6)
        for group in combinations(edges, width)
        if len(frozenset().union(*group)) < 2 * len(group) + 1
    ]


def loose_cycle_check():
    names = range(12)
    edges = [frozenset((i, (i + 1) % 6, 6 + i)) for i in range(6)]
    formula = nae_formula(edges)
    assert not expansion_failures(edges)

    @cache
    def hull(seeds):
        domain = seeds
        while True:
            updated = domain.union(*(e for e in edges if len(e - domain) == 1))
            if domain == updated:
                return domain
            domain = updated

    @cache
    def colorings(domain):
        internal = [e for e in edges if e <= domain]
        return {
            on for on in small_sets(domain, len(domain))
            if all(on & e and e - on for e in internal)
        }

    all_seeds = list(small_sets(names, 5))
    for seeds in all_seeds:
        domain = hull(seeds)
        assert len(domain) <= max(0, 2 * len(seeds) - 1)
        assert sum(e <= domain for e in edges) <= max(0, len(seeds) - 1)
    initial = 0
    extensions = 0
    for seeds in all_seeds:
        domain = hull(seeds)
        if len(seeds) <= 3:
            assert {c & seeds for c in colorings(domain)} == colorings(seeds)
            initial += 1
        if len(seeds) <= 4:
            for v in names:
                larger = hull(seeds | {v})
                assert domain <= larger
                assert {c & domain for c in colorings(larger)} == colorings(domain)
                extensions += 1

    row_checks = 0
    affines = []
    for scope in small_sets(names, 3):
        ordered = tuple(sorted(scope))
        for bits in product((False, True), repeat=len(scope)):
            row = tuple(zip(ordered, bits))
            assert certifies(formula, row) == (row in formula)
            row_checks += 1
        for rhs in (False, True):
            if all(certifies(formula, r) for r in forbidden(ordered, rhs)):
                affines.append((ordered, rhs))
    assert affines == [((), False)]
    assert not probe(formula, 2)
    print(f"Loose six-cycle: {len(all_seeds)} support closures, {initial} initial extension tests, "
          f"{extensions} pivot extensions, {row_checks} short clause checks, "
          "and only a constant tautological affine equation.", flush=True)
    probe.cache_clear()


def fano_check():
    # The nonzero vectors of GF(2)^3 are labeled 1 through 7.
    points = frozenset(range(1, 8))
    edges = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(points, 2)})
    edges = list(map(frozenset, edges))
    assert len(edges) == 7
    assert not any(all(on & e and e - on for e in edges) for on in small_sets(points, 7))
    bad = min(expansion_failures(edges))
    assert bad == (3, 6)
    formula = nae_formula(edges)
    assert not probe(formula, 2)
    assert certifies(formula, ((1, False),)) and certifies(formula, ((1, True),))
    candidates = words(list(product(sorted(points), (False, True))))
    equations = list(product(words(sorted(points)), (False, True)))
    learned = complete_round(formula, candidates, equations, frozenset())
    assert len(learned) == len(candidates) and () in learned
    print(f"Fano plane: the initial probe declines. Opposite verified units "
          f"let the first mixed round learn all {len(learned)} clauses.", flush=True)
    probe.cache_clear()


def check_existence_constants():
    count = 2**50
    assert 4 * Fraction(9, 10)**32 < Fraction(1, 2)
    assert 2 * sum(384**size for size in range(2, 6)) < count
    print("The explicit probabilistic existence bounds are below one half.", flush=True)


if __name__ == "__main__":
    loose_cycle_check()
    fano_check()
    check_existence_constants()
