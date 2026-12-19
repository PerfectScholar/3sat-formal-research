"""Replay bounded refutations of the normalized boundary and an odd parity limit."""

from functools import cache
from itertools import product
from random import Random

from canonical_residual_experiment import boundary_family, encode, restrict, run
from residual_autarky_profile_experiment import prepare
from residual_binary_lookahead_experiment import protect
from residual_guard_alignment_experiment import change
from residual_guard_discovery_experiment import build
from residual_two_layer_experiment import two_layer
from residual_uniform_autarky_experiment import normalized
from residual_unique_autarky_experiment import tag


def unit_reduce(key):
    while frozenset() not in key:
        unit = next((row for row in key if len(row) == 1), None)
        if unit is None:
            break
        pivot, bit = next(iter(unit))
        key = restrict(key, pivot, bit)
    return key


@cache
def bounded_refutes(key, depth):
    key = unit_reduce(key)
    if frozenset() in key:
        return True
    if not depth:
        return False
    names = sorted({v for row in key for v, _ in row})
    return any(bounded_refutes(restrict(key, v, False), depth-1)
               and bounded_refutes(restrict(key, v, True), depth-1) for v in names)


def refuted_phases(formula, fixed):
    total = 0
    root = encode(formula)
    for values in product((False, True), repeat=len(fixed)):
        key = root
        for name, bit in zip(fixed, values):
            key = restrict(key, name, bit)
        if frozenset() in unit_reduce(key):
            total += 1
    return total


def pivots(n):
    # Two shared pin variables and two copies in the first boundary-core row.
    return (6, 7, 9 + 18*n, 11 + 18*n)


def odd_ladder():
    edges = [(i, (i+1) % 8) for i in range(8)] + [(i, i+4) for i in range(4)]
    return [
        tuple((edge, not bit) for edge, bit in zip(incident, bits))
        for v in range(8)
        for incident in [[e for e, pair in enumerate(edges) if v in pair]]
        for bits in product((False, True), repeat=3)
        if sum(bits) % 2 != (v == 0)
    ]


if __name__ == "__main__":
    results = []
    for n in range(8):
        source = normalized(boundary_family(n))
        protected = protect(source)
        prior, _ = prepare(protected)
        sat, trace = run(prior)
        assert not sat
        phases = refuted_phases(prior, [v+6 for v in pivots(n)])
        assert phases == 16
        results.append((n, len(prior), len(trace), phases))
    print(f"Normalized source size, old worklist expansions and refuted phases: {results}.", flush=True)

    base = protect(normalized(boundary_family(0)))
    assert not bounded_refutes(encode(base), 3)
    bounded_refutes.cache_clear()
    assert refuted_phases(protect(normalized(boundary_family(0)[:-1])),
                          [v+6 for v in pivots(0)]) < 16

    rng = Random(89)
    for n in (0, 2):
        protected = protect(normalized(boundary_family(n)))
        outer, _ = build(protected, copies=3)
        live = sorted({v for row in outer for v, _ in row})
        rename = dict(zip(live, rng.sample(range(1 << 63, (1 << 63)+30_000_000), len(live))))
        renamed = [tuple((rename[v], bit) for v, bit in rng.sample(row, len(row))) for row in outer]
        rng.shuffle(renamed)
        mask = {v for v in rename.values() if rng.getrandbits(1)}
        _, clean = two_layer(change(renamed, mask))
        names = [rename[tag(0, 74+6+v)] for v in pivots(n)]
        assert refuted_phases(clean, names) == 16
        print(f"Both-layer replay n={n}: {len(outer)} to {len(clean)} rows, all 16 phases refuted.",
              flush=True)

    limit = odd_ladder()
    assert len(limit) == 32 and all(len(row) == 3 for row in limit)
    assert not bounded_refutes(encode(limit), 4)
    print("The 32-clause odd parity example survives the complete four-decision scan.", flush=True)
