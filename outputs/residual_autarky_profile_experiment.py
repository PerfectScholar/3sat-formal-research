"""Replay frequency-based pruning, arbitrary flips and polarity lower bounds."""

from collections import Counter
from itertools import product
from random import Random

from residual_binary_lookahead_experiment import look, protect
from residual_binary_saturation_experiment import names
from residual_pure_sweep_experiment import autarky_pad, is_autarky, relabel
from residual_semantic_binary_experiment import assignments, evaluate
from residual_uniform_autarky_experiment import (
    changed,
    greatest,
    normalized,
    prepare as uniform_prepare,
    restrict,
    subsets,
)


def base_profile(formula):
    count = Counter(literal for row in formula for literal in set(row))
    return {v: count[v, False] < count[v, True] for v in names(formula)}


def profile_step(formula):
    base = base_profile(formula)
    covered = set()
    trail = []
    for override in (None, *base):
        def bit(v):
            return base[v] ^ (v == override)

        domain = greatest(formula, bit)
        if domain:
            selected = {v: bit(v) for v in domain}
            assert is_autarky(formula, selected)
            covered.update(domain)
            trail.append(selected)
    return restrict(formula, covered), trail


def prepare(formula):
    trail = []
    while True:
        step, selected = profile_step(formula)
        reduced, uniform, _ = uniform_prepare(step)
        if reduced == formula:
            return reduced, trail
        assert len(reduced) < len(formula)
        trail.extend(selected)
        trail.extend(uniform)
        formula = reduced


def change_signs(formula, flip):
    return [tuple((v, bit ^ flip(v)) for v, bit in row) for row in formula]


def check_small(rng):
    small_literals = list(product(range(5), (False, True)))
    counts = [0, 0]
    for _ in range(240):
        f = [tuple(rng.choices(small_literals, k=rng.randrange(4))) for _ in range(rng.randrange(9))]
        base = base_profile(f)
        residual, trace = prepare(f)
        for override in (None, *base):
            def bit(v):
                return base[v] ^ (v == override)

            expected = set().union(*(set(a) for a in subsets(base)
                                     if is_autarky(f, {v: bit(v) for v in a})))
            assert greatest(f, bit) == expected
            counts[0] += 1
        assert any(evaluate(f, a) for a in assignments(names(f))) == any(
            evaluate(residual, a) for a in assignments(names(residual))
        )
        for a in assignments(names(residual)):
            if evaluate(residual, a):
                model = dict(a)
                for bindings in reversed(trace):
                    model.update(bindings)
                assert evaluate(f, model)
                assert all(model[v] == b for v, b in a.items())
                counts[1] += 1
    return counts


def check_padding(rng, cases):
    eight = []
    arbitrary = 0
    for f in cases:
        source = normalized(f)
        for k in (2, 3, 6):
            padded = autarky_pad(protect(source), k)
            shifted_source = relabel(source, 8*k+16)
            twisted, flags = changed(padded, k)
            assert uniform_prepare(twisted)[0] == twisted
            residual, _ = prepare(twisted)
            assert set(residual) <= set(change_signs(shifted_source, flags.__contains__))
            if k == 2:
                eight.append((len(padded), len(residual), look(residual)))
            for flipped in (set(names(padded)), {v for v in names(padded) if v % 2 == 0},
                            {v for v in names(padded) if rng.getrandbits(1)}):
                formula = change_signs(padded, flipped.__contains__)
                residual, _ = prepare(formula)
                assert set(residual) <= set(change_signs(shifted_source, flipped.__contains__))
                arbitrary += 1
    return eight, arbitrary


def check_sparse_deviations(cases):
    checks = 0
    fixed = []
    for n in (2, 3, 5):
        for raw in cases:
            f = change_signs(autarky_pad(protect(normalized(raw)), 2*n), lambda v: v % 2 == 0)
            groups = {(v, b): [] for v in names(f) for b in (False, True)}
            negative = []
            for row in f:
                if len(row) == 3 and len({b for _, b in row}) == 1:
                    sign = row[0][1]
                    if not sign:
                        negative.append(row)
                    for v, b in row:
                        groups[v, b].append({w for w, _ in row if w != v})
            # The formal construction gives disjoint pairs among root tester rows.
            for v, b in groups:
                k = 2*n
                root_sign = b ^ (v % 2 == 0)
                offset = 0 if v == 0 or v > 4*k else 4*k
                pairs = []
                for j in range(n):
                    i = k*root_sign + 2*j + (not b)
                    pair = {offset+i+1, offset+2*k+i+1}
                    assert pair in groups[v, b]
                    pairs.append(pair)
                assert len(set().union(*pairs)) == 2*n
                checks += 1
            if n == 2:
                repeated = f + negative * (len(f) + 1)
                assert set(repeated) == set(f)
                assert not any(base_profile(repeated).values())
                assert prepare(repeated)[0] == repeated
                fixed.append((len(f), len(repeated)))
    return checks, fixed


if __name__ == "__main__":
    rng = Random(84)
    cases = [
        [],
        [()],
        [((0, True),)],
        [((0, False),), ((0, True),)],
        [((0, True), (1, False), (2, True)), ((0, False), (1, True), (2, False))],
    ]
    candidates, lifted = check_small(rng)
    eight, arbitrary = check_padding(rng, cases)
    pair_checks, fixed = check_sparse_deviations(cases[:2])
    print(f"{candidates} greatest domains compared with exhaustive subsets; {lifted} models lifted.")
    print(f"All {arbitrary} arbitrary-flip controls lost the padding.")
    print(f"Eight-flip controls (input rows, residual rows, lookahead): {eight}.")
    print(f"{pair_checks} variables and target signs checked for disjoint pairs.")
    print(f"Repeated-negative controls fixed by all profiles (before, after adding copies): {fixed}.")
