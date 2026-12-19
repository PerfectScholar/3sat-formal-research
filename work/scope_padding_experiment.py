"""Replay incidence padding and exact recovery of the pre-padding formula."""

from itertools import combinations
from random import Random

from anchored_core_experiment import anchor_step
from guarded_core_projection import attempt, evaluate, restrict, valuations
from support_blind_recovery import find_pins, variables
from support_blind_reduction import encode


def pad(cap, formula):
    q = cap + 10
    shifted = tuple(tuple((q + v, sign) for v, sign in row) for row in formula)
    links = tuple(
        ((0, 1), (j, 1), (q + v, 1))
        for v in sorted(variables(formula))
        for j in range(1, q)
    )
    fence = tuple(((0, 1), (j, 1), (k, 1)) for j, k in combinations(range(1, q), 2))
    return shifted + links + fence, shifted


def check_neighborhoods(q, formula):
    supports = tuple(frozenset(v for v, _ in row) for row in formula)
    assert all(len(row) == len(support) == 3 for row, support in zip(formula, supports))
    assert len(set(supports)) == len(supports)
    neighborhoods = {v: set() for v in variables(formula)}
    for support in supports:
        for v in support:
            neighborhoods[v].update(support)
    assert all(set(range(q)) <= neighbors for neighbors in neighborhoods.values())


def verify_shape(cap, source):
    q = cap + 10
    padded, pref = pad(cap, source)
    assert len(padded) == len(source) + (q - 1) * len(variables(source)) + (q - 1) * (q - 2) // 2
    check_neighborhoods(q, padded)
    assert find_pins(padded) == padded
    assert all((0, 0) not in row for row in padded)
    assert restrict(padded, {0: 1}) == pref
    return padded


def add_signs(padded):
    special = ((0, 1), (1, 1), (2, 1))
    flipped = tuple(((0, 0), (1, 1), (2, 1)) if row == special else row for row in padded)
    extra = tuple(
        ((v, 0), (3, 1), (4, 1)) if v <= 2 else ((v, 0), (1, 1), (2, 1))
        for v in sorted(variables(padded) - {0})
    )
    return flipped + extra


def verify_signed(cap, source):
    padded, pref = pad(cap, source)
    signed = add_signs(padded)
    check_neighborhoods(cap + 10, signed)
    signs = {v: set() for v in variables(signed)}
    for row in signed:
        for v, sign in row:
            signs[v].add(sign)
    assert all(found == {0, 1} for found in signs.values())
    assert find_pins(signed) == signed
    assert restrict(signed, {0: 1, 1: 1, 3: 1}) == pref
    return signed


def fixtures():
    yield 0, ()
    yield 0, ((),)
    yield 1, (((0, 1),), ((0, 0),))
    rng = Random(0xCA9)
    for _ in range(30):
        labels = rng.randrange(1, 6)
        yield labels, tuple(
            tuple((rng.randrange(labels), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(7))
        )


def verify():
    cases = 0
    adaptive_cases = 0
    assignments = 0
    for labels, source in fixtures():
        wrapped = encode(source, labels)
        # Preserve the shape while making source names too sparse for allocation by maximum label.
        sparse = tuple(tuple((2 ** 128 + 17 * v, s) for v, s in row) for row in wrapped)
        for cap in (0, 1, 4, 7, 16):
            verify_shape(cap, sparse)
            verify_signed(cap, sparse)
            cases += 1
        adaptive = verify_shape(len(sparse) + 16, sparse)
        assert len(adaptive).bit_length() - 1 <= len(sparse) + 16
        signed_adaptive = verify_signed(len(sparse) + 16, sparse)
        assert len(signed_adaptive).bit_length() - 1 <= len(sparse) + 16
        adaptive_cases += 1
        # Exhaust the witnesses of the padding step on direct small formulas.
        naked, _ = pad(2, source)
        signed_naked = add_signs(naked)
        for values in valuations(tuple(sorted(variables(source)))):
            extended = {**dict.fromkeys(range(12), 1), **{12 + v: s for v, s in values.items()}}
            assert evaluate(naked, extended) == evaluate(source, values)
            assert evaluate(signed_naked, extended) == evaluate(source, values)
            assignments += 1

    xor = (
        ((0, 1), (1, 1), (2, 1)), ((0, 0), (1, 0), (2, 1)),
        ((0, 1), (1, 0), (2, 0)), ((0, 0), (1, 1), (2, 0)),
    )
    before = encode(xor, 3)
    after = verify_shape(7, before)
    assert attempt(7, after) == (None, "limit")
    assert anchor_step(7, after) == after
    signed_after = verify_signed(7, before)
    assert attempt(7, signed_after) == (None, "limit")
    assert anchor_step(7, signed_after) == signed_after
    log_after = verify_shape(len(before) + 16, before)
    log_cap = len(log_after).bit_length() - 1
    print(f"Verified degree, all incident scopes, and pure-auxiliary recovery on {cases} padded formulas.")
    print(f"Verified the output logarithmic scope inequality on {adaptive_cases} adaptive paddings.")
    print(f"Checked witness lifting for {assignments} source assignments.")
    print(f"At cap seven, the {len(before)}-clause instance grows to {len(after)} clauses and both searches stop unchanged.")
    print(f"Adaptive padding has {len(log_after)} clauses, an output cap of {log_cap}, and {len(before) + 26} shared padding labels per incident scope.")
    print(f"The signed variants had no pure literal on {cases + adaptive_cases} inputs. Assigning names 0, 1, and 3 to true recovered the shifted source in all of them.")


if __name__ == "__main__":
    verify()
