"""Check the seeded stopping query and the one-witness gap of the gated reduction."""

from itertools import product
from random import Random

from affine_volume_experiment import canonical
from local_affine_recognition import evaluate
from ternary_selector_hull import encode_probe, true_slots
from ternary_selector_witnesses import covered_slots


def candidate_points(source, width):
    base = 1 << (width + 2)
    yield from (monitor << width for monitor in range(8))
    yield from (base | (1 << v) for v in range(width))
    all_input = (1 << width) - 1

    for c, clause in enumerate(source):
        offset = width + 3 + 2 * c
        for monitor, input_bits, gate_bits in product(range(8), range(8), range(4)):
            assigned = {}
            for i, (v, _) in enumerate(clause):
                assigned.setdefault(v, input_bits >> i & 1)
            original = sum(bit << v for v, bit in assigned.items())
            yield original | (monitor << width) | (gate_bits << offset)
        for i, (_, sign) in enumerate(clause[:2]):
            original = all_input if sign else 0
            yield original | base
            yield original | base | (1 << (offset + i))


def enabled(x, width):
    return x >> width & 3 == 3


def build_seed(source, width, encoded):
    candidates = list(candidate_points(source, width))
    assert len(candidates) == width + 260 * len(source) + 8
    return {x for x in candidates if not enabled(x, width) and evaluate(encoded, x)}


def coverage(encoded, points):
    exposed = [0] * len(encoded)
    for x in points:
        masks = covered_slots(tuple(true_slots(row, x) for row in encoded))
        for i, mask in enumerate(masks):
            exposed[i] |= mask
    return tuple(exposed)


def lifted_rank(encoded, points, width):
    # One anchor and the one-row changes generate the affine hull of each fiber.
    def differences():
        anchor = None
        for x in points:
            bases = []
            for row in encoded:
                available = true_slots(row, x)
                bases.append((available, available & -available))
            point = x | sum(bit << (width + 3 * j) for j, (_, bit) in enumerate(bases))
            if anchor is None:
                anchor = point
            yield point ^ anchor, 0
            for j, (available, bit) in enumerate(bases):
                for other in (1, 2, 4):
                    if available & other and other != bit:
                        yield (bit ^ other) << (width + 3 * j), 0

    return len(canonical(differences()))


def verify_seed(source, width, encoded, seed):
    anchor = 1 << (width + 2)
    assert anchor in seed
    rank = len(canonical((x ^ anchor, 0) for x in seed))
    assert rank == width + 3 + 2 * len(source)
    exposed = coverage(encoded, seed)
    assert exposed == (6,) + (7,) * (len(encoded) - 1)
    return exposed


def check_small(source, width):
    encoded = encode_probe(source, width)
    seed = build_seed(source, width, encoded)
    exposed = verify_seed(source, width, encoded, seed)
    dimension = width + 3 + 2 * len(source)
    models = [x for x in range(1 << dimension) if evaluate(encoded, x)]
    inactive = [x for x in models if not enabled(x, width)]
    for row in encoded:
        assert {true_slots(row, x) for x in seed} == {true_slots(row, x) for x in inactive}
    useful = []
    for x in models:
        news = covered_slots(tuple(true_slots(row, x) for row in encoded))
        new_slots = any(new & ~old for old, new in zip(exposed, news, strict=True))
        assert new_slots == enabled(x, width)
        if new_slots:
            useful.append(x)
            assert tuple(old | new for old, new in zip(exposed, news, strict=True)) == (7,) * len(encoded)
    assert bool(useful) == any(evaluate(source, x) for x in range(1 << width))
    assert (exposed == coverage(encoded, models)) == (not useful)
    assert lifted_rank(encoded, models, dimension) - lifted_rank(encoded, seed, dimension) == bool(useful)
    return bool(useful), len(models), len(useful)


def large_witness(source, width, original):
    assert evaluate(source, original)
    point = original | (3 << width)
    for c, clause in enumerate(source):
        t = width + 3 + 2 * c
        point |= 1 << t
        if not evaluate((clause[:1],), original):
            point |= 1 << (t + 1)
    return point


def main():
    rng = Random(403297)
    tests = []
    for first, second in product(product((False, True), repeat=3), repeat=2):
        tests.append((1, tuple(tuple((0, sign) for sign in row) for row in (first, second))))
    for _ in range(96):
        width = rng.randint(1, 4)
        source = tuple(tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
                       for _ in range(rng.randrange(4)))
        tests.append((width, source))
    for _ in range(32):
        width = rng.randint(1, 4)
        v = rng.randrange(width)
        third = tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
        tests.append((width, (((v, False),) * 3, ((v, True),) * 3, third)))
    tests.append((0, ()))

    sat = model_checks = completion_checks = 0
    for width, source in tests:
        result, models, completions = check_small(source, width)
        sat += result
        model_checks += models
        completion_checks += completions
    print(f"{len(tests)} exact reductions ({sat} SAT, {len(tests) - sat} UNSAT).")
    print(f"{model_checks} exact warm-query comparisons; {completion_checks} one-witness completions.")
    print("The independently computed lifted rank gap was one on SAT inputs and zero on UNSAT inputs.")

    width = 64
    source = tuple(((rng.randrange(width), True),) +
                   tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(2))
                   for _ in range(64))
    encoded = encode_probe(source, width)
    seed = build_seed(source, width, encoded)
    verify_seed(source, width, encoded, seed)
    witness = large_witness(source, width, (1 << width) - 1)
    assert evaluate(encoded, witness)
    assert coverage(encoded, seed | {witness}) == (7,) * len(encoded)
    print(f"64-clause input: {width + 260 * len(source) + 8} enumerated candidates, {len(seed)} retained points.")


if __name__ == "__main__":
    main()
