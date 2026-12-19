"""Check the exact ternary selector hull and the coactivation reduction."""

from itertools import product
from random import Random

from affine_hull_propagation import envelope
from affine_volume_experiment import canonical
from local_affine_recognition import evaluate


ODD3 = (1, 2, 4, 7)


def true_slots(clause, value):
    return sum(1 << i for i, (label, sign) in enumerate(clause)
               if bool(value & (1 << label)) == sign)


def selector_points(original, slot_options, width):
    for slots in product(*slot_options):
        yield original | sum(bits << (width + 3 * row) for row, bits in enumerate(slots))


def check_exact_hull(source, width):
    models = {x for x in range(1 << width) if evaluate(source, x)}
    masks = {x: tuple(true_slots(row, x) for row in source) for x in models}
    lifted = {
        point
        for x, rows in masks.items()
        for point in selector_points(x, ([s for s in ODD3 if not (s & ~t)] for t in rows), width)
    }
    # A slot is isolated exactly when every occurrence of that bit is alone in its row.
    isolated = tuple(7 ^ _union(rows[c] for rows in masks.values() if rows[c].bit_count() > 1)
                     for c in range(len(source)))
    predicted = set()
    for x in envelope(models):
        choices = [
            [s for s in ODD3 if not ((s ^ true_slots(row, x)) & fixed)]
            for row, fixed in zip(source, isolated, strict=True)
        ]
        predicted.update(selector_points(x, choices, width))
    assert envelope(lifted) == predicted, (source, width, isolated)
    return len(isolated), sum(mask.bit_count() for mask in isolated)


def _union(values):
    total = 0
    for value in values:
        total |= value
    return total


def encode_probe(source, width):
    a, b, c = width, width + 1, width + 2
    rows = [((a, True), (b, True), (c, True)),
            ((a, False), (c, False), (b, True))]
    for row, (first, second, third) in enumerate(source):
        t = width + 3 + 2 * row
        u = t + 1
        rows.extend((((a, False), (b, False), (t, True)),
                     ((t, False), first, (u, True)),
                     ((u, False), second, third)))
    return tuple(rows)


def check_probe(source, width):
    encoded = encode_probe(source, width)
    dimension = width + 3 + 2 * len(source)
    assert len(encoded) == 2 + 3 * len(source)
    assert all(len(row) == 3 for row in encoded)
    original_models = {x for x in range(1 << dimension) if evaluate(encoded, x)}
    anchor = 1 << (width + 2)  # Turn on only the third monitor variable.
    assert anchor in original_models
    rank = len(canonical((x ^ anchor, 0) for x in original_models))
    assert rank == dimension
    monitor_masks = {true_slots(encoded[0], x) for x in original_models}
    assert _union(monitor_masks) == 7
    equation = all(bool(s & 1) == bool(t & 1)
                   for t in monitor_masks for s in ODD3 if not (s & ~t))
    satisfiable = any(evaluate(source, x) for x in range(1 << width))
    assert equation == (not satisfiable)
    return satisfiable


def check_width_four_limit():
    # The low bits give four literal values. The fifth bit selects a pair.
    # Both choices within a pair can occur together, and each pair is nonempty.
    original = {0b10000 | bits for bits in (1, 2, 3)} | {bits << 2 for bits in (1, 2, 3)}
    assert len(envelope(original)) == 32
    assert _union((x & 15) for x in original if (x & 15).bit_count() > 1) == 15
    models = {x | (s << 5) for x in original for s in (1, 2, 4, 8) if x & s}
    hull = envelope(models)
    assert all(bool(x & 16) == bool((x >> 5 & 3).bit_count() & 1) for x in hull)
    assert (1 << 5) not in hull  # This point satisfies the original hull and odd parity.


def main():
    rng = Random(290413)
    formulas = hull_rows = isolated_slots = 0
    for width, cases in ((1, 80), (2, 100), (3, 100), (4, 100)):
        for _ in range(cases):
            source = tuple(tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
                           for _ in range(rng.randrange(4)))
            rows, fixed = check_exact_hull(source, width)
            formulas += 1
            hull_rows += rows
            isolated_slots += fixed
    sat = total = 0
    for a, b in product(product((False, True), repeat=3), repeat=2):
        source = tuple(tuple((0, p) for p in signs) for signs in (a, b))
        sat += check_probe(source, 1)
        total += 1
    for _ in range(180):
        width = rng.randint(1, 4)
        source = tuple(tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
                       for _ in range(rng.randrange(4)))
        sat += check_probe(source, width)
        total += 1
    for _ in range(64):
        width = rng.randint(1, 4)
        label = rng.randrange(width)
        extra = tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
        source = (((label, False),) * 3, ((label, True),) * 3, extra)
        assert not check_probe(source, width)
        total += 1
    check_width_four_limit()
    print(f"{formulas} exact hull comparisons over {hull_rows} rows, {isolated_slots} isolated slots.")
    print(f"{total} reductions with full original hull and live monitor slots: {sat} SAT, {total - sat} UNSAT.")
    print("The singleton-isolation description fails on the displayed width-four support family.")


if __name__ == "__main__":
    main()
