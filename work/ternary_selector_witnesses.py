"""Check the batched selector progress query against complete lifted fibers."""

from itertools import combinations
from random import Random

from affine_hull_propagation import envelope
from local_affine_recognition import evaluate
from ternary_selector_hull import ODD3, selector_points, true_slots


def covered_slots(masks):
    return tuple(mask if mask.bit_count() > 1 else 0 for mask in masks)


def model_data(source, width):
    masks = {x: tuple(true_slots(row, x) for row in source)
             for x in range(1 << width) if evaluate(source, x)}
    fibers = {
        x: set(selector_points(x, ([s for s in ODD3 if not (s & ~t)] for t in rows), width))
        for x, rows in masks.items()
    }
    return masks, fibers


def greedy(source, width, order):
    masks, fibers = model_data(source, width)
    sample = set()
    covered = (0,) * len(source)
    lifted = set()
    target_hull = envelope(set().union(*fibers.values()))
    original_hull = envelope(set(masks))
    comparisons = only_coactivation = after_full_rank = calls = 0

    while True:
        sample_hull = envelope(sample)
        lifted_hull = envelope(lifted)
        candidates = {}
        for x, rows in masks.items():
            expanded = tuple(old | new for old, new in zip(covered, covered_slots(rows), strict=True))
            predicted = x not in sample_hull or expanded != covered
            actual = bool(fibers[x] - lifted_hull)
            assert predicted == actual, (source, sample, x)
            comparisons += 1
            if predicted:
                candidates[x] = expanded
        calls += 1
        assert bool(candidates) == (lifted_hull != target_hull)
        if not candidates:
            break
        chosen = min(candidates, key=order.__getitem__)
        if chosen in sample_hull:
            only_coactivation += 1
        if sample_hull == original_hull:
            after_full_rank += 1
        sample.add(chosen)
        covered = candidates[chosen]
        lifted.update(fibers[chosen])

    assert len(sample) <= len(target_hull).bit_length() <= width + 2 * len(source) + 1
    assert calls == len(sample) + 1
    return comparisons, only_coactivation, after_full_rank, len(sample)


def four_witnesses():
    example = (((0, True), (1, True), (1, False)),
               ((0, False), (1, True), (1, False)))
    _, fibers = model_data(example, 2)
    assert len(fibers) == 4
    full = envelope(set().union(*fibers.values()))
    for three in combinations(fibers, 3):
        assert envelope(set(three)) == set(fibers)
        assert envelope(set().union(*(fibers[x] for x in three))) < full
    return example


def rank_only_counterexample():
    example = (((0, True), (1, True), (2, True)),)
    _, fibers = model_data(example, 3)
    basis = (1, 2, 4, 6)
    assert len(envelope(set(basis))) == 8
    assert envelope(set().union(*(fibers[x] for x in basis))) < envelope(set().union(*fibers.values()))


def main():
    rng = Random(26349)
    cases = [(2, four_witnesses()), (0, ())]
    rank_only_counterexample()
    for _ in range(320):
        width = rng.randint(1, 4)
        source = tuple(tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
                       for _ in range(rng.randrange(4)))
        cases.append((width, source))
    total = only = after_rank = maximum = 0
    for width, source in cases:
        order = list(range(1 << width))
        for _ in range(2):
            rng.shuffle(order)
            checked, additional, late, retained = greedy(source, width, order)
            total += checked
            only += additional
            after_rank += late
            maximum = max(maximum, retained)
    print(f"{2 * len(cases)} runs with {total} exact query comparisons; maximum {maximum} witnesses.")
    print(f"{only} additions revealed coactivation without increasing original affine rank.")
    print(f"{after_rank} additions were needed after the entire original hull was already known.")
    print("All four witnesses are necessary in the two-variable example.")
    print("An ordinary non-tautological clause also defeats rank-only stopping on the displayed sample.")


if __name__ == "__main__":
    main()
