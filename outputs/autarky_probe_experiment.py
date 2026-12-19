"""Replay batch probing and test whether exact closure keys still grow."""

from itertools import product

from autarky_activation_experiment import autarky, partials
from autarky_conflict_experiment import all_marks, close, conflicts, fixtures, names
from autarky_memo_experiment import connected, worklist


def prepare(formula, eligible):
    closure_calls = 0
    limit = (len(eligible) + 1) * (2 + 2 * len(conflicts(formula, eligible)))
    while True:
        closed = close(formula, eligible)
        pending = conflicts(formula, closed)
        dropped = {
            (v, s)
            for v in pending
            for s in (0, 1)
            if (v, s) not in close(formula, closed - {(v, 1 - s)})
        }
        after = close(formula, closed - dropped)
        closure_calls += 2 + 2 * len(pending)
        assert closure_calls <= limit
        if after == eligible:
            return after, closure_calls
        eligible = after


def probe_normalize(formula, eligible):
    return prepare(formula, eligible)[0]


def buffered(n):
    anchor, first, second = n, n + 1, n + 2
    prefix = (((anchor, 1),),) + tuple(((v, 1), (anchor, 1)) for v in range(n))
    core = tuple(((first, a), (second, b)) for a, b in product((1, 0), repeat=2))
    links = tuple(((v, s), (first, 1), (second, 1)) for v in range(n + 1) for s in (1, 0))
    return prefix + core + links


def verify():
    checked = 0
    for formula in fixtures():
        marks = sorted(all_marks(formula))
        witnesses = [frozenset(a.items()) for a in partials(names(formula)) if autarky(formula, a)]
        for bits in product((0, 1), repeat=len(marks)):
            allowed = frozenset(mark for mark, bit in zip(marks, bits) if bit)
            prepared, _ = prepare(formula, allowed)
            assert all(witness <= prepared for witness in witnesses if witness <= allowed)
            expected = any(witness <= allowed for witness in witnesses)
            assert worklist(formula, prepared, probe_normalize)[0] == expected
            checked += 1
    for n in range(7):
        formula = connected(n)
        prepared, calls = prepare(formula, all_marks(formula))
        assert not prepared
        assert worklist(formula, prepared, probe_normalize) == (False, {frozenset()})
    print(f"Checked witness preservation and whole worklist answers on {checked} candidate states.")
    print(f"Earlier connected family at n=6: empty root after {calls} closure calls, one expanded key.")

    sizes = []
    for n in range(7):
        formula = buffered(n)
        answer, seen = worklist(formula, normalize=probe_normalize)
        assert not answer
        assert len(formula) == 3 * n + 7
        for choices in product((0, 1), repeat=n):
            leaf = frozenset(enumerate(choices)) | {(n, 1)} | {(v, s) for v in (n + 1, n + 2) for s in (0, 1)}
            assert leaf in seen and probe_normalize(formula, leaf) == leaf
        start, stop = n + 1, n + 5
        core_first = formula[start:stop] + formula[:start] + formula[stop:]
        reordered, reordered_keys = worklist(core_first, normalize=probe_normalize)
        assert not reordered and len(reordered_keys) == 2
        sizes.append(len(seen))
    print(f"Buffered examples at n=0 through 6 retained all 2^n designated keys, with total keys {sizes}.")
    print("Putting the four contradictory core rows first used two keys at every tested size.")


if __name__ == "__main__":
    verify()
