"""Replay the worklist on four-clause blocks and connected ordered inputs."""

from itertools import product

from autarky_conflict_experiment import all_marks, close, conflicts, fixtures, search


def worklist(formula, root=None, normalize=close):
    root = normalize(formula, all_marks(formula)) if root is None else root
    pending = [root]
    queued = {root}
    seen = set()
    while pending:
        state = pending.pop()
        queued.remove(state)
        seen.add(state)
        if not state:
            continue
        choices = conflicts(formula, state)
        if not choices:
            return True, seen
        v = choices[0]
        for sign in (1, 0):
            child = normalize(formula, state - {(v, sign)})
            if child not in seen and child not in queued:
                pending.append(child)
                queued.add(child)
    return False, seen


def four_blocks(n):
    return tuple(((2 * i, a), (2 * i + 1, b)) for i in range(n) for a, b in product((1, 0), repeat=2))


def connected(n):
    first, second = 2 * n, 2 * n + 1
    prefix = tuple(((2 * i, 1), (2 * i + 1, 1)) for i in range(n))
    units = tuple(((v, s),) for v in (first, second) for s in (1, 0))
    links = tuple(((v, s), (first, 1), (second, 1)) for v in range(2 * n) for s in (1, 0))
    return prefix + units + links


def verify():
    for formula in fixtures():
        answer, _ = worklist(formula)
        assert answer == search(formula, all_marks(formula))[0]
    for n in range(10):
        answer, seen = worklist(four_blocks(n))
        assert not answer and len(seen) == 3 * n + 1

    key_counts = []
    for n in range(1, 7):
        formula = connected(n)
        answer, seen = worklist(formula)
        assert not answer
        assert len(formula) == 5 * n + 4
        assert all(len({v for v, _ in row}) == len(row) <= 3 for row in formula)
        for bits in product((0, 1), repeat=n):
            marks = frozenset((2 * i, value) for i, value in enumerate(bits)) | frozenset(
                (2 * i + 1, 1) for i in range(n)
            ) | frozenset((v, s) for v in (2 * n, 2 * n + 1) for s in (0, 1))
            assert marks in seen
        hubs_first = formula[n : n + 4] + formula[:n] + formula[n + 4 :]
        reordered, reordered_keys = worklist(hubs_first)
        assert not reordered and len(reordered_keys) == 2 * n + 3
        key_counts.append(len(seen))

    print("Replayed worklist equivalence on 78 inputs and the 3n+1 count for n=0 through 9.")
    print(f"Connected ordered inputs at n=1 through 6 visited {key_counts} exact states.")
    print("Every one of the 2^n designated polarity patterns was present in the rejecting traces.")
    print("Moving the contradictory hub rows first reduced the connected replays to 2n+3 keys.")


if __name__ == "__main__":
    verify()
