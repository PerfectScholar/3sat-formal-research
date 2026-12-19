"""Enumerate guarded equality networks with at most four labeled edges.

Run with Python 3.12: py network_search.py
Each state records its direct truth table on the three switches and two
terminals. Series composition quantifies over the shared internal terminal.
"""
from itertools import product

ASSIGNMENTS = tuple(product((False, True), repeat=3))
FULL = (1 << len(ASSIGNMENTS)) - 1
LETTERS = "abc"


def mask(test):
    return sum(int(test(row)) << index for index, row in enumerate(ASSIGNMENTS))


def series(left, right):
    return tuple(
        (left[2 * a] & right[b]) | (left[2 * a + 1] & right[2 + b])
        for a, b in product(range(2), repeat=2)
    )


def parallel(left, right):
    return tuple(a & b for a, b in zip(left, right, strict=True))


def discover(max_edges=4):
    layers = [[] for _ in range(max_edges + 1)]
    for i, letter in enumerate(LETTERS):
        for positive in (True, False):
            active = mask(lambda row: row[i] == positive)
            label = letter if positive else f"!{letter}"
            opposite = FULL ^ active
            layers[1].append(((FULL, opposite, opposite, FULL), label))

    earliest = {}
    candidates = 0
    for size in range(1, max_edges + 1):
        if size > 1:
            layer = layers[size]
            for cut in range(1, size):
                for (l, le), (r, re) in product(layers[cut], layers[size - cut]):
                    layer.append((series(l, r), f"series({le}, {re})"))
                    layer.append((parallel(l, r), f"parallel({le}, {re})"))

        for (same_zero, opposite, opposite_flip, same_one), tree in layers[size]:
            assert same_zero == same_one == FULL and opposite == opposite_flip
            earliest.setdefault(opposite, (size, tree))
        candidates += len(layers[size])
        print(f"{size} edges: {len(layers[size]):,} ordered networks")

    print(f"Checked {candidates:,} networks. Smallest networks for three-literal clauses:")
    for signs in ASSIGNMENTS:
        wanted = mask(lambda row: any(bit == sign for bit, sign in zip(row, signs, strict=True)))
        size, tree = earliest[wanted]
        assert size == 3
        clause = " or ".join(letter if sign else f"!{letter}"
                             for letter, sign in zip(LETTERS, signs, strict=True))
        print(f"{clause:18s}  {tree}")


if __name__ == "__main__":
    discover()
