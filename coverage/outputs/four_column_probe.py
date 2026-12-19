"""Replay small negative-edge choice tables; not a Lean replay of #366/#368.

Each row has three positive option variables. A binary negative edge forbids its
two endpoints from both being true. No clauses besides these and the row ORs are
examined. The support audit uses all pins on at most two original variables.
"""

from itertools import combinations, product


def audit(nrows, edges):
    rows = [tuple(range(3 * i, 3 * i + 3)) for i in range(nrows)]
    sites = tuple(x for row in rows for x in row)
    conflicts = {frozenset(e) for e in edges}

    def clash(x, y):
        return frozenset((x, y)) in conflicts

    def adjacent(x):
        return {y for y in sites if clash(x, y)}

    def label(x):
        return min({x} | adjacent(x) | set().union(*(adjacent(y) for y in adjacent(x))))

    mismatch = [(x, y) for x, y in combinations(sites, 2)
                if x // 3 != y // 3 and clash(x, y) != (label(x) == label(y))]
    blockers = []
    for i, row in enumerate(rows):
        others = [r for r in rows if r != row]
        coherent = (p for p in product(*others)
                    if not any(clash(x, y) for x, y in combinations(p, 2)))
        blockers.append(next((p for p in coherent if all(
            any(clash(x, y) for y in p) for x in row)), None))

    # A surviving model falsifies each nontrivial short clause missing from
    # the binary background. Only the existence of each short extension is used.
    models = [a for a in range(1 << len(sites))
              if all(any(a >> x & 1 for x in r) for r in rows)
              and all(not (a >> x & 1 and a >> y & 1) for x, y in edges)]
    checked = 0
    for size in range(3):
        for scope in combinations(sites, size):
            for bits in product(range(2), repeat=size):
                if size == 2 and bits == (1, 1) and clash(*scope):
                    continue
                assert any(all((a >> x & 1) == b for x, b in zip(scope, bits)) for a in models)
                checked += 1

    groups = sorted({tuple(sorted((x // 3, y // 3))) for x, y in mismatch})
    well_grouped = len({r for pair in groups for r in pair}) == 2 * len(groups)
    return mismatch, blockers, checked, well_grouped


if __name__ == '__main__':
    grid = [(c, 3 + c) for c in range(3)]
    cases = [
        ('two rows', 2, grid),
        ('three-row star', 3, grid + [(c, 6 + c) for c in range(3)]),
        ('disjoint exceptions', 4, [(0, 10), (1, 3), (2, 8), (4, 8), (5, 6), (5, 9), (7, 11)]),
    ]
    for name, nrows, edges in cases:
        mismatch, blockers, checked, well_grouped = audit(nrows, edges)
        print(f'{name}: mismatches={mismatch}, blockers={blockers}, '
              f'extendible short pins checked={checked}, disjoint groups={well_grouped}')
    assert audit(*cases[-1][1:])[:2] == (
        [(2, 4), (6, 9)], [(3, 8, 10), (1, 8, 9), (2, 5, 11), (0, 5, 7)])
