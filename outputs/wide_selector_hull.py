"""Check affine hulls of binary guard groups under all selector parity rows."""

from itertools import combinations
from random import Random

from affine_hull_propagation import envelope
from affine_volume_experiment import canonical, fits
from local_affine_recognition import evaluate


def encode(source, width, budget):
    row_width = budget + 3
    ids = tuple(tuple(width + c * row_width + i for i in range(row_width))
                for c in range(len(source)))
    parity = tuple((sum(1 << label for label in row), 1) for row in ids)
    binary = {(c, i): ((label, False), source[c][min(i, 2)])
              for c, row in enumerate(ids) for i, label in enumerate(row)}
    return ids, parity, binary


def check_small(source, width, budget, groups):
    ids, parity, binary = encode(source, width, budget)
    dimension = width + sum(map(len, ids))
    original_mask = (1 << width) - 1
    context = {x for x in range(1 << dimension) if fits(parity, x)}
    assert len(context) == 1 << (dimension - len(source))

    short_ids, short_parity, short_binary = encode(source, width, 0)
    short_clauses = tuple(short_binary.values())
    short_models = {x for x in range(1 << (width + 3 * len(source)))
                    if fits(short_parity, x) and evaluate(short_clauses, x)}

    def compressed(point):
        result = point & original_mask
        for c, row in enumerate(ids):
            for i, label in enumerate(row):
                if point & (1 << label):
                    result ^= 1 << short_ids[c][min(i, 2)]
        return result

    all_clauses = tuple(binary.values())
    assert {compressed(x) for x in context if evaluate(all_clauses, x)} == short_models

    comparisons = 0
    unchanged = 0
    for selected in groups:
        clauses = tuple(binary[key] for key in selected)
        models = {x for x in context if evaluate(clauses, x)}
        completed = tuple(source[c] for c, row in enumerate(ids)
                          if all((c, i) in selected for i in range(len(row))))
        projected = {x & original_mask for x in models}
        expected = {x for x in range(1 << width) if evaluate(completed, x)}
        assert projected == expected, (source, selected, projected, expected)
        comparisons += 1
        if not completed:
            assert envelope(models) == context, (source, selected)
            unchanged += 1
    return comparisons, unchanged


def check_direction_witnesses(source, width, budget, selected):
    ids, parity, binary = encode(source, width, budget)
    holes = [next(i for i in range(len(row)) if (c, i) not in selected)
             for c, row in enumerate(ids)]
    anchor = sum(1 << row[holes[c]] for c, row in enumerate(ids))
    clauses = tuple(binary[key] for key in selected)
    differences = []

    def witness_pair(left, right):
        for point in left, right:
            assert fits(parity, point)
            assert evaluate(clauses, point)
        differences.append(left ^ right)

    for label in range(width):
        witness_pair(anchor, anchor | (1 << label))
    for c, row in enumerate(ids):
        hole = holes[c]
        for i, selector in enumerate(row):
            if i == hole:
                continue
            var, sign = source[c][min(i, 2)]
            lower = anchor | (int(sign) << var)
            witness_pair(lower, lower ^ (1 << row[hole]) ^ (1 << selector))

    rank = len(canonical((direction, 0) for direction in differences))
    expected = width + sum(len(row) - 1 for row in ids)
    assert len(differences) == rank == expected
    return rank


def main():
    rng = Random(437019)
    total_checks = total_fixed = 0
    positive = (0, True)
    negative = (0, False)
    contradiction = ((positive,) * 3, (negative,) * 3)
    for budget in (0, 1):
        _, _, binary = encode(contradiction, 1, budget)
        all_groups = (frozenset(group) for n in range(len(binary) + 1)
                      for group in combinations(binary, n))
        checks, fixed = check_small(contradiction, 1, budget, all_groups)
        total_checks += checks
        total_fixed += fixed
        _, parity, binary = encode(contradiction, 1, budget)
        complete_first = tuple(row for (c, _), row in binary.items() if c == 0)
        partial = {x for x in range(1 << (1 + len(binary)))
                   if fits(parity, x) and evaluate(complete_first, x)}
        assert partial and all(x & 1 for x in envelope(partial))

    for _ in range(180):
        width = rng.randint(1, 3)
        budget = rng.randint(0, 1)
        source = tuple(tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
                       for _ in range(rng.randrange(3)))
        _, _, binary = encode(source, width, budget)
        groups = [frozenset(), frozenset(binary)]
        for _ in range(6):
            groups.append(frozenset(rng.sample(tuple(binary), rng.randint(0, len(binary)))))
        checks, fixed = check_small(source, width, budget, groups)
        total_checks += checks
        total_fixed += fixed

    witness_ranks = {}
    for budget in (1, 2, 4, 8, 16, 32):
        width = 8
        extras = tuple(tuple((rng.randrange(width), bool(rng.randrange(2))) for _ in range(3))
                       for _ in range(18))
        source = contradiction + extras
        _, _, binary = encode(source, width, budget)
        selected = frozenset(rng.sample(tuple(binary), budget))
        assert not any(evaluate(source, x) for x in range(1 << width))
        witness_ranks[budget] = check_direction_witnesses(source, width, budget, selected)

    print(f"{total_checks} exact projection comparisons; {total_fixed} full conditioned hull checks.")
    print("Full-rank witness directions on unsatisfiable sources:", witness_ranks)
    print("182 model-exact checks of XOR compression to three selectors per row.")
    print("Completing one row of the explicit contradiction first forces its source literal.")


if __name__ == "__main__":
    main()
