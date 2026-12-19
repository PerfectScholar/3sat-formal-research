"""Replay discovery on explicitly materialized, smaller analogues of the blocked images."""

from collections import defaultdict
from random import Random

from residual_binary_lookahead_experiment import protect
from residual_unique_autarky_experiment import parity_image, tag, targets, vote
from residual_uniform_autarky_experiment import normalized


def build(source, copies):
    cores = [parity_image(source)] + [parity_image([])] * copies
    local = [
        [tuple((tag(i, v), bit) for v, bit in row) for row in block]
        for i, block in enumerate(cores)
    ]
    cross = [
        vote(i, v, j)
        for i, block in enumerate(cores)
        for v in sorted(targets(block))
        for j in range(1, copies + 1)
        if j != i
    ]
    return list(dict.fromkeys([*(row for block in local for row in block), *cross])), local[0]


def inspect(formula):
    incident = defaultdict(set)
    neighbors = defaultdict(set)
    supports = []
    for index, row in enumerate(formula):
        names = {v for v, _ in row}
        supports.append(names)
        for v in names:
            incident[v].add(index)
        if any(bit for _, bit in row):
            for v in names:
                neighbors[v].update(names)
    selected = {}
    closed = set()
    candidates = 0
    for hub in incident:
        region = neighbors[hub]
        if any(not neighbors[v] <= region for v in region):
            continue
        closed.add(frozenset(region))
        active = set().union(*(incident[v] for v in region))
        inside = [i for i in active if supports[i] <= region]
        flags = {
            v for i in inside if hub in supports[i] for v, bit in formula[i] if bit
        }
        clauses = [
            tuple((v, bit) for v, bit in formula[i] if v in region)
            for i in active
            if supports[i] <= region or sum(v in region for v, _ in formula[i]) >= 2
        ]
        for bit in (False, True):
            choices = {v: v in flags for v in region}
            if hub in region:
                choices[hub] = bit
            if all(any(choices.get(v) == b for v, b in row) for row in clauses):
                candidates += 1
                for v, b in choices.items():
                    selected.setdefault(v, b)
    surviving = []
    for row in formula:
        if any(v in selected for v, _ in row):
            if not any(selected.get(v) == bit for v, bit in row):
                return formula, len(closed), candidates, False
        else:
            surviving.append(row)
    return surviving, len(closed), candidates, True


if __name__ == "__main__":
    rng = Random(86)
    examples = [
        protect([]),
        protect([((0, True), (1, True), (2, True))]),
        protect([((0, False), (1, False), (2, False))]),
        protect(normalized([()])),
    ]
    results = []
    for source in examples:
        formula, main = build(source, copies=3)
        names = sorted({v for row in formula for v, _ in row})
        renamed = dict(zip(names, rng.sample(range(1 << 60, (1 << 60) + 10_000_000), len(names))))
        changed = [tuple((renamed[v], b) for v, b in rng.sample(row, len(row))) for row in formula]
        rng.shuffle(changed)
        remaining, scopes, accepted, safe = inspect(changed)
        main_view = {frozenset((renamed[v], b) for v, b in row) for row in main}
        observed = {frozenset(row) for row in remaining}
        assert observed in (set(), main_view)
        assert safe and scopes == 4 and accepted >= 3
        complemented = [tuple((v, not b) for v, b in row) for row in changed]
        result, flipped_scopes, _, flipped_safe = inspect(complemented)
        assert flipped_safe and flipped_scopes == 0 and result == complemented
        results.append((len(formula), len(remaining), scopes, flipped_scopes))
    print(f"Rows before and after recovery, with region counts before and after global sign flip: {results}.")
