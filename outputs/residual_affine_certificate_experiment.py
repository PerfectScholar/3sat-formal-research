"""Replay checked affine hints and a parity branching-depth recurrence."""

from functools import cache
from itertools import combinations, product
from random import Random

from canonical_residual_experiment import encode
from residual_probe_experiment import bounded_refutes, refuted_phases
from residual_uniform_autarky_experiment import normalized
from support_blind_recovery import recover


def ladder(n):
    return [(i, (i+1) % n) for i in range(n)] + [(i, i+n//2) for i in range(n//2)]


def cycle_chain(n):
    return [
        (3*i+j, 3*i+(j+1) % 3) for i in range(n) for j in range(3)
    ] + [(3*i+1, 3*(i+1)) for i in range(n-1)]


def cubic_chain(n):
    edges = []
    previous = None
    fresh = 0
    for index in range(n):
        block = list(range(fresh, fresh+4))
        fresh += 4
        left = (block[0], block[1])
        right = (block[2], block[3])
        for edge in combinations(block, 2):
            if (edge == left and index > 0) or (edge == right and index+1 < n):
                edges.extend((v, fresh) for v in edge)
                if edge == left:
                    edges.append((previous, fresh))
                else:
                    previous = fresh
                fresh += 1
            else:
                edges.append(edge)
    return edges


def parity_cnf(edges):
    vertices = sorted({v for edge in edges for v in edge})
    formula = []
    for v in vertices:
        incident = [j for j, edge in enumerate(edges) if v in edge]
        for bits in product((False, True), repeat=len(incident)):
            if sum(bits) % 2 != (v == vertices[0]):
                formula.append(tuple((j, not bit) for j, bit in zip(incident, bits)))
    return formula


def affine_rows(formula):
    clause_sets = {frozenset(row) for row in formula}
    equations = set()
    for row in formula:
        if len(row) != 3 or len({v for v, _ in row}) != 3:
            continue
        columns = tuple(sorted(v for v, _ in row))
        rhs = sum(bit for _, bit in row) % 2
        if all(frozenset((v, not bit) for v, bit in zip(columns, values)) in clause_sets
               for values in product((False, True), repeat=3) if sum(values) % 2 != rhs):
            equations.add((columns, rhs))
    return equations


def contradiction(equations):
    dense = {v: i for i, v in enumerate(sorted({v for row, _ in equations for v in row}))}
    pivots = {}
    for labels, rhs in sorted(equations):
        support = 0
        for v in labels:
            support ^= 1 << dense[v]
        while support:
            p = support.bit_length()-1
            if p not in pivots:
                pivots[p] = support, rhs
                break
            other, rhs_other = pivots[p]
            support ^= other
            rhs ^= rhs_other
        if not support and rhs:
            return True
    return False


def graph_depth(edges):
    n = max(max(edge) for edge in edges)+1
    incident = [sum(1 << j for j, edge in enumerate(edges) if v in edge) for v in range(n)]

    @cache
    def remove_trees(mask):
        while True:
            leaves = 0
            for row in incident:
                used = row & mask
                if used.bit_count() == 1:
                    leaves |= used
            if not leaves:
                return mask
            mask ^= leaves

    def split(mask):
        while mask:
            active = mask & -mask
            seen = 0
            while active != seen:
                seen = active
                for j, (v,w) in enumerate(edges):
                    if seen & (1 << j):
                        active |= mask & (incident[v] | incident[w])
            yield active
            mask ^= active

    @cache
    def refutable(mask, d):
        mask = remove_trees(mask)
        if not mask:
            return True
        if not d:
            return False
        return any(all(refutable(part, d-1) for part in split(mask ^ (1 << j)))
                   for j in range(len(edges)) if mask & (1 << j))

    full = (1 << len(edges))-1
    return next(d for d in range(len(edges)+1) if refutable(full, d))


if __name__ == "__main__":
    rng = Random(90)
    for n in (6, 8, 10, 12):
        source = parity_cnf(ladder(n))
        direct = affine_rows(source)
        assert len(direct) == n and contradiction(direct)
        target = normalized(source)
        assert not affine_rows(target)

        _, hints = recover(target)
        assert len(hints) == len(source)
        checked = []
        for row in hints:
            context = [((v, not bit),) for v, bit in row]
            assert refuted_phases(context + target, (6, 7)) == 4
            checked.append(row)
        assert contradiction(affine_rows(target + checked))
        if n == 8:
            flipped_copy = [tuple((v, bit ^ (v == 9)) for v, bit in row) for row in target]
            _, changed_hints = recover(flipped_copy)
            assert sum(len(row) < 3 for row in changed_hints) == 1
            print("Flipping one occurrence copy removes one literal from its suggested row.",
                  flush=True)

        names = {v: rng.randrange(1 << 60, 1 << 61) for v in range(3*n//2)}
        assert len(set(names.values())) == len(names)
        mask = {v for v in names if rng.randrange(2)}
        renamed = [tuple((names[v], bit ^ (v in mask)) for v, bit in reversed(row)) for row in source]
        assert contradiction(affine_rows(list(reversed(renamed))))

        depth = graph_depth(ladder(n))
        if n <= 8:
            assert not bounded_refutes(encode(source), depth-1)
            assert bounded_refutes(encode(source), depth)
            bounded_refutes.cache_clear()
        print(f"Ladder {n}: {len(source)} input rows, {len(target)} normalized rows, "
              f"{len(direct)} equations, {len(checked)} certified hints, graph depth {depth}.",
              flush=True)

    for n in range(1, 9):
        edges = cycle_chain(n)
        actual = graph_depth(edges)
        expected = 1 + (n-1).bit_length()
        assert actual == expected
        if n <= 4:
            root = encode(parity_cnf(edges))
            assert not bounded_refutes(root, expected-1)
            assert bounded_refutes(root, expected)
            bounded_refutes.cache_clear()
    print("The bridge-linked cycle chain has depths 1, 2, 3, 3, 4, 4, 4, 4.", flush=True)

    for n in (1, 2, 3):
        edges = cubic_chain(n)
        formula = parity_cnf(edges)
        assert all(len(row) == 3 for row in formula)
        assert contradiction(affine_rows(formula))
        height = (n-1).bit_length()
        depth = graph_depth(edges)
        assert 1+height <= depth <= 3+height
        print(f"Cubic chain {n}: {len(formula)} ternary clauses, graph depth {depth}.", flush=True)
