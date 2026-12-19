"""Replay signed XOR extraction, shared affine profiles, and exact barriers."""

from itertools import combinations, product
from random import Random

from local_witness_repair import holds
from signed_propagation_substitution import restore, rewrite, xor_rows


def signed_gate(left, right, output, odd):
    return tuple(tuple((v, bit ^ (odd if i == 2 else 0))
                       for i, (v, bit) in enumerate(clause))
                 for clause in xor_rows(left, right, output))


def gate_row(n, left, right, output, odd):
    return (1 << left) ^ (1 << right) ^ (1 << output) ^ (odd << n)


def extract(formula, n):
    source = tuple(frozenset(c) for c in formula)
    return [gate_row(n, left, right, output, odd)
            for left, right, output in product(range(n), repeat=3)
            for odd in (0, 1)
            if all(any(supplied <= frozenset(target) for supplied in source)
                   for target in signed_gate(left, right, output, odd))]


def echelon(rows, n):
    live = list(rows)
    basis = []
    writes = 0
    for coordinate in (n, *range(n)):
        mask = 1 << coordinate
        pivot = next((row for row in live if row & mask), None)
        if pivot is not None:
            basis.append((mask, pivot))
            live = [row ^ pivot if row & mask else row for row in live]
            writes += len(live)
    assert all(row == 0 for row in live)
    assert writes <= (n + 1) * len(rows)
    return basis, writes


def reduce_row(basis, row):
    for mask, pivot in basis:
        if row & mask:
            row ^= pivot
    return row


def profiles(basis, n):
    return tuple(reduce_row(basis, 1 << i) for i in range(n + 1))


def affine_holds(rows, assignment, n):
    extended = assignment | (1 << n)
    return all((extended & row).bit_count() % 2 == 0 for row in rows)


def mapping(signature, representative):
    constant = signature[-1]
    known = signature[representative]
    result = {}
    for v, form in enumerate(signature[:-1]):
        if form == known:
            result[v] = (representative, 0)
        elif form == known ^ constant:
            result[v] = (representative, 1)
    return result


def check_random():
    rng = Random(0xAFF3)
    matrices = 0
    tested_pairs = 0
    mixed_roundtrips = 0
    for _ in range(120):
        n = rng.randrange(3, 8)
        gates = [(*rng.sample(range(n), 3), rng.randrange(2)) for _ in range(rng.randrange(7))]
        formula = tuple(clause for g in gates for clause in signed_gate(*g))
        formula += tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(n), rng.randrange(1, 4)))
                         for _ in range(rng.randrange(5)))
        rows = extract(formula, n)
        assert {gate_row(n, *g) for g in gates} <= set(rows)
        basis, _ = echelon(rows, n)
        signature = profiles(basis, n)
        affine_models = [a for a in range(1 << n) if affine_holds(rows, a, n)]
        cnf_models = [a for a in range(1 << n) if holds(formula, a)]
        assert set(cnf_models) <= set(affine_models)
        assert (signature[-1] == 0) == (not affine_models)
        matrices += 1
        if not affine_models:
            continue
        for left, right in combinations(range(n), 2):
            for odd in (0, 1):
                query = signature[left] == signature[right] ^ (signature[-1] if odd else 0)
                target = (1 << left) ^ (1 << right) ^ (odd << n)
                assert query == (reduce_row(basis, target) == 0)
                assert query == all(((a >> left) ^ (a >> right)) & 1 == odd for a in affine_models)
                tested_pairs += 1
        replacement = mapping(signature, rng.randrange(n))
        residual = rewrite(formula, replacement)
        assert all(restore(a, replacement) == a for a in cnf_models)
        for a in range(1 << n):
            assert holds(residual, a) == holds(formula, restore(a, replacement))
            mixed_roundtrips += 1
    return matrices, tested_pairs, mixed_roundtrips


def check_fixtures():
    gates = ((0, 1, 2, 0), (1, 3, 4, 0), (2, 3, 5, 0), (4, 5, 6, 1))
    formula = tuple(c for g in gates for c in signed_gate(*g)) + (((6, 1), (1, 1), (3, 0)),)
    targets = [gate_row(7, *g) for g in gates]
    desired = (1 << 6) ^ 1 ^ (1 << 7)
    witnesses = []
    for mask in range(16):
        combined = 0
        for index, row in enumerate(targets):
            if mask >> index & 1:
                combined ^= row
        if combined == desired:
            witnesses.append(mask)
    assert witnesses == [15]
    rows = extract(formula, 7)
    assert set(rows) == set(targets)
    basis, writes = echelon(rows, 7)
    signature = profiles(basis, 7)
    replacement = mapping(signature, 0)
    assert replacement[6] == (0, 1)
    assert sum(affine_holds(rows, a, 7) for a in range(128)) == 8
    assert sum(holds(formula, a) for a in range(128)) == 7

    patterns = [6, 1, 1, 4, 2, 5, 3, 4, 4, 2, 7, 2, 4, 4, 0, 0, 0, 0, 2, 7, 5, 2, 3, 4, 3, 7, 2, 4,
                4, 2, 6, 2, 3, 2, 0, 3, 2, 0, 3, 7, 2, 6, 4, 1, 2, 7, 0, 6, 5, 1, 2, 5, 7, 3, 5, 0]
    blind = tuple(tuple((v, 1 ^ (mask >> i & 1)) for i, v in enumerate(triple))
                  for triple, mask in zip(combinations(range(8), 3), patterns, strict=True))
    assert len(blind) == 56 and not any(holds(blind, a) for a in range(256))
    assert extract(blind, 8) == []
    return len(rows), len(basis), writes


def verify():
    systems, pairs, evaluations = check_random()
    redundant, rank, writes = check_fixtures()
    print(f"Verified {systems} affine systems, {pairs} exact pair queries, and {evaluations} mixed truth evaluations.")
    print(f"Four XOR rows hidden in mixed CNF: {redundant} extracted rows, rank {rank}, and {writes} row writes.")
    print("An 8-variable, 56-clause unsatisfiable 3-CNF yields zero extracted XOR rows.")


if __name__ == "__main__":
    verify()
