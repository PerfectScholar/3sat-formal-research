"""Replay exact mixed projection, witness lifting, and the parity size gap."""

from itertools import product
from random import Random

from affine_gate_rows import affine_holds, echelon, extract, gate_row, signed_gate
from local_witness_repair import holds


def detach(formula, n):
    source = [frozenset(clause) for clause in formula]
    rows = []
    entailed = set()
    for a, b, c, odd in product(range(n), range(n), range(n), (0, 1)):
        pattern = [frozenset(clause) for clause in signed_gate(a, b, c, odd)]
        if all(any(supplied <= target for supplied in source) for target in pattern):
            rows.append(gate_row(n, a, b, c, odd))
            entailed.update(pattern)
    rest = tuple(clause for clause, literals in zip(formula, source, strict=True)
                 if not any(target <= literals for target in entailed))
    return rows, rest


def project(rows, hidden, n):
    remaining = list(rows)
    trail = []
    writes = 0
    for var in hidden:
        mask = 1 << var
        pivot = next((row for row in remaining if row & mask), None)
        trail.append((var, pivot))
        if pivot is not None:
            remaining = [row ^ pivot if row & mask else row for row in remaining]
            writes += len(remaining)
        assert all(not row & mask for row in remaining)
    basis, compact_writes = echelon(remaining, n)
    assert writes + compact_writes <= (n + 1) * len(rows)
    return [row for _, row in basis], trail, writes + compact_writes


def lift(assignment, trail, n):
    for var, pivot in reversed(trail):
        if pivot is not None and (pivot & (assignment | (1 << n))).bit_count() % 2:
            assignment ^= 1 << var
    return assignment


def audit(formula, n):
    rows, rest = detach(formula, n)
    assert rows == extract(formula, n)
    visible = {v for clause in rest for v, _ in clause}
    hidden = [v for v in range(n) if v not in visible]
    visible_mask = sum(1 << v for v in visible)
    compact, trail, _ = project(rows, hidden, n)
    assert len(compact) <= len(visible) + 1
    assert all(not row & (visible_mask ^ ((1 << n) - 1)) for row in compact)
    accepted = {a & visible_mask for a in range(1 << n) if holds(formula, a)}
    lifts = 0
    for a in range(1 << n):
        assert holds(formula, a) == (holds(rest, a) and affine_holds(rows, a, n))
        projected = holds(rest, a) and affine_holds(compact, a, n)
        assert projected == (a & visible_mask in accepted)
        if projected:
            b = lift(a, trail, n)
            assert b & visible_mask == a & visible_mask
            assert holds(formula, b)
            lifts += 1
    return len(hidden), len(compact), lifts


def chain_gates(visible):
    """Cumulative XOR with the last visible coordinate as the final output."""
    accumulator = 0
    for i in range(1, visible - 1):
        output = visible - 1 if i == visible - 2 else visible + i - 1
        yield accumulator, i, output, 0
        accumulator = output


def check_chains():
    assignments = 0
    for visible in range(3, 12):
        n = 2 * visible - 3
        rows = [gate_row(n, *g) for g in chain_gates(visible)]
        compact, trail, _ = project(rows, list(range(visible, n)), n)
        assert compact == [(1 << visible) - 1]
        for a in range(1 << visible):
            ok = affine_holds(compact, a, n)
            assert ok == (a.bit_count() % 2 == 0)
            if ok:
                b = lift(a, trail, n)
                assert b & ((1 << visible) - 1) == a
                assert affine_holds(rows, b, n)
            assignments += 1
    visible = 24
    n = 2 * visible - 3
    original = list(chain_gates(visible))
    compact, _, writes = project([gate_row(n, *g) for g in original], list(range(visible, n)), n)
    assert compact == [(1 << visible) - 1]
    return assignments, 4 * len(original), writes, 1 << (visible - 1)


def verify():
    rng = Random(0x902E)
    tested = 0
    lifted = 0
    for _ in range(120):
        n = rng.randrange(3, 9)
        gates = [(*rng.sample(range(n), 3), rng.randrange(2)) for _ in range(rng.randrange(7))]
        formula = tuple(tuple(reversed(c)) if rng.randrange(2) else c
                        for gate in gates for c in signed_gate(*gate))
        formula += tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(n), rng.randrange(4)))
                         for _ in range(rng.randrange(5)))
        _, _, lifts = audit(formula, n)
        tested += 1 << n
        lifted += lifts

    formula = tuple(c for g in chain_gates(5) for c in signed_gate(*g))
    formula += (((0, 1), (1, 1), (2, 0)), ((3, 1), (4, 1), (0, 0)))
    hidden, compact, _ = audit(formula, 7)
    assert (hidden, compact) == (2, 1)

    assignments, input_clauses, writes, target_clauses = check_chains()
    print(f"Verified {tested} total assignments, {lifted} reconstructed witnesses, "
          f"and {assignments} visible parity assignments.")
    print("Mixed 7-variable fixture: two auxiliaries eliminated, one affine row retained.")
    print(f"24 visible variables: {input_clauses} input clauses, {writes} row writes, "
          f"one projected row, {target_clauses} required clauses without auxiliaries.")


if __name__ == "__main__":
    verify()
