"""Synthesize the exact clause-preserving sign-flip subgroup of a 3-CNF.

Run with Python 3.12: py flip_normalization.py
The search examines all shifts of each local truth table (at most eight) and
combines them with elimination over F2. No SAT oracle is used by the reduction.
"""
from collections import defaultdict
from itertools import combinations, product
from random import Random


def scope_tables(clauses):
    groups = defaultdict(set)
    for clause in clauses:
        ordered = sorted(set(clause), key=abs)
        if len(ordered) > 3 or 0 in ordered:
            raise ValueError("Clauses must contain at most three nonzero literals")
        if any(-literal in ordered for literal in ordered):
            continue
        scope = tuple(abs(literal) - 1 for literal in ordered)
        forbidden = sum(1 << index for index, literal in enumerate(ordered) if literal < 0)
        groups[scope].add(forbidden)
    return groups


def parity(bits):
    return bits.bit_count() % 2


def local_equations(scope, forbidden):
    patterns = range(1 << len(scope))
    shifts = [shift for shift in patterns if {row ^ shift for row in forbidden} == forbidden]
    for dual in patterns:
        if dual and all(not parity(dual & shift) for shift in shifts):
            yield sum(1 << variable for i, variable in enumerate(scope) if dual & (1 << i))


def flip_basis(n, clauses):
    rows = {}
    for scope, forbidden in scope_tables(clauses).items():
        if any(variable >= n for variable in scope):
            raise ValueError("Clause refers to a variable beyond n")
        for equation in local_equations(scope, forbidden):
            while equation:
                pivot = equation.bit_length() - 1
                if pivot not in rows:
                    rows[pivot] = equation
                    break
                equation ^= rows[pivot]

    sorted_rows = sorted(rows.items())
    basis = {}
    for free in range(n):
        if free in rows:
            continue
        vector = 1 << free
        for pivot, equation in sorted_rows:
            if parity(vector & equation):
                vector ^= 1 << pivot
        basis[free] = vector
    return basis


def canonical(assignment, basis):
    for pivot, vector in basis.items():
        if assignment & (1 << pivot):
            assignment ^= vector
    return assignment


def eliminate(clauses, basis):
    fixed = {pivot + 1 for pivot in basis}
    return tuple(
        tuple(literal for literal in clause if abs(literal) not in fixed)
        for clause in clauses
        if all(-literal not in fixed for literal in clause)
    )


def literal_value(assignment, literal):
    return bool(assignment & (1 << (abs(literal) - 1))) == (literal > 0)


def evaluate(clauses, assignment):
    return all(any(literal_value(assignment, literal) for literal in clause) for clause in clauses)


def check_all_flips(n, clauses):
    basis = flip_basis(n, clauses)
    raw = {frozenset(clause) for clause in clauses}
    independent = {
        mask for mask in range(1 << n)
        if {frozenset(-l if mask & (1 << (abs(l) - 1)) else l for l in c) for c in raw} == raw
    }
    generated = {0}
    for vector in basis.values():
        generated |= {mask ^ vector for mask in generated}
    assert generated == independent

    reduced = eliminate(clauses, basis)
    pivot_bits = sum(1 << pivot for pivot in basis)
    representatives = set()
    for assignment in range(1 << n):
        representative = canonical(assignment, basis)
        assert not representative & pivot_bits
        assert evaluate(clauses, assignment) == evaluate(reduced, representative)
        for vector in basis.values():
            assert canonical(assignment ^ vector, basis) == representative
        representatives.add(representative)
    assert len(representatives) == 1 << (n - len(basis))
    return basis


def fresh_copy_cycles(clauses):
    copies = defaultdict(list)
    rewritten = []
    next_id = 0
    for clause in clauses:
        new_clause = []
        for literal in clause:
            next_id += 1
            copies[abs(literal)].append(next_id)
            new_clause.append(next_id if literal > 0 else -next_id)
        rewritten.append(tuple(new_clause))

    for chain in copies.values():
        while len(chain) < 3:
            next_id += 1
            chain.append(next_id)
        rewritten.extend(
            (-left, right) for left, right in zip(chain, chain[1:] + chain[:1], strict=True)
        )
    return next_id, tuple(rewritten)


def fresh_formula(rng, n, count):
    forms = tuple(
        tuple(var if sign else -var for var, sign in zip(scope, signs, strict=True))
        for scope in combinations(range(1, n + 1), 3)
        for signs in product((False, True), repeat=3)
    )
    return tuple(rng.sample(forms, count))


def main():
    scopes = tuple(
        tuple(-i if forbidden & (1 << (i - 1)) else i for i in (1, 2, 3))
        for forbidden in range(8)
    )
    for table in range(1 << len(scopes)):
        check_all_flips(3, tuple(c for i, c in enumerate(scopes) if table & (1 << i)))

    rng = Random(17000000)
    for _ in range(128):
        n = rng.randrange(3, 9)
        clauses = fresh_formula(rng, n, rng.randrange(1, min(24, 8 * (n - 2)) + 1))
        check_all_flips(n, clauses)
    print("Verified all 256 three-variable truth tables and 128 generated 3-CNFs.")

    chain = tuple(clause for i in range(1, 10) for clause in ((-i, i + 1), (i, -i - 1)))
    basis = check_all_flips(10, chain)
    assert len(basis) == 1 and next(iter(basis.values())).bit_count() == 10
    print("10-variable equality chain: one free flip, which changes all 10 variables.")

    for case in range(32):
        n = 3 + case % 2
        clauses = fresh_formula(rng, n, 1 + case % 3)
        m, transformed = fresh_copy_cycles(clauses)
        assert len({frozenset(map(abs, c)) for c in transformed}) == len(transformed)
        assert not flip_basis(m, transformed)
        assert any(evaluate(clauses, a) for a in range(1 << n)) == any(
            evaluate(transformed, a) for a in range(1 << m)
        )
    print("32 copy-cycle instances retained satisfiability and had no nonzero scope-preserving flip.")


if __name__ == "__main__":
    main()
