"""Replay certified overwrites, convergence, and the support-size obstruction."""

from itertools import combinations
from random import Random

from balanced_cut_rank import hypercube
from linear_residual_order import matrix_rank, pack_assignment


def clause_holds(clause, assignment):
    return any((assignment >> var) & 1 == sign for var, sign in clause)


def holds(clauses, assignment):
    return all(clause_holds(clause, assignment) for clause in clauses)


def overwrite(assignment, var, bit):
    return (assignment & ~(1 << var)) | (bit << var)


def local_check(premises, target, var, bit):
    variables = tuple(dict.fromkeys(v for clause in (target, *premises) for v, _ in clause))
    for case in range(1 << len(variables)):
        assignment = pack_assignment(case, variables)
        if (clause_holds(target, assignment) and holds(premises, assignment)
                and not clause_holds(target, overwrite(assignment, var, bit))):
            return False
    return True


def discover(formula, var, bit, cap):
    # Repeating a premise does not change its conjunction.
    candidates = [support for size in range(cap + 1) for support in combinations(formula, size)]
    return all(any(local_check(support, target, var, bit) for support in candidates)
               for target in formula)


def restrict(formula, var, bit):
    return tuple(tuple((v, p) for v, p in clause if v != var)
                 for clause in formula if (var, bit) not in clause)


def variables(formula):
    return {v for clause in formula for v, _ in clause}


def contract(formula, cap):
    log = []
    while True:
        before = variables(formula)
        choice = next(((v, bit) for v in sorted(before) for bit in (0, 1)
                       if discover(formula, v, bit, cap)), None)
        if choice is None:
            return formula, log
        formula = restrict(formula, *choice)
        assert variables(formula) <= before - {choice[0]}
        log.append(choice)


def signed_graph(edges, size):
    original = tuple(((u, 1), (v, 1), (size, bit)) for u, v in edges for bit in (0, 1))
    return original, original + tuple(((v, 0), (size, 1)) for v in range(size))


def truth_rank(formula, left, right):
    cols = [pack_assignment(bits, right) for bits in range(1 << len(right))]
    rows = []
    for bits in range(1 << len(left)):
        row = pack_assignment(bits, left)
        rows.append(sum(int(holds(formula, row | col)) << i for i, col in enumerate(cols)))
    return matrix_rank(rows)


def check_random():
    rng = Random(0x0A7)
    verified_fixes = 0
    checks = 0
    for _ in range(125):
        size = rng.randrange(1, 7)
        clauses = tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(size), rng.randrange(min(3, size) + 1)))
                        for _ in range(rng.randrange(10)))
        all_cases = range(1 << size)
        models = [a for a in all_cases if holds(clauses, a)]
        for v in variables(clauses):
            for bit in (0, 1):
                if discover(clauses, v, bit, 1):
                    assert all(holds(clauses, overwrite(a, v, bit)) for a in models)
                    verified_fixes += 1
                for a in all_cases:
                    assert holds(restrict(clauses, v, bit), a) == holds(clauses, overwrite(a, v, bit))
                    checks += 1
        residual, log = contract(clauses, 1)
        residual_models = [a for a in all_cases if holds(residual, a)]
        assert len(log) <= len(variables(clauses))
        assert bool(residual_models) == bool(models)
        for a in residual_models:
            for v, bit in reversed(log):
                a = overwrite(a, v, bit)
            assert holds(clauses, a)
    return verified_fixes, checks


def check_chain():
    for length in range(8):
        x = length + 1
        start = ((x, 1), (0, 1))
        finish = ((x, 0), (length, 1))
        core = (start,) + tuple(((i, 0), (i + 1, 1)) for i in range(length))
        whole = core + (finish,)
        assert local_check(core, finish, x, 1)
        for index, missing in enumerate(core):
            assert not local_check(tuple(clause for clause in whole if clause != missing), finish, x, 1)
            witness = (1 << index) - 1
            assert clause_holds(finish, witness) and not clause_holds(finish, overwrite(witness, x, 1))
            assert all(clause_holds(clause, witness) == (clause != missing) for clause in whole)


def check_signed_graph():
    size = 8
    original, signed = signed_graph(hypercube(3), size)
    signs = {literal for clause in signed for literal in clause}
    assert signs == {(v, b) for v in range(size + 1) for b in (0, 1)}
    assert all(not discover(signed, v, b, 0) for v, b in signs)
    assert discover(signed, size, 1, 1)
    binary = restrict(signed, size, 1)
    assert all(len(c) == 2 and all(v < size and bit == 1 for v, bit in c) for c in binary)
    assert contract(signed, 1)[0] == ()
    variables_all = range(size + 1)
    tested_cuts = 0
    for left_mask in range(1 << (size + 1)):
        left = [v for v in variables_all if left_mask >> v & 1]
        right = [v for v in variables_all if not left_mask >> v & 1]
        assert truth_rank(signed, left, right) >= truth_rank(original, left, right)
        tested_cuts += 1
    return tested_cuts


def verify():
    fixes, checks = check_random()
    check_chain()
    tested_cuts = check_signed_graph()
    equality = (((0, 0), (1, 1)), ((0, 1), (1, 0)))
    assert contract(equality, 2) == (equality, [])
    assert [a for a in range(4) if holds(equality, a)] == [0, 3]
    print(f"Verified {fixes} discovered overwrites and {checks} direct restriction evaluations.")
    print("Eight chain fixtures have exact support sizes 1 through 8.")
    print(f"The signed cube has both polarities on every variable, contracts to empty, and retains all {tested_cuts} original cut-rank lower bounds.")
    print("Equality is satisfiable and stalls with single-variable overwrites.")


if __name__ == "__main__":
    verify()
