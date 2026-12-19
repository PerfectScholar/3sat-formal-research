"""Replay closure reuse, one-shot and joint repairs, and scoped counterexamples."""

from itertools import product
from random import Random

from local_witness_repair import holds, overwrite, restrict


def opposite(literal):
    var, bit = literal
    return var, 1 - bit


def compile_rules(formula):
    return tuple((frozenset(opposite(lit) for lit in clause if lit != head), head)
                 for clause in formula for head in clause)


def close(program, seed):
    known = frozenset(seed)
    missing = {head for _, head in program} - known
    visits = 0
    for _ in range(len(missing)):
        following = known | {head for body, head in program if body <= known}
        visits += len(program)
        if following == known:
            break
        known = following
    return known, visits


def conflict(known):
    return any(opposite(lit) in known for lit in known)


def query(program, known, clause):
    seed = known | {opposite(lit) for lit in clause}
    if conflict(seed):
        return True, 0
    final, visits = close(program, seed)
    return conflict(final), visits


def audit(formula, plan, warm=True):
    if () in formula:
        return True, 0
    program = compile_rules(formula)
    residual = formula
    for var, bit in plan:
        residual = restrict(residual, var, bit)
    visits = 0
    for literal in plan:
        seed = frozenset((opposite(literal),))
        if warm:
            seed, extra_visits = close(program, seed)
            visits += extra_visits
        for clause in residual:
            passed, extra_visits = query(program, seed, clause)
            visits += extra_visits
            if not passed:
                return False, visits
    return True, visits


def check_random():
    rng = Random(0xC105E)
    reused = 0
    accepted = 0
    for _ in range(180):
        size = rng.randrange(1, 7)
        atoms = tuple(product(range(size), (0, 1)))
        formula = tuple(
            tuple(rng.sample(atoms, rng.randrange(min(3, len(atoms)) + 1)))
            for _ in range(rng.randrange(9))
        )
        program = compile_rules(formula)
        heads = {head for _, head in program}
        for _ in range(5):
            seed = frozenset(rng.sample(atoms, rng.randrange(len(atoms) + 1)))
            extra = frozenset(rng.sample(atoms, rng.randrange(len(atoms) + 1)))
            base, _ = close(program, seed)
            assert close(program, base | extra)[0] == close(program, seed | extra)[0]
            saved = (heads - (seed | extra)) & base
            assert len(heads - (seed | extra)) == len(heads - (base | extra)) + len(saved)
            reused += 1
        for _ in range(4):
            plan = tuple((v, rng.randrange(2)) for v in rng.sample(range(size), rng.randrange(size + 1)))
            passed, _ = audit(formula, plan)
            assert passed == audit(formula, plan, warm=False)[0]
            if passed:
                accepted += 1
                for assignment in range(1 << size):
                    if holds(formula, assignment):
                        updated = assignment
                        for v, b in reversed(plan):
                            updated = overwrite(updated, v, b)
                        assert holds(formula, updated)
    return reused, accepted


def chain(links):
    return (((0, 1), (1, 1)), ((0, 0), (links + 1, 1))) + tuple(
        ((i, 0), (i + 1, 1)) for i in range(1, links + 1)
    )


def check_chain():
    for links in (0, 1, 2, 4, 8, 16, 64, 128):
        formula = chain(links)
        program = compile_rules(formula)
        seed = frozenset(((0, 0),))
        base, base_visits = close(program, seed)
        residual = restrict(formula, 0, 1)
        assert all(query(program, base, clause) == (True, 0) for clause in residual)
        passed, warm = audit(formula, ((0, 1),))
        cold_passed, cold = audit(formula, ((0, 1),), warm=False)
        assert passed and cold_passed and warm == base_visits <= (2 * (links + 2)) ** 2
        assert all((v, 1) in base for v in range(1, links + 2))
    return warm, cold


def check_hidden():
    formula = (((0, 0), (1, 1)),) + tuple(((1, 1), (2, x), (3, y)) for x, y in product((0, 1), repeat=2))
    models = [a for a in range(16) if holds(formula, a)]
    assert {a & 1 for a in models} == {0, 1}
    assert all(holds(formula, overwrite(a, 0, 1)) for a in models)
    assert not audit(formula, ((0, 1),))[0]


def check_consensus():
    tested = 0
    for size in range(2, 7):
        formula = tuple(clause for i in range(1, size)
                        for clause in (((0, 0), (i, 1)), ((0, 1), (i, 0))))
        for choice in product((None, 0, 1), repeat=size):
            plan = tuple((i, bit) for i, bit in enumerate(choice) if bit is not None)
            if not plan:
                continue
            passed, _ = audit(formula, plan)
            if len(plan) < size:
                assert not passed
            else:
                assert passed == (len(set(choice)) == 1)
            tested += 1
    return tested


def verify():
    reused, accepted = check_random()
    warm, cold = check_chain()
    check_hidden()
    plans = check_consensus()
    print(f"Verified {reused} closure reuses and {accepted} accepted repairs against full model checks.")
    print(f"128-link chain: {warm} rule visits with reuse, {cold} from cold queries.")
    print(f"Verified {plans} nonempty consensus overwrite plans and one safe overwrite missed by propagation.")


if __name__ == "__main__":
    verify()
