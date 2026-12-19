"""Construct and verify representative branches of logarithmic 3-CNF blocks.

Examples and finite checks: py block_representatives.py
The search uses 2-SAT for implication and constant-size collective covers.
"""
from itertools import combinations, product
from random import Random


def satisfiable_2cnf(n, clauses):
    literals = tuple(lit for v in range(1, n + 1) for lit in (-v, v))
    edges = {lit: set() for lit in literals}
    for clause in clauses:
        if not clause:
            return False
        if len(clause) == 1:
            left = right = clause[0]
        else:
            left, right = clause
        edges[-left].add(right)
        edges[-right].add(left)

    def reaches(src, dst):
        pending = [src]
        seen = {src}
        while pending:
            current = pending.pop()
            for nxt in edges[current] - seen:
                if nxt == dst:
                    return True
                seen.add(nxt)
                pending.append(nxt)
        return False

    return all(not (reaches(v, -v) and reaches(-v, v)) for v in range(1, n + 1))


def restrict(clauses, fixed):
    residual = []
    for clause in clauses:
        if any(abs(lit) in fixed and fixed[abs(lit)] == (lit > 0) for lit in clause):
            continue
        residual.append(tuple(lit for lit in clause if abs(lit) not in fixed))
    return tuple(residual)


def partition(clauses, block):
    selected = set(block)
    bodies = []
    easy_context = []
    other_context = []
    for clause in clauses:
        if any(abs(lit) in selected for lit in clause):
            bodies.append(clause)
        elif len(clause) <= 2:
            easy_context.append(clause)
        else:
            other_context.append(clause)
    residuals = tuple(
        tuple(easy_context) + restrict(bodies, dict(zip(block, values, strict=True)))
        for values in product((False, True), repeat=len(block))
    )
    return residuals, tuple(other_context)


def dominated_by(n, source, target):
    return all(
        not satisfiable_2cnf(n, source + tuple((-lit,) for lit in clause))
        for clause in target
    )


def maximal_representatives(n, residuals):
    live = tuple(i for i, f in enumerate(residuals) if satisfiable_2cnf(n, f))
    relation = {
        (i, j): dominated_by(n, residuals[i], residuals[j]) for i, j in product(live, repeat=2)
    }
    maxima = tuple(i for i in live if not any(relation[i, j] and not relation[j, i] for j in live))
    return tuple(i for i in maxima if not any(j < i and relation[i, j] for j in maxima))


def covered_by_union(n, residuals, keep):
    roots = tuple(residuals[j] for j in keep)
    for source in residuals:
        for fails in product(*roots):
            units = tuple((-lit,) for clause in fails for lit in clause)
            if satisfiable_2cnf(n, source + units):
                return False
    return True


def bounded_collective_representatives(n, residuals, bound):
    for size in range(bound + 1):
        for keep in combinations(range(len(residuals)), size):
            if covered_by_union(n, residuals, keep):
                return keep
    return None


def evaluates(clauses, assignment):
    return all(any(assignment[abs(lit) - 1] == (lit > 0) for lit in c) for c in clauses)


def main():
    # The four block cases impose y, -y, x, and -y in some order.
    # All three distinct cases are maximal, while two can cover all completions.
    example = ((1, 2, 3), (1, -2, 4), (-1, 2, -3), (-1, -2, -3))
    residuals, _ = partition(example, (1, 2))
    assert len(maximal_representatives(4, residuals)) == 3
    assert len(bounded_collective_representatives(4, residuals, 2)) == 2

    # In a matching, the exterior variables distinguish every block case.
    matching = tuple(clause for i in range(1, 4) for clause in ((-i, i + 3), (i, -i - 3)))
    residuals, _ = partition(matching, (1, 2, 3))
    assert len(maximal_representatives(6, residuals)) == 8
    assert bounded_collective_representatives(6, residuals, 2) is None

    rng = Random(17000000)
    checked = 0
    for _ in range(64):
        n = rng.randrange(3, 9)
        clauses = tuple(
            tuple(v if rng.randrange(2) else -v for v in rng.sample(range(1, n + 1), rng.randrange(1, 4)))
            for _ in range(rng.randrange(1, 13))
        )
        block = tuple(rng.sample(range(1, n + 1), rng.randrange(1, min(3, n) + 1)))
        residuals, outside = partition(clauses, block)
        maximal = maximal_representatives(n, residuals)
        collective = bounded_collective_representatives(n, residuals, 2)
        for assignment in product((False, True), repeat=n):
            exact = any(evaluates(f, assignment) for f in residuals)
            assert exact == any(evaluates(residuals[i], assignment) for i in maximal)
            if collective is not None:
                assert exact == any(evaluates(residuals[i], assignment) for i in collective)
            on_original = False
            for values in product((False, True), repeat=len(block)):
                extended = list(assignment)
                for var, value in zip(block, values, strict=True):
                    extended[var - 1] = value
                on_original |= evaluates(clauses, extended)
            assert on_original == (exact and evaluates(outside, assignment))
            checked += 1
    print(f"64 constructed inputs; {checked:,} assignments checked.")
    print("Three maximal cases can be replaced collectively by two.")
    print("Independent matched variables need all eight cases in the selected block.")


if __name__ == "__main__":
    main()
