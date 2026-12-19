"""Replay bounded-rank contraction and the cost of materializing projections."""

from dataclasses import dataclass
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from affine_boundary_experiment import Basis, restrict, satisfied
from affine_hall_experiment import pad_equalities


@dataclass(frozen=True)
class Factor:
    scope: Basis
    accepted: frozenset

    def table_on(self, scope, signature):
        return restrict(signature, scope.restriction_to(self.scope)) in self.accepted


def row_from_coordinates(scope, coordinates):
    return reduce(xor, (row for bit, row in scope.pivots.items() if coordinates & (1 << bit)), 0)


def annihilator(scope, dual_rows):
    basis = Basis(dual_rows)
    return Basis(
        row_from_coordinates(scope, coordinates)
        for coordinates in scope.signatures()
        if all((row & coordinates).bit_count() % 2 == 0 for row in basis.pivots.values())
    )


def summarize(factor, scope):
    projection = factor.scope.restriction_to(scope)
    return Factor(scope, frozenset(restrict(sig, projection) for sig in factor.accepted))


def normalize(factor):
    periods = [
        delta for delta in factor.scope.signatures()
        if all(sig ^ delta in factor.accepted for sig in factor.accepted)
    ]
    return summarize(factor, annihilator(factor.scope, periods))


def encode_clause(clause):
    scope = Basis(row for row, _ in clause)
    accepted = frozenset(
        sig for sig in scope.signatures()
        if satisfied((clause,), lambda row: scope.evaluation(row, sig))
    )
    return normalize(Factor(scope, accepted))


def forced_equations(factor):
    center = min(factor.accepted)
    scope = annihilator(factor.scope, (sig ^ center for sig in factor.accepted))
    return [(row, factor.scope.evaluation(row, center)) for row in scope.pivots.values()]


def quotient_row(row, bit, equations):
    for pivot in sorted(equations, reverse=True):
        if row & (1 << pivot):
            other, value = equations[pivot]
            row ^= other
            bit ^= value
    return row, bit


def independent_equations(factors):
    basis = {}
    for factor in factors:
        for row, bit in forced_equations(factor):
            row, bit = quotient_row(row, bit, basis)
            if row:
                basis[row.bit_length() - 1] = (row, bit)
            elif bit:
                return None
    return basis


def substitute(factor, equations):
    rows = [
        (pivot, *quotient_row(row, 0, equations)) for pivot, row in factor.scope.pivots.items()
    ]
    scope = Basis(row for _, row, _ in rows)
    accepted = frozenset(
        sig for sig in scope.signatures()
        if sum((scope.evaluation(row, sig) ^ offset) << pivot for pivot, row, offset in rows)
        in factor.accepted
    )
    return normalize(Factor(scope, accepted))


def joint_scope(factors):
    return Basis(row for factor in factors for row in factor.scope.pivots.values())


def select_group(factors, cap):
    same = {}
    for index, factor in enumerate(factors):
        key = frozenset(row_from_coordinates(factor.scope, s) for s in factor.scope.signatures())
        same.setdefault(key, []).append(index)
    for group in same.values():
        if len(group) > 1:
            return group
    for left, right in combinations(range(len(factors)), 2):
        if len(factors[left].scope + factors[right].scope) <= cap:
            return [left, right]
    return None


def contract(factors, group):
    inside = [factors[i] for i in group]
    outside = [factor for i, factor in enumerate(factors) if i not in group]
    scope = joint_scope(inside)
    boundary = scope.intersection(joint_scope(outside))
    accepted = frozenset(
        sig for sig in scope.signatures()
        if all(factor.table_on(scope, sig) for factor in inside)
    )
    return outside + [normalize(summarize(Factor(scope, accepted), boundary))]


def reduce_factors(clauses, cap):
    factors = [encode_clause(clause) for clause in clauses]
    steps = []
    while True:
        if any(not factor.accepted for factor in factors):
            return False, factors, steps
        factors = [factor for factor in factors if len(factor.scope)]
        if not factors:
            return True, factors, steps
        rank = len(joint_scope(factors))
        potential = len(factors) + rank
        equations = independent_equations(factors)
        if equations is None:
            return False, factors, steps
        if equations:
            factors = [substitute(factor, equations) for factor in factors]
            assert len(joint_scope(factors)) <= rank - len(equations)
            steps.append(("quotient", len(equations)))
        else:
            group = select_group(factors, cap)
            if group is None:
                return None, factors, steps
            factors = contract(factors, group)
            steps.append(("contract", len(group)))
        assert len(factors) + len(joint_scope(factors)) < potential


def satisfiable(clauses, dimension):
    return any(
        satisfied(clauses, lambda row: (row & witness).bit_count() % 2)
        for witness in range(1 << dimension)
    )


def satisfiable_factors(factors, dimension):
    return any(
        all(sum(((row & x).bit_count() % 2) << i for i, row in f.scope.pivots.items())
            in f.accepted for f in factors)
        for x in range(1 << dimension)
    )


def small_checks(rng, count):
    solved = 0
    for _ in range(count):
        dimension = rng.randrange(2, 9)
        clauses = [
            tuple((rng.randrange(1 << dimension), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(1, 15))
        ]
        cap = rng.randrange(3, 6)
        result, factors, steps = reduce_factors(clauses, cap)
        assert all(len(f.scope) <= cap for f in factors)
        assert len(steps) <= dimension + len(clauses)
        expected = satisfiable(clauses, dimension)
        if result is None:
            assert satisfiable_factors(factors, dimension) == expected
        else:
            assert result == expected
            solved += 1
    print(f"bounded contraction checked={count}, closed={solved}")


def padding_checks(rng, count):
    for _ in range(count):
        n = rng.randrange(1, 5)
        clauses = [
            tuple((1 << rng.randrange(n), rng.randrange(2)) for _ in range(3))
            for _ in range(rng.randrange(1, 10))
        ]
        extended = pad_equalities(clauses, n)
        result, residual, _ = reduce_factors(extended, 3)
        expected = satisfiable(clauses, n)
        assert (satisfiable_factors(residual, 3 * n) if result is None else result) == expected
        # A separate direct contraction checks each padding group as a relation.
        factors = [encode_clause(clause) for clause in extended]
        for _ in range(n):
            group = list(range(len(clauses), len(clauses) + 6))
            factors = contract(factors, group)
            assert not len(factors[-1].scope) and factors[-1].accepted == {0}
            factors.pop()
        assert len(factors) == len(clauses)
    print(f"padding projections checked={count}")


def selector_encoding(n):
    selectors = [1 << (2 * n + i) for i in range(n)]
    clauses = []
    for i, selector in enumerate(selectors):
        clauses.extend((((selector, 0), (1 << (2 * i), 1)), ((selector, 0), (1 << (2 * i + 1), 1))))
    if n <= 3:
        clauses.append(tuple((s, 1) for s in selectors))
    else:
        chain = [1 << (3 * n + i) for i in range(n - 3)]
        clauses.append(((selectors[0], 1), (selectors[1], 1), (chain[0], 1)))
        for i in range(2, n - 2):
            clauses.append(((chain[i - 2], 0), (selectors[i], 1), (chain[i - 1], 1)))
        clauses.append(((chain[-1], 0), (selectors[-2], 1), (selectors[-1], 1)))
    return clauses


def projection_checks():
    for n in range(1, 6):
        clauses = selector_encoding(n)
        ambient = max(row.bit_length() for clause in clauses for row, _ in clause)
        for boundary in range(1 << (2 * n)):
            extendible = any(
                satisfied(clauses, lambda row: (row & (boundary | (hidden << (2 * n)))).bit_count() % 2)
                for hidden in range(1 << (ambient - 2 * n))
            )
            assert extendible == any((boundary >> (2 * i)) & 3 == 3 for i in range(n))
        print(f"pairs={n}, input clauses={len(clauses)}, projected affine CNF needs >= {(3**n + 2**n - 1)//2**n}")


def stopped_core_check():
    triples = [triple for triple in combinations(range(1, 8), 3) if reduce(xor, triple) == 0]
    rng = Random(717)
    stop_states = set()
    for shifts in ([0] * len(triples), *([rng.randrange(8) for _ in triples] for _ in range(40))):
        clauses = [
            tuple((1 << (var - 1), 1 ^ ((pattern >> index) & 1)) for index, var in enumerate(triple))
            for triple, shift in zip(triples, shifts)
            for pattern in range(8)
            if (pattern ^ shift).bit_count() >= 2
        ]
        decision, residual, steps = reduce_factors(clauses, 4)
        assert decision is None and len(residual) == len(triples) == 7
        assert all(len(f.scope) == 3 for f in residual)
        assert steps == [("contract", 4)] * len(triples)
        stop_states.add(satisfiable(clauses, 7))
    assert stop_states == {False, True}
    print("rank-4 cap leaves seven factors on both SAT and UNSAT inputs")


def main():
    rng = Random(780201)
    small_checks(rng, 500)
    padding_checks(rng, 60)
    projection_checks()
    stopped_core_check()


if __name__ == "__main__":
    main()
