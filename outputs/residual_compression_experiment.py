"""Recheck the small switched CNFs by exact enumeration with unit propagation."""

from itertools import product
from math import factorial, prod


def restrict(clauses, literal):
    return tuple(
        tuple(value for value in clause if value != -literal)
        for clause in clauses
        if literal not in clause
    )


def count_models(clauses, variables):
    """Count all models on the declared variables, including unused ones."""
    while clauses:
        if () in clauses:
            return 0
        unit = next((clause[0] for clause in clauses if len(clause) == 1), None)
        if unit is None:
            break
        clauses = restrict(clauses, unit)
        variables = variables - {abs(unit)}
    if not clauses:
        return 1 << len(variables)
    variable = abs(min(clauses, key=len)[0])
    remaining = variables - {variable}
    return sum(count_models(restrict(clauses, value), remaining) for value in (variable, -variable))


class Formula:
    def __init__(self, clauses=()):
        self.clauses = list(clauses)
        self.last = max((abs(value) for clause in self.clauses for value in clause), default=0)

    def variable(self):
        self.last += 1
        return self.last

    def gate(self, left, right, *, conjunction):
        out = self.variable()
        if conjunction:
            self.clauses.extend(((-left, -right, out), (-out, left), (-out, right)))
        else:
            self.clauses.extend(((left, right, -out), (out, -left), (out, -right)))
        return out

    def comparator(self, bits, cutoff):
        if not bits:
            out = self.variable()
            self.clauses.append((out if cutoff > 0 else -out,))
            return out
        half = 1 << (len(bits) - 1)
        conjunction = cutoff <= half
        smaller = self.comparator(bits[:-1], cutoff if conjunction else cutoff - half)
        return self.gate(-bits[-1], smaller, conjunction=conjunction)


def assert_connected(clauses, variables):
    neighborhoods = {variable: set() for variable in variables}
    for clause in clauses:
        support = {abs(value) for value in clause}
        for variable in support:
            neighborhoods[variable].update(support)
    reached = set()
    pending = [next(iter(variables))]
    while pending:
        variable = pending.pop()
        if variable not in reached:
            reached.add(variable)
            pending.extend(neighborhoods[variable] - reached)
    assert reached == variables


def check_count_family(size):
    formula = Formula()
    hub = formula.variable()
    selectors = [formula.variable() for _ in range(size)]
    markers = [1 + (index + 1) * 2 * factorial(size) for index in range(size)]
    for selector, marker in zip(selectors, markers, strict=True):
        bits = [formula.variable() for _ in range(marker.bit_length())]
        accept = formula.comparator(bits, marker)
        formula.gate(hub, bits[-1], conjunction=True)
        formula.clauses.extend(((-selector, accept), (selector, -bits[-1])))

    live = set(range(1, formula.last + 1)) - set(selectors)
    assert max(map(len, formula.clauses)) == 3
    counts = {}
    for switches in product((False, True), repeat=size):
        clauses = tuple(formula.clauses)
        for selector, enabled in zip(selectors, switches, strict=True):
            clauses = restrict(clauses, selector if enabled else -selector)
        assert {abs(value) for clause in clauses for value in clause} == live
        assert_connected(clauses, live)
        count = count_models(clauses, live)
        expected = 2 * prod(
            marker if enabled else 1 << (marker.bit_length() - 1)
            for marker, enabled in zip(markers, switches, strict=True)
        )
        assert count == expected
        assert all(
            (count % marker == 0) == enabled
            for marker, enabled in zip(markers, switches, strict=True)
        )
        counts["".join("1" if bit else "0" for bit in switches)] = count
    assert len(set(counts.values())) == 1 << size
    print(f"n={size}, clauses={len(formula.clauses)}, connected residual counts={counts}")


def check_directed_pair(clauses):
    formula = Formula(clauses)
    old_variables = set(range(1, formula.last + 1))
    left, right = formula.variable(), formula.variable()
    passed = formula.gate(-left, right, conjunction=False)
    fixed_gate = formula.clauses[len(clauses) :]
    formula.clauses = fixed_gate
    for clause in clauses:
        helper = formula.variable()
        formula.clauses.extend(((passed, *clause[:1], helper), (-helper, *clause[1:])))

    live = set(range(1, formula.last + 1))
    common = tuple(formula.clauses)
    assert count_models((*common, (left,)), live) > 0
    assert count_models((*common, (right,)), live) > 0
    assert count_models((*common, (right,), (-left,)), live) > 0
    assert (count_models((*common, (left,), (-right,)), live) == 0) == (
        count_models(clauses, old_variables) == 0
    )


if __name__ == "__main__":
    for size in (1, 2, 3):
        check_count_family(size)
    examples = ((), ((),), ((1,),), ((1,), (-1,)), ((1, -2, 3), (-1, 2), (-3,)))
    for example in examples:
        check_directed_pair(example)
    print(f"Verified directed representative construction on {len(examples)} input CNFs.")
