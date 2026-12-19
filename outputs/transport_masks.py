"""Search for a fixed XOR transport between two 2-CNF branch residues.

Python 3.12. Keep block_representatives.py alongside this module.
The compiled clauses and the parity constraints are on the mask bits.
A set touching every ternary parity equation can be branched on explicitly.
"""
from itertools import combinations, product
from random import Random

from block_representatives import evaluates, satisfiable_2cnf


def compile_mask(n, source, target):
    result = set()
    for clause in target:
        scope = tuple(sorted({abs(lit) for lit in clause}))
        for values in product((False, True), repeat=len(scope)):
            assignment = dict(zip(scope, values, strict=True))
            units = tuple((var if value else -var,) for var, value in assignment.items())
            if satisfiable_2cnf(n, source + units):
                result.add(tuple(-lit if assignment[abs(lit)] else lit for lit in clause))
    return tuple(sorted(result))


def xor_two_cnf(variables, rhs):
    if not variables:
        return ((),) if rhs else ()
    if len(variables) == 1:
        var = variables[0]
        return ((var if rhs else -var,),)
    left, right = variables
    if rhs:
        return ((left, right), (-left, -right))
    return ((-left, right), (left, -right))


def model_2cnf(n, clauses):
    if not satisfiable_2cnf(n, clauses):
        return None
    fixed = []
    for variable in range(1, n + 1):
        negative = (-variable,)
        if satisfiable_2cnf(n, clauses + tuple(fixed) + (negative,)):
            fixed.append(negative)
        else:
            fixed.append((variable,))
    return tuple(lit > 0 for (lit,) in fixed)


def find_mask(n, source, target, parity):
    clauses = compile_mask(n, source, target)
    cover = set()
    for variables, _ in parity:
        if len(variables) == 3 and cover.isdisjoint(variables):
            cover.add(variables[0])
    chosen = tuple(sorted(cover))

    for values in product((False, True), repeat=len(chosen)):
        fixed = dict(zip(chosen, values, strict=True))
        extra = [(variable if value else -variable,) for variable, value in fixed.items()]
        for variables, rhs in parity:
            residual = []
            for variable in variables:
                if variable in fixed:
                    rhs ^= fixed[variable]
                else:
                    residual.append(variable)
            extra.extend(xor_two_cnf(tuple(residual), rhs))
        answer = model_2cnf(n, clauses + tuple(extra))
        if answer is not None:
            return answer
    return None


def valid_parity(mask, parity):
    return all(sum(mask[v - 1] for v in variables) % 2 == rhs for variables, rhs in parity)


def valid_transport(source, target, mask, universe):
    return all(
        not evaluates(source, row) or evaluates(target, tuple(a ^ b for a, b in zip(row, mask, strict=True)))
        for row in universe
    )


def two_bit_relation(table):
    return tuple(
        tuple(-i if row[i - 1] else i for i in (1, 2))
        for index, row in enumerate(product((False, True), repeat=2)) if not table & (1 << index)
    )


def check_all_binary_relations():
    universe = tuple(product((False, True), repeat=2))
    for a, b in product(range(16), repeat=2):
        source, target = two_bit_relation(a), two_bit_relation(b)
        compiled = compile_mask(2, source, target)
        for mask in universe:
            assert evaluates(compiled, mask) == valid_transport(source, target, mask, universe)
    print("All 256 ordered pairs of binary relations agreed on every one of the four masks.")


def check_coordinate_group():
    rng = Random(420)
    found = 0
    for _ in range(128):
        n = rng.randrange(2, 8)
        universe = tuple(product((False, True), repeat=n))

        def binary_formula():
            result = []
            for _ in range(rng.randrange(0, 9)):
                scope = rng.sample(range(1, n + 1), rng.randrange(1, 3))
                result.append(tuple(var if rng.randrange(2) else -var for var in scope))
            return tuple(result)

        source, target = binary_formula(), binary_formula()
        parity = tuple((tuple(rng.sample(range(1, n + 1), 2)), False) for _ in range(rng.randrange(0, n)))
        expected = next((m for m in universe
                         if valid_parity(m, parity) and valid_transport(source, target, m, universe)), None)
        answer = find_mask(n, source, target, parity)
        assert (answer is None) == (expected is None)
        if answer is not None:
            assert valid_parity(answer, parity) and valid_transport(source, target, answer, universe)
            found += 1
    print(f"128 coordinate-group searches agreed with enumeration, {found} with a mask.")


def check_representative_example():
    k = 6
    target = tuple((-i,) for i in range(1, k + 1))
    parity = tuple(((i, i + k), False) for i in range(1, k + 1))
    for beta in product((False, True), repeat=k):
        source = tuple((i if value else -i,) for i, value in enumerate(beta, start=1))
        answer = find_mask(2 * k, source, target, parity)
        assert answer == beta + beta
    print("64 disjoint unchanged-exterior cases can move to one representative.")


def reduction(n, original):
    equations = []
    target = []
    for index, (a, b, c) in enumerate(original):
        u, v, w = (n + 3 * index + delta for delta in (1, 2, 3))
        equations.append(((u, v, w), False))
        target.extend(((u, a), (-v, b), (-w, c)))
    total = n + 3 * len(original)
    return total, tuple((-v,) for v in range(1, total + 1)), tuple(target), tuple(equations)


def check_hardness_mapping():
    cube = tuple(
        tuple(-i if row[i - 1] else i for i in (1, 2, 3))
        for row in product((False, True), repeat=3)
    )
    contexts = [cube, cube[:-1]]
    rng = Random(160)
    for _ in range(24):
        contexts.append(tuple(rng.sample(cube, rng.randrange(1, len(cube) + 1))))

    found = 0
    for original in contexts:
        n, source, target, parity = reduction(3, original)
        expected = any(evaluates(original, row) for row in product((False, True), repeat=3))
        mask = find_mask(n, source, target, parity)
        assert (mask is not None) == expected
        if mask is not None:
            assert valid_parity(mask, parity) and evaluates(target, mask)
            found += 1
    print(f"26 hardness gadgets matched their original 3-CNFs ({found} SAT, {len(contexts) - found} UNSAT).")


def guarded_pair_ladder(n, original):
    """Adaptivity gadget with only independent paired flips."""
    guard = n + 1
    nodes = tuple(range(guard + 1, guard + len(original) + 3))
    counter = nodes[-1]
    source = [(guard,)] + [(-v,) for v in nodes]
    target = [(nodes[0],), (-nodes[-1],), (-nodes[-2], nodes[-1])]
    parity = [((guard,), False)] if original else []
    context = []
    for layer, clause in enumerate(original):
        for lit in clause:
            p, q = counter + 1, counter + 2
            counter += 2
            parity.append(((p, q), False))
            source.extend(((-p,), (-q, -lit), (q, lit)))
            target.extend(((-nodes[layer], p), (-q, nodes[layer + 1])))
            context.extend(((guard, -p, q), (guard, p, -q)))
    return counter, tuple(source), tuple(target), tuple(parity), tuple(context)


def check_adaptive_hardness_mapping():
    all_clauses = tuple(
        tuple(-i if row[i - 1] else i for i in (1, 2, 3))
        for row in product((False, True), repeat=3)
    )
    rng = Random(21)
    formulas = [(), all_clauses, all_clauses[:-1]]
    for _ in range(16):
        formulas.append(tuple(rng.sample(all_clauses, rng.randrange(1, len(all_clauses) + 1))))

    checked = 0
    for original in formulas:
        total, source, target, parity, context = guarded_pair_ladder(3, original)
        for row in product((False, True), repeat=3):
            units = tuple((i if bit else -i,) for i, bit in enumerate(row, start=1))
            chosen_source = source + units
            witness = model_2cnf(total, chosen_source)
            assert witness is not None and evaluates(context, witness)
            mask = find_mask(total, chosen_source, target, parity)
            assert (mask is not None) == (not evaluates(original, row))
            if mask is not None:
                moved = tuple(u ^ v for u, v in zip(witness, mask, strict=True))
                assert valid_parity(mask, parity)
                assert evaluates(context, moved) and evaluates(target, moved)
            checked += 1
    print(f"{checked} fixed source assignments checked in the adaptive coNP reduction.")

if __name__ == "__main__":
    check_all_binary_relations()
    check_coordinate_group()
    check_representative_example()
    check_hardness_mapping()

    check_adaptive_hardness_mapping()
