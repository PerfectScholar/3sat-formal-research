"""Independent quotient representatives, their least residual, and replay checks."""

from collections import deque
from itertools import combinations, product
from random import Random


def reduce_row(row, basis):
    combination = 0
    for pivot in sorted(basis, reverse=True):
        if row & (1 << pivot):
            prior, origin = basis[pivot]
            row ^= prior
            combination ^= origin
    return row, combination


def row_basis(rows):
    basis = {}
    for index, row in enumerate(rows):
        remainder, origin = reduce_row(row, basis)
        if remainder:
            basis[remainder.bit_length() - 1] = (remainder, origin ^ (1 << index))
    return basis


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent_transversal(clauses):
    """Use shortest exchange paths; recover the residual in the last search."""
    literal_options = []
    by_clause = []
    for index, clause in enumerate(clauses):
        by_clause.append(list(range(len(literal_options), len(literal_options) + len(clause))))
        literal_options.extend((index, row, bit) for row, bit in clause)

    selected = set()
    while True:
        order = sorted(selected)
        represented = {literal_options[option][0] for option in order}
        missing = set(range(len(clauses))) - represented
        basis = row_basis(literal_options[option][1] for option in order)
        assert len(basis) == len(order) == len(represented)
        sources = [option for clause in sorted(missing) for option in by_clause[clause]]
        previous = dict.fromkeys(sources)
        queue = deque(sources)
        terminal = None
        while queue:
            option = queue.popleft()
            clause, row, _ = literal_options[option]
            if option in selected:
                # Exchanges into missing clauses were already considered as sources.
                neighbors = (other for other in by_clause[clause] if other != option)
            else:
                remainder, combination = reduce_row(row, basis)
                if remainder:
                    terminal = option
                    break
                neighbors = (order[index] for index in set_bits(combination))
            for neighbor in neighbors:
                if neighbor not in previous:
                    previous[neighbor] = option
                    queue.append(neighbor)

        if terminal is None:
            residual = missing | {literal_options[opt][0] for opt in previous}
            chosen = {literal_options[opt][0]: literal_options[opt][1:] for opt in order}
            return residual, chosen

        path = []
        while terminal is not None:
            path.append(terminal)
            terminal = previous[terminal]
        selected.symmetric_difference_update(path)


def find_certificate(clauses):
    residual, chosen = independent_transversal(clauses)
    retained = row_basis(row for index, (row, _) in chosen.items() if index in residual)
    assert set(range(len(clauses))) - residual <= chosen.keys()
    assert all(not reduce_row(row, retained)[0] for i in residual for row, _ in clauses[i])
    assert len(row_basis(row for row, _ in chosen.values())) == len(chosen)
    return residual, chosen


def clause_rank(clauses, indices):
    return len(row_basis(row for index in indices for row, _ in clauses[index]))


def exhaustive_residual(clauses):
    indexed = list(range(len(clauses)))
    greatest = -1
    least = set(indexed)
    for count in range(len(clauses) + 1):
        for indices in combinations(indexed, count):
            deficiency = count - clause_rank(clauses, indices)
            if deficiency > greatest:
                greatest = deficiency
                least = set(indices)
            elif deficiency == greatest:
                least.intersection_update(indices)
    return least, greatest


def sat(clauses, dimension):
    return any(
        all(any((row & witness).bit_count() % 2 == bit for row, bit in clause) for clause in clauses)
        for witness in range(1 << dimension)
    )


def random_checks(rng, trials):
    nontrivial = 0
    for _ in range(trials):
        dimension = rng.randrange(1, 8)
        clauses = [
            [(rng.randrange(1 << dimension), rng.randrange(2)) for _ in range(rng.randrange(4))]
            for _ in range(rng.randrange(0, 10))
        ]
        residual, chosen = find_certificate(clauses)
        exact, deficiency = exhaustive_residual(clauses)
        assert exact == residual
        assert len(chosen) == len(clauses) - deficiency
        assert sat(clauses, dimension) == sat([clauses[i] for i in residual], dimension)
        nontrivial += 0 < len(residual) < len(clauses)
    assert nontrivial
    return nontrivial


def high_width_examples():
    for vertices in (3, 8, 20):
        clauses = []
        for edge, (u, v) in enumerate(combinations(range(vertices), 2)):
            clauses.append(((1 << u, 0), (1 << v, 1), (1 << (vertices + edge), edge % 2)))
        residual, chosen = find_certificate(clauses)
        assert not residual
        assert len(chosen) == len(clauses)
        print(f"complete graph vertices={vertices}, clauses={len(clauses)}, retained={len(residual)}")


def pad_equalities(clauses, variables):
    padded = list(clauses)
    for x in range(variables):
        y, z = variables + 2 * x, variables + 2 * x + 1
        for forbidden in product((0, 1), repeat=3):
            if forbidden not in ((0, 0, 0), (1, 1, 1)):
                padded.append(tuple((1 << v, 1 - bit) for v, bit in zip((x, y, z), forbidden)))
    return padded


def padding_checks(rng, trials):
    for _ in range(trials):
        variables = rng.randrange(1, 5)
        clauses = [
            tuple((1 << rng.randrange(variables), rng.randrange(2)) for _ in range(rng.randrange(1, 4)))
            for _ in range(rng.randrange(1, 10))
        ]
        padded = pad_equalities(clauses, variables)
        residual, _ = find_certificate(padded)
        assert residual == set(range(len(padded)))
        assert sat(clauses, variables) == sat(padded, 3 * variables)


def repeated_scope_checks():
    # Every tuple names the single assignment that falsifies its clause.
    for dimension in (1, 2):
        capacity = 1 << dimension
        for size in range(capacity + 1):
            universal = True
            for forbidden in product(range(capacity), repeat=size):
                clauses = [
                    tuple((1 << bit, 1 - ((point >> bit) & 1)) for bit in range(dimension))
                    for point in forbidden
                ]
                universal &= sat(clauses, dimension)
            assert universal == (size < capacity)
    triple = [((1, 1), (2, 1)), ((1, 1), (2, 0)), ((1, 0), (2, 1))]
    assert find_certificate(triple)[0] == {0, 1, 2}
    assert sat(triple, 2)


def main():
    rng = Random(417926)
    small, padded = 700, 80
    nontrivial = random_checks(rng, small)
    print(f"exhaustive comparisons={small}, nonempty proper residuals={nontrivial}")
    high_width_examples()
    padding_checks(rng, padded)
    print(f"equality-padded cases={padded}, every clause retained")
    repeated_scope_checks()
    print("common-scope polarity thresholds checked exhaustively at ranks 1 and 2")


if __name__ == "__main__":
    main()
