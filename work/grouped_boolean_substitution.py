"""Check signed grouping, direct coefficient queries, and rank-based identity testing."""

from random import Random

from ternary_monitor_calculus import ONE, ZERO, normalize, substitute, variable


def groups_of(poly, mapping):
    groups = set()
    for power_product in poly:
        positive = negative = 0
        for index in power_product:
            factor = mapping[index]
            if factor == ZERO:
                break
            if factor != ONE:
                (term,) = factor - ONE
                (label,) = term
                if ONE <= factor:
                    negative |= 1 << label
                else:
                    positive |= 1 << label
        else:
            if not positive & negative:
                groups.symmetric_difference_update(((positive, negative),))
    return groups


def expand_groups(groups):
    monomials = set()
    for positive, negative in groups:
        optional = negative
        while True:
            term = positive | optional
            monomials.symmetric_difference_update(
                (tuple(i for i in range(term.bit_length()) if term >> i & 1),)
            )
            if optional == 0:
                break
            optional = (optional - 1) & negative
    return frozenset(monomials)


def coefficient(groups, support):
    return sum(positive & ~support == 0 and support & ~(positive | negative) == 0
               for positive, negative in groups) % 2


def value(groups, assignment):
    return sum(positive & ~assignment == 0 and negative & assignment == 0
               for positive, negative in groups) % 2


def witness_by_span(groups, width):
    """Return an actual assignment of odd value, preserving basis rows with witnesses."""
    rows = sorted(groups)
    if not rows:
        return None, 0, 0
    all_rows = (1 << len(rows)) - 1
    states = [(all_rows, 0)]
    candidates = max_rank = 0
    for v in range(width):
        bit = 1 << v
        on = sum(1 << j for j, (_, neg) in enumerate(rows) if not neg & bit)
        off = sum(1 << j for j, (pos, _) in enumerate(rows) if not pos & bit)
        masks = ((0, off), (bit, on))
        pivots = {}
        retained = []
        for state, assignment in states:
            for choice, mask in masks:
                candidates += 1
                next_state = state & mask
                reduced = next_state
                while reduced:
                    pivot = reduced.bit_length() - 1
                    if pivot not in pivots:
                        pivots[pivot] = reduced
                        retained.append((next_state, assignment | choice))
                        break
                    reduced ^= pivots[pivot]
        states = retained
        max_rank = max(max_rank, len(states))
    assert max_rank <= len(rows)
    assert candidates <= 2 * len(rows) * width
    for state, assignment in states:
        if state.bit_count() & 1:
            assert value(groups, assignment)
            return assignment, candidates, max_rank
    return None, candidates, max_rank


def sample_factor(rng, width):
    choice = rng.randrange(2 + 2 * width)
    if choice == 0:
        return ZERO
    if choice == 1:
        return ONE
    return variable((choice - 2) // 2) ^ (ONE if choice % 2 else ZERO)


def check_small():
    rng = Random(29573)
    discarded = coefficient_checks = total_candidates = 0
    for _ in range(420):
        width = rng.randint(1, 6)
        mapped = [sample_factor(rng, width) for _ in range(rng.randint(1, 15))]
        poly = frozenset(tuple(sorted(rng.randrange(len(mapped)) for _ in range(rng.randrange(7))))
                         for _ in range(rng.randrange(20)))
        groups = groups_of(poly, mapped)
        discarded += len(poly) - len(groups)
        grouped = expand_groups(groups)
        assert grouped == normalize(substitute(poly, mapped))
        assert len(grouped) <= sum(1 << neg.bit_count() for _, neg in groups)
        for mask in range(1 << width):
            term = tuple(i for i in range(width) if mask >> i & 1)
            assert coefficient(groups, mask) == (term in grouped)
            coefficient_checks += 1
        assignment, candidates, _ = witness_by_span(groups, width)
        assert (assignment is not None) == bool(grouped)
        if assignment is not None:
            assert value(groups, assignment)
        total_candidates += candidates
    print(f"420 grouped substitutions, {coefficient_checks} direct coefficient checks, "
          f"{discarded} raw terms dropped before expansion.")
    print(f"Rank-based witness testing considered {total_candidates} state candidates.")


def check_large():
    n = 48
    negative = [variable(i) ^ ONE for i in range(n)]
    all_aux = tuple(range(n))
    equivalent_terms = frozenset((all_aux, (0,) + all_aux))
    canceled = groups_of(equivalent_terms, negative)
    assert not canceled and not expand_groups(canceled)
    print(f"Two equivalent products cancel before expanding up to {2 ** (n + 1):,} terms.")

    # The two half-cubes for the last variable partition the first cube.
    # No two signed patterns agree, but their XOR is the zero function.
    negative_bits = (1 << (n - 1)) - 1
    switch = 1 << (n - 1)
    distinct = {(0, negative_bits), (switch, negative_bits), (0, negative_bits | switch)}
    witness, steps, rank = witness_by_span(distinct, n)
    assert witness is None
    print(f"Nonduplicate 48-variable identity checked with {steps} state candidates and rank at most {rank}.")


def check_disjoint_clauses():
    for n in range(1, 9):
        size = 1 << n
        pivots = {}
        for first in range(size):
            row = sum(1 << second for second in range(size) if (first | second) == size - 1)
            while row:
                pivot = row.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = row
                    break
                row ^= pivots[pivot]
        assert len(pivots) == size
    print("Disjoint two-literal clauses gave truth-matrix ranks 2 through 256, doubling per clause.")


if __name__ == "__main__":
    check_small()
    check_large()
    check_disjoint_clauses()
