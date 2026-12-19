"""Replay the outcome signatures and additive component budget."""

from functools import cache
from itertools import product

from autarky_activation_experiment import saturate
from autarky_component_experiment import component_search, components
from autarky_conflict_experiment import all_marks, conflicts, fixtures
from autarky_memo_experiment import worklist
from autarky_probe_experiment import buffered, probe_normalize


@cache
def prepared(formula, marks):
    return probe_normalize(formula, marks)


@cache
def signature(formula, marks, name):
    return frozenset(prepared(formula, marks - {(name, sign)}) for sign in (0, 1))


def rank(formula, marks):
    return len({signature(formula, marks, v) for v in conflicts(formula, marks)})


def potential(formula, marks):
    return max(1, 2 * len(marks) - 1) * 2 ** rank(formula, marks)


def equality_star(leaves):
    return tuple(
        clause
        for leaf in range(1, leaves + 1)
        for clause in (((0, 1), (leaf, 0)), ((0, 0), (leaf, 1)))
    )


def check_budget(formula, marks):
    ready = prepared(formula, marks)
    pieces = components(formula, ready)
    polarity_branch = False
    if len(pieces) >= 2:
        children = pieces
    elif active := conflicts(formula, ready):
        children = [prepared(formula, ready - {(active[0], s)}) for s in (1, 0)]
        assert all(rank(formula, child) < rank(formula, marks) for child in children)
        polarity_branch = True
    else:
        children = ()
    assert 1 + sum(potential(formula, child) for child in children) <= potential(formula, marks)
    return polarity_branch


def verify():
    state_count, deletions, branches = 0, 0, 0
    for formula in fixtures():
        rails = sorted(all_marks(formula))
        for bits in product((0, 1), repeat=len(rails)):
            marks = frozenset(mark for mark, selected in zip(rails, bits) if selected)
            before = rank(formula, marks)
            for mark in marks:
                restricted = marks - {mark}
                assert rank(formula, restricted) <= before
                for v in conflicts(formula, restricted):
                    image = frozenset(
                        prepared(formula, restricted & outcome)
                        for outcome in signature(formula, marks, v)
                    )
                    assert image == signature(formula, restricted, v)
                deletions += 1
            branches += check_budget(formula, marks)
            state_count += 1

    star_counts = []
    for n in (1, 3, 7, 15, 31):
        formula = equality_star(n)
        ready = prepared(formula, all_marks(formula))
        assert components(formula, ready) == [ready]
        assert len(conflicts(formula, ready)) == n + 1 and rank(formula, ready) == 1
        answer, keys = component_search(formula)
        assert answer and keys <= 8 * n + 6
        branches += check_budget(formula, ready)
        state_count += 1
        star_counts.append(keys)

    buffered_ranks = []
    independent_ranks = []
    for n in range(7):
        formula = buffered(n)
        ready = prepared(formula, all_marks(formula))
        answer, keys = component_search(formula)
        assert not answer and 2 ** n <= keys <= potential(formula, ready)
        buffered_ranks.append(rank(formula, ready))
        _, states = worklist(formula, normalize=prepared)
        assert keys == len(states)
        branches += sum(check_budget(formula, state) for state in states)
        state_count += len(states)

        formula = saturate(tuple(((v, 1), (v, 0)) for v in range(n)))
        ready = prepared(formula, all_marks(formula))
        independent_ranks.append(rank(formula, ready))
        assert independent_ranks[-1] >= n

    print(f"Checked {state_count} local budgets, {deletions} restriction steps and {branches} polarity branches.")
    print(f"Equality stars with 2, 4, 8, 16, 32 variables had one signature and expanded {star_counts} keys.")
    print(f"Buffered signature counts at n=0..6: {buffered_ranks}.")
    print(f"Directly saturated independent inputs at n=0..6: {independent_ranks}.")


if __name__ == "__main__":
    verify()
