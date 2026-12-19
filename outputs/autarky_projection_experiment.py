"""Replay the projection checker, buffered collapse, and guarded obstruction."""

from functools import partial
from itertools import product

from autarky_component_experiment import component_search, components
from autarky_conflict_experiment import all_marks, close, conflicts, fixtures
from autarky_probe_experiment import buffered, probe_normalize


def projection_check(formula, source, target, normalize=close):
    if normalize(formula, source - target):
        return False
    for row in formula:
        retained_heads = set(row) & target
        candidates = normalize(formula, source - retained_heads) & target
        if any((v, s) in candidates for v, _ in row for s in (0, 1)):
            return False
    return True


def projection_search(formula, check=projection_check):
    initial = probe_normalize(formula, all_marks(formula))
    expanded = set()
    charge = 0
    allowance = len(formula) + 1
    for part in components(formula, initial):
        pending, known = [part], {part}
        while pending:
            key = pending.pop()
            expanded.add(key)
            marks = probe_normalize(formula, key)
            separated = components(formula, marks)
            if len(separated) >= 2:
                children = separated
            elif not marks:
                children = ()
            elif not (live := conflicts(formula, marks)):
                return True, expanded, charge
            else:
                children = [probe_normalize(formula, marks - {(live[0], s)}) for s in (1, 0)]

            if len(children) == 2:
                left, right = children
                charge += allowance
                if check(formula, right, left):
                    children = [left]
                else:
                    charge += allowance
                    if check(formula, left, right):
                        children = [right]
            for child in children:
                if child not in known:
                    known.add(child)
                    pending.append(child)
    return False, expanded, charge


def guarded_buffered(n):
    h, j = n + 1, n + 2
    rows = list(buffered(n))
    for v in range(n):
        guard = n + 3 + v
        rows.extend(((guard, s), (h, 1), (j, 1)) for s in (0, 1))
        rows.append(((guard, 0), (v, 1), (h, 1)))
        rows.append(((guard, 0), (v, 0), (j, 1)))
    return tuple(rows)


def verify():
    checks = 0
    for formula in fixtures():
        universe = all_marks(formula)
        ordered = sorted(universe)
        subsets = [
            frozenset(mark for mark, used in zip(ordered, pattern) if used)
            for pattern in product((0, 1), repeat=len(ordered))
        ]
        witnesses = {marks for marks in subsets if marks and close(formula, marks) == marks}
        for source in subsets:
            contained = [marks for marks in witnesses if marks <= source]
            targets = {universe, source, frozenset(), universe - source}
            targets.update(source ^ {mark} for mark in universe)
            for target in targets:
                exact = all((marks & target) in witnesses for marks in contained)
                assert projection_check(formula, source, target) == exact
                checks += 1
        assert projection_search(formula)[0] == component_search(formula)[0]

    old_counts = []
    new_counts = []
    scheduled = []
    prepared_counts = []
    prepared_check = partial(projection_check, normalize=probe_normalize)
    for n in range(9):
        formula = buffered(n)
        answer, expanded, charge = projection_search(formula)
        assert not answer and len(expanded) == n + 2
        assert charge <= len(expanded) * 2 * (len(formula) + 1)
        old_counts.append(len(expanded))
        scheduled.append(charge)

        formula = guarded_buffered(n)
        assert len(formula) == 7 * n + 7
        answer, expanded, charge = projection_search(formula)
        assert not answer and len(expanded) >= 2 ** n
        assert charge <= len(expanded) * 2 * (len(formula) + 1)
        anchor = {(n, 1)}
        hubs_and_guards = {(v, s) for v in range(n + 1, 2 * n + 3) for s in (0, 1)}
        for choices in product((0, 1), repeat=n):
            key = frozenset(enumerate(choices)) | anchor | hubs_and_guards
            assert key in expanded
        new_counts.append(len(expanded))
        if n <= 6:
            decision, keys, _ = projection_search(formula, check=prepared_check)
            assert not decision and len(keys) == n + 2
            prepared_counts.append(len(keys))

    print(f"Checked exact relaxed-witness projection on {checks} source-target pairs.")
    print(f"Buffered expansions at n=0..8: {old_counts}; scheduled certificate closures: {scheduled}.")
    print(f"Guarded buffered expansions at n=0..8: {new_counts}; every designated prefix key was visited.")
    print(f"Experimental preparation inside the guard certificate at n=0..6: {prepared_counts} expansions.")


if __name__ == "__main__":
    verify()
