"""Replay charged consistency-aware projection and a private-backup obstruction."""

from itertools import product

from autarky_component_experiment import component_search
from autarky_conflict_experiment import all_marks, close, conflicts, fixtures
from autarky_probe_experiment import buffered, prepare
from autarky_projection_experiment import guarded_buffered, projection_check, projection_search


def private_backed_buffered(n):
    h, j = n + 1, n + 2
    rows = list(buffered(n))
    for pivot in range(n):
        guard, positive_backup, negative_backup = (n + 3 + 3 * pivot + offset for offset in range(3))
        for name in (guard, positive_backup, negative_backup):
            rows.extend(((name, s), (h, 1), (j, 1)) for s in (0, 1))
        rows.append(((guard, 0), (pivot, 1), (positive_backup, 1)))
        rows.append(((guard, 0), (pivot, 0), (negative_backup, 1)))
    return tuple(rows)


def prepared_budget(formula, marks):
    return (len(marks) + 1) * (2 + 2 * len(conflicts(formula, marks)))


def checked_projection(formula, source, target):
    spent = 0

    def normalizer(f, allowed):
        nonlocal spent
        result, closures = prepare(f, allowed)
        spent += closures
        return result

    accepted = projection_check(formula, source, target, normalize=normalizer)
    assert spent <= (len(formula) + 1) * prepared_budget(formula, source)
    return accepted, spent


def measured_search(formula):
    closures = 0

    def checker(f, source, target):
        nonlocal closures
        accepted, spent = checked_projection(f, source, target)
        closures += spent
        return accepted

    answer, keys, _ = projection_search(formula, check=checker)
    assert closures <= len(keys) * 2 * (len(formula) + 1) * prepared_budget(formula, all_marks(formula))
    return answer, keys, closures


def verify():
    comparisons = 0
    for formula in fixtures():
        universe = all_marks(formula)
        order = sorted(universe)
        subsets = [
            frozenset(mark for mark, used in zip(order, bits) if used)
            for bits in product((0, 1), repeat=len(order))
        ]
        witnesses = {
            marks for marks in subsets
            if marks and not conflicts(formula, marks) and close(formula, marks) == marks
        }
        for source in subsets:
            contained = [w for w in witnesses if w <= source]
            targets = {universe, source, frozenset(), universe - source}
            targets.update(source ^ {mark} for mark in universe)
            for target in targets:
                accepted, _ = checked_projection(formula, source, target)
                assert accepted or not projection_check(formula, source, target)
                assert not accepted or all(w & target in witnesses for w in contained)
                comparisons += 1
        assert measured_search(formula)[0] == component_search(formula)[0]

    guarded_counts, guarded_costs, private_counts, private_costs = [], [], [], []
    for n in range(7):
        formula = guarded_buffered(n)
        answer, keys, closures = measured_search(formula)
        assert not answer and len(keys) == n + 2
        guarded_counts.append(len(keys))
        guarded_costs.append(closures)

        formula = private_backed_buffered(n)
        assert len(formula) == 11 * n + 7
        answer, keys, closures = measured_search(formula)
        assert not answer
        all_hub_and_extra_marks = {(v, s) for v in range(n + 1, 4 * n + 3) for s in (0, 1)}
        for choices in product((0, 1), repeat=n):
            key = frozenset(enumerate(choices)) | {(n, 1)} | all_hub_and_extra_marks
            assert key in keys
        private_counts.append(len(keys))
        private_costs.append(closures)

    print(f"Checked {comparisons} source-target pairs against consistent witness enumeration.")
    print(f"Guarded n=0..6: expansions {guarded_counts}; certificate closures {guarded_costs}.")
    print(f"Private-backup n=0..6: expansions {private_counts}; certificate closures {private_costs}.")
    print("Both families rejected at every tested size; every designated private-backup prefix key was visited.")


if __name__ == "__main__":
    verify()
