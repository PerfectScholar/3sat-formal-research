"""Compare search-state normalization with unit propagation on the source."""

from itertools import product
from random import Random

from autarky_activation_experiment import mate, original
from autarky_conflict_experiment import all_marks, names
from autarky_probe_experiment import prepare
from autarky_saturated_projection_experiment import source_family, saturate_ordered


def unit_prepare(formula, eligible):
    centers = {s for s in (0, 1) if (0, s) in eligible and (1, 1 - s) in eligible}
    if not centers:
        return frozenset(), 0
    variables = names(formula)
    domains = {(v, s) for v in variables for s in (0, 1)
               if (original(v), s) in eligible and (mate(v), 1 - s) in eligible}
    scans = 0
    while all((v, 0) in domains or (v, 1) in domains for v in variables):
        forbidden = set()
        for row in formula:
            scans += 1
            available = domains.intersection(row)
            if not available:
                return frozenset(), scans
            if len(available) == 1:
                v, sign = next(iter(available))
                forbidden.add((v, 1 - sign))
        reduced = domains - forbidden
        if reduced == domains:
            keep = {(0, s) for s in centers} | {(1, 1 - s) for s in centers}
            for v, s in domains:
                keep.update(((original(v), s), (mate(v), 1 - s)))
            return frozenset(keep), scans
        domains = reduced
    return frozenset(), scans


def verify_formula(formula, eligibilities):
    g = saturate_ordered(formula)
    queries = old_cost = new_cost = 0
    for state in eligibilities:
        actual, closures = prepare(g, state)
        expected, scans = unit_prepare(formula, state)
        assert expected == actual, (formula, state, actual, expected)
        queries += 1
        old_cost += closures
        new_cost += scans
    return queries, old_cost, new_cost


def every_mask(formula):
    marks = sorted(all_marks(saturate_ordered(formula)))
    for bits in product((False, True), repeat=len(marks)):
        yield frozenset(mark for mark, keep in zip(marks, bits) if keep)


def verify():
    exhaustive = ((), (((0, 1),),), (((0, 1),), ((0, 0),)),
                  (((0, 1), (0, 1), (1, 0)), ((1, 1),)),
                  (((0, 0), (0, 1)), ((0, 1), (1, 1)), ((0, 0), (1, 0))))
    queries = sum(verify_formula(f, every_mask(f))[0] for f in exhaustive)
    print(f"Matched preparation on every mask of five formulas ({queries} masks).", flush=True)

    random = Random(0xD911)
    queries = 0
    for _ in range(96):
        n = random.randrange(1, 8)
        formula = tuple(tuple((random.randrange(n), random.randrange(2))
                              for _ in range(random.randrange(1, 4)))
                        for _ in range(random.randrange(1, 10)))
        marks = sorted(all_marks(saturate_ordered(formula)))
        tests = [frozenset(marks), frozenset()]
        for _ in range(24):
            probability = random.choice((0.55, 0.75, 0.9, 0.96))
            tests.append(frozenset(s for s in marks if random.random() < probability))
        queries += verify_formula(formula, tests)[0]
    print(f"Matched preparation on {queries} seeded masks.", flush=True)

    formula = source_family(12)
    root = all_marks(saturate_ordered(formula))
    _, old, new = verify_formula(formula, [root])
    print(f"Connected root at n=12: {old} scheduled probe closures and {new} source row scans.", flush=True)


if __name__ == "__main__":
    verify()
