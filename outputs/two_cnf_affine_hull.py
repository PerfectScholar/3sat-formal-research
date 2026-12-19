"""Recover the full affine hull of 2-CNF models from its signed implication graph."""

from dataclasses import dataclass
from itertools import combinations, product
from random import Random

from affine_hull_propagation import envelope
from affine_volume_experiment import canonical, fits
from layered_copy_cnf import strongly_connected
from local_affine_recognition import evaluate


@dataclass(frozen=True)
class Result:
    rows: tuple | None
    graph_visits: int
    reach_visits: int
    reach_queries: int
    unforced_pairs: int


def signed_lit(atom):
    label, sign = atom
    return 2 * label + int(sign)


def affine_hull(clauses, width):
    if any(not clause for clause in clauses):
        return Result(None, 0, 0, 0, 0)
    edges = []
    for clause in clauses:
        if len(clause) == 1:
            (a,) = map(signed_lit, clause)
            edges.append((a ^ 1, a))
        elif len(clause) == 2:
            a, b = map(signed_lit, clause)
            edges.extend(((a ^ 1, b), (b ^ 1, a)))
        else:
            raise ValueError("This extraction accepts clauses of width at most two.")
    component, graph_visits = strongly_connected(2 * width, edges)
    for negative, positive in zip(component[::2], component[1::2], strict=True):
        if negative == positive:
            return Result(None, graph_visits, 0, 0, 0)

    condensation = {c: set() for c in component}
    for a, b in edges:
        if component[a] != component[b]:
            condensation[component[a]].add(component[b])
    reach_visits, reach_queries = 0, 0

    def reaches(start, target):
        nonlocal reach_visits, reach_queries
        reach_queries += 1
        found = {start}
        queue = [start]
        while queue:
            for neighbor in condensation[queue.pop()]:
                reach_visits += 1
                if neighbor == target:
                    return True
                if neighbor not in found:
                    found.add(neighbor)
                    queue.append(neighbor)
        return False

    pair_state = {}
    rows = []
    unforced_pairs = 0
    for label, (negative, positive) in enumerate(zip(component[::2], component[1::2], strict=True)):
        pair = min(negative, positive), max(negative, positive)
        orientation = int(positive == pair[0])
        if pair not in pair_state:
            if reaches(*pair):
                pair_state[pair] = 0, label, orientation
            elif reaches(*reversed(pair)):
                pair_state[pair] = 1, label, orientation
            else:
                pair_state[pair] = None, label, orientation
                unforced_pairs += 1
        low_true, representative, sign = pair_state[pair]
        if low_true is not None:
            bit = int(bool(low_true) == bool(orientation))
            rows.append((1 << label, bit))
        elif representative != label:
            rows.append(((1 << label) | (1 << representative), orientation ^ sign))

    return Result(tuple(rows), graph_visits, reach_visits, reach_queries, unforced_pairs)


def check_formula(clauses, width):
    models = {x for x in range(1 << width) if evaluate(clauses, x)}
    expected = envelope(models)
    result = affine_hull(clauses, width)
    actual = ({x for x in range(1 << width) if fits(result.rows, x)}
              if result.rows is not None else set())
    assert expected == actual
    assert (result.rows is None) == (not models)
    if models:
        assert len(result.rows) == len(canonical(result.rows)) == width - result.unforced_pairs
    assert result.reach_queries <= 2 * width
    return bool(models), actual == models


def exhaustive_and_random():
    atoms = tuple(product(range(2), (False, True)))
    choices = [(a,) for a in atoms]
    choices.extend((a, b) for a, b in combinations(atoms, 2) if a[0] != b[0])
    for mask in range(1 << len(choices)):
        check_formula([c for i, c in enumerate(choices) if mask >> i & 1], 2)
    rng = Random(202193)
    satisfiable = affine = 0
    for _ in range(1200):
        width = rng.randrange(1, 8)
        clauses = [tuple((rng.randrange(width), rng.choice((True, False)))
                         for _ in range(rng.choices((0, 1, 2), (1, 5, 40))[0]))
                   for _ in range(rng.randrange(20))]
        sat, exact = check_formula(clauses, width)
        satisfiable += sat
        affine += sat and exact
    print(f"all two-variable CNFs on eight clauses=256; random CNFs=1200; "
          f"random satisfiable={satisfiable}; random nonempty affine={affine}")


def long_chain():
    width = 2048
    level = width // 2
    # Each adjacent pair is an equality or a disequality of a representative.
    clauses = []
    for i in range(level):
        a, b = (2 * i, True), (2 * i + 1, i % 2 == 0)
        clauses.extend((((a[0], False), b), ((b[0], not b[1]), a)))
        if i + 1 < level:
            clauses.append(((a[0], False), (2 * i + 2, True)))
    clauses.append(((0, True),))
    inferred = affine_hull(clauses, width)
    assert inferred.rows is not None and len(inferred.rows) == width
    expected = sum(1 << i for i in range(width) if i % 4 != 3)
    assert evaluate(clauses, expected) and fits(inferred.rows, expected)
    print(f"large signed chain variables={width}; clauses={len(clauses)}; "
          f"rows={len(inferred.rows)}; edge visits={inferred.graph_visits}; "
          f"reachability tests={inferred.reach_queries}; condensation visits={inferred.reach_visits}")


def ternary_boundary():
    parity = {x for x in range(8) if x.bit_count() % 2 == 0}
    for a, b in combinations(range(3), 2):
        assert {(x >> a & 1, x >> b & 1) for x in parity} == set(product((0, 1), repeat=2))
    assert len(envelope(parity)) == 4
    print("even ternary parity: affine rank 2; all three binary projections have rank 2")


def mixed_checks():
    rng = Random(94227)
    assignments = 0
    for _ in range(160):
        width = rng.randrange(1, 6)
        clauses = [tuple((rng.randrange(width), rng.choice((False, True))) for _ in range(3))
                   for _ in range(rng.randrange(10))]
        binary = [((width + 3 * row + i, False), literal)
                  for row, clause in enumerate(clauses) for i, literal in enumerate(clause)]
        assert affine_hull(binary, width + 3 * len(clauses)).rows == ()
        for inputs in range(1 << width):
            projected = all(any(
                all(not selector & 1 << i or bool(inputs & (1 << label)) == sign
                    for i, (label, sign) in enumerate(clause))
                for selector in (1, 2, 4, 7)) for clause in clauses)
            assert projected == evaluate(clauses, inputs)
            assignments += 1
    print(f"mixed binary-plus-parity encodings=160; projected assignments checked={assignments}")


if __name__ == "__main__":
    exhaustive_and_random()
    long_chain()
    ternary_boundary()
    mixed_checks()
