"""Replay the prepared worklist prefix on exact native saturation images."""

from functools import partial
from itertools import product

from autarky_activation_experiment import link, mate, original, pair
from autarky_component_experiment import components
from autarky_conflict_experiment import all_marks, conflicts, names
from autarky_prepared_projection_experiment import checked_projection
from autarky_probe_experiment import probe_normalize
from autarky_projection_experiment import projection_check, projection_search
from support_blind_reduction import PINS


def saturate_ordered(formula):
    relabeled = tuple(tuple((original(v), sign) for v, sign in row) for row in formula)
    blocks = tuple(row for v in names(formula)
                   for row in pair(original(v), mate(v)) + link(original(v), 0, 1)
                   + link(0, original(v), mate(v)))
    return relabeled + pair(0, 1) + blocks


def native_image(source):
    """Match the natural-name compiler on inputs of exactly width three."""
    main, wires = [], []
    for i, row in enumerate(source):
        assert len(row) == 3
        copies = [(9 + 2 * (3 * i + j), sign) for j, (_, sign) in enumerate(row)]
        main.append(tuple(copies))
        for (copy, _), (name, _) in zip(copies, row):
            shared = 8 + 2 * name
            wires.append(((copy, 0), (shared, 1), (3, 1)))
            wires.append(((copy, 1), (shared, 0), (4, 1)))
    return saturate_ordered(tuple(main + wires) + PINS), tuple(main)


def source_family(n):
    """Clauses before the core use distinct private names and share two core names."""
    a, b, c = n, n + 1, n + 2
    prefix = tuple(((v, s), (a, s), (b, s)) for v in range(n) for s in (1, 0))
    core = tuple(tuple(zip((a, b, c), signs)) for signs in product((1, 0), repeat=3))
    return prefix + core


def remove_phase(missing, copy, sign):
    missing.add((original(copy), sign))
    missing.add((mate(copy), 1 - sign))


def projected_marks(universe, prefix, choices):
    missing = set()
    for row, patterns in zip(prefix, choices):
        for j, (copy, _) in enumerate(row):
            for sign in (0, 1):
                if not any(pattern[j] == sign for pattern in patterns):
                    remove_phase(missing, copy, sign)
    return universe - missing


def verify_prefix(formula, prefix, choices, check_every_split=False):
    universe = all_marks(formula)
    expected = 1
    for patterns in choices:
        expected *= len(patterns)
    locations = {original(copy): (i, j) for i, row in enumerate(prefix)
                 for j, (copy, _) in enumerate(row)}
    pending = [(probe_normalize(formula, universe), choices)]
    terminal_keys = set()
    checked_directions = 0
    replayed_pivots = set()
    while pending:
        state, choices = pending.pop()
        assert state == projected_marks(universe, prefix, choices)
        live = conflicts(formula, state)
        assert live
        pivot = live[0]
        if pivot not in locations:
            assert all(len(patterns) == 1 for patterns in choices)
            terminal_keys.add(state)
            continue
        assert components(formula, state) == [state]
        i, j = locations[pivot]
        children = []
        for sign in (0, 1):
            patterns = tuple(pattern for pattern in choices[i] if pattern[j] == sign)
            assert patterns
            restricted = choices[:i] + (patterns,) + choices[i + 1:]
            child = probe_normalize(formula, state - {(pivot, 1 - sign)})
            assert (pivot, 1 - sign) not in child
            children.append(child)
            pending.append((child, restricted))
        if check_every_split or pivot not in replayed_pivots:
            for source_side, target_side in (children, children[::-1]):
                answer, _ = checked_projection(formula, source_side, target_side)
                assert not answer
                checked_directions += 1
            replayed_pivots.add(pivot)
    assert len(terminal_keys) == expected
    return len(terminal_keys), checked_directions


def native_prefix(n):
    formula, main = native_image(source_family(n))
    prefix = main[:2 * n]
    assert len(formula) == 56 * n + 275
    assert len(all_marks(formula)) == 28 * n + 140
    all_patterns = tuple(product((0, 1), repeat=3))
    choices = tuple(tuple(pattern for pattern in all_patterns
                          if any(bit == sign for bit, (_, sign) in zip(pattern, row)))
                    for row in prefix)
    return formula, prefix, choices


def connected_direct_source(n):
    triples = tuple(tuple(range(3 * i, 3 * i + 3)) for i in range(n))
    prefix = tuple(tuple((v, s) for v in triple) for triple in triples for s in (1, 0))
    a, b, c = 3 * n, 3 * n + 1, 3 * n + 2
    core = tuple(tuple(zip((a, b, c), signs)) for signs in product((1, 0), repeat=3))
    links = tuple(((triple[0], 1), (a, 1), (b, 1)) for triple in triples)
    return prefix + core + links


def direct_hard_prefix(n):
    formula = saturate_ordered(connected_direct_source(n))
    assert len(formula) == 21 * n + 28
    positive = tuple(tuple((3 * i + j, 1) for j in range(3)) for i in range(n))
    allowed = tuple(pattern for pattern in product((0, 1), repeat=3)
                    if 0 in pattern and 1 in pattern)
    return formula, positive, (allowed,) * n


if __name__ == "__main__":
    for n in range(2):
        formula, prefix, choices = native_prefix(n)
        terminal_keys, checks = verify_prefix(formula, prefix, choices)
        print(f"Native n={n}: {len(formula)} clauses, {terminal_keys} terminal prefix keys, "
              f"{checks} direct projection checks.", flush=True)
    checker = partial(projection_check, normalize=probe_normalize)
    direct_counts = []
    for n in range(7):
        formula = saturate_ordered(source_family(n))
        assert len(formula) == 8 * n + 28
        answer, keys, _ = projection_search(formula, check=checker)
        assert not answer
        direct_counts.append(len(keys))
    print(f"Direct saturation expansions at n=0..6: {direct_counts}.", flush=True)
    for n in range(1, 4):
        formula, prefix, choices = direct_hard_prefix(n)
        terminal_keys, checks = verify_prefix(formula, prefix, choices, check_every_split=True)
        print(f"Connected direct n={n}: {len(formula)} clauses, {terminal_keys} terminal prefix keys, "
              f"{checks} direct projection checks.", flush=True)
