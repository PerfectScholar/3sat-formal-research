"""Replay certified co-occurrence cuts and the maximal binary consequence summary."""

from itertools import product
from random import Random

from guarded_core_projection import evaluate, proposal, satisfiable, valuations
from support_blind_recovery import find_pins, variables
from support_blind_reduction import PINS, encode


def cut(formula, pair):
    marked = set(pair)
    core = []
    rest = []
    for row in formula:
        bucket = core if any(v in marked for v, _ in row) else rest
        bucket.append(row)
    return tuple(core), tuple(rest)


def ordered_pairs(formula):
    return tuple((x, y) for clause in formula for (x, _), (y, _) in product(clause, repeat=2))


def anchor_step(limit, formula):
    for pair in ordered_pairs(formula):
        result, _ = proposal(limit, *cut(formula, pair))
        if result is not None and len(result) < len(formula):
            return result
    return formula


def noisy_fixture():
    source = (
        ((0, 1), (1, 1), (2, 1)), ((0, 0), (1, 0), (2, 1)),
        ((0, 1), (1, 0), (2, 0)), ((0, 0), (1, 1), (2, 0)),
    )
    n = 3
    wrapped = encode(source, n)
    fresh = max(variables(wrapped)) + 1
    padding = tuple(
        ((copy, 0), (fresh + 2 * i, 1), (fresh + 2 * i + 1, 1))
        for i, copy in enumerate(range(n, n + 3 * len(source)))
    )
    cap_pad = n + 3 * len(source)
    return wrapped, wrapped + padding, (cap_pad + 6, cap_pad + 7)


def verify_anchors():
    clean, noisy, core_pair = noisy_fixture()
    selected = find_pins(noisy)
    assert len(selected) == 41
    assert len(variables(selected)) > 7
    candidates = ordered_pairs(noisy)
    assert len(candidates) == 9 * len(noisy)
    assert core_pair in candidates
    local, remaining = cut(noisy, core_pair)
    assert local == clean[-13:]
    proposed, reason = proposal(7, local, remaining)
    assert reason == "projected" and len(proposed) == len(noisy) - 13
    first = anchor_step(7, noisy)
    assert len(first) < len(noisy)
    fresh = max(variables(noisy)) + 1
    invasive = noisy + tuple(
        ((core_pair[0], 1), (fresh + i, 1), (fresh + i + 1, 1)) for i in (0, 2, 4, 6)
    )
    assert proposal(7, *cut(invasive, core_pair)) == (None, "limit")
    return len(noisy), len(candidates), len(proposed), len(first)


def verify_recursive_safety():
    rng = Random(0xC0A0)
    successes = 0
    for _ in range(120):
        formula = tuple(
            tuple((rng.randrange(6), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(16))
        )
        expected = satisfiable(formula)
        residual = formula
        for _ in range(len(formula) + 1):
            shortened = anchor_step(4, residual)
            assert satisfiable(shortened) == expected
            if shortened == residual:
                break
            assert len(shortened) < len(residual)
            successes += 1
            residual = shortened
        else:
            raise AssertionError("Strict length decrease did not finish in the allotted rounds.")
    return successes


def maximal_summary(names, table):
    literals = tuple((v, sign) for v in names for sign in (0, 1))
    catalog = ((),) + tuple((l,) for l in literals) + tuple(product(literals, repeat=2))
    return tuple(c for c in catalog if all(evaluate((c,), row) for row in table))


def prune_units(formula):
    # A nonempty satisfiable table guarantees that opposite unit clauses do not both occur.
    units = {row[0] for row in formula if len(row) == 1}
    return {
        tuple(sorted(set(row)))
        for row in formula
        if not (len(row) == 2 and any(lit in units for lit in row))
        if not (len(row) == 2 and row[0][0] == row[1][0] and row[0][1] != row[1][1])
    }


def verify_binary():
    names = tuple(range(3))
    all_rows = tuple(product((0, 1), repeat=3))

    def majority(a, b, c):
        return tuple(int(x + y + z >= 2) for x, y, z in zip(a, b, c))

    accepted = 0
    for mask in range(256):
        allowed = {r for i, r in enumerate(all_rows) if mask >> i & 1}
        table = tuple(dict(zip(names, row)) for row in allowed)
        summary = maximal_summary(names, table)
        explains = {r for r in all_rows if evaluate(summary, dict(zip(names, r)))}
        assert allowed <= explains
        closed = all(majority(*t) in allowed for t in product(allowed, repeat=3))
        assert closed == (allowed == explains)
        accepted += closed

    names = tuple(sorted(variables(PINS)))
    table = tuple(a for a in valuations(names) if evaluate(PINS, a))
    raw = maximal_summary(names, table)
    reduced = prune_units(raw)
    assert all(evaluate(PINS, a) == evaluate(raw, a) == evaluate(reduced, a) for a in valuations(names))
    assert len(reduced) == 8
    return accepted, len(raw), len(reduced)


if __name__ == "__main__":
    rows, pairs, shortcut, first = verify_anchors()
    successful_steps = verify_recursive_safety()
    accepted, before, after = verify_binary()
    print(f"Padding: {rows} clauses, {pairs} ordered pairs, guaranteed gadget cut leaves {shortcut} clauses.")
    print(f"First accepted cut leaves {first} clauses. Adding rows through an anchor can exhaust the cap.")
    print(f"Checked satisfiability through {successful_steps} accepted reductions on 120 arbitrary formulas.")
    print(f"Binary summary is exact on {accepted}/256 ternary relations, exactly the majority-closed relations.")
    print(f"Gadget summary has {before} raw clauses and {after} after removing repeats, tautologies, and unit-subsumed clauses.")
