"""Replay saturation, literal activation and the two-bit autarky encoding."""

from itertools import product
from random import Random

from guarded_core_projection import evaluate, valuations
from support_blind_recovery import variables


def original(v):
    return 2 * v + 2


def mate(v):
    return 2 * v + 3


def pair(x, y):
    return (((x, 1), (y, 1)), ((x, 0), (y, 0)))


def link(x, y, z):
    return (((x, 1), (y, 1), (z, 1)), ((x, 0), (y, 1), (z, 1)))


def saturate(formula):
    relabeled = tuple(tuple((original(v), s) for v, s in row) for row in formula)
    blocks = tuple(
        row
        for v in sorted(variables(formula))
        for row in pair(original(v), mate(v)) + link(original(v), 0, 1) + link(0, original(v), mate(v))
    )
    return relabeled + pair(0, 1) + blocks


def autarky(formula, partial):
    return bool(partial) and all(
        all(v not in partial for v, _ in row) or any(partial.get(v) == sign for v, sign in row)
        for row in formula
    )


def partials(names):
    for choices in product((None, 0, 1), repeat=len(names)):
        yield {v: sign for v, sign in zip(names, choices) if sign is not None}


def rail(v, s):
    return original(v) if s else mate(v)


def encode_autarky(formula):
    names = sorted(variables(formula))
    nonempty = tuple((rail(v, s), 1) for v in names for s in (1, 0))
    conflicts = tuple(((original(v), 0), (mate(v), 0)) for v in names)
    demands = []
    for row in formula:
        hit = tuple((rail(v, s), 1) for v, s in row)
        demands.extend(((rail(v, s), 0),) + hit for v, _ in row for s in (1, 0))
    return (nonempty,) + conflicts + tuple(demands)


def guard_source(formula):
    """Use the guard at 1 and the slack literal at 0, with a fresh split for width four."""
    extra = 2 * max(variables(formula), default=0) + 4
    rows = []
    for clause in formula:
        row = ((1, 0),) + tuple((2 * v + 3, s) for v, s in clause)
        if len(row) == 4:
            rows.extend((row[:2] + ((extra, 1),), ((extra, 0),) + row[2:]))
            extra += 2
        else:
            rows.append(row)
    return tuple(rows) + (((1, 0), (0, 1)),)


def fixtures():
    yield ()
    yield (((0, 0),), ((0, 1),))
    yield (((0, 1), (0, 0)),)
    yield (((0, 1), (1, 1), (2, 0)),)
    rng = Random(0xE17)
    for _ in range(65):
        names = (0, 7, 2**128 + 5)[: rng.randint(1, 3)]
        yield tuple(
            tuple((rng.choice(names), rng.randrange(2)) for _ in range(rng.randint(1, 3)))
            for _ in range(rng.randrange(7))
        )


def verify():
    saturation_states = 0
    translation_states = 0
    guarded_cases = 0
    for source in fixtures():
        names = sorted(variables(source))
        source_sat = any(evaluate(source, a) for a in valuations(names))
        wrapped = saturate(source)
        wrapped_names = sorted(variables(wrapped))
        assert len(wrapped) == len(source) + 2 + 6 * len(names)
        wrapped_sat = False
        for partial in partials(wrapped_names):
            saturation_states += 1
            if autarky(wrapped, partial):
                assert len(partial) == len(wrapped_names)
                assert evaluate(wrapped, partial)
                wrapped_sat = True
        assert wrapped_sat == source_sat

        encoded = encode_autarky(source)
        rails = tuple((v, s) for v in names for s in (0, 1))
        for bits in product((0, 1), repeat=len(rails)):
            translation_states += 1
            claim = dict(zip(rails, bits))
            consistent = all(not (claim[v, 0] and claim[v, 1]) for v in names)
            partial = {v: s for (v, s), bit in claim.items() if bit}
            assign = {rail(v, s): bit for (v, s), bit in claim.items()}
            assert evaluate(encoded, assign) == (consistent and autarky(source, partial))

        guarded = guard_source(source)
        models = [a for a in valuations(sorted(variables(guarded))) if evaluate(guarded, a)]
        assert models
        assert any(a[1] == 1 for a in models) == source_sat
        guarded_cases += 1

    # Empty rows are untouched by every partial assignment, so the reduction must normalize them.
    bad_source = ((),)
    assert autarky(saturate(bad_source), {0: 0, 1: 1})
    assert not evaluate(bad_source, {})
    assert not evaluate(encode_autarky(bad_source), {})
    print(f"Checked saturation on {saturation_states} partial assignments and the empty-row boundary case.")
    print(f"Checked the reverse SAT encoding on {translation_states} bit patterns, including inconsistent claims.")
    print(f"Replayed {guarded_cases} always satisfiable activation fixtures with a designated literal.")


if __name__ == "__main__":
    verify()
