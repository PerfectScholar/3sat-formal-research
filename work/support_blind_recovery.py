"""Find the shared clauses by incidence and undo the wires without ordering assumptions."""

from collections import Counter
from random import Random

from support_blind_reduction import encode


def variables(formula):
    return {v for clause in formula for v, _ in clause}


def find_pins(formula, minimum_degree=4):
    degree = Counter(v for clause in formula for v in {v for v, _ in clause})
    return tuple(clause for clause in formula if all(degree[v] >= minimum_degree for v, _ in clause))


def recover(formula):
    """Undo the reduction on its image under an injective relabeling and permutations."""
    pins = find_pins(formula)
    pin_vars = variables(pins)
    main = []
    possible_sources = {}
    for clause in formula:
        kept = tuple((v, sign) for v, sign in clause if v not in pin_vars)
        if len(kept) == 3:
            main.append(kept)
        elif len(kept) == 2:
            for (v, sign), (w, sign_w) in [kept, kept[::-1]]:
                if not sign and sign_w:
                    possible_sources.setdefault(v, []).append(w)

    def decode(clause):
        row = []
        for v, sign in clause:
            candidates = possible_sources.get(v, ())
            if len(candidates) == 1:
                row.append((candidates[0], sign))
        return tuple(row)

    return pins, tuple(map(decode, main))


def normalize(formula):
    return Counter(tuple(sorted(clause)) for clause in formula)


def relabel(formula, naming):
    return tuple(tuple((naming[v], s) for v, s in clause) for clause in formula)


def scramble(formula, rng):
    rows = [tuple(rng.sample(clause, len(clause))) for clause in formula]
    rng.shuffle(rows)
    return tuple(rows)


def inputs(rng):
    yield 0, ()
    yield 0, ((), ())
    yield 1, (((0, 1), (0, 0), (0, 1)),)
    yield 1, (((0, 1),), ((0, 0),))
    for _ in range(240):
        n = rng.randrange(1, 16)
        clauses = tuple(
            tuple((rng.randrange(n), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(35))
        )
        yield n, clauses


def verify():
    rng = Random(0x4C0E)
    checked = 0
    removed = 0
    for n, source in inputs(rng):
        encoded = encode(source, n)
        labels = variables(encoded)
        names = dict(zip(sorted(labels), rng.sample(range(2 ** 41, 2 ** 42), len(labels))))
        renamed = relabel(encoded, names)
        core, restored = recover(scramble(renamed, rng))
        assert normalize(core) == normalize(renamed[-13:])
        assert normalize(restored) == normalize(relabel(source, names))
        assert len(labels) - len(variables(restored)) == 3 * len(source) + 7
        checked += 1
        removed += len(labels) - len(variables(restored))

    repeated = encode((((0, 1), (0, 1), (0, 1)),), 1)
    assert len(find_pins(repeated, 3)) > 13
    assert len(find_pins(repeated, 5)) < 13
    print(f"Recovered the original clauses and all 13 shared clauses in {checked} scrambled inputs.")
    print(f"The inputs contained {removed} auxiliary variables in total, with exactly 3m+7 per input.")
    print("One repeated-literal input rejects degree thresholds three and five.")


if __name__ == "__main__":
    verify()
