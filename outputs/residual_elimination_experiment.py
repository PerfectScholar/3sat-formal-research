"""Replay width-bounded resolution and its neutral grid obstruction."""

from itertools import product
from random import Random

from canonical_residual_experiment import boundary_family, encode, restrict, run, step, truth


def is_tautology(row):
    return any((v, 1 - s) in row for v, s in row)


def eliminate(key, pivot):
    plus, minus = (pivot, 1), (pivot, 0)
    positive = {row - {plus} for row in key if plus in row and minus not in row}
    negative = {row - {minus} for row in key if minus in row and plus not in row}
    unchanged = {row for row in key if plus not in row and minus not in row}
    merged = {p | q for p in positive for q in negative}
    candidates = unchanged | {row for row in merged if not is_tautology(row)}
    return frozenset(row for row in candidates if not any(other < row for other in candidates))


def pick(key):
    if frozenset() in key:
        return None
    for v in sorted({name for row in key for name, _ in row}):
        after = eliminate(key, v)
        if len(after) <= len(key) and all(len(r) <= 3 for r in after):
            return v, after
    return None


def run_elimination(formula):
    root = encode(formula)
    todo, known, expanded = [root], {root}, []
    eliminations = branches = 0
    while todo:
        key = todo.pop()
        expanded.append(key)
        found = pick(key)
        if found is None:
            outcome = step(key)
        else:
            _, child = found
            outcome = (child,)
            eliminations += 1
        if outcome is True:
            return True, len(expanded), eliminations, branches
        if outcome is False:
            continue
        branches += int(len(outcome) == 2)
        for child in outcome:
            if child not in known:
                known.add(child)
                todo.append(child)
    return False, len(expanded), eliminations, branches


def grid(root):
    base = 9 * root
    positive = tuple(tuple((base + 3 * r + c, 1) for c in range(3)) for r in range(3))
    negative = tuple(tuple((base + 3 * r + c, 0) for r in range(3)) for c in range(3))
    return positive + negative


def pad(formula):
    names = sorted({v for row in formula for v, _ in row})
    renamed = tuple(tuple((9 * v, s) for v, s in row) for row in formula)
    return renamed + tuple(row for v in names for row in grid(v))


def grid_model(bits, names):
    assignment = {}
    for v in names:
        shift = 0 if bits[v] else 1
        assignment.update((9 * v + 3 * r + c, int(c == (r + shift) % 3))
                          for r in range(3) for c in range(3))
    return assignment


def verify_padded_prefix(n):
    layers = {encode(pad(boundary_family(n)))}
    for i in range(n):
        next_layer = set()
        for key in layers:
            assert pick(key) is None
            assert min(v for row in key for v, _ in row) == 9 * i
            children = step(key)
            assert len(children) == 2
            for child in children:
                while (found := pick(child)) is not None:
                    v, child = found
                    assert 9 * i < v < 9 * (i + 1)
                next_layer.add(child)
        layers = next_layer
        assert len(layers) == 2 ** (i + 1)
    return len(layers)


def verify():
    rng = Random(0x3D0)
    checked = 0
    for _ in range(400):
        n = rng.randrange(1, 6)
        formula = tuple(tuple((rng.randrange(n), rng.randrange(2))
                              for _ in range(rng.randrange(4)))
                        for _ in range(rng.randrange(9)))
        bits = tuple(product((0, 1), repeat=n))
        assert run_elimination(formula)[0] == any(truth(formula, a) for a in bits)
        for pivot in range(n):
            state = encode(formula)
            after = eliminate(state, pivot)
            for a in bits:
                assert truth(after, a) == any(truth(restrict(state, pivot, s), a) for s in (0, 1))
                checked += 1
    print(f"Matched existential projection on {checked} assignment queries and 400 solver answers.", flush=True)

    for n in (0, 1, 2, 4, 8, 16, 32, 64):
        formula = boundary_family(n)
        answer, keys, reductions, branches = run_elimination(formula)
        assert not answer and keys == 2 * n + 4 and reductions == 2 * n + 3 and branches == 0
        previous = f", old keys {len(run(formula)[1])}" if n <= 4 else ""
        print(f"Boundary n={n}: keys {keys}, eliminations {reductions}, binary splits {branches}{previous}.", flush=True)

    padded_cases = [boundary_family(n) for n in range(5)]
    for _ in range(18):
        n = rng.randrange(3, 8)
        padded_cases.append(tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(n), 3))
                                  for _ in range(rng.randrange(1, 10))))
    tested = lifts = 0
    for source in padded_cases:
        names = sorted({v for row in source for v, _ in row})
        formula = pad(source)
        key = encode(formula)
        assert len(formula) <= len(source) + 6 * len(names)
        assert all(len(row) == 3 for row in key)
        for v in {x for row in key for x, _ in row}:
            assert any(len(row) == 4 for row in eliminate(key, v))
            tested += 1
        for _ in range(12):
            bits = {v: rng.randrange(2) for v in names}
            assert truth(formula, grid_model(bits, names)) == truth(source, bits)
            lifts += 1
    print(f"All {tested} tested padded pivots keep a four-literal row after subsumption; {lifts} explicit lifts.", flush=True)

    for n in range(1, 5):
        count = verify_padded_prefix(n)
        print(f"Padded boundary n={n}: {count} distinct terminal keys in the combined search.", flush=True)


if __name__ == "__main__":
    verify()
