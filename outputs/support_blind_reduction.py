"""Replay the fixed constant gadget and reduction to 3-CNF with distinct supports."""

from random import Random

from affine_gate_rows import extract, signed_gate
from local_witness_repair import holds


PATTERN = (
    ((1, 2, 7), 7), ((1, 3, 7), 2), ((1, 5, 6), 2), ((1, 6, 7), 3),
    ((2, 3, 6), 3), ((2, 4, 6), 6), ((2, 4, 7), 4), ((2, 5, 7), 2),
    ((2, 6, 7), 7), ((3, 4, 6), 6), ((3, 5, 7), 2), ((4, 6, 7), 5), ((5, 6, 7), 0),
)
PINS = tuple(tuple((var, 1 ^ (mask >> i & 1)) for i, var in enumerate(triple))
             for triple, mask in PATTERN)
PIN_MODELS = tuple(a for a in range(256) if holds(PINS, a))


def encode(formula, n):
    pad_offset = n + 3 * len(formula)
    pad0, pad1 = pad_offset + 3, pad_offset + 4
    main = []
    wires = []
    for index, clause in enumerate(formula):
        assert len(clause) <= 3
        entries = []
        for slot in range(3):
            copy = n + 3 * index + slot
            if slot < len(clause):
                original, sign = clause[slot]
                entries.append((copy, sign))
                wires.append(((copy, 0), (original, 1), (pad0, 1)))
                wires.append(((copy, 1), (original, 0), (pad1, 1)))
            else:
                entries.append((copy, 1))
                wires.append(((copy, 0), (pad0, 1), (pad1, 1)))
        main.append(tuple(entries))
    gadget = [tuple((pad_offset + x, sign) for x, sign in clause) for clause in PINS]
    out = tuple(main + wires + gadget)
    assert len(out) == 4 * len(formula) + sum(map(len, formula)) + 13
    assert len(out) <= 7 * len(formula) + 13
    assert all(len(clause) == 3 for clause in out)
    supports = [frozenset(v for v, _ in clause) for clause in out]
    assert all(len(support) == 3 for support in supports)
    assert len(set(supports)) == len(supports)
    return out


def lift(formula, n, assignment):
    bits = assignment | (1 << (n + 3 * len(formula) + 6))
    for index, clause in enumerate(formula):
        for slot, (v, _) in enumerate(clause):
            bits |= ((assignment >> v) & 1) << (n + 3 * index + slot)
    return bits


def small_inputs():
    rng = Random(0xB11D)
    yield 0, ()
    yield 0, ((),)
    yield 1, (((0, 0),), ((0, 1),))
    yield 1, (((0, 1), (0, 0), (0, 1)),)
    for _ in range(28):
        n = rng.randrange(1, 4)
        clauses = tuple(
            tuple((rng.randrange(n), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(4))
        )
        yield n, clauses


def verify():
    assert 64 in PIN_MODELS
    assert all(a & ((1 << 3) | (1 << 4) | (1 << 5)) == 0 for a in PIN_MODELS)
    assert not any(holds(PINS + (((3, 1), (4, 1), (5, 1)),), a) for a in range(256))
    checked = 0
    reconstructed = 0
    for n, formula in small_inputs():
        out = encode(formula, n)
        cutoff = n + 3 * len(formula)
        source_models = {a for a in range(1 << n) if holds(formula, a)}
        target_models = set()
        for block in PIN_MODELS:
            for low in range(1 << cutoff):
                assignment = low | (block << cutoff)
                if holds(out, assignment):
                    target_models.add(assignment & ((1 << n) - 1))
                checked += 1
        assert target_models == source_models
        for a in source_models:
            assert holds(out, lift(formula, n, a))
            reconstructed += 1

    source = signed_gate(0, 1, 2, 0)
    assert extract(source, 3)
    out = encode(source, 3)
    assert extract(out, 3 + 3 * len(source) + 8) == []
    print(f"Checked {checked} assignments over feasible gadget states and {reconstructed} explicit model lifts.")
    print(f"The {len(PINS)}-clause gadget has {len(PIN_MODELS)} models, all pinning three variables to false.")
    print(f"One recoverable XOR: {len(source)} source clauses, {len(out)} output clauses, no recovered XOR.")


if __name__ == "__main__":
    verify()
