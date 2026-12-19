"""Iterate the affine hulls of local CNF models under an affine context."""

from collections import defaultdict
from dataclasses import dataclass
from random import Random

from affine_circuit_profile import indices
from affine_volume_experiment import canonical, fits
from local_affine_recognition import affine_table, evaluate


@dataclass(frozen=True)
class Block:
    scope: tuple[int, ...]
    allowed: tuple[int, ...]

    def lifted_rows(self, rows):
        return tuple((sum(1 << self.scope[i] for i in indices(mask)), rhs)
                     for mask, rhs in rows)

    def restrict(self, context):
        return {point for point in self.allowed
                if canonical(context + self.lifted_rows(
                    tuple((1 << i, point >> i & 1) for i in range(len(self.scope))))) is not None}


def compile_blocks(clauses, group=True):
    by_scope = defaultdict(list)
    for position, clause in enumerate(clauses):
        scope = tuple(sorted({i for i, _ in clause}))
        by_scope[(scope, None if group else position)].append(clause)
    blocks = []
    for (scope, _), formulas in by_scope.items():
        local = {v: i for i, v in enumerate(scope)}
        compact = [tuple((local[v], p) for v, p in clause) for clause in formulas]
        values = tuple(x for x in range(1 << len(scope)) if evaluate(compact, x))
        blocks.append(Block(scope, values))
    return blocks


def envelope(points):
    if not points:
        return set()
    anchor = min(points)
    hull = {anchor}
    for point in sorted(points - hull):
        if point not in hull:
            hull.update(value ^ point ^ anchor for value in tuple(hull))
    return hull


@dataclass(frozen=True)
class Result:
    context: tuple | None
    exact: bool
    passes: int
    ranks: tuple[int, ...]


def propagate(blocks, dimension, initial=()):
    current = canonical(initial)
    if current is None:
        return Result(None, True, 0, ())
    ranks = [len(current)]
    budget = dimension - len(current) + 1
    for sweep in range(1, budget + 1):
        former = current
        exact = True
        for block in blocks:
            local = block.restrict(current)
            if not local:
                return Result(None, True, sweep, tuple(ranks))
            hull = envelope(local)
            exact &= hull == local
            recovered = affine_table(hull, len(block.scope))
            assert recovered is not None
            current = canonical(current + block.lifted_rows(recovered))
            assert current is not None
        if current == former:
            return Result(current, exact, sweep, tuple(ranks))
        assert len(current) > ranks[-1]
        ranks.append(len(current))
    raise AssertionError("A nonempty strictly descending affine chain exceeded the rank budget.")


def exhaustive_checks():
    rng = Random(547093)
    certified = unresolved = 0
    for _ in range(360):
        width = rng.randrange(1, 7)
        clauses = [tuple((rng.randrange(width), rng.choice((False, True)))
                         for _ in range(rng.randrange(4))) for _ in range(rng.randrange(12))]
        rows = [(rng.randrange(1 << width), rng.randrange(2)) for _ in range(rng.randrange(4))]
        blocks = compile_blocks(clauses)
        result = propagate(blocks, width, rows)
        exact = {x for x in range(1 << width) if fits(rows, x) and evaluate(clauses, x)}
        surviving = ({x for x in range(1 << width) if fits(result.context, x)}
                     if result.context is not None else set())
        assert exact <= surviving
        if result.exact:
            assert exact == surviving
            certified += 1
        else:
            assert result.context is not None
            for block in blocks:
                learned = affine_table(envelope(block.restrict(result.context)), len(block.scope))
                assert all(fits(block.lifted_rows(learned), x) for x in surviving)
            unresolved += 1
        assert result.passes <= width + 1
    print(f"random systems=360; exact fixed-point or inconsistent={certified}; unresolved={unresolved}")


def reversed_chains():
    for width in (1, 4, 8, 16, 32):
        edges = [((i, False), (i + 1, True)) for i in reversed(range(width - 1))]
        clauses = edges + [((0, True),)]
        result = propagate(compile_blocks(clauses), width)
        assert result.exact and result.context is not None
        assert result.ranks == tuple(range(width + 1))
        assert all(fits(result.context, x) == (x == (1 << width) - 1)
                   for x in (0, (1 << width) - 1, (1 << width) - 2))
        print(f"reverse implication chain bits={width}; strict rounds={width}; sweeps={result.passes}")


def fano_check():
    lines = ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5),
             (1, 4, 6), (2, 3, 6), (2, 4, 5))
    clauses = [tuple((v, sign) for v in line) for line in lines for sign in (True, False)]
    groups = compile_blocks(clauses)
    assert all(len(block.allowed) == 6 and len(envelope(set(block.allowed))) == 8 for block in groups)
    result = propagate(groups, 7)
    assert not result.exact and result.context == () and result.passes == 1
    assert not any(evaluate(clauses, a) for a in range(1 << 7))
    print("Fano NAE formula clauses=14; surviving affine assignments=128; satisfying assignments=0")


def copied_formula(width, triple_clauses):
    encoded = []
    next_var = width
    correspondences = []
    for clause in triple_clauses:
        assert len(clause) == 3
        main = []
        for name, sign in clause:
            occurrence, shadow = next_var, next_var + 1
            next_var += 2
            main.append((occurrence, sign))
            encoded.extend((((name, False), (occurrence, True)),
                            ((occurrence, False), (shadow, True)),
                            ((shadow, False), (name, True))))
            correspondences.append((name, occurrence, shadow))
        encoded.append(tuple(main))
    return encoded, next_var, correspondences


def copied_checks():
    rng = Random(6771)
    cases = [[((0, True),) * 3, ((0, False),) * 3]]
    cases.extend([tuple((rng.randrange(4), rng.choice((False, True))) for _ in range(3))
                  for _ in range(rng.randrange(1, 9))] for _ in range(100))
    unsat = 0
    for clauses in cases:
        encoded, size, correspondences = copied_formula(4, clauses)
        assert len(encoded) == 10 * len(clauses)
        blocks = compile_blocks(encoded)
        assert len(blocks) == len(encoded)
        assert all(len(envelope(set(b.allowed))) == 1 << len(b.scope) for b in blocks)
        result = propagate(blocks, size)
        assert result.context == () and not result.exact and result.passes == 1
        originals_fit = False
        for inputs in range(16):
            extended = inputs
            for v, occurrence, shadow in correspondences:
                if inputs & 1 << v:
                    extended |= (1 << occurrence) | (1 << shadow)
            value = evaluate(clauses, inputs)
            assert evaluate(encoded, extended) == value
            originals_fit |= value
            for _, occurrence, _ in correspondences:
                assert not evaluate(encoded, extended ^ (1 << occurrence))
        unsat += not originals_fit
    print(f"copied formulas with distinct scopes={len(cases)}; unsatisfiable among them={unsat}")


if __name__ == "__main__":
    exhaustive_checks()
    reversed_chains()
    fano_check()
    copied_checks()
