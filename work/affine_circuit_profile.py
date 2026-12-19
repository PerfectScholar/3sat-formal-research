"""Exact projection profiles and witnessed conflicts for guarded parity equations."""

from dataclasses import dataclass
from functools import reduce
from itertools import product
from operator import xor
from random import Random


def parity(value):
    return value.bit_count() & 1


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@dataclass(frozen=True)
class Equation:
    row: int
    target: int
    guard: tuple[int, int] | None = None

    def active(self, signature):
        if self.guard is None:
            return True
        row, bit = self.guard
        return parity(row & signature) == bit


def gaussian_profile(equations, retained, signature):
    """Return either a residual assignment or an active fundamental circuit."""
    pivots = {}
    for i, eq in enumerate(equations):
        if not eq.active(signature):
            continue
        row = eq.row >> retained
        bit = eq.target ^ parity(eq.row & signature)
        support = 1 << i
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row, bit, support
                break
            known_row, known_bit, known_support = pivots[pivot]
            row ^= known_row
            bit ^= known_bit
            support ^= known_support
        else:
            if bit:
                return None, support

    residual = 0
    for pivot, (row, bit, _) in sorted(pivots.items()):
        if bit ^ parity(row & residual):
            residual |= 1 << pivot
    return residual, None


def circuit_list(equations, retained):
    """Enumerate minimal supports on small inputs to check the exact formula."""
    sums = [0] * (1 << len(equations))
    minimal = []
    for subset in range(1, len(sums)):
        first = subset & -subset
        sums[subset] = sums[subset ^ first] ^ equations[first.bit_length() - 1].row
        if sums[subset] >> retained:
            continue
        if not any(support & subset == support for support, _, _ in minimal):
            target = reduce(xor, (equations[i].target for i in indices(subset)), 0)
            minimal.append((subset, sums[subset], target))
    return minimal


def profile_accepts(equations, catalog, signature):
    return all(parity(row & signature) == target or
               any(not equations[i].active(signature) for i in indices(support))
               for support, row, target in catalog)


def extends(equations, signature, retained, residual):
    full = signature | (residual << retained)
    return all(not eq.active(signature) or parity(eq.row & full) == eq.target for eq in equations)


def certifies(equations, retained, signature, support):
    chosen = [equations[i] for i in indices(support)]
    assert all(eq.active(signature) for eq in chosen)
    total = reduce(xor, (eq.row for eq in chosen), 0)
    rhs = reduce(xor, (eq.target for eq in chosen), 0)
    assert total >> retained == 0
    assert parity(total & signature) != rhs


def random_checks():
    rng = Random(967381)
    checks = conflicts = 0
    for _ in range(500):
        retained, hidden = rng.randrange(5), rng.randrange(7)
        equations = [
            Equation(rng.randrange(1 << (retained + hidden)), rng.randrange(2),
                     None if rng.randrange(4) == 0 else
                     (rng.randrange(1 << retained), rng.randrange(2)))
            for _ in range(rng.randrange(11))
        ]
        catalog = circuit_list(equations, retained)
        supports = {support for support, _, _ in catalog}
        for signature in range(1 << retained):
            exact = any(extends(equations, signature, retained, residual)
                        for residual in range(1 << hidden))
            residual, support = gaussian_profile(equations, retained, signature)
            assert exact == (residual is not None) == profile_accepts(equations, catalog, signature)
            if residual is not None:
                assert extends(equations, signature, retained, residual)
            else:
                certifies(equations, retained, signature, support)
                assert support in supports
                conflicts += 1
            checks += 1
    print(f"random systems=500, signature checks={checks}, minimal conflict certificates={conflicts}")


def diamond_formula(stages):
    retained = 2 * stages
    equations = [Equation(((1 << stages) | 1) << retained, 1)]
    for i, side in product(range(stages), range(2)):
        edge = ((1 << i) | (1 << (i + 1))) << retained
        equations.append(Equation(edge, 0, (1 << (2 * i + side), 1)))
    return equations


def diamond_checks():
    for stages in range(1, 7):
        equations = diamond_formula(stages)
        catalog = circuit_list(equations, 2 * stages)
        odd = {support for support, _, target in catalog if target}
        assert len(odd) == 1 << stages
        unique = set()
        for signature in range(1 << (2 * stages)):
            gap = any(((signature >> (2 * i)) & 3) == 0 for i in range(stages))
            residual, conflict = gaussian_profile(equations, 2 * stages, signature)
            assert gap == (residual is not None) == profile_accepts(equations, catalog, signature)
            if gap:
                assert extends(equations, signature, 2 * stages, residual)
            else:
                certifies(equations, 2 * stages, signature, conflict)
                if signature.bit_count() == stages:
                    live = (1 << (len(equations))) - 1
                    live &= 1 | (signature << 1)
                    assert [support for support in odd if support & live == support] == [conflict]
                    unique.add(conflict)
        assert unique == odd
    print("diamond chains: complete tables through 6 stages, 5460 signatures")

    rng = Random(80343)
    for stages in (16, 32, 64, 128):
        equations = diamond_formula(stages)
        checked = set()
        for _ in range(200):
            signature = sum(1 << (2 * i + rng.randrange(2)) for i in range(stages))
            residual, conflict = gaussian_profile(equations, 2 * stages, signature)
            assert residual is None
            certifies(equations, 2 * stages, signature, conflict)
            assert conflict == 1 | (signature << 1)
            checked.add(conflict)
            gap = (signature & ~(3 << (2 * rng.randrange(stages))))
            residual, conflict = gaussian_profile(equations, 2 * stages, gap)
            assert conflict is None and extends(equations, gap, 2 * stages, residual)
        print(f"stages={stages}, equations={len(equations)}, odd circuit count={1 << stages}, "
              f"sampled certificates={len(checked)}")


def block_checks():
    rng = Random(30513)
    retained = 6
    for count in (1, 2, 4, 32, 128):
        blocks = [[Equation((1 << (retained + block)) | rng.randrange(1 << retained),
                            rng.randrange(2), (rng.randrange(1 << retained), rng.randrange(2)))
                   for _ in range(3)]
                  for block in range(count)]
        equations = [eq for block in blocks for eq in block]
        catalog = [(support << (3 * k), row, rhs)
                   for k, block in enumerate(blocks)
                   for support, row, rhs in circuit_list(block, retained)]
        assert len(catalog) == count * 3
        if count <= 4:
            assert sorted(catalog) == sorted(circuit_list(equations, retained))
        for signature in range(1 << retained):
            w, failed = gaussian_profile(equations, retained, signature)
            assert (failed is None) == profile_accepts(equations, catalog, signature)
            if failed is not None:
                certifies(equations, retained, signature, failed)
                assert len({i // 3 for i in indices(failed)}) == 1
            else:
                assert extends(equations, signature, retained, w)
        print(f"independent projected blocks={count}, circuit clauses={len(catalog)}, "
              f"shared signature checks={1 << retained}")


def main():
    random_checks()
    diamond_checks()
    block_checks()


if __name__ == "__main__":
    main()
