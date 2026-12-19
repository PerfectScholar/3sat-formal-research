"""Synthesize a simultaneous affine witness for a specified affine region."""

from dataclasses import dataclass
from functools import reduce
from operator import xor
from random import Random

from affine_circuit_profile import Equation, certifies, gaussian_profile, indices, parity
from affine_volume_experiment import canonical


@dataclass(frozen=True)
class GuardedRow:
    visible: int
    hidden: int
    rhs: int
    guard: tuple[int, int] | None = None

    def holds(self, x, y):
        if self.guard is not None:
            row, value = self.guard
            if parity(row & x) != value:
                return True
        return parity(self.visible & x) ^ parity(self.hidden & y) == self.rhs


@dataclass(frozen=True)
class Region:
    center: int
    basis: tuple[int, ...]

    def displacement(self, coordinate):
        return reduce(xor, (self.basis[j] for j in indices(coordinate)), 0)

    def point(self, coordinate):
        return self.center ^ self.displacement(coordinate)


def activation(row, region):
    """Return a slice anchor and direction basis in region coordinates."""
    axes = range(len(region.basis))
    if row.guard is None:
        return 0, tuple(1 << i for i in axes)
    guard, value = row.guard
    rhs = value ^ parity(guard & region.center)
    observed = sum(1 << i for i in axes if parity(guard & region.basis[i]))
    if not observed:
        return None if rhs else (0, tuple(1 << i for i in axes))
    toggle = observed & -observed
    directions = tuple((1 << i) ^ (toggle if (observed >> i) & 1 else 0)
                       for i in axes if 1 << i != toggle)
    return (toggle if rhs else 0), directions


def parameter_row(hidden_form, hidden_width, coordinate, offset):
    slots = sum(hidden_form << ((i + 1) * hidden_width) for i in indices(coordinate))
    return slots | (hidden_form if offset else 0)


def compile_rows(source, region, hidden_width):
    compiled = []
    for row in source:
        slice_data = activation(row, region)
        if slice_data is None:
            continue
        anchor, directions = slice_data
        compiled.append(Equation(parameter_row(row.hidden, hidden_width, anchor, True),
                                 row.rhs ^ parity(row.visible & region.point(anchor))))
        for direction in directions:
            compiled.append(Equation(parameter_row(row.hidden, hidden_width, direction, False),
                                     parity(row.visible & region.displacement(direction))))
    return compiled


def apply_witness(parameters, hidden_width, coordinate):
    mask = (1 << hidden_width) - 1
    return reduce(xor, ((parameters >> ((i + 1) * hidden_width)) & mask
                        for i in indices(coordinate)), parameters & mask)


def synthesize(source, region, hidden_width):
    compiled = compile_rows(source, region, hidden_width)
    return gaussian_profile(compiled, 0, 0)[0], len(compiled)


def satisfies_source(source, region, hidden_width, parameters):
    return all(row.holds(region.point(coordinate),
                         apply_witness(parameters, hidden_width, coordinate))
               for coordinate in range(1 << len(region.basis)) for row in source)


def random_cases():
    rng = Random(62107)
    parameters_checked = points_checked = sectionless = 0
    for _ in range(600):
        width, hidden = rng.randrange(5), rng.randrange(3)
        source = [GuardedRow(rng.randrange(1 << width), rng.randrange(1 << hidden),
                             rng.randrange(2), None if rng.randrange(4) == 0 else
                             (rng.randrange(1 << width), rng.randrange(2)))
                  for _ in range(rng.randrange(9))]
        basis = canonical((rng.randrange(1 << width), 0)
                          for _ in range(rng.randrange(5)))
        region = Region(rng.randrange(1 << width), tuple(row for row, _ in basis))
        compiled = compile_rows(source, region, hidden)
        assert len(compiled) <= len(source) * (len(region.basis) + 1)
        candidate, _ = gaussian_profile(compiled, 0, 0)
        has_affine = False
        for params in range(1 << ((len(region.basis) + 1) * hidden)):
            fits_compiled = all(parity(line.row & params) == line.target for line in compiled)
            assert fits_compiled == satisfies_source(source, region, hidden, params)
            has_affine |= fits_compiled
            parameters_checked += 1
        assert has_affine == (candidate is not None)
        if candidate is not None:
            assert satisfies_source(source, region, hidden, candidate)
        feasible = all(any(all(row.holds(region.point(coordinate), y) for row in source)
                           for y in range(1 << hidden))
                       for coordinate in range(1 << len(region.basis)))
        if feasible and not has_affine:
            sectionless += 1
        assert not has_affine or feasible
        points_checked += 1 << len(region.basis)
    print(f"random regions=600, domain points={points_checked}, witness maps tested={parameters_checked}, "
          f"pointwise feasible regions without a common affine witness={sectionless}")


def and_rows(pairs):
    return [GuardedRow((1 << (2 * i + 1)) if side else 0, 1 << i, 0, (1 << (2 * i), side))
            for i in range(pairs) for side in (0, 1)]


def and_output(x, pairs):
    return sum(int((x >> (2 * i)) & 3 == 3) << i for i in range(pairs))


def phase(firsts, pairs):
    return Region(sum(((firsts >> i) & 1) << (2 * i) for i in range(pairs)),
                  tuple(1 << (2 * i + 1) for i in range(pairs)))


def and_checks():
    rng = Random(351329)
    checked = 0
    for pairs in (1, 2, 3, 4, 5, 8, 16, 32):
        source = and_rows(pairs)
        entire = Region(0, tuple(1 << i for i in range(2 * pairs)))
        global_rows = compile_rows(source, entire, pairs)
        common, conflict = gaussian_profile(global_rows, 0, 0)
        assert common is None and conflict is not None
        certifies(global_rows, 0, 0, conflict)
        assert conflict.bit_count() == 2
        if pairs <= 5:
            first_choices = range(1 << pairs)
            second_choices = list(range(1 << pairs))
        else:
            first_choices = [0, (1 << pairs) - 1, *(rng.randrange(1 << pairs) for _ in range(6))]
            second_choices = [0, (1 << pairs) - 1, *(rng.randrange(1 << pairs) for _ in range(30))]
        for first in first_choices:
            region = phase(first, pairs)
            candidate, actual = synthesize(source, region, pairs)
            assert candidate is not None and actual == pairs * (pairs + 1)
            for second in second_choices:
                x = region.point(second)
                y = apply_witness(candidate, pairs, second)
                assert y == and_output(x, pairs)
                assert all(row.holds(x, y) for row in source)
                checked += 1
        print(f"AND pairs={pairs}, input points={1 << (2 * pairs)}, "
              f"exact number of affine witness regions={1 << pairs}")
    print(f"affine partitions: checked witnesses={checked}")


def planted_large_region():
    rng = Random(28561)
    d, hidden, count = 64, 6, 200
    terms = [rng.randrange(1 << hidden) for _ in range(d + 1)]
    region = Region(0, tuple(1 << i for i in range(d)))
    source = []
    for _ in range(count):
        body = rng.randrange(1 << hidden)
        visible = sum(parity(body & terms[i + 1]) << i for i in range(d))
        source.append(GuardedRow(visible, body, parity(body & terms[0]),
                                 (rng.randrange(1, 1 << d), rng.randrange(2))))
    compiled = compile_rows(source, region, hidden)
    found, _ = gaussian_profile(compiled, 0, 0)
    assert found is not None and len(compiled) == count * d
    assert all(parity(eq.row & found) == eq.target for eq in compiled)
    for _ in range(500):
        x = rng.randrange(1 << d)
        y = apply_witness(found, hidden, x)
        assert all(row.holds(x, y) for row in source)
    print(f"planted dimension={d}, guarded equations={count}, unknowns={(d + 1) * hidden}, "
          f"compiled equations={len(compiled)}, sampled witness checks=500")


def main():
    random_cases()
    and_checks()
    planted_large_region()


if __name__ == "__main__":
    main()
