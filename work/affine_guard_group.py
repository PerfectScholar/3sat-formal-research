"""Incrementally merge affine systems that use the same selector row."""

from random import Random

from affine_overlap_compression import accepted, compile_overlap, unit_rejections
from affine_paired_cover import dot
from affine_volume_experiment import canonical, fits


class RowBasis:
    """An echelon basis for equations and one sticky contradiction flag."""

    def __init__(self):
        self.pivots = {}
        self.inconsistent = False

    def extend(self, equations):
        for row, value in equations:
            if self.inconsistent:
                return
            while row:
                pivot = row.bit_length() - 1
                old = self.pivots.get(pivot)
                if old is None:
                    self.pivots[pivot] = row, value
                    break
                row ^= old[0]
                value ^= old[1]
            else:
                self.inconsistent = bool(value)

    def snapshot(self):
        if self.inconsistent:
            return None
        return tuple(self.pivots[i] for i in sorted(self.pivots))


def compile_branches(zero, one):
    if zero is None and one is None:
        return [()]
    if zero is None or one is None:
        return unit_rejections(one if zero is None else zero)
    return compile_overlap(zero, one)[0]


class GuardGroup:
    """Retain exactly the current zero and one systems for one selector."""

    def __init__(self, selector, shared=()):
        self.selector = selector
        self.systems = (RowBasis(), RowBasis())
        for bit, system in enumerate(self.systems):
            system.extend(((selector, bit),))
            system.extend(shared)

    def add(self, on_zero, on_one):
        for system, added in zip(self.systems, (on_zero, on_one)):
            system.extend(added)

    def compile(self):
        return compile_branches(*(system.snapshot() for system in self.systems))

    def forget(self):
        """Project out a selector that is a coordinate bit."""
        selector = self.selector
        if not selector or selector & (selector - 1):
            raise ValueError("forget expects the selector to be a coordinate")
        projected = []
        for bit, system in enumerate(self.systems):
            equations = system.snapshot()
            if equations is None:
                projected.append(None)
            else:
                projected.append(canonical(
                    (row & ~selector, value ^ (bit if row & selector else 0))
                    for row, value in equations))
        return compile_branches(*projected)


def original_accepts(selector, shared, prefix, point):
    return fits(shared, point) and all(fits(factor[dot(selector, point)], point) for factor in prefix)


def random_checks():
    rng = Random(32317)
    tested = projected = feasible_prefixes = 0
    for _ in range(400):
        width = rng.randrange(1, 9)
        selector = rng.randrange(1, 1 << width)
        if rng.randrange(2):
            selector = 1 << (width - 1)
        coordinate = selector & (selector - 1) == 0

        def equations(count):
            return tuple((rng.randrange(1 << width), rng.randrange(2)) for _ in range(count))

        shared = equations(rng.randrange(3))
        group = GuardGroup(selector, shared)
        inputs = [(equations(rng.randrange(4)), equations(rng.randrange(4)))
                  for _ in range(rng.randrange(9))]
        prefix = []
        accumulated = [list(shared) + [(selector, bit)] for bit in (0, 1)]
        for factor in inputs:
            prefix.append(factor)
            group.add(*factor)
            for equations_slot, added in zip(accumulated, factor):
                equations_slot.extend(added)
            output = group.compile()
            rank = len(canonical((row, 0) for system in accumulated for row, _ in system))
            assert len(output) <= max(1, rank)
            if all(system.snapshot() is not None for system in group.systems):
                assert len(output) + 1 == rank
                feasible_prefixes += 1
            for point in range(1 << width):
                assert accepted(output, point) == original_accepts(selector, shared, prefix, point)
                tested += 1
            if coordinate:
                result = group.forget()
                for point in range(1 << width):
                    if point & selector:
                        continue
                    possible = (original_accepts(selector, shared, prefix, point) or
                                original_accepts(selector, shared, prefix, point | selector))
                    assert possible == accepted(result, point)
                    projected += 1
    print(f"random groups=400, prefix assignments={tested}, projected assignments={projected}, "
          f"prefixes with both branches feasible={feasible_prefixes}")


def repeat_checks():
    rng = Random(8102764)
    private = 32
    selector = 1 << (2 * private)
    width = 2 * private + 1
    group = GuardGroup(selector)
    for i in range(private):
        group.add(((1 << i, 0),), ((1 << (private + i), 0),))
    assert len(group.compile()) == 2 * private
    visits = 0
    max_length = 0
    for prefix in range(1, 2049):
        # Each phase receives a new source equation from its existing span.
        on_zero = rng.randrange(1 << private)
        on_one = rng.randrange(1 << private) << private
        group.add(((on_zero, 0),), ((on_one, 0),))
        if prefix in (1, 32, 256, 2048):
            state = group.compile()
            max_length = max(max_length, len(state))
            assert len(state) == 2 * private
            for _ in range(100):
                point = rng.randrange(1 << width)
                assert accepted(state, point) == (
                    point & (((1 << private) - 1) << (private if point & selector else 0)) == 0)
                visits += 1
    projected = group.forget()
    assert len(projected) < private * private
    print(f"large shared group: factors={private + 2048}, raw branch equations={2 * (private + 2048)}, "
          f"retained clauses={max_length}, after forgetting selector={len(projected)}, "
          f"retained checks={visits}")


def independent_groups():
    for size in (2, 4, 8, 16, 32):
        factored = []
        for i in range(size):
            group = GuardGroup(1 << (2 * size + i))
            group.add(((1 << (2 * i), 0),), ((1 << (2 * i + 1), 0),))
            result = group.forget()
            assert len(result) == 1
            factored.extend(result)
        if size <= 8:
            count = sum(accepted(factored, point) for point in range(1 << (2 * size)))
            assert count == 3 ** size
        lower_bound = -(-(3 ** size) // (2 ** size))
        print(f"independent groups={size}, factored clauses={len(factored)}, "
              f"explicit affine union lower bound={lower_bound}")


def main():
    random_checks()
    repeat_checks()
    independent_groups()


if __name__ == "__main__":
    main()
