"""Replay midpoint coefficient lower bounds for monotone graph formulas."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from random import Random

from affine_stream_experiment import count_models


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


def adjacency(n, edges):
    neighbors = [0] * n
    for u, v in edges:
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
    return neighbors


def independently_count_prefix(n, prefix, live):
    neighbors = adjacency(n, prefix)
    independent = bytearray(1 << n)
    independent[0] = 1
    weights = Counter({0: 1})
    for selected in range(1, 1 << n):
        first = selected & -selected
        rest = selected ^ first
        if independent[rest] and not (neighbors[first.bit_length() - 1] & rest):
            independent[selected] = 1
            weights[selected & live] += 1
    return weights


def mobius(weights, live):
    coeff = dict(weights)
    for bit in bits(live):
        for rest in subsets(live ^ bit):
            key = rest | bit
            coeff[key] = coeff.get(key, 0) - coeff.get(rest, 0)
    return {key: value for key, value in coeff.items() if value}


def sparse_midpoint(n, order):
    """Specialize affine intersection and projection to coordinate-zero keys."""
    incidence = [0] * n
    for u, v in order:
        incidence[u] += 1
        incidence[v] += 1
    live = sum(1 << v for v, degree in enumerate(incidence) if degree)
    coeff = {0: 1 << (n - live.bit_count())}
    for u, v in order[: len(order) // 2]:
        removed = 0
        for endpoint in (u, v):
            incidence[endpoint] -= 1
            if not incidence[endpoint]:
                removed |= 1 << endpoint
        live ^= removed
        out = defaultdict(int)
        reject = (1 << u) | (1 << v)
        for key, value in coeff.items():
            out[key & live] += value << (removed & ~key).bit_count()
            meet = key | reject
            out[meet & live] -= value << (removed & ~meet).bit_count()
        coeff = {key: value for key, value in out.items() if value}
    return live, coeff


def induced_matching(candidates, neighbors):
    forbidden = 0
    result = []
    for u, v in candidates:
        endpoints = (1 << u) | (1 << v)
        if not (endpoints & forbidden):
            result.append((u, v))
            forbidden |= endpoints | neighbors[u] | neighbors[v]
    return result


def check_order(n, order, neighbors, expansion):
    split = len(order) // 2
    prefix = order[:split]
    live, coefficients = sparse_midpoint(n, order)
    retired = ((1 << n) - 1) ^ live
    assert live == sum(1 << v for v in {v for edge in order[split:] for v in edge})
    weights = independently_count_prefix(n, prefix, live)
    assert coefficients == mobius(weights, live)
    live_edges = [(1 << u) | (1 << v) for u, v in prefix if ((live >> u) & (live >> v)) & 1]
    for zeros in subsets(live):
        assert (weights[zeros] > 0) == all((zeros & edge) != edge for edge in live_edges)

    crosses = [(u, v) for u, v in prefix if ((retired >> u) ^ (retired >> v)) & 1]
    touching_retired = retired
    for bit in bits(retired):
        touching_retired |= neighbors[bit.bit_length() - 1]
    remaining = [(u, v) for u, v in prefix if not (touching_retired >> u & 1)
                 and not (touching_retired >> v & 1)]
    crossing = induced_matching(crosses, neighbors)
    separate = induced_matching(remaining, neighbors)

    if crossing:
        selected = 0
        hidden = 0
        for u, v in crossing:
            selected |= ((1 << u) | (1 << v)) & live
            hidden |= ((1 << u) | (1 << v)) & retired
        for bit in bits(hidden):
            assert not (neighbors[bit.bit_length() - 1] & hidden)
        for key in subsets(selected):
            coefficient = coefficients.get(key, 0)
            assert coefficient * (-1) ** key.bit_count() > 0

    if separate:
        pairs = [(1 << u) | (1 << v) for u, v in separate]
        selected = sum(pairs)
        scale = weights[0]
        assert scale > 0
        for zeros in subsets(selected):
            hits_pair = any((zeros & pair) == pair for pair in pairs)
            assert weights[zeros] == (0 if hits_pair else scale)
        for subset in range(1 << len(pairs)):
            key = sum(pair for i, pair in enumerate(pairs) if (subset >> i) & 1)
            assert coefficients[key] == (-1) ** subset.bit_count() * scale

    degree = max(mask.bit_count() for mask in neighbors)
    epsilon = Fraction(1, 32 * degree * (degree + 1))
    conflict_bound = 2 * degree * (degree + 1)
    if retired.bit_count() >= epsilon * n:
        assert len(crosses) >= expansion * min(live.bit_count(), retired.bit_count())
        assert conflict_bound * len(crossing) >= len(crosses)
        assert len(crossing) >= expansion * epsilon * n / conflict_bound
    elif n >= 16:
        assert len(remaining) >= Fraction(n, 8)
        assert conflict_bound * len(separate) >= len(remaining)
    assert len(coefficients) >= 1 << max(len(crossing), len(separate))
    return len(coefficients), bool(crossing), bool(separate)


def edge_expansion(n, neighbors):
    full = (1 << n) - 1
    return min(
        Fraction(sum((neighbors[bit.bit_length() - 1] & (full ^ side)).bit_count()
                     for bit in bits(side)), side.bit_count())
        for side in range(1, full)
        if side.bit_count() <= n // 2
    )


def run_graph(name, n, edges, orders, generic_checks=0):
    neighbors = adjacency(n, edges)
    assert all(neighbors)
    expansion = edge_expansion(n, neighbors)
    assert expansion > 0
    expected = independently_count_prefix(n, edges, 0)[0]
    counts = []
    crossing_cases = separate_cases = 0
    for i, order in enumerate(orders):
        support, crossing, separate = check_order(n, order, neighbors, expansion)
        counts.append(support)
        crossing_cases += crossing
        separate_cases += separate
        if i < generic_checks:
            formula = [((1 << u, 1), (1 << v, 1)) for u, v in order]
            total, peak, _, _ = count_models(formula, n, audit=False)
            assert total == expected
            assert peak >= support
    print(f"{name}: orders={len(counts)}, expansion={expansion}, "
          f"midpoint keys={min(counts)}..{max(counts)}, "
          f"crossing certificates={crossing_cases}, live certificates={separate_cases}, "
          f"affine replays={generic_checks}")


def sampled_orders(edges, count, seed):
    rng = Random(seed)
    yield sorted(edges)
    yield sorted(edges, key=lambda edge: edge[1])
    yield sorted(edges, key=lambda edge: edge[0] ^ edge[1])
    for _ in range(count):
        order = list(edges)
        rng.shuffle(order)
        yield order


def main():
    complete = tuple(combinations(range(4), 2))
    run_graph("K4, exhaustive", 4, complete, permutations(complete), generic_checks=12)
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(i, i + 5) for i in range(5)] +
                [(i + 5, (i + 2) % 5 + 5) for i in range(5)])
    run_graph("Petersen", 10, petersen, sampled_orders(petersen, 100, 730), generic_checks=6)
    cube = [(u, u | bit) for u in range(16) for bit in (1, 2, 4, 8) if not (u & bit)]
    run_graph("4-cube", 16, cube, sampled_orders(cube, 60, 731), generic_checks=4)


if __name__ == "__main__":
    main()
