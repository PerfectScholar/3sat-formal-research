"""Replay cut-rank restrictions, greedy selection, and ternary padding."""

from itertools import combinations
from random import Random

from linear_residual_order import indicator, matrix_rank, truth_rows


def hypercube(dimension):
    return [(vertex, vertex ^ (1 << dimension_bit))
            for vertex in range(1 << dimension)
            for dimension_bit in range(dimension)
            if not (vertex >> dimension_bit) & 1]


def neighborhoods(vertices, edges):
    adjacent = [set() for _ in range(vertices)]
    for left, right in edges:
        adjacent[left].add(right)
        adjacent[right].add(left)
    return adjacent


def cut_edges(edges, seen):
    return [(u, v) if u in seen else (v, u) for u, v in edges if (u in seen) != (v in seen)]


def induced_pairs(crossing, adjacent):
    blocked = set()
    pairs = []
    for left, right in crossing:
        if left not in blocked and right not in blocked:
            pairs.append((left, right))
            blocked.update({left, right}, adjacent[left], adjacent[right])
    return pairs


def check_cut(vertices, edges, adjacent, seen):
    crossing = cut_edges(edges, seen)
    pairs = induced_pairs(crossing, adjacent)
    degree = max(map(len, adjacent), default=0)
    cap = 2 * (degree + 1) * degree
    assert len(crossing) <= cap * len(pairs)
    endpoints = {vertex for edge in pairs for vertex in edge}
    local = {frozenset(e) for e in edges if set(e) <= endpoints}
    assert len(endpoints) == 2 * len(pairs)
    assert local == {frozenset(e) for e in pairs}
    if vertices <= 8:
        right = sorted(set(range(vertices)) - seen)
        actual = matrix_rank(truth_rows(edges, sorted(seen), right))
        assert actual >= 1 << len(pairs)
    return len(crossing), len(pairs)


def padded_clauses(edges, padding):
    return [((u, 1), (v, 1), (padding, sign)) for u, v in edges for sign in (0, 1)]


def padded_indicator(assignment, clauses):
    return all(any((assignment >> var) & 1 == truth for var, truth in clause) for clause in clauses)


def verify():
    rng = Random(0xC07)
    tested_cuts = 0
    padded_checks = 0
    for _ in range(100):
        size = rng.randrange(0, 9)
        vertices = range(size)
        edges = [(i, j) for i, j in combinations(vertices, 2) if rng.randrange(4) == 0]
        adjacent = neighborhoods(size, edges)
        for bits in range(1 << size):
            check_cut(size, edges, adjacent, {i for i in vertices if bits >> i & 1})
            tested_cuts += 1
        padded = padded_clauses(edges, size)
        assert all(len({var for var, _ in clause}) == 3 for clause in padded)
        for bits in range(1 << (size + 1)):
            assert padded_indicator(bits, padded) == indicator(bits, edges)
            padded_checks += 1

    complete_bipartite = [(u, v) for u in (0, 1) for v in (2, 3)]
    with_internal_edge = [(0, 2), (1, 3), (0, 1)]
    assert matrix_rank(truth_rows(complete_bipartite, (0, 1), (2, 3))) == 2
    assert matrix_rank(truth_rows(with_internal_edge, (0, 1), (2, 3))) == 3

    vertices = 16
    edges = hypercube(4)
    adjacent = neighborhoods(vertices, edges)
    all_balanced = [check_cut(vertices, edges, adjacent, set(side))
                    for side in combinations(range(vertices), vertices // 2)]
    min_crossing = min(crossing for crossing, _ in all_balanced)
    assert min_crossing == 8

    vertices = 256
    edges = hypercube(8)
    adjacent = neighborhoods(vertices, edges)
    arbitrary = [check_cut(vertices, edges, adjacent, set(rng.sample(range(vertices), vertices // 2)))
                 for _ in range(150)]
    coordinate = check_cut(vertices, edges, adjacent, set(range(vertices // 2)))
    assert coordinate == (128, 64)
    print(f"Verified {tested_cuts} exact-rank cuts and {padded_checks} padded truth evaluations.")
    print("Ordinary matchings with extra crossing or internal edges give ranks 2 and 3.")
    print(f"Minimum crossing size in all {len(all_balanced)} balanced 4-cube cuts: {min_crossing}.")
    print(f"Minimum greedy matching size over 150 sampled balanced 8-cube cuts: {min(k for _, k in arbitrary)}.")
    print(f"8-cube coordinate cut: {coordinate[0]} crossings, induced-matching rank bound 2^{coordinate[1]}.")


if __name__ == "__main__":
    verify()
