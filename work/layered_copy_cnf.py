"""Check bounded affine observations and global implication contraction."""

from dataclasses import dataclass
from itertools import combinations
from random import Random

from affine_hull_propagation import envelope
from local_affine_recognition import evaluate


@dataclass(frozen=True)
class Instance:
    cycle_leg: int
    clauses: tuple
    layers: tuple[int | None, ...]
    edges: tuple[tuple[int, int], ...]
    root: tuple[int, ...]
    locations: tuple
    polarity: dict[int, bool]


def encode(source, original_count, cap):
    """Each literal occurrence has two directed paths of cap + 1 edges."""
    leg = cap + 1
    root = list(range(original_count))
    locations = [None] * original_count
    clauses, layers, edges = [], [], []
    polarity = {}
    for row in source:
        assert len(row) == 3
        rewritten = []
        for variable, sign in row:
            occ = len(root)
            root.append(variable)
            locations.append(None)
            polarity[occ] = sign
            rewritten.append((occ, sign))
            for a, b in ((variable, occ), (occ, variable)):
                arm = [a]
                for position in range(1, leg):
                    arm.append(len(root))
                    root.append(variable)
                    locations.append((a, b, position))
                arm.append(b)
                for layer, (left, right) in enumerate(zip(arm, arm[1:])):
                    edges.append((left, right))
                    clauses.append(((left, False), (right, True)))
                    layers.append(layer)
        clauses.append(tuple(rewritten))
        layers.append(None)
    return Instance(leg, tuple(clauses), tuple(layers), tuple(edges),
                    tuple(root), tuple(locations), polarity)


def prove_sample(instance, selection):
    """Construct a pair of satisfying assignments for each coordinate direction."""
    checked = [instance.clauses[i] for i in selection]
    used = {instance.layers[i] for i in selection}
    cut = next(i for i in range(instance.cycle_leg) if i not in used)
    owners, ranks = [], []
    for vertex, location in enumerate(instance.locations):
        if location is None:
            owner, position = vertex, 0
        else:
            a, b, position = location
            owner = a if position <= cut else b
        owners.append(owner)
        ranks.append((position - cut - 1) % instance.cycle_leg)
    for i, clause in zip(selection, checked, strict=True):
        if instance.layers[i] is not None:
            (left, _), (right, _) = clause
            assert owners[left] == owners[right] and ranks[left] < ranks[right]
    saved = [(int(instance.polarity.get(owner, False)) << i)
             for i, owner in enumerate(owners)]
    for pivot, (owner, rank) in enumerate(zip(owners, ranks, strict=True)):
        low = sum((int(rank < ranks[i]) << i) if owner == other else saved[i]
                  for i, other in enumerate(owners))
        high = low | (1 << pivot)
        assert low ^ high == 1 << pivot
        assert evaluate(checked, low) and evaluate(checked, high)


def brute_local_full_hull(clauses):
    labels = sorted({v for clause in clauses for v, _ in clause})
    dense = {x: k for k, x in enumerate(labels)}
    translated = [tuple((dense[v], sign) for v, sign in clause) for clause in clauses]
    allowed = {x for x in range(1 << len(labels)) if evaluate(translated, x)}
    return len(envelope(allowed)) == 1 << len(labels)


def bounded_checks():
    source = [((0, True),) * 3, ((0, False),) * 3]
    checked = 0
    for cap in (1, 2):
        instance = encode(source, 1, cap)
        for size in range(cap + 1):
            for group in combinations(range(len(instance.clauses)), size):
                assert brute_local_full_hull([instance.clauses[i] for i in group])
                checked += 1
    rng = Random(38161)
    certified = 0
    for cap in (3, 5, 8, 16):
        instance = encode(source, 1, cap)
        for _ in range(80):
            group = rng.sample(range(len(instance.clauses)), cap)
            prove_sample(instance, group)
            if cap == 3:
                assert brute_local_full_hull([instance.clauses[i] for i in group])
            certified += 1
    print(f"exhaustive clause-family samples={checked}; constructive full-span samples={certified}")


def strongly_connected(count, edges):
    """Return the SCC ID of every vertex and the two-pass edge-visit count."""
    outgoing, incoming = [[] for _ in range(count)], [[] for _ in range(count)]
    for a, b in edges:
        outgoing[a].append(b)
        incoming[b].append(a)
    visited = set()
    finished = []
    inspected = 0
    for root in range(count):
        if root in visited:
            continue
        visited.add(root)
        active = [(root, iter(outgoing[root]))]
        while active:
            vertex, remaining = active[-1]
            neighbor = next(remaining, None)
            if neighbor is None:
                finished.append(vertex)
                active.pop()
            else:
                inspected += 1
                if neighbor not in visited:
                    visited.add(neighbor)
                    active.append((neighbor, iter(outgoing[neighbor])))
    component = [-1] * count
    for root in reversed(finished):
        if component[root] >= 0:
            continue
        component[root] = root
        active = [root]
        while active:
            vertex = active.pop()
            for neighbor in incoming[vertex]:
                inspected += 1
                if component[neighbor] < 0:
                    component[neighbor] = root
                    active.append(neighbor)
    return component, inspected


def contract(clauses, variable_count):
    """Find copy equalities from binary clauses in the raw input alone."""
    edges = []
    for clause in clauses:
        if len(clause) == 2 and clause[0][1] != clause[1][1]:
            first, second = clause
            antecedent, consequent = (second, first) if first[1] else (first, second)
            edges.append((antecedent[0], consequent[0]))
    components, edge_visits = strongly_connected(variable_count, edges)
    representatives = {}
    for vertex, cid in enumerate(components):
        representatives.setdefault(cid, vertex)
    renamed = tuple(representatives[cid] for cid in components)
    reduced = []
    for clause in clauses:
        folded = tuple((renamed[label], sign) for label, sign in clause)
        if len(folded) == 2 and folded[0][0] == folded[1][0] and folded[0][1] != folded[1][1]:
            continue
        reduced.append(folded)
    return tuple(reduced), renamed, edge_visits


def scc_checks():
    rng = Random(21900)
    assignments = 0
    for _ in range(100):
        labels, rows, cap = rng.randrange(1, 6), rng.randrange(1, 9), rng.randrange(1, 8)
        source = tuple(tuple((rng.randrange(labels), rng.choice((True, False)))
                             for _ in range(3)) for _ in range(rows))
        instance = encode(source, labels, cap)
        recovered, renamed, visits = contract(instance.clauses, len(instance.root))
        assert renamed == instance.root
        assert recovered == source and visits == len(instance.edges) * 2
        assert len(instance.clauses) == rows * (1 + 6 * (cap + 1))
        for assignment in range(1 << labels):
            lifted = sum(((assignment >> root) & 1) << i for i, root in enumerate(instance.root))
            assert evaluate(instance.clauses, lifted) == evaluate(source, assignment)
            assignments += 1
    original_count, rows, cap = 73, 100, 32
    source = tuple(tuple((rng.randrange(original_count), rng.choice((True, False)))
                         for _ in range(3)) for _ in range(rows))
    example = encode(source, original_count, cap)
    shuffled = list(example.clauses)
    rng.shuffle(shuffled)
    recovered, renamed, visits = contract(shuffled, len(example.root))
    assert renamed == example.root and sorted(recovered) == sorted(source)
    print(f"random contraction cases=100; retained assignments={assignments}")
    print(f"stretched example clauses={len(example.clauses)}; edges={len(example.edges)}; "
          f"two-pass edge visits={visits}; recovered clauses={len(recovered)}")


def graph_hull_checks():
    rng = Random(728914)
    for _ in range(240):
        width = rng.randrange(1, 8)
        edges = [(u, v) for u in range(width) for v in range(width) if rng.randrange(5) == 0]
        classes, visits = strongly_connected(width, edges)
        assert visits == 2 * len(edges)
        points = {value for value in range(1 << width)
                  if all(not value & (1 << u) or value & (1 << v) for u, v in edges)}
        same_component = [(u, v) for u, v in combinations(range(width), 2)
                          if classes[u] == classes[v]]
        expected = {value for value in range(1 << width)
                    if all(((value >> u) ^ (value >> v)) & 1 == 0 for u, v in same_component)}
        assert envelope(points) == expected
        clauses = [((u, False), (v, True)) for u, v in edges]
        clauses.extend(tuple((rng.randrange(width), rng.choice((False, True))) for _ in range(3))
                       for _ in range(4))
        reduced, rename, _ = contract(clauses, width)
        for value in range(1 << width):
            lifted = sum(((value >> owner) & 1) << i for i, owner in enumerate(rename))
            assert evaluate(clauses, lifted) == evaluate(reduced, value)
            if evaluate(clauses, value):
                assert value == lifted
    print("arbitrary implication graph hulls cross-checked exhaustively=240")


if __name__ == "__main__":
    bounded_checks()
    scc_checks()
    graph_hull_checks()
