"""Replay the first-missed-clause edits and the complete phase-selection reduction."""

from itertools import combinations, product
from random import Random

from residual_interface_experiment import active_names, cone, encode, inspect, plan, scopes, truth
from residual_interface_units_experiment import close


def local_parts(key, side):
    opposite = active_names(key) - side
    labels = scopes(key)
    return (frozenset(row for row, used in labels.items() if used <= side),
            frozenset(row for row, used in labels.items() if used <= opposite))


def offered(key, side, first, last):
    seed_l, seed_r = plan(first), plan(last)
    p, _, _ = close(first, seed_l)
    q, _, _ = close(last, seed_r)
    open_rows = [row for row in key - first - last if not row & (p | q)]
    if not open_rows:
        return [(p, q)]
    first_miss = min(open_rows, key=lambda row: sorted(row, reverse=True))
    live_l, live_r = active_names(first), active_names(last)
    revised = []
    for variable, value in sorted(first_miss):
        if variable in side and variable in live_l:
            new_seed = {(v, s) for v, s in seed_l if v != variable} | {(variable, value)}
            revised.append((close(first, new_seed)[0], q))
        elif variable not in side and variable in live_r:
            new_seed = {(v, s) for v, s in seed_r if v != variable} | {(variable, value)}
            revised.append((p, close(last, new_seed)[0]))
    assert len(revised) <= len(first_miss)
    return revised


def check_pair(key, first, last, p, q, cap):
    if any(row.isdisjoint(p | q) for row in key - first - last):
        return None
    children = []
    for child, marked in ((first, p), (last, q)):
        assignment = dict(marked)
        if len(assignment) != len(marked):
            return None
        result = inspect(child, assignment, cap)
        if result is None or len(active_names(result[0])) >= len(active_names(child)):
            return None
        children.append(result[0])
    return tuple(children)


def attempt(key, side, cap):
    g, h = local_parts(key, side)
    candidates = offered(key, side, g, h)
    outcome = next((yes for p, q in candidates if (yes := check_pair(key, g, h, p, q, cap)) is not None), None)
    return outcome, len(candidates)


def verify_small():
    rng = Random(0x74A0)
    cubes = [dict(enumerate(a)) for a in product((0, 1), repeat=6)]
    accepted = checks = offers = 0
    for _ in range(160):
        key = encode(tuple(tuple((v, rng.randrange(2)) for v in rng.sample(range(6), rng.randrange(4)))
                           for _ in range(rng.randrange(14))))
        keysat = any(truth(key, a) for a in cubes)
        names = sorted(active_names(key))
        for width in range(len(names)+1):
            for subset in combinations(names, width):
                current, count = attempt(key, frozenset(subset), 4)
                checks += 1
                offers += count
                assert count <= 3
                if current is not None:
                    accepted += 1
                    assert keysat == all(any(truth(block, a) for a in cubes) for block in current)
                    assert sum(len(active_names(block)) for block in current) + 2 <= len(names)
    print(f"Checked {checks} partitions, {offers} offered phase pairs and {accepted} reductions against exact SAT.")


def disjoint_family(size):
    triples = [(4 + 2*i, 5 + 4*i, 7 + 4*i) for i in range(size)]
    rows = []
    for left, a, b in triples:
        rows.extend((((0,1),(2,1),(left,1)), ((1,1),(3,1),(a,1)), ((1,1),(3,1),(b,1)),
                     ((left,0),(a,0),(b,0))))
    key = encode(tuple(rows))
    side = cone(key, 0, 2, 1)
    assert side == frozenset({0,2} | {left for left, _, _ in triples})
    return key, side, triples


def verify_repairs():
    known = encode((((0,1),(1,1),(2,1)), ((3,1),(4,1),(5,1)), ((0,0),(3,0),(4,0))))
    a = cone(known, 0, 1, 1)
    f, g = local_parts(known, a)
    assert check_pair(known, f, g, close(f,plan(f))[0], close(g,plan(g))[0], 0) is None
    assert attempt(known, a, 0) == ((frozenset(), frozenset()), 3)
    for n in (1,2,4,8,32):
        key, side, triples = disjoint_family(n)
        g, h = local_parts(key, side)
        edited = {v for v,_,_ in triples}
        alternative = {(v,s) for v,s in plan(g) if v not in edited} | {(v,0) for v in edited}
        assert len({v for v,_ in alternative - plan(g)}) == n
        assert check_pair(key, g, h, alternative, plan(h), 0) == (frozenset(),frozenset())
        result, offered_count = attempt(key, side, 0)
        assert (result is not None) == (n == 1) and offered_count == 3
    print("The original six-name gap is repaired. Disjoint widths 2, 4, 8 and 32 each exceed one edit on the displayed partition.")


def embed(source):
    names = sorted({v for row in source for v,_ in row})
    carry = lambda lit: (2*lit[0]+4, lit[1])
    native = [((0,1),(2,1)), ((1,1),(3,1))]
    native.extend(((0,1),(2,1),(2*v+4,1)) for v in names)
    for index, (a,b,c) in enumerate(source):
        gate = 2*index+5
        native.extend(((carry(a),carry(b),(gate,1)), ((gate,0),carry(c)), ((1,1),(3,1),(gate,1))))
    return native


def verify_crossing_reduction():
    rng = Random(0x74B1)
    trials = no = 0
    for _ in range(160):
        source = [tuple((v, rng.randrange(2)) for v in rng.sample(range(5),3)) for _ in range(rng.randrange(28))]
        native = encode(embed(source))
        side = cone(native,0,2,1)
        assert side == {v for v in active_names(native) if v % 2 == 0}
        g, h = local_parts(native, side)
        assert g and h and all((0,1) in r for r in g) and all((1,1) in r for r in h)
        sat = False
        for values in product((0,1),repeat=5):
            orig = dict(enumerate(values))
            lift = {0:1,1:1,2:1,3:1} | {2*v+4:s for v,s in orig.items()}
            for i,(_,_,(v,s)) in enumerate(source):
                lift[2*i+5] = int(orig[v] == s)
            valid = all(any(orig[v] == s for v,s in clause) for clause in source)
            assert truth(native,lift) == valid
            # With disjoint ports the extension test is a conjunction of two-value tests.
            exists_port = True
            for (a,b,c) in source:
                exists_port &= any((orig[a[0]] == a[1] or orig[b[0]] == b[1] or z) and
                                   (not z or orig[c[0]] == c[1]) for z in (False,True))
            assert exists_port == valid
            sat |= valid
            trials += 1
        no += not sat
    print(f"Checked {trials} source assignments and both trivial local witnesses on 160 crossing reductions, {no} unsatisfiable.")


if __name__ == "__main__":
    verify_small()
    verify_repairs()
    verify_crossing_reduction()
