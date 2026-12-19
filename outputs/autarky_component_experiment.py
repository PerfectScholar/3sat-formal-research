"""Replay directed support decomposition on witness states and connected fixtures."""

from itertools import product

from autarky_activation_experiment import autarky, partials
from autarky_conflict_experiment import all_marks, conflicts, fixtures, names
from autarky_memo_experiment import worklist
from autarky_probe_experiment import buffered, probe_normalize


def components(formula, allowed):
    forward = {mark: set() for mark in allowed}
    backward = {mark: set() for mark in allowed}
    for clause in formula:
        heads = set(clause)
        sources = {(v, 1 - s) for v, s in clause} - heads
        for source in sources & allowed:
            for target in heads & allowed:
                forward[source].add(target)
                backward[target].add(source)

    def reach(edges, root):
        seen = {root}
        pending = [root]
        while pending:
            new = edges[pending.pop()] - seen
            seen.update(new)
            pending.extend(new)
        return seen

    unseen = set(allowed)
    parts = []
    while unseen:
        start = min(unseen)
        part = frozenset(reach(forward, start) & reach(backward, start))
        parts.append(part)
        unseen.difference_update(part)
    return sorted(parts, key=max)


def component_search(formula, eligible=None):
    eligible = all_marks(formula) if eligible is None else eligible
    parts = components(formula, probe_normalize(formula, eligible))
    total = 0
    for part in parts:
        pending, seen = [part], {part}
        expansions = 0
        while pending:
            state = probe_normalize(formula, pending.pop())
            expansions += 1
            pieces = components(formula, state)
            if len(pieces) >= 2:
                children = pieces
            elif not state:
                children = ()
            else:
                live = conflicts(formula, state)
                if not live:
                    return True, total + expansions
                children = [probe_normalize(formula, state - {(live[0], s)}) for s in (1, 0)]
            for child in children:
                if child not in seen:
                    seen.add(child)
                    pending.append(child)
        assert expansions <= 2 ** len(part)
        total += expansions
    return False, total


def chained_buffered(n):
    blocks = [
        tuple(tuple((v + 4 * i, s) for v, s in clause) for clause in buffered(1))
        for i in range(n)
    ]
    prefix = tuple(clause for block in blocks for clause in block[:2])
    bodies = tuple(clause for block in blocks for clause in block[2:])
    bridges = tuple(((4 * i + 1, 1), (4 * i + 5, 1)) for i in range(n - 1))
    return prefix + bodies + bridges


def verify():
    checked = 0
    for formula in fixtures():
        marks = sorted(all_marks(formula))
        witnesses = [
            frozenset(a.items())
            for a in partials(names(formula))
            if autarky(formula, a)
        ]
        for bits in product((0, 1), repeat=len(marks)):
            allowed = frozenset(mark for mark, bit in zip(marks, bits) if bit)
            expected = any(witness <= allowed for witness in witnesses)
            pieces = components(formula, allowed)
            assert expected == any(witness <= part for witness in witnesses for part in pieces)
            assert component_search(formula, allowed)[0] == expected
            checked += 1

    counts = []
    for n in range(1, 8):
        formula = chained_buffered(n)
        mark_set = probe_normalize(formula, all_marks(formula))
        assert sorted(map(len, components(formula, mark_set))) == [7] * n
        ordinary, seen = worklist(formula, normalize=probe_normalize)
        divided, keys = component_search(formula)
        assert not ordinary and not divided
        assert len(seen) >= 2 ** n
        assert keys == 4 * n
        counts.append(len(seen))

    for n in range(7):
        formula = buffered(n)
        _, states = worklist(formula, normalize=probe_normalize)
        assert all(components(formula, state) == ([state] if state else []) for state in states)
        assert component_search(formula) == (False, len(states))

    print(f"Checked directed component restriction and the solver on {checked} eligibility states.")
    print(f"Chained buffered n=1..7: original keys {counts}, component keys {[4 * i for i in range(1, 8)]}.")
    print("The original single core retained one component at every nonempty tested key.")


if __name__ == "__main__":
    verify()
