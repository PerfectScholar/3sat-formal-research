"""Replay cut-rank formulas and the ordered linear representation for small CNFs."""

from random import Random


class RowBasis:
    """An echelon basis of GF(2) vectors represented by bit masks."""

    def __init__(self):
        self.rows = []
        self.pivots = {}

    def insert(self, row):
        while row:
            pivot = row.bit_length() - 1
            if pivot in self.pivots:
                row ^= self.rows[self.pivots[pivot]]
            else:
                self.pivots[pivot] = len(self.rows)
                self.rows.append(row)
                return

    def coordinates(self, row):
        result = 0
        while row:
            index = self.pivots[row.bit_length() - 1]
            row ^= self.rows[index]
            result ^= 1 << index
        return result


def indicator(assignment, edges):
    return all((assignment >> left | assignment >> right) & 1 for left, right in edges)


def pack_assignment(bits, variables):
    return sum(((bits >> index) & 1) << var for index, var in enumerate(variables))


def truth_rows(edges, left, right):
    """Enumerate the truth matrix directly from the original clauses."""
    columns = [pack_assignment(bits, right) for bits in range(1 << len(right))]
    for bits in range(1 << len(left)):
        assignment = pack_assignment(bits, left)
        yield sum(int(indicator(assignment | col, edges)) << j for j, col in enumerate(columns))


def matrix_rank(rows):
    basis = RowBasis()
    for row in rows:
        basis.insert(row)
    return len(basis.rows)


def add_neighborhood(unions, neighborhood):
    return unions | {current | neighborhood for current in unions}


def union_count(neighbors):
    unions = {0}
    for neighborhood in neighbors:
        unions = add_neighborhood(unions, neighborhood)
    return len(unions)


def brute_unions(neighbors):
    unions = set()
    for subset in range(1 << len(neighbors)):
        combined = 0
        for index, neighborhood in enumerate(neighbors):
            if subset >> index & 1:
                combined |= neighborhood
        unions.add(combined)
    return unions


def restrictions(row, bit, suffix_size):
    """Set the first unread variable and renumber the remaining suffix."""
    return sum(((row >> (2 * j + bit)) & 1) << j for j in range(1 << suffix_size))


def linear_layers(edges, order):
    """Build coordinates and transitions by enumerating the starting truth table."""
    full, = truth_rows(edges, (), order)
    current = RowBasis()
    current.insert(full)
    initial = current.coordinates(full)
    widths = [len(current.rows)]
    transitions = []
    for remaining in range(len(order) - 1, -1, -1):
        candidates = [[restrictions(row, bit, remaining) for row in current.rows] for bit in (0, 1)]
        following = RowBasis()
        for branch in candidates:
            for row in branch:
                following.insert(row)
        transitions.append([[following.coordinates(row) for row in branch] for branch in candidates])
        widths.append(len(following.rows))
        current = following
    return widths, transitions, initial


def linear_eval(transitions, state, order, assignment):
    for choices, var in zip(transitions, order, strict=True):
        images = choices[(assignment >> var) & 1]
        following = 0
        for index, image in enumerate(images):
            if state >> index & 1:
                following ^= image
        state = following
    return bool(state)


def verify():
    rng = Random(0xB1A7)
    union_updates = 0
    for _ in range(300):
        nleft, nright = rng.randrange(7), rng.randrange(7)
        neighbors = [rng.randrange(1 << nright) for _ in range(nleft)]
        edges = [(i, nleft + j) for i, group in enumerate(neighbors)
                 for j in range(nright) if group >> j & 1]
        assert matrix_rank(truth_rows(edges, range(nleft), range(nleft, nleft + nright))) == union_count(neighbors)
        unions = {0}
        for index, neighborhood in enumerate(neighbors):
            following = add_neighborhood(unions, neighborhood)
            assert following == brute_unions(neighbors[:index + 1])
            assert (following == unions) == (neighborhood in unions)
            assert len(unions) <= len(following) <= 2 * len(unions)
            unions = following
            union_updates += 1

    cuts = 0
    evaluations = 0
    for _ in range(150):
        pairs = rng.randrange(1, 6)
        edges = [(i, i + pairs) for i in range(pairs)]
        order = list(range(2 * pairs))
        rng.shuffle(order)
        widths, transitions, initial = linear_layers(edges, order)
        for cut, width in enumerate(widths):
            seen = set(order[:cut])
            crosses = sum((i in seen) != (j in seen) for i, j in edges)
            direct = matrix_rank(truth_rows(edges, order[:cut], order[cut:]))
            assert width == direct == (1 << crosses)
            cuts += 1
        for assignment in range(1 << len(order)):
            assert linear_eval(transitions, initial, order, assignment) == indicator(assignment, edges)
            evaluations += 1

    pairs = 8
    edges = [(i, i + pairs) for i in range(pairs)]
    grouped = list(range(2 * pairs))
    interleaved = [var for pair in edges for var in pair]
    grouped_rank = matrix_rank(truth_rows(edges, grouped[:pairs], grouped[pairs:]))
    interleaved_width = max(
        matrix_rank(truth_rows(edges, interleaved[:cut], interleaved[cut:]))
        for cut in range(len(interleaved) + 1)
    )
    assert (grouped_rank, interleaved_width) == (256, 2)
    assert union_count([1 << i for i in range(8)]) == 256
    assert union_count([(1 << (i + 1)) - 1 for i in range(8)]) == 9
    assert union_count([255] * 8) == 2
    print(f"Verified 300 bipartite instances, {union_updates} union updates, "
          f"{cuts} matching cuts, and {evaluations} compiled evaluations.")
    print(f"Eight disjoint clauses: split-cut rank {grouped_rank}, interleaved maximum rank {interleaved_width}.")
    print("Eight neighborhoods: disjoint rank 256, nested rank 9, identical rank 2.")


if __name__ == "__main__":
    verify()
