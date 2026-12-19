"""Recover local affine systems from CNF and project the recovered rows."""

from collections import defaultdict
from itertools import product
from random import Random

from affine_circuit_profile import indices, parity
from affine_contraction_experiment import quotient_row
from affine_volume_experiment import canonical, fits


def evaluate(clauses, value):
    return all(any(bool(value & (1 << label)) == sign for label, sign in clause)
               for clause in clauses)


def affine_table(points, width):
    """Return equations for the table, or None if the table is non-affine."""
    if not points:
        return ((0, 1),)
    anchor = min(points)
    directions = canonical((point ^ anchor, 0) for point in points)
    if len(points) != 1 << len(directions):
        return None
    return canonical((mask, parity(mask & anchor))
                     for mask in range(1 << width)
                     if all(not parity(mask & row) for row, _ in directions))


def compile_cnf(clauses, max_scope=3):
    """Dense label encoding and exact affine replacement by shared variable scope."""
    labels = sorted({label for clause in clauses for label, _ in clause})
    order = {label: index for index, label in enumerate(labels)}
    grouped = defaultdict(list)
    for clause in clauses:
        dense = tuple((order[label], sign) for label, sign in clause)
        scope = tuple(sorted({label for label, _ in dense}))
        grouped[scope].append(dense)
    rows, residual = [], []
    inspected = 0
    for scope, block in sorted(grouped.items()):
        if len(scope) > max_scope:
            residual.extend(block)
            continue
        local = {label: slot for slot, label in enumerate(scope)}
        compact = [tuple((local[label], sign) for label, sign in clause) for clause in block]
        values = 1 << len(scope)
        table = {x for x in range(values) if evaluate(compact, x)}
        inspected += values
        learned = affine_table(table, len(scope))
        if learned is None:
            residual.extend(block)
        else:
            for mask, bit in learned:
                rows.append((sum(1 << scope[slot] for slot in indices(mask)), bit))
    return labels, tuple(rows), residual, inspected


def project_rows(rows, retained):
    basis = canonical(rows)
    if basis is None:
        return ((0, 1),)
    return tuple((row, bit) for row, bit in basis if row >> retained == 0)


def entails(context, certificate):
    basis = canonical(context)
    if basis is None:
        return True
    echelon = {row.bit_length() - 1: (row, bit) for row, bit in basis}
    return all(quotient_row(row, bit, echelon) == (0, 0) for row, bit in certificate)


def xor_clauses(a, b, c):
    return (((a, True), (b, True), (c, False)),
            ((a, True), (b, False), (c, True)),
            ((a, False), (b, True), (c, True)),
            ((a, False), (b, False), (c, False)))


def parity_cnf(n):
    clauses = [((n, False),), ((2 * n, False),)]
    for i in range(n):
        clauses.extend(xor_clauses(n + i, i, n + i + 1))
    return clauses


def exact_block_checks():
    recognized = 0
    for membership in range(1 << 8):
        table = {x for x in range(8) if membership >> x & 1}
        expected = all(a ^ b ^ c in table for a, b, c in product(table, repeat=3))
        learned = affine_table(table, 3)
        assert (learned is not None) == expected
        if learned is not None:
            assert {x for x in range(8) if fits(learned, x)} == table
            recognized += 1
    print(f"all width-three relations checked=256; affine or empty={recognized}")


def random_checks():
    rng = Random(19961)
    checked = 0
    for _ in range(480):
        width = rng.randrange(1, 7)
        label_pool = sorted(rng.sample(range(50, 10000), width))
        clauses = [tuple((rng.choice(label_pool), rng.choice((True, False)))
                   for _ in range(rng.randrange(4))) for _ in range(rng.randrange(14))]
        labels, rows, residual, inspected = compile_cnf(clauses)
        renamed = {v: i for i, v in enumerate(labels)}
        dense = [tuple((renamed[v], sign) for v, sign in c) for c in clauses]
        assert inspected <= 8 * len(clauses)
        for value in range(1 << len(labels)):
            assert evaluate(dense, value) == (fits(rows, value) and evaluate(residual, value))
            checked += 1
        context = [(rng.randrange(1 << width), rng.randrange(2)) for _ in range(rng.randrange(8))]
        certificate = [(rng.randrange(1 << width), rng.randrange(2)) for _ in range(rng.randrange(8))]
        assert entails(context, certificate) == all(
            not fits(context, x) or fits(certificate, x) for x in range(1 << width))
        retained = rng.randrange(width + 1)
        keep_mask = (1 << retained) - 1
        expected = {x & keep_mask for x in range(1 << width) if fits(context, x)}
        projected = project_rows(context, retained)
        assert {x for x in range(1 << retained) if fits(projected, x)} == expected
    print(f"random CNFs and implication systems=480; input valuations checked={checked}")


def chain_checks():
    rng = Random(94561)
    for n in (1, 4, 8, 32, 128, 512):
        clauses = parity_cnf(n)
        rng.shuffle(clauses)
        # Large, sparse labels exercise dense renaming before bit-mask operations.
        clauses = [tuple((1000003 * label + 1301, sign) for label, sign in clause)
                   for clause in clauses]
        labels, recovered, residual, inspected = compile_cnf(clauses)
        projected = project_rows(recovered, n)
        assert len(labels) == 2 * n + 1 and not residual
        assert len(recovered) == n + 2
        assert inspected == 8 * n + 4
        assert projected == (((1 << n) - 1, 0),)
        print(f"parity chain bits={n}; source clauses={len(clauses)}; "
              f"local candidates={inspected}; projected rows={len(projected)}")


def and_graph_checks():
    local = {a | (b << 1) | ((a & b) << 2) for a, b in product((0, 1), repeat=2)}
    assert all(a ^ b ^ c not in local for a, b, c in product(local, repeat=3)
               if len({a, b, c}) == 3)
    for n in range(1, 6):
        total = 0
        for x in range(1 << (2 * n)):
            a, b = x & ((1 << n) - 1), x >> n
            point = x | ((a & b) << (2 * n))
            phase = [(1 << i, (a >> i) & 1) for i in range(n)]
            phase.extend((((1 << (2 * n + i)) | (((a >> i) & 1) << (n + i))), 0)
                         for i in range(n))
            assert fits(phase, point)
            total += 1
        print(f"AND graph gates={n}; graph points={total}; exact affine cover pieces={1 << n}")


def mismatch_checks():
    checked = 0
    for n in range(4):
        clauses = [tuple((4 * n + i, True) for i in range(n))]
        for a in range(n):
            b, reported, product_bit, different = n + a, 2 * n + a, 3 * n + a, 4 * n + a
            clauses.extend((((a, False), (b, False), (product_bit, True)),
                            ((a, True), (product_bit, False)),
                            ((b, True), (product_bit, False))))
            clauses.extend(xor_clauses(product_bit, reported, different))
        boundary_mask = (1 << n) - 1
        for visible in range(1 << (3 * n)):
            a = visible & boundary_mask
            b = (visible >> n) & boundary_mask
            reported = visible >> (2 * n)
            extends = any(evaluate(clauses, visible | (aux << (3 * n)))
                          for aux in range(1 << (2 * n)))
            assert extends == (a & b != reported)
            checked += 1
    print(f"mismatch CNF boundary assignments checked exhaustively={checked}")


if __name__ == "__main__":
    exact_block_checks()
    random_checks()
    chain_checks()
    and_graph_checks()
    mismatch_checks()
