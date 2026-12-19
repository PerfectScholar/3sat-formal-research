"""Replay raw-degree polynomial-calculus traces across the monitor reduction."""

from itertools import product
from random import Random

from local_affine_recognition import evaluate
from ternary_selector_hull import encode_probe


ZERO = frozenset()
ONE = frozenset(((),))


def variable(label):
    return frozenset(((label,),))


def multiply(left, right):
    result = set()
    for a in left:
        for b in right:
            result.symmetric_difference_update((tuple(sorted(a + b)),))
    return frozenset(result)


def normalize(poly):
    result = set()
    for term in poly:
        result.symmetric_difference_update((tuple(sorted(set(term))),))
    return frozenset(result)


def degree(poly):
    return max(map(len, poly), default=0)


def product_polynomials(factors):
    result = ONE
    for factor in factors:
        result = multiply(result, factor)
    return result


def false_factor(atom):
    label, sign = atom
    return variable(label) ^ (ONE if sign else ZERO)


def clause_poly(row):
    return product_polynomials(map(false_factor, row))


class Trace:
    def __init__(self, rows, bound):
        self.rows = rows
        self.bound = bound
        self.lines = []

    def polynomial(self, index):
        assert 0 <= index < len(self.lines)
        return self.lines[index][2]

    def emit(self, operation, args, expected=None):
        if operation == "input":
            poly = self.rows[args[0]]
        elif operation == "zero":
            poly = ZERO
        elif operation == "add":
            poly = self.polynomial(args[0]) ^ self.polynomial(args[1])
        elif operation == "mul":
            poly = multiply(variable(args[0]), self.polynomial(args[1]))
        else:
            assert operation == "normalize"
            poly = args[1]
            assert normalize(self.polynomial(args[0])) == normalize(poly)
        assert degree(poly) <= self.bound
        assert expected is None or poly == expected
        self.lines.append((operation, args, poly))
        return len(self.lines) - 1

    def times_factor(self, factor, index):
        if factor == ZERO:
            return self.emit("zero", ())
        if factor == ONE:
            return index
        (one_term,) = factor - ONE
        (label,) = one_term
        changed = self.emit("mul", (label, index))
        if ONE <= factor:
            return self.emit("add", (index, changed))
        return changed


def source_trace(source, width):
    trace = Trace(tuple(map(clause_poly, source)), width + 3)
    axioms = [trace.emit("input", (c,)) for c in range(len(source))]
    total = trace.emit("zero", ())
    for x in range(1 << width):
        clause = next(c for c, row in enumerate(source) if not evaluate((row,), x))
        line = axioms[clause]
        factors = [variable(v) ^ (ZERO if x >> v & 1 else ONE) for v in range(width)]
        for factor in factors:
            line = trace.times_factor(factor, line)
        point = trace.emit("normalize", (line, product_polynomials(factors)))
        total = trace.emit("add", (total, point))
    assert trace.polynomial(total) == ONE
    return trace, total


def lift_trace(source, width, trace):
    encoded = Trace(tuple(map(clause_poly, encode_probe(source, width))), max(6, trace.bound + 2))
    a, b = width, width + 1
    monitor = multiply(variable(a), variable(b))
    prepared = []
    for c, row in enumerate(source):
        first = len(encoded.lines)
        A, B, C = (encoded.emit("input", (2 + 3 * c + i,)) for i in range(3))
        U0, U1, U2 = map(false_factor, row)
        noU = ONE ^ variable(width + 4 + 2 * c)
        pathB = encoded.emit("mul", (b, encoded.emit("mul", (a, B))))
        pathA = encoded.times_factor(noU, encoded.times_factor(U0, A))
        partial = encoded.emit("add", (pathB, pathA))
        left = encoded.times_factor(U2, encoded.times_factor(U1, partial))
        right = encoded.times_factor(U0, encoded.emit("mul", (b, encoded.emit("mul", (a, C)))))
        prepared.append(encoded.emit("add", (left, right), multiply(monitor, clause_poly(row))))
        assert len(encoded.lines) - first <= 19
    mapped = []
    for op, args, poly in trace.lines:
        expected = multiply(monitor, poly)
        if op == "input":
            line = prepared[args[0]]
        elif op == "zero":
            line = encoded.emit(op, ())
        elif op == "add":
            line = encoded.emit(op, (mapped[args[0]], mapped[args[1]]))
        elif op == "mul":
            line = encoded.emit(op, (args[0], mapped[args[1]]))
        else:
            line = encoded.emit(op, (mapped[args[0]], expected))
        assert encoded.polynomial(line) == expected
        mapped.append(line)
    assert len(encoded.lines) <= len(trace.lines) + 19 * len(source)
    return encoded, mapped


def activation(source, width):
    variables = [variable(v) for v in range(width)] + [ONE, ONE, ZERO]
    for row in source:
        variables.extend((ONE, false_factor(row[0])))
    return variables


def substitute(poly, variables):
    value = ZERO
    for term in poly:
        value ^= product_polynomials(variables[v] for v in term)
    return value


def specialize_trace(source, width, trace):
    result = Trace(tuple(map(clause_poly, source)), trace.bound)
    factors = activation(source, width)
    mapped = []
    for op, args, poly in trace.lines:
        start = len(result.lines)
        expected = substitute(poly, factors)
        if op == "input":
            clause = args[0]
            if clause >= 2 and (clause - 2) % 3 == 2:
                line = result.emit("input", ((clause - 2) // 3,), expected)
            else:
                line = result.emit("normalize", (result.emit("zero", ()), expected))
        elif op == "zero":
            line = result.emit(op, ())
        elif op == "add":
            line = result.emit(op, (mapped[args[0]], mapped[args[1]]), expected)
        elif op == "mul":
            line = result.times_factor(factors[args[0]], mapped[args[1]])
        else:
            line = result.emit(op, (mapped[args[0]], expected))
        assert result.polynomial(line) == expected
        assert len(result.lines) - start <= 2
        mapped.append(line)
    return result, mapped


def main():
    rng = Random(28607)
    counts = []
    for width in (1, 2, 3):
        for _ in range(6):
            blockers = []
            for signs in product((False, True), repeat=width):
                row = list(enumerate(signs))
                row += [rng.choice(row) for _ in range(3 - width)]
                rng.shuffle(row)
                blockers.append(tuple(row))
            rng.shuffle(blockers)
            source = tuple(blockers)
            original, one = source_trace(source, width)
            warm, mapped = lift_trace(source, width, original)
            monitor = multiply(variable(width), variable(width + 1))
            assert warm.polynomial(mapped[one]) == monitor
            recovered, back = specialize_trace(source, width, warm)
            assert recovered.polynomial(back[mapped[one]]) == ONE
            counts.append((len(original.lines), len(warm.lines), len(recovered.lines)))
    print(f"{len(counts)} complete trace round trips with exact rule replay.")
    print("Source, lift, and restriction line counts by width:", counts[0], counts[6], counts[12])
    for n in (2, 4, 8, 12):
        width = n + 1
        source = tuple(((v, True), (n, False), (n, False)) for v in range(n))
        warm = Trace(tuple(map(clause_poly, encode_probe(source, width))), n + 2)
        line = warm.emit("input", (4,))
        for j in range(1, n):
            line = warm.emit("mul", (width + 4 + 2 * j, line))
        restricted, mapped = specialize_trace(source, width, warm)
        assert len(warm.polynomial(line)) == 1
        assert len(restricted.polynomial(mapped[line])) == 2 ** n
    print("One monomial expanded to 4096 after substituting 12 complemented variables.")


if __name__ == "__main__":
    main()
