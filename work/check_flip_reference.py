from collections import Counter
from random import Random

from pysat.solvers import Glucose4
from flip_normalization import eliminate, flip_basis, fresh_copy_cycles, fresh_formula

rng = Random(1225)
counts = Counter()
for _ in range(256):
    n = rng.randrange(3, 9)
    clauses = fresh_formula(rng, n, min(8 * (n - 2), round(4.26 * n)))
    m, transformed = fresh_copy_cycles(clauses)
    assert not flip_basis(m, transformed)
    with Glucose4(bootstrap_with=clauses) as solver:
        expected = solver.solve()
    with Glucose4(bootstrap_with=transformed) as solver:
        assert solver.solve() == expected
    with Glucose4(bootstrap_with=eliminate(clauses, flip_basis(n, clauses))) as solver:
        assert solver.solve() == expected
    counts['SAT' if expected else 'UNSAT'] += 1
assert counts['SAT'] and counts['UNSAT']
print(dict(counts))
