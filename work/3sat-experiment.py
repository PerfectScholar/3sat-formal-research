"""Run a paired 3-SAT benchmark.

Reproduce the reported run with Python 3.12:
    py -m pip install python-sat==1.9.dev25
    py 3sat-experiment.py --diagnose --output-dir results

A counted step is a literal inspection, an assignment/candidate event,
or a charged operation for ordering, inference or conflict resolution.
Wall time is recorded separately. CAP denotes a right-censored run.
"""
from __future__ import annotations

import argparse
import csv
import math
import random
import statistics
import time
from collections import defaultdict
from dataclasses import asdict, dataclass
from itertools import product
from pathlib import Path

from pysat.solvers import Glucose4


Clause = tuple[int, ...]
Formula = tuple[Clause, ...]
STAGES = ("K0", "K1", "K2", "K3-CDCL", "K3-affine")
SIZES = (9, 12, 15, 18, 24, 30, 36, 45, 60, 72, 96)


class BudgetExceeded(Exception):
    pass


@dataclass
class Work:
    limit: int
    literals: int = 0
    assignments: int = 0
    rule_ops: int = 0
    branches: int = 0
    candidates: int = 0
    conflicts: int = 0
    learned_clauses: int = 0
    affine_groups: int = 0
    equations: int = 0
    fallback: bool = False

    @property
    def steps(self):
        return self.literals + self.assignments + self.rule_ops

    def check(self):
        if self.steps >= self.limit:
            raise BudgetExceeded


def exhaustive(n: int, formula: Formula, work: Work):
    for candidate in range(1 << n):
        work.check()
        work.candidates += 1
        work.assignments += 1
        for clause in formula:
            for literal in clause:
                work.literals += 1
                if bool(candidate & (1 << (abs(literal) - 1))) == (literal > 0):
                    break
            else:
                break
        else:
            return [int(bool(candidate & (1 << index))) for index in range(n)]
    return None


def set_literal(values, literal, work):
    work.assignments += 1
    values[abs(literal) - 1] = int(literal > 0)


def inspect_clause(clause, values, work):
    unknown_count = 0
    last_unknown = 0
    for literal in clause:
        work.literals += 1
        value = values[abs(literal) - 1]
        if value == -1:
            unknown_count += 1
            last_unknown = literal
        elif value == int(literal > 0):
            return -1, 0
    return unknown_count, last_unknown


def propagate(formula, values, work, on_unit):
    while True:
        changed = False
        all_satisfied = True
        for clause in formula:
            work.check()
            count, literal = inspect_clause(clause, values, work)
            if count == 0:
                work.conflicts += 1
                return clause, False
            if count > 0:
                all_satisfied = False
            if count == 1:
                on_unit(literal, clause)
                changed = True
        if not changed:
            return None, all_satisfied


def choose_literal(n, formula, values, work, weighted):
    if not weighted:
        for index, value in enumerate(values):
            work.rule_ops += 1
            if value == -1:
                return -(index + 1)

    positive = [0] * n
    negative = [0] * n
    work.rule_ops += 2 * n
    for clause in formula:
        work.check()
        unassigned = []
        for literal in clause:
            work.literals += 1
            value = values[abs(literal) - 1]
            if value == -1:
                unassigned.append(literal)
            elif value == int(literal > 0):
                break
        else:
            # Short residual clauses are more likely to constrain the next move.
            weight = 4 if len(unassigned) == 2 else 1
            for literal in unassigned:
                work.rule_ops += 1
                scores = positive if literal > 0 else negative
                scores[abs(literal) - 1] += weight
    work.rule_ops += n
    index = max(range(n), key=lambda i: positive[i] + negative[i])
    return index + 1 if positive[index] >= negative[index] else -(index + 1)


def dpll(n, formula, work, weighted):
    values = [-1] * n
    trail = []

    def assign(literal, _reason=None):
        set_literal(values, literal, work)
        trail.append(abs(literal) - 1)

    def rewind(keep):
        while len(trail) > keep:
            values[trail.pop()] = -1
            work.assignments += 1

    def visit():
        conflict, solved = propagate(formula, values, work, assign)
        if conflict is not None:
            return None
        if solved:
            return [max(value, 0) for value in values]

        literal = choose_literal(n, formula, values, work, weighted)
        keep = len(trail)
        for decision in (literal, -literal):
            work.branches += 1
            assign(decision)
            answer = visit()
            if answer is not None:
                return answer
            rewind(keep)
        return None

    return visit()


def cdcl(n, formula, work):
    clauses = list(formula)
    values = [-1] * n
    reasons: list[Clause | None] = [None] * n
    levels = [-1] * n
    trail = []
    level = 0
    work.rule_ops += len(clauses) + 3 * n

    def assign(literal, reason):
        index = abs(literal) - 1
        set_literal(values, literal, work)
        reasons[index], levels[index] = reason, level
        trail.append(index)

    while True:
        conflict, solved = propagate(clauses, values, work, assign)
        if solved:
            return [max(value, 0) for value in values]
        if conflict is None:
            decision = choose_literal(n, clauses, values, work, weighted=True)
            level += 1
            work.branches += 1
            assign(decision, None)
            continue
        if level == 0:
            return None

        # Resolve against the most recent current-level implication until the
        # learned clause has exactly one literal at this decision level.
        clause = {abs(literal) - 1: literal for literal in conflict}
        work.rule_ops += len(conflict)
        current = {index for index in clause if levels[index] == level}
        for index in reversed(trail):
            if len(current) == 1:
                break
            work.rule_ops += 1
            work.check()
            if index not in current:
                continue
            del clause[index]
            current.remove(index)
            reason = reasons[index]
            assert reason is not None
            for literal in reason:
                work.rule_ops += 1
                other = abs(literal) - 1
                if other != index:
                    clause[other] = literal
                    if levels[other] == level:
                        current.add(other)
        asserting = next(iter(current))
        work.rule_ops += len(clause)
        back_level = max((levels[i] for i in clause if i != asserting), default=0)
        learned = tuple(clause.values())
        clauses.append(learned)
        work.learned_clauses += 1
        while trail and levels[trail[-1]] > back_level:
            index = trail.pop()
            values[index], reasons[index], levels[index] = -1, None, -1
            work.assignments += 1
        level = back_level
        assign(clause[asserting], learned)


def affine_system(formula, work):
    """Infer parity constraints using only the input's local truth tables."""
    groups = defaultdict(set)
    for clause in formula:
        work.rule_ops += 2 * len(clause) + 1
        work.check()
        scope = tuple(sorted(abs(literal) - 1 for literal in clause))
        assert len(set(scope)) == len(scope) <= 3
        # Each clause over distinct variables forbids exactly one local row.
        forbidden = sum(1 << i for i, literal in enumerate(sorted(clause, key=abs))
                        if literal < 0)
        groups[scope].add(forbidden)

    equations = []
    equivalent = True
    for scope, forbidden in groups.items():
        size = 1 << len(scope)
        allowed = set(range(size)) - forbidden
        work.rule_ops += size
        if not allowed:
            return [(0, 1)], True
        remaining = set(range(size))
        for mask in range(1, size):
            # Try every nonempty subset of variables. Keep only equalities
            # implied by all allowed rows, and test the joint representation.
            work.rule_ops += len(allowed)
            parity = {(row & mask).bit_count() % 2 for row in allowed}
            if len(parity) != 1:
                continue
            rhs = next(iter(parity))
            work.rule_ops += len(remaining) + len(scope)
            remaining = {row for row in remaining
                         if (row & mask).bit_count() % 2 == rhs}
            columns = sum(1 << index for i, index in enumerate(scope) if mask & (1 << i))
            equations.append((columns, rhs))
        if remaining == allowed:
            work.affine_groups += 1
        else:
            equivalent = False
        work.check()
    return equations, equivalent


def solve_equations(n, equations, work):
    pivots = {}
    words = max(1, (n + 29) // 30)
    for mask, rhs in equations:
        while mask:
            work.rule_ops += words
            work.check()
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = (mask, rhs)
                break
            other_mask, other_rhs = pivots[pivot]
            mask ^= other_mask
            rhs ^= other_rhs
        if not mask and rhs:
            return None

    model = 0
    for index in range(n):
        work.rule_ops += words
        if index in pivots:
            mask, rhs = pivots[index]
            bit = rhs ^ ((mask & model).bit_count() % 2)
            model |= bit << index
    work.check()
    return [int(bool(model & (1 << i))) for i in range(n)]


def infer_and_solve(n, formula, work):
    equations, equivalent = affine_system(formula, work)
    work.equations = len(equations)
    if equations or equivalent:
        answer = solve_equations(n, equations, work)
        # A contradiction in implied equations proves UNSAT even when some
        # clauses contribute constraints that are not expressible as parities.
        if answer is None or equivalent or verify(answer, formula, work):
            return answer
    work.fallback = True
    return cdcl(n, formula, work)


def verify(answer, formula, work=None):
    for clause in formula:
        for literal in clause:
            if work is not None:
                work.literals += 1
            if bool(answer[abs(literal) - 1]) == (literal > 0):
                break
        else:
            return False
    return True


def parity_clauses(variables, rhs):
    return [tuple(-v if b else v for v, b in zip(variables, bits))
            for bits in product((0, 1), repeat=3) if sum(bits) % 2 != rhs]


def tseitin_pair(n, rng):
    """Same cubic graph and charges, with one charge toggled in the UNSAT twin."""
    vertices = 2 * n // 3
    cycle = {tuple(sorted((i, (i + 1) % vertices))) for i in range(vertices)}
    order = list(range(vertices))
    while True:
        rng.shuffle(order)
        matching = {tuple(sorted((order[i], order[i + 1]))) for i in range(0, vertices, 2)}
        if not matching & cycle:
            break
    edges = sorted(cycle | matching)
    labels = list(range(1, n + 1))
    rng.shuffle(labels)
    scopes = [[] for _ in range(vertices)]
    for (left, right), label in zip(edges, labels, strict=True):
        scopes[left].append(label)
        scopes[right].append(label)
    charges = [rng.randrange(2) for _ in range(vertices - 1)]
    charges.append(sum(charges) % 2)
    flip = rng.randrange(vertices)
    permutation = list(range(4 * vertices))
    rng.shuffle(permutation)
    for unsat in (0, 1):
        clauses = []
        for vertex, scope in enumerate(scopes):
            clauses.extend(parity_clauses(scope, charges[vertex] ^ (unsat and vertex == flip)))
        yield tuple(clauses[i] for i in permutation)


def random_cnf(n, rng):
    count = round(4.26 * n)
    clauses = {}
    while len(clauses) < count:
        variables = sorted(rng.sample(range(1, n + 1), 3))
        clause = tuple(v if rng.randrange(2) else -v for v in variables)
        clauses[clause] = None
    return tuple(clauses)


def run_stage(stage, n, formula, budget):
    work = Work(budget)
    started = time.perf_counter_ns()
    try:
        if stage == "K0":
            answer = exhaustive(n, formula, work)
        elif stage in ("K1", "K2"):
            answer = dpll(n, formula, work, weighted=stage == "K2")
        elif stage == "K3-CDCL":
            answer = cdcl(n, formula, work)
        elif stage == "K3-affine":
            answer = infer_and_solve(n, formula, work)
        else:
            raise ValueError(stage)
        work.check()
        status = "SAT" if answer is not None else "UNSAT"
    except BudgetExceeded:
        answer, status = None, "CAP"
    elapsed_ms = (time.perf_counter_ns() - started) / 1e6
    return answer, status, elapsed_ms, work


def reference(formula):
    with Glucose4(bootstrap_with=formula) as solver:
        return "SAT" if solver.solve() else "UNSAT"


def diagnose():
    """Compare every local truth table and a development set against Glucose."""
    hypotheses = [parity_clauses((1, 2, 3), rhs) for rhs in (0, 1)]
    for clauses in hypotheses:
        work = Work(10000)
        equations, exact = affine_system(tuple(clauses), work)
        assert exact and len(equations) == 1
        mask, rhs = equations[0]
        variables = [i + 1 for i in range(3) if mask & (1 << i)]
        print(f"Probe inferred variables {variables} and parity {rhs}.", flush=True)

    rng = random.Random(101)
    expected = []
    for rows in range(256):
        forbidden = [tuple(-(i + 1) if row & (1 << i) else i + 1 for i in range(3))
                     for row in range(8) if not rows & (1 << row)]
        formula = tuple(forbidden)
        equations, exact = affine_system(formula, Work(10000))
        allowed = {row for row in range(8) if rows & (1 << row)}
        reconstructed = {row for row in range(8)
                         if all((row & mask).bit_count() % 2 == rhs
                                for mask, rhs in equations)}
        assert allowed <= reconstructed and exact == (allowed == reconstructed)
        expected.append((3, formula))
    for _ in range(144):
        n = rng.randrange(4, 11)
        expected.append((n, random_cnf(n, rng)))
    for n, formula in expected:
        truth = reference(formula)
        for stage in STAGES:
            answer, status, _, _ = run_stage(stage, n, formula, 1_000_000)
            assert status == truth and (answer is None or verify(answer, formula))
    print(f"Development checks: {len(expected)} formulas x {len(STAGES)} stages.", flush=True)


def benchmark(output_dir, sizes, replicates, budget, seed):
    rows = []
    for n in sizes:
        for replicate in range(replicates):
            pair_seed = seed + 10000 * n + 2 * replicate
            random_seed = pair_seed + 1
            sat, unsat = tseitin_pair(n, random.Random(pair_seed))
            mixed = random_cnf(n, random.Random(random_seed))
            samples = (("tseitin_sat", pair_seed, sat), ("tseitin_unsat", pair_seed, unsat),
                       ("random_4.26", random_seed, mixed))
            for family, case_seed, formula in samples:
                truth = reference(formula)
                assert family == "random_4.26" or truth == family.split("_")[1].upper()
                for stage in STAGES:
                    answer, status, ms, work = run_stage(stage, n, formula, budget)
                    assert status in (truth, "CAP"), (stage, family, n, replicate)
                    if answer is not None:
                        assert verify(answer, formula), (stage, family, n, replicate)
                    rows.append(dict(family=family, variables=n, clauses=len(formula),
                                     replicate=replicate, seed=case_seed, stage=stage,
                                     reference=truth, result=status, steps=work.steps,
                                     elapsed_ms=round(ms, 5), **asdict(work)))
        print(f"Completed n={n}.", flush=True)

    output_dir.mkdir(parents=True, exist_ok=True)
    with (output_dir / "3sat-runs.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

    groups = defaultdict(list)
    for row in rows:
        groups[row["family"], row["variables"], row["stage"]].append(row)
    summaries = []
    for (family, n, stage), group in groups.items():
        solved = [row for row in group if row["result"] != "CAP"]
        # CAP results are right-censored, so only report the full-cohort
        # median when the central order statistics were actually observed.
        full_median = statistics.median(sorted(row["steps"] for row in solved)
                                       + [math.inf] * (len(group) - len(solved)))
        summaries.append(dict(family=family, variables=n, stage=stage, completed=len(solved),
                              total=len(group), median_steps=full_median if math.isfinite(full_median)
                              else "", median_branches=statistics.median(row["branches"] for row in solved)
                              if len(solved) == len(group) else ""))
    with (output_dir / "3sat-summary.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(summaries[0]))
        writer.writeheader()
        writer.writerows(summaries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--budget", type=int, default=240_000)
    parser.add_argument("--replicates", type=int, default=6)
    parser.add_argument("--seed", type=int, default=2601125)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--diagnose", action="store_true")
    args = parser.parse_args()
    if args.diagnose:
        diagnose()
    benchmark(args.output_dir, (9, 12, 15) if args.quick else SIZES,
              min(2, args.replicates) if args.quick else args.replicates, args.budget, args.seed)
