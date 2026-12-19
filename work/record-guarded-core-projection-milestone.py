"""Record exact guarded core replacement and the gadget's optimal clause count."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/guarded_core_projection.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/GuardedCoreProjection.lean",
        "outputs/GuardedCoreIteration.lean",
        "outputs/GuardedCoreGadget.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Replacing a core by only the literals fixed on its interface "
        "preserves the result in all unit contexts exactly when all tuples "
        "extending those literals project from a model. A failed check "
        "implies an explicit separating unit-context assignment exists.",
        "The guarded degree-based reduction preserves satisfiability for "
        "every CNF. An unsatisfiable selected core becomes one empty clause. "
        "For width-at-most-three inputs, replacement does not widen clauses.",
        "A successful recursive step strictly decreases the clause count. "
        "There are at most m successful steps for m starting clauses, and "
        "the sum of candidate boundary/core-model pair budgets, including a "
        "final rejected round, is at most (m+1)*4^k for a k-variable core cap.",
        "The shared 13-clause construction passes the guarded degree-based "
        "check with cap seven and loses at least 13 clauses. The prior "
        "14-clause counterexample is mapped to one empty clause.",
        "The 13-clause gadget has a semantically exact 7-clause 2-CNF form, "
        "valid under any relabeling and in any context. Seven clauses are "
        "necessary on the same variable set at arbitrary clause width, "
        "by seven rejecting assignments no pair of which a valid clause can "
        "falsify together.",
        "Appending clauses can only grow the set of selected clauses. "
        "It cannot hide previously detected core clauses from that set.",
    ],
    "replay": (
        "Compile CslibFrontier.Logics.Propositional.CNF.Restrict in the pinned "
        "library if absent, then run work/check-research-lean.ps1 -Source "
        "on the three listed outputs in order with SupportBlindRecovery "
        "already compiled. Run py -3.12 -B outputs/guarded_core_projection.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the three modules using only standard axioms. "
        "The replay checks all 128 subsets of the seven occurring gadget "
        "names and constructs separating unit contexts in 64. It checks "
        "320 small arbitrary cuts, exact evaluation on 256 assignments, "
        "all pairs of the seven lower-bound witnesses, and a distinct-support "
        "padding case increasing the degree-selected rows from 13 to 41."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "A candidate core is treated as a subformula, not assumed to be a "
        "copy of the old gadget. Enumerate models only if its distinct scope "
        "is at most the cap. Compute the common bits on the intersection of "
        "core and remainder scopes. Audit every assignment to the intersection "
        "that fits those bits against the exact table before removing the core."
    ),
    "convergence": (
        "Charge one removed clause per progressing round. The fixed point "
        "is reached in at most the original clause count of progressing rounds, "
        "with a separate proved bound on candidate pairs across those rounds "
        "and a possible last rejected round."
    ),
    "obstruction": (
        "Marginals alone lose correlations. Too many selected variables cause "
        "a safe skip, which occurs after low-degree padding in the replay. "
        "The pair bound does not include machine-level scan and encoding "
        "overheads and does not solve arbitrary residual formulas."
    ),
    "nextTest": (
        "Use the exact seven-clause interface representation as a test for "
        "general cheap correlation summaries, including signed equivalence "
        "quotients. Try to identify a bounded certified subset even when "
        "degree padding makes the full selection exceed the scope cap. "
        "Measure whether residual structure gains survive those costs."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic solver for arbitrary 3-SAT with "
    "kernel-verified correctness and fixed polynomial worst-case machine "
    "time, then apply the existing P=NP bridge. The verified guarded "
    "preprocessing step reaches a fixed point that may still contain "
    "an arbitrary residual. The current total bound counts candidate pairs."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
