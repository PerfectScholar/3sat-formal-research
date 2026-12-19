"""Record reuse of propagation, its costs, and joint-overwrite limitations."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/propagation_repair.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/ForwardKnowledge.lean",
        "outputs/PropagationRepair.lean",
        "outputs/PropagationChain.lean",
        "outputs/JointPropagationRepair.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Explicit finite implications have a least closed superset. Reusing "
        "the closure of the common seed before adding a query's assumptions "
        "yields the same result as one fresh closure. The exact per-query "
        "fuel decrease is the count of newly shared rule heads not already "
        "assumed in that query.",
        "Signed-literal unit propagation soundly certifies a model-preserving "
        "overwrite by refuting the negations of all residual clauses under "
        "the opposite branch. A known literal makes its query terminate "
        "before any additional rule sweeps.",
        "For the chain that requires n+1 local antecedents, one common "
        "closure certifies the overwrite for all n. Every residual clause "
        "contains an already-derived literal. The common closure uses at "
        "most (2*(n+2))^2 rule visits with the simple full-scan implementation.",
        "A satisfiable four-variable formula has models in both input "
        "branches and a safe overwrite that this propagation audit misses.",
        "A simultaneous list of p writes needs at most p*m residual-clause "
        "queries on an m-clause formula. Passing preserves satisfiability "
        "and reconstructs witnesses. On the consensus family, the minimum "
        "size of any nonempty model-preserving constant overwrite is the "
        "full variable count, which the explicit all-true plan attains.",
    ],
    "replay": (
        "With WitnessRepairChain compiled, run work/check-research-lean.ps1 "
        "-Source on the Lean modules above in order, then py -3.12 -B "
        "outputs/propagation_repair.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 verified the stated theorems with only standard "
        "axioms. Python checked 900 closure reuses, 673 accepted repairs "
        "against exhaustive small truth tables, 1084 nonempty consensus "
        "plans, and eight implication-chain sizes. The 128-link chain "
        "used 33800 rule visits with reuse versus 3278860 without reuse "
        "using the same full-scan implementation."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Convert each clause to one rule per head literal, taking the "
        "negations of all other literals as premises. Closure only adds "
        "true facts on every model satisfying its initial assumptions. "
        "For an overwrite, one of the overwritten literals differs from "
        "the original model unless the overwrite acts as the identity."
    ),
    "convergence": (
        "When a scan changes the fact set, at least one possible rule "
        "head is removed from the missing-head set. Reuse the least fixed "
        "point for each common opposite-bit assumption and verify the "
        "reduced clause by adding its negation. The per-query fuel "
        "saving counts only shared facts that the query did not assume."
    ),
    "obstruction": (
        "A safe overwrite can depend on a global implication with no "
        "unit refutation under the tested assumptions, even if the "
        "source branch has models. Enlarging the overwrite width by a "
        "fixed constant also leaves the consensus family unresolved by "
        "nonempty model-preserving constant overwrites. These are "
        "obstructions specific to the certified reduction choices."
    ),
    "nextTest": (
        "Use propagation to derive signed equivalences from both values "
        "of a pivot, then substitute equal or complementary variables "
        "without committing their common value. Certify witness lifting, "
        "contraction and size bounds for repeated substitution, and "
        "look for locked formulas where even these two conditional "
        "closures discover no eliminable relation."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. The audited propagations are "
    "sufficient certificates for specific reductions. They do not ensure "
    "progress or decide every residual 3-CNF. The checked costs count "
    "rule visits and queries, separately from native bit time."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
