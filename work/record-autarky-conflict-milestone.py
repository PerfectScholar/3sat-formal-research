"""Record conflict branching, exact sibling sharing and the counterexamples."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = ["outputs/AutarkyConflictSearch.lean", "outputs/AutarkyConflictFixtures.lean"]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_conflict_experiment.py",
    "verifiedTheorems": [
        "The positive autarkies of the relaxed encoding are exactly the "
        "sets of signs satisfying every touched input clause. Their greatest "
        "eligible set preserves every consistent witness. Normalizing before "
        "a deletion gives the same closed set as deleting before normalizing.",
        "For each live sign conflict, feasibility is the disjunction of "
        "deleting either sign and continuing. A sign that dies in the closure "
        "where its opposite is deleted may itself be safely removed. Containment "
        "of closed states for the same formula certifies one-sided reuse.",
        "The deterministic search, including its equal-sibling version, decides "
        "arbitrary 3-SAT correctly through the prior native saturation reduction. "
        "With k eligible conflicts, the unshared evaluation has a bound of "
        "2^(k+1)-1 nodes. The bound counts nodes, not native machine steps.",
        "Two branches of (x or y) and (x or not y) have identical live names, "
        "mark counts and conflicts, but only the branch retaining the positive "
        "sign of x is feasible.",
        "On n independent pairs of opposite unit clauses, the exact unshared "
        "and equal-sibling search node counts are 2^(n+1)-1 and n+1. Both "
        "deletions from a pair normalize to the same child.",
    ],
    "replay": (
        "With AutarkyEncoding compiled, compile the listed Lean modules using "
        "work/check-research-lean.ps1 -Source. Run py -3.12 -B "
        "outputs/autarky_conflict_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the theorems with standard axioms. The replay "
        "checked 1008 eligibility states against exhaustive partial assignments. "
        "Twelve pairs of opposite unit clauses took 8191 unshared nodes or "
        "13 nodes with sibling sharing. On seven four-clause blocks, sibling "
        "sharing took 509 nodes while global memoization computed 22 distinct "
        "closed states. The latter is a prototype measurement."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Close the admissible signs before inspecting exclusion pairs. "
        "A nonempty conflict-free closure is a witness; an empty closure "
        "proves infeasibility. Otherwise branch on one exclusion pair."
    ),
    "convergence": (
        "Each branch resolves at least one counted exclusion pair. Exact "
        "closure equality preserves all future branches and can collapse "
        "subtrees, even when inconsistent choices remain in the relaxed state."
    ),
    "obstruction": (
        "Which single sign is left can matter even at identical conflict "
        "sets and live domains. Global equality can share further work than "
        "sibling equality, but a polynomial upper bound on the number and "
        "encoded cost of distinct closed states is still missing."
    ),
    "nextTest": (
        "Formalize the global memoized recurrence and the non-sibling merge "
        "in repeated four-clause blocks. Test whether components or exact "
        "boundary obligations characterize safe sharing in connected instances. "
        "Charge closure calculation, state encoding and lookup in the same bound."
    ),
}
state["remaining"] = (
    "The conflict search is correct for arbitrary 3-SAT, but its checked "
    "budget counts nodes and has an exponential unshared case. Supply a "
    "uniform deterministic solver with kernel-verified fixed polynomial "
    "worst-case native time, then apply the existing P=NP bridge."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
