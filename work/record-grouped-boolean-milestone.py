"""Record exact signed grouping, identity testing, and the representation lower bound."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/grouped_boolean_substitution.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/BooleanSquarefree.lean",
        "outputs/BooleanSignedPatterns.lean",
        "outputs/GroupedBooleanSubstitution.lean",
        "outputs/BooleanPatternSpan.lean",
        "outputs/GroupedBooleanIdentity.lean",
        "outputs/SignedPatternCNFLower.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Canonical squarefree coefficient equality is equivalent to equality on "
        "every Boolean assignment, including for a normalization step of the "
        "previous polynomial calculus.",
        "Under monitor activation, repeated factors collapse to positive and "
        "negative variable sets; coefficients for the same pair combine over F2 "
        "before expansion, and a pair with overlapping signs contributes zero. "
        "One consistent pair has exactly 2^|negative set| terms. Each coefficient "
        "can be queried directly by a positive-subset and union-superset test.",
        "Given r signed products, keeping a spanning subset of reached state "
        "vectors per variable is complete for finding a nonzero witness. At most "
        "2*r candidates arise at each update, at most r are retained, and the "
        "readout tests the grouped identity without expanding its monomials.",
        "With n disjoint clauses x_i OR y_i, any signed-product XOR expression "
        "representing the satisfying-assignment indicator needs at least 2^n "
        "products. The direct expansion attains the bound.",
    ],
    "replay": (
        "With earlier imports compiled, run work/check-research-lean.ps1 -Source "
        "on the listed files in order, then run py -3.12 -B "
        "outputs/grouped_boolean_substitution.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 verified the listed statements. Python tested 420 "
        "substitutions, 8994 coefficient queries, and 5578 candidate states. "
        "Two 48-variable products cancel before expansion. A nonduplicate "
        "48-variable identity was tested with 96 candidates and rank at most two. "
        "Truth-matrix ranks for disjoint clauses matched 2^n through n=8."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Compile a product to its signed variable sets. Repeated literals disappear "
        "by idempotence; opposite factors multiply to zero. XOR duplicate signatures "
        "before expansion. A coefficient indexed by S is the XOR of precisely "
        "the surviving pairs whose positive set is contained in S and whose union "
        "contains S."
    ),
    "convergence": (
        "If the group list is supplied, each bit choice acts diagonally on the "
        "r-dimensional vector of residual term weights. Compress the two images "
        "of the previous basis to a witnessed spanning subset. The zero test "
        "then follows from the linear parity readout. The candidate count and "
        "correctness are verified; the concrete Gaussian code is replayed in Python."
    ),
    "obstruction": (
        "A small explicit signed representation is a separate premise. For a "
        "conjunction of disjoint two-literal clauses, fixing the left coordinates "
        "exhibits every squarefree monomial in the right coordinates. Each signed "
        "product supplies just one right-hand vector, forcing 2^n terms even "
        "for this satisfiability-easy family."
    ),
    "nextTest": (
        "Analyze the rank of residual functions across variable orderings for "
        "factorized CNF. Compare the exponential flat signed representation with "
        "a varying-width sequence of linear transitions that contracts independent "
        "clauses as soon as they are processed. Test which repeated constraints "
        "keep the cut ranks small and whether a suitable ordering can be found "
        "with a verified bounded cost."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply "
    "the P=NP bridge. The current identity test uses an explicit list of signed "
    "products whose minimum size can be exponential on small CNFs."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
