"""Record the checked ordered linear representation and exact cut ranks."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/linear_residual_order.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/LinearResidualOrder.lean",
        "outputs/BipartiteResidualRank.lean",
        "outputs/PairedClauseCut.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "The GF(2) residual row-span rank at each cut lower-bounds every linear "
        "state dimension with a linear map to residual functions. The canonical "
        "row spans attain the ranks simultaneously, with exact linear "
        "transitions and a terminal readout equal to the original function.",
        "In a positive two-literal CNF with all edges crossing a bipartition, "
        "the rank across that partition equals the number of distinct unions "
        "of left neighborhoods. For nested neighborhoods this is the number of "
        "distinct neighborhoods with the empty set included.",
        "Adding one neighborhood extends the existing family of unions by "
        "at most one image per old union. The family is unchanged exactly "
        "when the added neighborhood is already one of those unions.",
        "For disjoint positive pairs, the rank at any cut equals two to the "
        "number of pairs with exactly one endpoint read.",
    ],
    "replay": (
        "With BooleanPatternSpan and GroupedBooleanSubstitution dependencies "
        "compiled, run work/check-research-lean.ps1 -Source on the Lean modules "
        "above in order, then py -3.12 -B outputs/linear_residual_order.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked all three modules with only standard axioms. "
        "Python replayed 300 bipartite CNFs, 913 union updates, 1062 matching "
        "cuts, and 42108 input evaluations through explicit linear transition "
        "coordinates. Eight disjoint clauses require rank 256 at the split "
        "cut and rank at most two when read pair by pair."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Reading a bit restricts a residual function to that value, giving a "
        "linear transition between row spans. In the bipartite family, zeros "
        "on the left force the union of their neighborhoods on the right. "
        "The right residual is exactly the squarefree monomial of that union, "
        "and distinct such monomials are linearly independent."
    ),
    "convergence": (
        "Repeatedly adjoin one neighborhood by taking each current union both "
        "with and without it, coalescing equal unions. A step does nothing "
        "exactly when the neighborhood is already generated. A nested family "
        "has only the distinct neighborhoods and the empty set as unions. "
        "For the canonical general representation, reaching a cut containing "
        "all variables makes the readout equal the formula value."
    ),
    "obstruction": (
        "A split cut on disjoint clauses exposes independent residual choices "
        "and requires exponential dimension, even though a different order "
        "has constant dimension and the formula is satisfiability-easy. "
        "Rank lower-bounds this linear representation only. The exhaustive "
        "Python compilation constructs the starting truth table, and its "
        "cost is separate from the stored state dimension."
    ),
    "nextTest": (
        "Use restriction monotonicity to extract a matching submatrix from "
        "cuts in positive bounded-degree graphs. First prove a bound from "
        "induced crossing matchings with no internal edges on their selected "
        "endpoints, then test graphs which force many such pairs at a balanced "
        "cut in every variable order."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. The ordered row-span evaluation "
    "theorems neither bound native compilation costs nor provide a general "
    "search algorithm with the required time guarantee."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
