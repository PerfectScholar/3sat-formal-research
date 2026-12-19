"""Record exact progress queries and the selector witness bounds."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/ternary_selector_witnesses.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/TernarySelectorHull.lean",
        "outputs/TernarySelectorWitnesses.lean",
        "outputs/TernaryWitnessLower.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "The ternary selector affine hull description holds for the union of all lifts "
        "of any subset of valid original models, with its own original affine hull and "
        "its own isolated slots.",
        "A source model enlarges the sampled lifted hull exactly when it lies outside "
        "the sampled original hull or witnesses coactivation involving a previously "
        "isolated slot. No such model exists exactly when the sampled hull is full.",
        "Fuel-bounded iteration with a correct abstract witness oracle terminates with "
        "the full lifted hull. The sufficient fuel is the affine budget gap to the "
        "full hull. Starting from empty, n+2m+1 calls suffice for all inputs.",
        "Some list of at most n+2m+1 valid original witnesses generates the full lifted "
        "hull. The two-variable example requires all four assignments even though "
        "the original affine hull is already full for the displayed three witnesses.",
    ],
    "replay": (
        "With prior imports compiled, use work/check-research-lean.ps1 -Source on "
        "the listed modules in order, then run py -3.12 -B outputs/ternary_selector_witnesses.py. "
        "The previous TernarySelectorProbeHardness Lean module and ternary_selector_hull.py "
        "also replay against this change."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the delivered modules with standard axioms. Python "
        "verified 22955 query decisions against explicitly lifted fibers in 644 runs. "
        "There were 87 useful additions with no original rank increase and 76 after "
        "the original hull was already complete. All four triples of the two-variable "
        "example miss a lifted affine consequence. Rank-only stopping also fails "
        "on a sample of a single nontautological ternary clause."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "From known original witnesses keep their original affine hull and mark slots "
        "observed true with at least one neighbor in the same row. The exact next-witness "
        "query combines these two kinds of missing information in one disjunction."
    ),
    "convergence": (
        "Each returned witness strictly increases the affine budget of the lifted hull. "
        "The ambient lifted space has n+3m coordinates, and the row-sum map has rank m, "
        "so parity reduces the direction bound to n+2m. The empty-to-nonempty transition "
        "uses one extra unit of budget."
    ),
    "obstruction": (
        "The bound counts calls to a correct oracle. The first call from an empty "
        "sample asks for any model of the original formula. Full original rank "
        "does not settle whether the lifted hull is complete."
    ),
    "nextTest": (
        "Use the previous activation-gate reduction to analyze the stopping query "
        "after original rank has saturated. Construct a polynomial-size seed list "
        "covering all coactivation pairs in the off branch by enumerating the three "
        "monitor variables and the at most five local source and gate variables per "
        "clause. Show that deciding if another useful witness exists is then "
        "equivalent to arbitrary 3-SAT. Also examine restrictions where the "
        "combined query has an explicitly checkable low-cost certificate."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply the P=NP bridge. "
    "The verified recursion needs a correct original-witness oracle. Its small number of "
    "calls does not supply a time bound for implementing the oracle."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
