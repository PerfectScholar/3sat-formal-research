"""Record the checked directed decomposition and its remaining lower bounds."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = [
    "outputs/AutarkyDependencies.lean",
    "outputs/AutarkyComponentSearch.lean",
    "outputs/AutarkyComponentLower.lean",
]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_component_experiment.py",
    "verifiedTheorems": [
        "Directed edges connect a live sign to the possible satisfying signs of a "
        "touched clause when it does not already satisfy the clause itself. Bounded "
        "forward and backward reachability compute the strongly connected components. "
        "Their distinct mark sets are disjoint.",
        "Every feasible mark set has a nonempty consistent witness inside one of its "
        "directed support components. Choose a selected mark whose forward cone has "
        "minimum cardinality and restrict the witness to its component.",
        "The executable component worklist prepares roots, recurses through component "
        "splits, and falls back to the previous conflict step within a single component. "
        "It decides arbitrary 3-SAT correctly through the existing saturation reduction. "
        "All initial searches together expand at most the sum of 2^|C| over initial "
        "components C, hence at most m*2^w for m starting marks and maximum size w.",
        "On the single buffered family every nonempty probe-fixed subset of the "
        "occurring marks retains all four core signs and forms one directed support "
        "component. The original first-conflict transitions are preserved, and the "
        "component worklist still expands at least 2^n keys.",
        "For any feasible eligible subset of the marks of a saturated formula, its "
        "cardinality is at least the number of distinct occurring variables. Every "
        "satisfiable 3-SAT input has an initial prepared component at least that size "
        "after the reduction. This is a cardinality bound on eligible components.",
    ],
    "replay": (
        "After milestone 55, rebuild outputs/AutarkyProbeLower.lean for its generalized "
        "trace theorem and then the three listed modules in order with "
        "work/check-research-lean.ps1 -Source. "
        "Run py -3.12 -B outputs/autarky_component_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the theorem audits with standard axioms. Python "
        "compared 1008 eligibility states against exhaustive witnesses. On chained "
        "buffered cores at sizes 1..7 the original expansion counts were "
        "4, 10, 22, 46, 94, 190, and 382, and component expansion counts were "
        "4, 8, 12, 16, 20, 24, and 28. Each initial component had seven marks. "
        "The original single-core family retained one component at every tested "
        "nonempty key for n=0..6. Lean execution accepted a satisfiable clause, "
        "rejected bufferedFamily 1, and reported four expansions on that family."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "If a selected antecedent needs support, every eligible head in that clause "
        "is a candidate successor. A head actually used by a witness inside a "
        "minimal-cardinality cone cannot have a strictly smaller cone. It therefore "
        "lies in the same component as the selected starting mark. Taking a subset "
        "preserves all pairwise sign exclusions without adding graph edges for them."
    ),
    "convergence": (
        "Every recursive component split retains a proper subset of the mark set; "
        "the witness child of a polarity split is also strictly smaller. Once a "
        "component is chosen, all its descendants are subsets of it. Distinct "
        "expanded keys are bounded by the size of its powerset; the schedule of "
        "initial components is an existential union and incurs a sum of these bounds."
    ),
    "bitCost": (
        "A direct implementation of one component computation on m marks runs "
        "two reachability scans per starting mark, each with at most m passes "
        "over m^2 possible pairs, so at most 2m^4 edge predicate queries in this "
        "simple schedule. Each edge is obtained by a polynomial clause scan. "
        "Preparation, component computation, and key storage add polynomial overhead "
        "per expanded key for explicit encodings, with naive membership scans adding "
        "a quadratic factor in the total key count. This bit analysis is an "
        "implementation argument, while Lean certifies correctness and expansion counts."
    ),
    "obstruction": (
        "The graph adds all possible heads when any one may suffice. One buffered "
        "contradictory core can make all eligible marks mutually reachable. "
        "Moreover saturation forces a feasible component to span every occurring "
        "variable, so small component size alone cannot bound the uniform solver. "
        "The explicit exponential lower bound is for the current policy on "
        "width-at-most-three autarky inputs."
    ),
    "nextTest": (
        "Charge only surviving consistency choices inside each component, then test "
        "whether the graph of genuinely required dependencies can be certified "
        "without treating every possible support as necessary. Compare any proposed "
        "criterion on the single buffered core, the chained cores, and satisfiable "
        "inputs after the actual saturation reduction. Bound the cost of finding "
        "support-separation certificates along with the resulting search."
    ),
}
state["remaining"] = (
    "The directed-component solver is correct for arbitrary 3-SAT. Its additive "
    "component bound is conditional, a feasible component can be large after the "
    "actual saturation reduction, and an explicit width-three input family still "
    "forces exponentially many expansions under the current policy. A uniform "
    "fixed polynomial worst-case native machine bound and the unconditional "
    "P=NP proof remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
