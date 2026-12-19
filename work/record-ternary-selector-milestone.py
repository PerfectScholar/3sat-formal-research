"""Record the exact ternary selector hull and the coactivation reduction."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/ternary_selector_hull.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": ["outputs/TernarySelectorHull.lean", "outputs/TernarySelectorProbeHardness.lean"],
    "experiment": experiment,
    "verifiedTheorems": [
        "The full affine hull of an odd ternary selector encoding is the lifted original "
        "affine hull intersected with every parity row and the equations s_i = literal_i "
        "for each slot that never co-occurs with another true slot in any original model.",
        "Each such selector equality holds in the full lifted hull exactly when its slot "
        "is isolated. At most three unordered pair-feasibility results per row determine "
        "all isolated slots. These are global feasibility predicates.",
        "The reduction creates 2 + 3*m native width-three clauses and 3 + 2*m added "
        "variables. For every input their original model hull is full and the three "
        "monitor literals each occur in a model.",
        "A designated live monitor selector equals its literal on the entire lifted affine "
        "hull exactly when the input 3-CNF is unsatisfiable.",
    ],
    "replay": (
        "With prior imports compiled, run work/check-research-lean.ps1 -Source on "
        "the listed modules in order, then py -3.12 -B outputs/ternary_selector_hull.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted both modules with only standard axioms. Python compared "
        "the entire lifted affine hull on 380 formulas across 565 rows and verified 308 "
        "reductions, 242 satisfiable and 66 unsatisfiable. A four-slot support example "
        "has an extra linear equation with no isolated slot."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Over F2, the three coefficients of a linear functional in one selector row "
        "are a common value with at most one exception. If the exception can be active "
        "together with another slot on the same original model, swapping the two one-hot "
        "selections contradicts constancy. An isolated exception equals its affine "
        "literal, which rewrites the functional entirely in original variables."
    ),
    "convergence": (
        "Once the original hull and at most three global pair-feasibility answers per "
        "row are given, the complete mixed affine hull follows from explicit linear "
        "equations, with no further affine propagation needed. The probe count is "
        "formalized but does not account for the cost of deciding each probe."
    ),
    "obstruction": (
        "A pair of live monitor literals can activate arbitrary 3-SAT conditions while "
        "both literals are easy to realize separately. Explicit gate toggles prove "
        "that the original affine hull stays full. Therefore exact detection of one "
        "lifted equation can decide arbitrary 3-SAT even on these promised instances."
    ),
    "nextTest": (
        "Build constructive certificates that a collection of known original models "
        "already reveals all non-isolated slots and all original affine directions. "
        "Quantify the number of witnesses and what finding a missing direction costs. "
        "Seek structural promises supporting efficient discovery without a SAT oracle."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply the "
    "P=NP bridge. The current theorem gives a complete description of the mixed affine "
    "hull and a reduction showing the difficulty of discovering one of its equations."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
