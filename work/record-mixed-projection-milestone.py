"""Record exact mixed projection, witness replay, and the pure-CNF lower bound."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/mixed_affine_projection.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/AffineAuxiliaryProjection.lean",
        "outputs/MixedAffineProjection.lean",
        "outputs/ProjectedParityCNFLower.lean",
        "outputs/MixedProjectionFixture.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "For an arbitrary indexed CNF, extract sound XOR rows and remove "
        "a source clause only when a recognized gate clause implies it by "
        "literal inclusion. The conjunction of the retained CNF and the "
        "affine system evaluates exactly like the original formula.",
        "Eliminating coordinates absent from the retained clauses yields "
        "exactly the assignments on the remaining coordinates that extend "
        "to an original model. A recorded pivot per tested hidden coordinate "
        "gives an explicit reverse-order reconstruction. A single computed "
        "projection preserves satisfiability in every additional context "
        "depending only on the remaining coordinates.",
        "Projected rows have zero coefficients in all eliminated coordinates. "
        "Compaction leaves at most one plus the number of visible variables "
        "of rows including a possible constant equation. For R input rows, "
        "h hidden coordinates and v visible coordinates, projection and "
        "compaction perform at most (h+v+1)*R dense row writes.",
        "Even parity on k positive visible variables needs and admits "
        "exactly 2^(k-1) clauses for CNF over those variables alone. "
        "The existing linear-size 3-CNF chain projects to this relation.",
        "In a checked 5-variable mixed fixture, the computed transformation "
        "retains the two non-affine clauses and one affine row, and the "
        "elimination trace repairs an initial assignment that falsified "
        "an extracted gate.",
    ],
    "replay": (
        "With AffineGateRows and PolarityRejectionParityCNF compiled, run "
        "work/check-research-lean.ps1 -Source on the Lean modules in order, "
        "then py -3.12 -B outputs/mixed_affine_projection.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked all four modules with only standard axioms. "
        "Python checked 120 random inputs at 10360 assignments, reconstructed "
        "2777 models, and checked 4088 visible parity assignments. A mixed "
        "7-variable input eliminates two auxiliaries and leaves one affine "
        "row. A 24-variable visible parity chain has 88 original clauses, "
        "uses 484 row writes, and projects to one row, whereas the minimum "
        "exact CNF with only visible variables has 8388608 clauses."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "For a coordinate appearing only in recovered equations, a pivot "
        "with coefficient one expresses the eliminated bit as the unique "
        "value restoring the pivot equation. Row addition removes that "
        "coordinate in every other equation. CNF clauses are retained unless "
        "their truth already follows from recorded gate rows."
    ),
    "convergence": (
        "Each elimination stage zeros its coordinate permanently. "
        "Reverse the recorded pivot choices once to reconstruct hidden bits. "
        "One projection can be reused across all restrictions on the "
        "visible coordinates. A final echelon pass bounds the remaining "
        "number of rows by the ambient visible dimension including the constant."
    ),
    "obstruction": (
        "The same visible relation can require exponentially many clauses "
        "when encoded as a flat CNF without auxiliaries. The lower bound is "
        "about exact projected relations. The projection still leaves all "
        "non-affine constraints in the residual search problem."
    ),
    "nextTest": (
        "Determine whether the gate detector's blind subfamily retains the "
        "full complexity of arbitrary 3-SAT. Prove that exact width-three "
        "clauses with distinct variable supports yield no detected gate, "
        "and test a constant-forcing gadget obtained by deleting one clause "
        "from a fixed minimal unsatisfiable instance with distinct supports. "
        "Use fresh gadgets and occurrence copies to seek a uniform, "
        "witness-preserving reduction into this subfamily."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. The exact affine projection still "
    "leaves an arbitrary mixed residual. The formal work bound counts row "
    "writes for projection and compaction, not full native time."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
