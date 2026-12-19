"""Record the explicit warm-start reduction and its final one-dimensional gap."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/ternary_selector_warm_start.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": ["outputs/TernarySelectorProbeHardness.lean"],
    "experiment": experiment,
    "verifiedTheorems": [
        "An explicitly computable seed uses at most n+260*m+8 assignments for a "
        "source formula with n variables and m clauses. It has full original affine "
        "hull and covers every literal pattern on each row attainable in the inactive "
        "branch. The enumeration and Boolean filtering use no satisfiability search.",
        "The only isolated selector in this seed is the first monitor selector. "
        "The seed lifted hull is exactly the parity space cut by its equality "
        "with the first monitor variable.",
        "With this seed supplied, a useful witness exists exactly when the input "
        "3-CNF has a model. Every returned useful witness projects to an input model "
        "and immediately completes the lifted hull.",
        "On satisfiable inputs, the seed hull is exactly one direction short of the "
        "full lifted hull. On unsatisfiable inputs, the seed hull is already complete.",
    ],
    "replay": (
        "With TernarySelectorWitnesses and prior imports compiled, run "
        "work/check-research-lean.ps1 -Source outputs/TernarySelectorProbeHardness.lean "
        "and py -3.12 -B outputs/ternary_selector_warm_start.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the delivered case, exact rank gap and witness "
        "recovery theorems with standard axioms. Python checked 193 reductions "
        "(158 satisfiable, 35 unsatisfiable), 48198 warm-query decisions and 2454 "
        "one-witness completions. A 64-clause case enumerated 16712 candidates and "
        "retained 5244 distinct points."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "When the two monitor variables are not simultaneously one, retain the three "
        "monitor bits, up to three input variables and two auxiliary bits for any one "
        "source clause. Set other auxiliary bits to zero. This preserves the selected "
        "row pattern and yields an inactive model. Enumerate the 256 patterns per "
        "source clause and add explicit differences that span all variable coordinates."
    ),
    "convergence": (
        "The seeded state leaves only the equality between one selector and one "
        "monitor bit as a possible unfinished direction. A useful witness activates "
        "both monitor bits, eliminating the single unmatched equality. The direction "
        "dimension then increases by exactly one and equals the full parity dimension."
    ),
    "obstruction": (
        "Deciding whether the final useful witness exists decides the input 3-SAT "
        "instance even with actual starting models, complete original rank and only "
        "one possible missing affine direction. The reduction proves these promises "
        "without relying on a SAT oracle. The encoded clause count and candidate "
        "list size are certified, rather than a native bit-time implementation."
    ),
    "nextTest": (
        "Move beyond first-degree affine progress by analyzing the product of the "
        "two monitor bits as a quadratic observable. Test when multi-constraint "
        "elimination derives its vanishing with bounded-degree, bounded-size proofs, "
        "and use the gate embedding to compare that discovery mechanism with "
        "closure on unrestricted 3-CNF."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply the P=NP bridge. "
    "The targeted witness recursion has a small number of semantic refinement calls, "
    "but even its final call can decide arbitrary 3-SAT."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
