"""Record the label-independent recovery proofs and their replay."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/support_blind_recovery.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": ["outputs/SupportBlindRecovery.lean"],
    "experiment": experiment,
    "verifiedTheorems": [
        "Each occurrence copy is in exactly one main clause and the one or "
        "two clauses of its own wire. The gadget clauses have minimum "
        "degree four within the gadget. Filtering for rows all of whose "
        "variables have input degree at least four recovers exactly the "
        "13 gadget clauses on the reduction image.",
        "Recovery is equivariant under injective renaming and outer clause "
        "permutation. Strip gadget labels, select the remaining width-three "
        "rows, and reconnect each copy using its unique negative-to-positive "
        "binary wire. This restores the original formula up to those "
        "symmetries, including zero-width rows and repeated literals.",
        "On the reduction image the recovered formula evaluates exactly as "
        "the source under the projected assignment and is equisatisfiable "
        "with the input. The degree filter and inverse are polynomial-time "
        "on the binary CNF encoding.",
        "An explicit 14-clause formula satisfying the distinct-support "
        "condition is unsatisfiable while the same syntactic inverse returns "
        "a satisfiable formula. The inverse requires its image hypothesis.",
    ],
    "replay": (
        "Run work/check-research-lean.ps1 -Source outputs/SupportBlindRecovery.lean "
        "with SupportBlindNative already compiled, then "
        "py -3.12 -B outputs/support_blind_recovery.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the declarations with standard axioms. "
        "The Python replay exactly recovered all source and gadget clauses "
        "as signed multisets on 244 cases with injected sparse labels, shuffled "
        "clauses and shuffled literals. It checked a drop of exactly 3*m+7 "
        "occurring auxiliary variables and a repeated-literal counterexample "
        "to degree thresholds three and five. Literal permutations are "
        "tested by the replay, while Lean checks whole-clause permutations."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "An incidence degree threshold distinguishes each main or wire row "
        "from gadget rows even when high-degree source labels occur. The "
        "gadget variables are then recovered without recognizing the "
        "coordinates individually, and each copied occurrence reads its "
        "source from the single matching binary clause."
    ),
    "convergence": (
        "One pass recovers the planted gadget. Removing it and contracting "
        "the signed wire pairs restores the exact original clause family "
        "and eliminates the planted auxiliary variables on the image."
    ),
    "obstruction": (
        "This does not decrease the complexity of the arbitrary source "
        "formula. Exact-three distinct supports alone do not certify that "
        "the inverse is sound, as shown by the finite unsatisfiable fixture."
    ),
    "nextTest": (
        "Design a guarded, sound inverse on general input with a checkable "
        "local certificate for deletions and contractions. Test invariance "
        "to low-degree padding intended to spoil the threshold, and charge "
        "each certified reduction against the progress of the residual "
        "problem."
    ),
}
state["remaining"] = (
    "Supply a correct uniform deterministic 3-SAT solver with a fixed "
    "polynomial worst-case native time bound and apply the checked P=NP "
    "bridge. The recovered formulas can still be arbitrary 3-SAT instances."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
