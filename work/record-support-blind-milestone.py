"""Record the uniform indexed reduction into an affine preprocessing fixed point."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/support_blind_reduction.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/DistinctSupports.lean",
        "outputs/DistinctSupportPins.lean",
        "outputs/SupportBlindReduction.lean",
        "outputs/SupportBlindShape.lean",
        "outputs/SupportBlindIndexed.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "If every clause has exactly three distinct variable labels and "
        "each three-label support identifies a single signed clause, "
        "the current signed XOR detector reports no gate, including "
        "candidate triples with repeated labels.",
        "A fixed 13-clause gadget is satisfiable, its clause supports are "
        "distinct, and all its models set coordinates three, four, and "
        "five to false. Adding the clause requiring one of those bits "
        "to be true makes it unsatisfiable.",
        "For every indexed width-at-most-three formula, including empty "
        "clauses, shorter clauses, and repeated literal occurrences, "
        "the reduction gives an equisatisfiable exact-width-three "
        "formula together with both witness directions and the exact "
        "projection onto original assignments.",
        "For m clauses over Fin n, the output label type has n+3*m+8 "
        "slots, and the number of clauses is at most 7*m+13. The XOR "
        "detector and the full mixed affine projection together retain "
        "the output unchanged with no affine equations.",
    ],
    "replay": (
        "With AffineGateRows and MixedAffineProjection compiled, run "
        "work/check-research-lean.ps1 -Source on the listed modules in order, "
        "then py -3.12 -B outputs/support_blind_reduction.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked all five modules with only standard axioms. "
        "Python checked projection over 83802 assignments extending "
        "feasible gadget states and explicitly lifted 65 input models. "
        "The fixed gadget has six models. A detectable four-clause XOR "
        "became a 41-clause formula from which the detector recovers nothing."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Delete one clause from a fixed small unsatisfiable input to obtain "
        "a single satisfiable gadget enforcing the falsity of the deleted "
        "clause. Share two of its pinned bits across all links. Each source "
        "clause gets three unique occurrence labels, and the wires equate "
        "each filled occurrence to its original variable while fixing "
        "each blank occurrence to false."
    ),
    "convergence": (
        "The source and wire clauses can be reconstructed from the supports "
        "of their occurrence labels. A wire has one occurrence label, a "
        "source row has three, and a gadget clause has zero. The two wires "
        "for the same slot use distinct pad labels. These cases guarantee "
        "support uniqueness and reduce the affine preprocessing result "
        "to its original CNF with an empty equation list."
    ),
    "obstruction": (
        "Affine projection is exact, but the presently checked extractor "
        "can be made ineffective by a witness-preserving transformation "
        "of any input of width at most three. This is a fixed point for "
        "the present preprocessing stage, not a SAT time lower bound."
    ),
    "nextTest": (
        "Connect the indexed construction to the native CNF encoding via "
        "the existing polynomial zipIdx, map, and flatMap combinators. "
        "Test whether a checked discovery of the constant gadget followed "
        "by unit propagation and signed equivalence contraction can undo "
        "the construction, and quantify that recovery separately from "
        "solving the recovered arbitrary source formula."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. The current reduction certifies "
    "clause and label counts and exact witnesses, without a native bit-time "
    "theorem. It exposes a blind input class for one preprocessing pipeline."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
