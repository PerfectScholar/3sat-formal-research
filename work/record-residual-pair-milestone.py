"""Record the checked clause-twin fold and incidence-driven phase."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
path = workspace / "work" / "goal-research-state.json"
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
dependencies = ["ResidualSeedBarrier", "ResidualPhaseGrids"]
modules = [
    "ResidualTwinFold", "ResidualPairPlanner", "ResidualTwinFixedNative",
    "ResidualPairSpare", "ResidualPairSpareProjection",
]

for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 66 and state["latest"]["lean"][-1] == "outputs/ResidualSpareNative.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 67 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-pair-analysis.md",
    "experiment": "outputs/residual_pair_experiment.py",
    "verifiedTheorems": [
        "Folding exact opposite-tail clauses preserves formula evaluation on every assignment. "
        "For m rows of width at most w it adds at most m*w bodies, does not enlarge width "
        "or the active name set, and lowers width if all widest rows have mates.",
        "Scanning active variable pairs reads exactly the complete signed broadcasts. "
        "At least three active names imply that any discovered pair is a derived binary body. "
        "The scan has at most v^2 eligible records for v active names.",
        "The joint proposal sets every discovered endpoint true and uses the prior phase "
        "certificate. Every accepted proposal decreases the active name count and preserves "
        "satisfiability. The integrated fallback decider is correct on arbitrary encoded 3-SAT.",
        "Every canonical spare-pair construction has exactly four detected pairs. The resulting "
        "eight-name plan passes the bounded separator check, and every retained row is a "
        "renamed source row. The statement holds on the previous native reduction of "
        "every encoded input and preserves its 3-SAT decision bit.",
        "On exact width-three distinct supports the new scan and fold are both inert. "
        "SAT on these two new fixed points is NP-hard by the earlier native reduction.",
    ],
    "replay": "Build the exposed dependencies ResidualSeedBarrier and ResidualPhaseGrids "
    "and then the listed modules in order with work/check-research-lean.ps1 -Source. "
    "Run py -3.12 -B outputs/residual_pair_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the declared theorems with standard axioms. "
    "The Python replay matched the direct and indexed scans, tested 9,600 assignments "
    "on 300 small formulas, and rejected a satisfiable case whose proposed phase was incorrect. "
    "On the spare-pair family through n=32 it detected the four pairs without label hints. "
    "At n=32 folding alone changed 8,771 rows to 1,522. The separate shared-phase check "
    "used 101 local checks, projected 802 private variables, and left exactly 104 source rows. "
    "The resulting elimination trace had 68 expansions and no binary decisions. "
    "Four split-sign fixtures blocked 163,458 bounded phase probes, and the supplied "
    "twelve-name joint phase passed. A separate check tested 80 model lifts. "
    "The split-sign results are experiments, separate from the two-rule hardness theorem.",
}
state["algorithmArgument"] = {
    "convergence": "The incidence scan tests at most 2*v^3 row memberships and proposes "
    "one phase. Its separator checker scans at most v*(v+1) fence and seed pairs, with "
    "bounded local tables at fixed cap. The fold adds at most three bodies per width-three "
    "row. The charged scans, bit comparisons and subsumption are polynomial analytically "
    "for this preprocessing, with separate Lean proofs of semantics and counts.",
    "obstruction": "A complete broadcast implies a positive disjunction, so jointly "
    "assigning all endpoints requires a separate check. Exact-width distinct supports "
    "prevent all twin bodies and complete broadcasts while retaining NP-hardness. "
    "This is a fixed-point theorem for the new pair and fold stage only.",
    "nextTest": "Separate the implications furnished by a single opposite-tail pair "
    "from small derivations across distinct supports. Test sign-split link families "
    "that spread the evidence for phase changes across several positive pairs. Charge "
    "their discovery together with the surviving search states.",
}
state["remaining"] = (
    "The extended solver is correct for arbitrary encoded 3-SAT. The complete solver's "
    "fixed polynomial worst-case native time bound and the unconditional P=NP conclusion "
    "still require a uniform argument."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
