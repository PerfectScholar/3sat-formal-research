"""Record the unit-extended interface solver, recovery and phase-selection gap."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
dependencies = [
    "ResidualSplitProjection", "ResidualInterfaceSplit", "ResidualInterfaceRename",
    "ResidualInterfaceSchedule", "ResidualInterfaceCopies", "ResidualInterfaceBridge",
    "ResidualInterfaceMask", "ResidualInterfaceMaskNative",
]
modules = [
    "ResidualInterfaceUnits", "ResidualInterfaceUnitCorners", "ResidualInterfaceUnitSide",
    "ResidualInterfaceUnitFixture", "ResidualInterfaceUnitMask", "ResidualInterfaceUnitWork",
]

for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 71 and state["latest"]["lean"][-1] == "outputs/ResidualInterfaceMaskNative.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 72 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-interface-units-analysis.md",
    "experiment": "outputs/residual_interface_units_experiment.py",
    "verifiedTheorems": [
        "The executable rule compiler preserves row and literal membership. Every model agreeing with the local "
        "seed agrees with its least unit closure. The closure does not introduce names outside the local formula.",
        "If all retained rows have width at least two after a consistent phase, that phase is already closed. "
        "For the two anchor tiles, exactly six forced negatives extend the twelve positive marks to a full phase. "
        "On source rows of width at least two, the remaining distant rows and support rows leave the phase fixed.",
        "The negative-mask family has its original two scopes. The unit-extended checker certifies both phase "
        "lifts after entry preprocessing and reduces each side to a subformula of its renamed source rows. "
        "In particular the native reduction of every encoded 3-SAT input admits this split.",
        "The integrated decider is correct for every encoded 3-SAT input. The interface stage has at most v+1 "
        "visits and 2*v^2*(v+1) offered trials. For an initial explicit key with m rows of width at most w, "
        "at most 2*(m*w)^2 times that number of trials is charged in local unit rule examinations. "
        "The clause count and width do not grow on an accepted split.",
        "A six-name formula has a discovered partition where even all logical consequences of the selected "
        "phases cannot hit one crossing. A different phase passes both local certificates and covers it.",
    ],
    "replay": "Build the dependency and listed Lean modules in recorder order with work/check-research-lean.ps1 "
    "-Source. Run py -3.12 -B outputs/residual_interface_units_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named statements with standard axioms. Python checked 1,920 closures, "
    "12,613 matching witnesses, 4,825 derived signed facts and 392 accepted splits. On five masked sizes including "
    "the 1,818-name fixture it derived exactly six extra marks and used two sweeps per side, recovering the two "
    "104-row outputs at the largest size. It also reproduced the blocked six-name phase and its successful alternative. "
    "Small Lean evaluator checks passed. A direct evaluation of the masked native index was stopped after about "
    "three minutes without output, separately from the kernel proof of recovery.",
}
state["algorithmArgument"] = {
    "convergence": "Compile local signed unit implications and close the proposed marks. No unit remains in "
    "the fixed-phase residual on the masked reduction. Strict total variable decrease pays recursive visits, and "
    "the unchanged row-count and width caps bound unit examinations across all offered candidates.",
    "obstruction": "Saturating one given phase can reveal hidden literals but cannot select a different hypothesis. "
    "A six-name formula has two locally realizable original phases that jointly miss a negative crossing, even after "
    "complete consequence extraction. A different phase discharges the crossing on that partition.",
    "nextTest": "Design candidate phases from crossing clauses that the current certified phases miss. Study "
    "when a single flip or a small signed obligation set is enough, how to find it, and whether its native discovery "
    "and residual-state costs can be bounded independently of the failed phase.",
}
state["remaining"] = (
    "The new integrated algorithm is correct on every encoded 3-SAT input. Candidate discovery and unit-rule "
    "examinations in its interface stage have fixed polynomial schedules with a fixed local projection cap. "
    "Its complete fallback's native worst-case time and the unconditional P=NP proof remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
