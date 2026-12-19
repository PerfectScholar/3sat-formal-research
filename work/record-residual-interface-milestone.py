"""Record the verified interface factorization and its negative-crossing fixed point."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
dependencies = [
    "ResidualSeedNative", "ResidualSplitShape", "ResidualSplitNative", "ResidualTripleBridgeNative",
]
modules = [
    "ResidualInterfaceSplit", "ResidualInterfaceRename", "ResidualInterfaceSchedule", "ResidualInterfaceCopies",
    "ResidualInterfaceBridge", "ResidualInterfaceMask", "ResidualInterfaceMaskNative",
]

for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 70 and state["latest"]["lean"][-1] == "outputs/ResidualTripleBridgeNative.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 71 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-interface-analysis.md",
    "experiment": "outputs/residual_interface_experiment.py",
    "verifiedTheorems": [
        "When each side validates its local signed plan and the two plans hit every crossing row, SAT of the input "
        "equals the conjunction of the two reduced SAT questions. Witnesses lift by gluing on the disjoint scopes.",
        "The combined child size plus two is at most the parent size. At most v+1 structural visits and "
        "2*v^2*(v+1) offered signed seed pairs are charged across the recursion. The integrated decider is correct.",
        "Signed plan detection is equivariant under arbitrary injective renaming. Local phase checks transport, "
        "with each transported output contained in the renamed output from the original check.",
        "A signed seed pair recovers a side on any two disjoint renamed split copies with crossings covered "
        "by their local plans when the extra rows avoid the selected seed literal. The two outputs are subformulas "
        "of their renamed source rows. The number of crossings is unrestricted by the theorem.",
        "The native three-bridge family satisfies the sufficient conditions after entry preparation. The certified "
        "split solves two local problems with no enumeration of phases on the former three-name separator.",
        "A redundant negative row per active name preserves SAT and the active set, blocks every proposed interface "
        "split at every cap, and preserves the earlier repair, two coverage scans and small balanced-separator "
        "fixed points. Their simultaneous fixed-point SAT class is NP-hard by a verified native reduction.",
    ],
    "replay": "Build the reused dependency modules and the listed Lean modules in recorder order with "
    "work/check-research-lean.ps1 -Source. Run py -3.12 -B outputs/residual_interface_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named results with standard axioms. Python audited 4,752 partitions "
    "and 264 accepted splits on 160 small formulas with exhaustive answers. The 1,818-name fixture gave two 104-row "
    "outputs with zero phase branches, including after 512 additional crossings. An injectively relabeled fixture "
    "found its split after 152 distinct seed regions. The mask rejected all 4,421 distinct seed regions on a smaller "
    "fixture. Coverage failures, a satisfying lift and the capped repair skip were also replayed. A Python "
    "prototype extending the plan by unit consequences recovered both original outputs on five masked sizes.",
}
state["algorithmArgument"] = {
    "convergence": "Analyze the two local phases independently. A witness reconstruction certificate for each "
    "side suffices when every crossing shares a certified literal with their union. Decreasing total active size pays "
    "structural visits, and signed pairs bound discovery. Explicit-row overhead per candidate is polynomial analytically "
    "for the fixed local cap. Fallback decisions remain separate.",
    "obstruction": "All-negative crossing rows hit no literal in either offered positive plan. The common negative "
    "anchor is realized using an existing small grid row and two established phase marks, so the obstruction can be "
    "added by a satisfiability-preserving native polynomial map. The combined promise still carries arbitrary 3-SAT.",
    "nextTest": "Formalize the unit-extended phase prototype and prove the observed recovery for the entire negative-mask "
    "family. Charge propagation and revalidation, then seek a uniform encoded bound for the remaining states regardless "
    "of phase-cover failure.",
}
state["remaining"] = (
    "The whole algorithm decides arbitrary encoded 3-SAT correctly. The interface recursion has proved linear visit "
    "and cubic candidate-test bounds and uses the previous complete decision as a fallback. A uniform fixed polynomial "
    "native bound on the full algorithm and the unconditional P=NP proof remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
