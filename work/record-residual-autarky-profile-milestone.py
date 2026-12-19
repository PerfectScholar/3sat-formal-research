"""Record polarity recovery, native bounds and the next fallback obstruction."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualPureSweepNative",
    "ResidualUniformAutarky",
    "ResidualUniformAutarkyNative",
    "AutarkyPadding",
    "ResidualAutarkyProfile",
    "ResidualAutarkyProfileNative",
    "ResidualAutarkyProfileRecovery",
    "ResidualAutarkyPolarityLower",
    "ResidualAutarkyProfileBarrier",
]
for module in modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 82 and state["latest"]["lean"][-1] == "outputs/ResidualUniformAutarkyBarrier.lean":
    history.insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })
elif len(history) != 83 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-autarky-profile-analysis.md",
    "experiment": "outputs/residual_autarky_profile_experiment.py",
    "verifiedTheorems": [
        "The frequency prescription and all one-name overrides compute their greatest compatible "
        "autarkies. Erasing all touched clauses preserves satisfiability even if the prescriptions "
        "overlap and disagree. Saturated preparation reaches a fixed point in at most m+1 rounds.",
        "Preparation and the three existing binary shortcuts, including failed discovery, have "
        "a fixed native multitape polynomial bound. The full encoded decision is correct.",
        "For any coordinate sign mask, a single frequency step removes all previous auxiliary "
        "padding without receiving the mask, retaining a sublist of the shifted, sign-changed source.",
        "Parity-flipped padding forces every nonempty occurring autarky to assign at least n names "
        "with each sign. Prescriptions differing from either uniform assignment on fewer than n "
        "names therefore cannot find an autarky on these instances.",
        "Repeating existing all-negative clauses preserves every model but defeats both the "
        "frequency candidates and uniform preparation. A native polynomial reduction proves that "
        "satisfiability on inputs where the entire partial decider declines remains NP-hard.",
    ],
    "replay": "See work/residual-autarky-profile-analysis.md and run "
              "py -3.12 -B outputs/residual_autarky_profile_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named declarations with standard axioms. The Python "
               "replay compared 1,005 greatest domains with exhaustive subsets and lifted 79 models. "
               "It removed padding in 45 arbitrary-mask controls and all 15 eight-flip controls, "
               "checked 934 name-and-sign pair constructions, and reproduced two multiplicity-based "
               "fixed points. Small Lean runs confirmed both decisions and the original width guard.",
}
state["algorithmArgument"] = {
    "convergence": "The inner domain lists and outer clause lists shrink. Count comparisons, "
                   "all trial profiles and their rejects fit native polynomial time.",
    "obstruction": "Sign frequency discovers the old padding independently of the flip mask, "
                   "but it is sensitive to multiplicity. The new hardness family exploits that "
                   "sensitivity. Independently, parity-based examples rule out every fixed bound "
                   "on deviations from a uniform assignment.",
    "nextTest": "Make polarity discovery invariant under redundant copies and test whether "
                "distinct clauses can still force an unproductive prescription. Track how "
                "much of the normalized source survives after padding removal, since removing "
                "the padding leaves the original decision problem.",
}
state["remaining"] = (
    "There is a verified total correctness theorem. Frequency and uniform preparation plus the "
    "three binary shortcuts form a native polynomial partial decider. Its fallback SAT language "
    "is NP-hard. A uniform native polynomial worst-case bound for the full decision and an "
    "unconditional P=NP proof remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
