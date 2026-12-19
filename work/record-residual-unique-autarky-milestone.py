"""Record deduplication and the distinct-support frequency obstruction."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualUniqueAutarky",
    "ResidualUniqueAutarkyBlocks",
    "ResidualUniqueAutarkyShape",
    "ResidualUniqueAutarkyNative",
    "ResidualUniqueAutarkyPhase",
    "ResidualUniqueAutarkyBarrier",
]
for module in modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 83 and state["latest"]["lean"][-1] == "outputs/ResidualAutarkyProfileBarrier.lean":
    history.insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })
elif len(history) != 84 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-unique-autarky-analysis.md",
    "experiment": "outputs/residual_unique_autarky_experiment.py",
    "verifiedTheorems": [
        "Deduplicating exact signed clause lists preserves pointwise evaluation and the "
        "width-three language. Occurrence counts then depend only on the set of rows. "
        "The deduplicating partial decider is sound and runs in fixed native polynomial time.",
        "Distinct negative cross-block triples bias every nonanchor default polarity to false. "
        "Any nonempty candidate autarky must use at least four true names in some block, "
        "whereas the two anchor exceptions and one override supply at most three.",
        "The source projection is exact for each source assignment. A guard can honor one pin "
        "and keep an anchor false, so every satisfiable single-pivot phase of the protected "
        "image still fails majority closure.",
        "The native polynomial reduction produces a duplicate-free list of genuine ternary "
        "clauses with pairwise distinct supports and preserves 3-SAT membership as satisfiability. "
        "The language of such satisfiable inputs receiving no answer from the complete "
        "partial decider is NP-hard.",
    ],
    "replay": "See work/residual-unique-autarky-analysis.md and run "
              "py -3.12 -B outputs/residual_unique_autarky_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named declarations with standard axioms. "
               "The factored Python replay checked 706 profile trials, 192 materialized voting "
               "supports and 148 pinned guard assignments. It calculated the three expanded "
               "output sizes without allocating the full images.",
}
state["algorithmArgument"] = {
    "convergence": "Exact duplicate elimination and the previous preprocessing have native "
                   "fixed polynomial bounds, but this new family reaches a fixed point as supplied.",
    "obstruction": "A distinct cross-block clause changes occurrence statistics while leaving "
                   "the full projected source relation unchanged. The joined image defeats "
                   "both uniform prescriptions, every one-bit frequency override, and "
                   "the common-pivot, phase-lookahead and binary-group shortcuts.",
    "nextTest": "Use the exact main-block projection to seek observable guards or neutral "
                "interfaces without relying on the construction's numeric tags. Measure "
                "the normalized source left by such a projection and distinguish removal "
                "of artificial votes from progress on that source.",
}
state["remaining"] = (
    "The deduplicating partial decider is sound and native polynomial-time. Its fallback "
    "remains NP-hard even without repeated supports. The exact downstream solver "
    "has no verified uniform polynomial worst-case bound for all encoded 3-SAT. P=NP is open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
