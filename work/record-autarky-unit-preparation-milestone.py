"""Record the exact reduction of saturated probing to source unit propagation."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "outputs/AutarkyUnitClosure.lean",
    "outputs/AutarkyUnitPreparation.lean",
    "outputs/AutarkyUnitSearch.lean",
]

if len(history) == 59 and state["latest"]["lean"][0] == "outputs/AutarkySaturatedProjection.lean":
    history.insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })
elif len(history) != 60 or state["latest"]["lean"] != modules:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_unit_experiment.py",
    "verifiedTheorems": [
        "For a source without empty rows, a nonempty set of occurring saturated signs "
        "is probe-fixed exactly when original and mate signs are paired, each original "
        "and the center have an available phase, and the original domains are unit-closed.",
        "For every initial allowed set of occurring saturated signs, including initially "
        "unpaired signs, close the compendium of original unit-propagation rules from "
        "facts forced by absent phase pairs. Detect conflicts and lift the surviving "
        "domains and permitted center phases. The result equals the original probe preparation.",
        "With L source literal occurrences, the unit-rule sweep schedule examines "
        "at most L squared rules per normalization. The count covers rule examinations.",
        "If an original-variable split has two nonempty prepared children and the parent "
        "has both center phases, intersection projection retains both children.",
        "The executable replacement for normalization and the component step "
        "preserves every projection check and every logged transition on occurring "
        "sign sets. The replacement decides arbitrary 3-SAT correctly.",
    ],
    "replay": (
        "Rebuild AutarkySaturation and AutarkyPreparedProjection with "
        "work/check-research-lean.ps1 -Source. Rebuild the listed modules in order. "
        "Run py -3.12 -B outputs/autarky_unit_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the declarations with standard axioms. "
        "The independent domain-filter implementation matched the old probe normalizer "
        "on 8720 exhaustive masks and 2496 seeded masks. For the n=12 connected root, "
        "the old implementation scheduled 66 closure calls and the domain-filter "
        "implementation inspected 32 source rows. These counts use different units. "
        "Lean executed the replacement on an empty formula, an empty clause, "
        "opposing units, a satisfiable formula with repeated literals, and a width-four input."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "A unique eligible literal in an original clause rules out its opposite. "
        "Conversely, if every original unit consequence is already forced, erasing "
        "one conflicting sign still leaves a head on every lifted row and every "
        "saturation row. This makes the probe round inert."
    ),
    "convergence": (
        "Project allowed marks to paired domains and express missing phases as facts. "
        "Least forward closure reconstructs the greatest supported domain. "
        "The component theorem and transition equality eliminate repeated component "
        "computations and probes while preserving the existing logged search."
    ),
    "obstruction": (
        "Each surviving child retains the original center choices. Restrict a child "
        "to the positive center phase and keep the original domains; this yields "
        "a probe-fixed obstruction to intersection with an opposite sibling. The "
        "connected direct lower-bound family from milestone 60 still expands "
        "exponentially because the new evaluator preserves its trace."
    ),
    "nextTest": (
        "Use the original unit-closed domains to test witness maps that can change "
        "the pivot phase while preserving the unresolved clause relation. Compare "
        "the cost of recognizing sufficient certificates and the number of remaining "
        "reachable residuals."
    ),
}
state["remaining"] = (
    "The executable unit-propagation evaluator decides arbitrary 3-SAT correctly. "
    "The fixed polynomial worst-case bound on original encoded inputs and the "
    "resulting unconditional P=NP proof remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
