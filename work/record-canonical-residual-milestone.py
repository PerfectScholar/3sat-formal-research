"""Record the canonical residual search with its connected families."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "outputs/CanonicalResidual.lean",
    "outputs/RankedResidualWorklist.lean",
    "outputs/CanonicalResidualSearch.lean",
    "outputs/CanonicalResidualBoundary.lean",
]

if len(history) == 60 and state["latest"]["lean"][0] == "outputs/AutarkyUnitClosure.lean":
    history.insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })
elif len(history) != 61 or state["latest"]["lean"] != modules:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": modules,
    "analysis": "work/canonical-residual-analysis.md",
    "experiment": "outputs/canonical_residual_experiment.py",
    "verifiedTheorems": [
        "Canonical encoding preserves formula evaluation, while removing clause and literal "
        "duplicates and tautologies. Assignment restriction preserves exactly the models "
        "of the corresponding chosen branch after overwriting its pivot.",
        "Any shared residual witness lifts to a model along each path that produces the "
        "key. If every clause of a retained sibling contains a clause in the other "
        "sibling, overwriting the pivot with the retained value preserves every model.",
        "A binary worklist with a strictly decreasing natural rank has a proof-only "
        "forward-closed pool bounded by 2^(rank+1)-1. The executable worklist uses "
        "keys on demand and sets its fuel from rank.",
        "The canonical residual solver, with forced unit decisions and sibling coverage, "
        "correctly decides arbitrary inputs to the native 3-SAT language.",
        "The distinct-boundary family keeps both decisions at each of its first n pivots. "
        "The completed rejection visits at least 2^n different terminal keys. This is "
        "realizable by width-three inputs with at most 3*n+8 clauses and no label "
        "greater than 3*n+2.",
    ],
    "replay": (
        "Build the listed modules with work/check-research-lean.ps1 -Source. "
        "Run py -3.12 -B outputs/canonical_residual_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the declarations with standard axioms and ran the "
        "entry point on the empty formula, an empty clause, opposing units, a formula "
        "with repeated literals, and an invalid-width input. Python agreed with "
        "exhaustive truth tables on 520 formulas. On the earlier connected family "
        "Lean execution reproduced 13 expansions at n=2. At "
        "n=8, the worklist expanded 43 keys, versus 67 with equality alone and 1789 "
        "visits with cover and no global cache. It expanded 323 keys at n=64. "
        "The new family attained 1024 distinct terminal prefix keys at n=10."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Forget assignments once their effect is captured by the remaining clauses. "
        "Equality shares work between histories, and directed clause coverage supplies "
        "a witness transport that changes the pivot while keeping the unresolved assignment."
    ),
    "convergence": (
        "In the previous connected direct family, completed blocks affect the remaining "
        "formula by one repeated boundary clause or its absence. In the analytic layer "
        "count, the rejecting trace expands 5*n+3 keys for n>0 and four at n=0."
    ),
    "obstruction": (
        "The new family puts each prior branch choice into its own binary boundary row. "
        "All residual rows are at least binary before the terminal prefix layer, so a "
        "missing binary row cannot be covered by a strictly smaller row. Distinct "
        "prefix assignments give distinct keys under the verified pivot order."
    ),
    "nextTest": (
        "Search for certified summaries of distinct boundary rows, using the unresolved "
        "relation across the interface and charging discovery together with the number "
        "of remaining states."
    ),
}
state["remaining"] = (
    "The solver is correct on arbitrary 3-SAT. The certified exponential family rules "
    "out a uniform fixed polynomial bound for this worklist and pivot order. "
    "The goal still requires a fixed polynomial worst-case native time theorem "
    "on arbitrary encoded inputs and the unconditional P=NP consequence."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
