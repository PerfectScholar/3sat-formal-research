"""Record the Boolean polynomial certificate transfer and degree lower bound."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/ternary_monitor_certificates.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": ["outputs/TernaryMonitorCertificates.lean"],
    "experiment": experiment,
    "verifiedTheorems": [
        "A Boolean-cube certificate for the vanishing of the monitor product has "
        "clause weights of bounded polynomial degree. Restricting the two monitor "
        "bits to one and substituting an affine expression for each local gate "
        "converts it to an original 3-CNF refutation with no degree increase.",
        "A single gate identity lifts each original clause consequence in the "
        "opposite direction. It uses three gate rows with multiplier degrees at "
        "most four. Combining the identities takes an original degree-d "
        "refutation to a monitor certificate of degree at most d+4.",
        "For the displayed single-clause local consequence, degree four is necessary "
        "and sufficient, even when both monitor rows are available. An affine "
        "restriction isolates one nonzero gate row and forces its weight to compute "
        "the product of four independent Boolean coordinates.",
        "For n original variables an unsatisfiable input always has a source "
        "refutation with multiplier degree at most n, and a monitor certificate "
        "with degree at most n+4. Such a certificate implies the warm state is complete.",
    ],
    "replay": (
        "With the pinned prior imports compiled, run work/check-research-lean.ps1 "
        "-Source outputs/TernaryMonitorCertificates.lean and "
        "py -3.12 -B outputs/ternary_monitor_certificates.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the degree transfer and sharp local degree "
        "with only standard axioms. Python ran exact sparse Boolean coefficient "
        "search on 45 fixtures. The explicit unsatisfiable fixtures had "
        "source/monitor minimum degree pairs (0,2), (1,3), and (0,4); "
        "the local isolated gate example had minimum degree 4."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "The monitor product is quadratic, but certificate multipliers carry global "
        "context. The activation substitution leaves only the final local gate row, "
        "which evaluates to the source clause's falsity polynomial. All substitution "
        "polynomials are affine. The reverse proof eliminates the two gate bits "
        "by an exact three-term polynomial identity."
    ),
    "convergence": (
        "The degree budgets are related in both directions by shifts zero and four. "
        "A Boolean indicator for every original assignment proves a uniform "
        "degree ceiling of n for refutations, without bounding witness search "
        "or size polynomially."
    ),
    "obstruction": (
        "A bounded multiplier-degree method for the final monitor equality must "
        "supply a refutation of the same multiplier degree for the original 3-CNF. "
        "Degree four is sharp for the local lifting identity. The checked certificates "
        "are polynomial identities as functions on the Boolean cube, with a bound "
        "on raw clause multipliers, distinct from a dynamic proof-degree notion."
    ),
    "nextTest": (
        "Relate the Boolean-cube coefficient system to explicit sparse proof size "
        "and to degree-bounded polynomial calculus. Test whether substitution "
        "preserves certificate search cost or only existence, and characterize "
        "families where repeated clause intersections make adaptive polynomial "
        "proof discovery more efficient."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply the P=NP "
    "bridge. The degree transfers do not give a fixed bound on certificate size or "
    "an efficient method for finding certificates."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
