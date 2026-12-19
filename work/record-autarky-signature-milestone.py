"""Record the checked conflict signature measure and its scope."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = [
    "outputs/AutarkySignatures.lean",
    "outputs/AutarkySignatureBudget.lean",
    "outputs/AutarkySignatureFixtures.lean",
    "outputs/AutarkySignatureObstruction.lean",
]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_signature_experiment.py",
    "verifiedTheorems": [
        "A conflict signature is the unordered set of its two prepared deletion "
        "outcomes. After restricting eligibility, intersect each old outcome with "
        "the new eligible set and prepare it again. This gives the new signature. "
        "The number of distinct live signatures can only decrease under restriction.",
        "Both children of any polarity branch strictly decrease the signature "
        "count. The chosen deletion removes every live conflict with the pivot's "
        "signature, while restriction may coalesce surviving signatures.",
        "Write r(C) for the distinct signature count of a mark set C. The existing "
        "component worklist spends at most max(1,2*|C|-1)*2^r(C) expansions starting "
        "from C. Across initial components the bound is a sum. The local inequality "
        "pays for repeated child keys even before global memoization removes them.",
        "An equality star with n positive leaves has one signature at its prepared "
        "root. The complete worklist trace from that root expands at most 8*n+6 keys.",
        "Unary model variation and the ability to toggle a second variable while a "
        "first is true force the observed variables to have distinct signatures. "
        "Directly saturating n freely varying source variables therefore gives "
        "prepared root rank at least n.",
        "On the earlier single buffered component, the exponential trace lower "
        "bound and the new potential imply 2^n <= (4*n+15)*2^r at the prepared root. "
        "Consequently the signature count in that component is at least "
        "n-log2(4*n+15).",
    ],
    "replay": (
        "After milestone 56, rebuild outputs/AutarkyComponentLower.lean to expose "
        "the singleton component list lemma. Compile the four listed modules in "
        "order with work/check-research-lean.ps1 -Source. "
        "Run py -3.12 -B outputs/autarky_signature_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted all theorem audits with standard axioms. Python "
        "checked 1267 local budgets, 2428 restriction steps and 253 polarity "
        "branches. Equality stars with 2, 4, 8, 16 and 32 variables each had one "
        "signature, one initial component and two expansions. The buffered and "
        "directly saturated independent families had observed signature counts "
        "1, 2, 3, 4, 5, 6 and 7 for n=0..6."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Preparation is a monotone reductive idempotent map. The greatest fixed "
        "subset property makes preparing an intersection insensitive to an "
        "earlier preparation on one operand. This transports an outcome "
        "equivalence through every later deletion or component restriction."
    ),
    "convergence": (
        "On a split into disjoint nonempty components, the sum of 2*|C|-1 reserves "
        "one expansion for the parent. On a polarity branch the exponent falls "
        "for both children and each child uses fewer marks. A list mass inequality "
        "turns these local budgets into a bound on the exact worklist trace."
    ),
    "bitCost": (
        "The solver continues to use its existing branch policy. Signature counts "
        "are analysis quantities and do not add work to that policy. Evaluating "
        "a state's signature explicitly uses two preparations per live conflict "
        "and comparison of the resulting finite mark sets. The proved potential "
        "bounds expansions, and the native fixed-polynomial time theorem is pending."
    ),
    "obstruction": (
        "Exact normalized outcome equality is powerful when choices coincide, "
        "but pairwise model variability already forces separation. This can occur "
        "on easily satisfiable directly saturated formulas. On the buffered "
        "single-component family the near-linear signature count and exponential "
        "expansion bound are both within the current first-conflict policy."
    ),
    "nextTest": (
        "Seek a weaker computable comparison of branch outcomes that preserves "
        "existence and a witness-reconstruction rule even when their complete "
        "mark sets differ. Start with redundant sign differences and tested "
        "one-sided coverage, charging the search for a certificate and the "
        "residual expansions separately."
    ),
}
state["remaining"] = (
    "The existing component solver is correct for arbitrary 3-SAT and has a "
    "sharper conditional expansion bound by distinct normalized conflict "
    "outcomes. The buffered family still forces exponential expansions under "
    "the given policy. A uniform fixed polynomial worst-case native machine "
    "bound for arbitrary 3-SAT and the unconditional P=NP proof remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
