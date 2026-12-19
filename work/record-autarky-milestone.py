"""Record the verified width obstruction and fixed-polarity closure."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = [
    "outputs/AutarkyWidth.lean",
    "outputs/AutarkyPrune.lean",
    "outputs/AutarkyPadding.lean",
]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_padding_experiment.py",
    "verifiedTheorems": [
        "An autarky satisfies every touched clause and restricting by it "
        "preserves satisfiability. If an assigned variable appears with "
        "opposite sign in k clauses whose remaining variable pairs are "
        "disjoint and avoid it, the autarky has at least k+1 names.",
        "The sign-paired padding supplies the disjoint pairs for each name and "
        "each sign. Its supports are distinct and ternary, the prior scope "
        "obstruction survives, and source witnesses project and lift.",
        "A single native polynomial-time reduction from arbitrary 3-SAT reaches "
        "the prior common fixed-point promise at the logarithm of the output "
        "clause count, with no nonempty autarky up to that size. If the image "
        "has m clauses, every nonempty autarky restricted to occurring names "
        "has width s with m < 140*s^2. A native polynomial-time solver on "
        "the stated logarithmic promise implies P=NP.",
        "For any fixed value map, the greatest compatible autarky is found by "
        "pruning, in at most the number of occurring names in rounds. The "
        "all-true map finds every fence name in the padded family. A ternary "
        "two-clause instance has an autarky with mixed values but neither "
        "constant value map finds any assigned name.",
    ],
    "replay": (
        "With SignedScopePadding compiled, compile the modules in the listed "
        "order using work/check-research-lean.ps1 -Source. Run "
        "py -3.12 -B outputs/autarky_padding_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the declared theorems with standard axioms. "
        "The Python replay checked 99 padded cases, three adaptive cases, "
        "188 source assignment lifts, exhaustive widths one through three "
        "on an 844-clause fixture, and the fixed-polarity pruning behavior."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Re-sign existing hub clauses and attach opposite-sign testers using "
        "two disjoint groups of auxiliaries. A chosen literal must pick a "
        "partner from each disjoint pair among the clauses it falsifies."
    ),
    "convergence": (
        "The native reduction has an explicit quadratic clause bound and gives "
        "a square-root width obstruction. Given polarities, pruning preserves "
        "every compatible autarky and every strict round discards a name."
    ),
    "obstruction": (
        "Bounded assignment enumeration can fail even though a global "
        "fixed-polarity closure removes the padding. The verified native "
        "runtime here is for the reduction. The closure's formalized budget "
        "counts rounds, and arbitrary polarity selection is a separate problem."
    ),
    "nextTest": (
        "Classify discovery of a nonempty autarky when the polarities are also "
        "unknown. Test linking each variable to a private complementary copy "
        "and using the two opposite signs of a predecessor to require a "
        "successor or its copy to enter any autarky. Bidirectional links to a "
        "reserved center may force every nonempty autarky to reach all source "
        "variables while allowing every complete source witness to extend."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic 3-SAT solver with kernel-verified "
    "correctness and fixed polynomial worst-case native time, then apply "
    "the existing P=NP bridge. The new results delimit autarky width and "
    "fixed-polarity discovery for specific reductions."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
