"""Record the native reductions to scope-limited preprocessing fixed points."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/scope_padding_experiment.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/ScopePadding.lean",
        "outputs/PaddedScopeFixed.lean",
        "outputs/FixedScopeHardness.lean",
        "outputs/LogScopePadding.lean",
        "outputs/LogScopeHardness.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "The incidence-padding extension preserves models in both directions "
        "and preserves the distinct ternary supports under an injective "
        "shift of the original labels.",
        "Each occurring variable's incident clauses contain the same cap+10 "
        "new names, hence a co-occurrence cut for any candidate is outside "
        "the scope cap. The degree filter selects the whole formula on the "
        "distinct-support inputs and also skips by scope. The affine stage "
        "is unchanged on the corresponding dense finite representation.",
        "Fixing the pure positive hub to true removes the added clauses "
        "exactly and restores the shifted source.",
        "For each fixed cap, arbitrary 3-SAT has a native polynomial-time "
        "many-one reduction to the common fixed-point SAT language. A "
        "polynomial-time solver on the promise yields P=NP.",
        "Adaptive padding of a distinct-support formula with m clauses uses "
        "m+26 padding names and at most 5*(m+26)^2 total clauses. Its two "
        "bounded core preprocessors still stop when the cap is floor(log2 "
        "of the output's clause count), and the affine stage stays fixed.",
        "The adaptive padding compiles to one binary-encoding polynomial-time "
        "machine. The family of common fixed points for logarithmic clause-count "
        "cap is NP-hard and a polynomial solver on its promise also yields "
        "P=NP.",
        "At the same logarithmic cap the running candidate-pair budget on "
        "m clauses is at most 9*m^3*(m+1), excluding scan and encoding costs.",
    ],
    "replay": (
        "With AnchorCoreReduction and SupportBlindNative compiled, run "
        "work/check-research-lean.ps1 -Source on the listed modules in order. "
        "Run py -3.12 -B outputs/scope_padding_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the five modules with standard axioms. "
        "The Python replay checks 165 fixed-cap and 33 adaptive padded "
        "formulas with sparse binary labels, and 188 witness lifts. The "
        "41-clause case grows to 513 clauses at fixed cap seven and stops "
        "in both bounded searches. The adaptive version has 3638 clauses, "
        "a cap of 11, and 67 padding labels in every incident scope."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Shift old labels away from a set of fresh names. Use a common "
        "positive hub with one clause per old label and nonhub new name and "
        "every unordered pair of nonhub new names. One hub assignment "
        "satisfies every added clause. Every occurring name reaches all "
        "new names through its own incident clauses."
    ),
    "convergence": (
        "Both capped local reducers stop without an accepted step on the "
        "padded inputs. Increasing the cap to the output clause-count "
        "logarithm still permits a polynomial-size padding that outruns it. "
        "The source syntax still satisfies the affine detector's fixed-point "
        "condition after adding the unique supports."
    ),
    "obstruction": (
        "The fixed-point SAT promise is still NP-hard, even with the "
        "logarithmic clause-count cap. The result covers the audited stages; "
        "pure-literal elimination on the positive hub directly removes this "
        "padding. It does not establish a lower bound on general SAT."
    ),
    "nextTest": (
        "Try a signed padding in which every occurring name has both "
        "polarities while source assignments retain a uniform extension "
        "and scope continues to exceed the cap. Quantify which broader "
        "preprocessors can remove the padding and isolate the remaining "
        "arbitrary 3-SAT structure."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic 3-SAT solver with kernel-verified "
    "correctness and fixed polynomial worst-case native time, then apply "
    "the P=NP bridge. This milestone proves hardness of a preprocessor "
    "fixed-point family via native polynomial reductions."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
