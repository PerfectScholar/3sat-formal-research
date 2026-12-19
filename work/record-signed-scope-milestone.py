"""Record the verified signed common fixed-point reduction."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = ["outputs/ScopeIncidence.lean", "outputs/SignedScopePadding.lean"]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/scope_padding_experiment.py",
    "verifiedTheorems": [
        "Preserving all padded clause supports and using no additional names "
        "preserves the fence-size lower bound for any selector that includes "
        "all clauses incident to one occurring variable. Both bounded core "
        "preprocessors remain fixed on these support extensions of width three.",
        "The signed extension preserves models under the existing uniform "
        "lift and projection, retains distinct ternary supports and gives every "
        "occurring variable both polarities.",
        "A single native polynomial-time reduction from arbitrary 3-SAT "
        "reaches the common fixed points of the two core preprocessors and "
        "affine extraction at the logarithm of the output clause count, with no "
        "pure literal. A native polynomial solver on that promise implies P=NP.",
        "Restricting precisely auxiliary names 0, 1 and 3 to true in the "
        "signed padding restores the shifted source formula exactly.",
    ],
    "replay": (
        "With ScopePadding, PaddedScopeFixed and FixedScopeHardness compiled, "
        "compile outputs/LogScopePadding.lean, outputs/LogScopeHardness.lean "
        "and the listed modules using work/check-research-lean.ps1 -Source. "
        "Run py -3.12 -B outputs/scope_padding_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the public declarations with standard axioms. "
        "Python replay checked 198 signed padded cases for distinct supports, "
        "full incident scopes, both polarities and three-name recovery. It "
        "checked witness evaluation on 188 source assignments for both versions."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Flip the hub sign in one fence clause; append one negative occurrence "
        "for every nonhub name using distinct two-auxiliary supports. The name "
        "set and original supports still witness the same selection obstruction."
    ),
    "convergence": (
        "The added rows increase the total clause count by at most a factor of "
        "four. The strengthened size lemma preserves the logarithmic bound on "
        "the output cap; all checked stages start at a fixed point."
    ),
    "obstruction": (
        "The NP-hard promise incorporates no pure literals and defeats any "
        "scope-limited selector that takes an entire incident neighborhood. "
        "The signed padding still admits a safe partial assignment of size "
        "three and is removable by a method that finds that assignment."
    ),
    "nextTest": (
        "Study partial assignments satisfying every touched clause. A candidate "
        "obstruction is to require each assigned literal to have more than the "
        "allowed assignment size in clauses with disjoint remaining supports "
        "and opposite polarity. Test using separate groups of auxiliary names "
        "for the disjoint pairs. The hub tests would re-sign existing fence "
        "rows while the other tests would add previously unused supports."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic 3-SAT solver with kernel-verified "
    "correctness and fixed polynomial worst-case native time, then apply the "
    "existing P=NP bridge. The current negative results concern specified "
    "preprocessors and certify no general SAT time lower bound."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
