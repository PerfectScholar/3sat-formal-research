"""Record the checked branch projection and the guarded obstruction."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = [
    "outputs/AutarkyProjection.lean",
    "outputs/AutarkyProjectionSearch.lean",
    "outputs/AutarkyProjectionFixtures.lean",
    "outputs/AutarkyPreparedProjection.lean",
]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_projection_experiment.py",
    "verifiedTheorems": [
        "The closure test succeeds exactly when intersection with the target "
        "maps every nonempty relaxed witness in the source to another nonempty "
        "relaxed witness. Intersection preserves sign consistency, so success "
        "certifies a directed witness map for the original feasibility question.",
        "The new component worklist omits one child of a two-child branch when "
        "the projection test certifies coverage. Its arbitrary 3-SAT correctness "
        "and the earlier signature potential inequality hold in Lean.",
        "For L clauses one attempted test is charged L+1 closure calls. An "
        "expanded state is charged at most 2*(L+1) calls for the new check, "
        "and the sum over a trace is at most 2*(L+1) times its length.",
        "For the earlier buffered family the new worklist follows a single "
        "prefix path before reaching the hub and the empty state. From the "
        "prepared root its trace is bounded by n+2 expansions and "
        "2*(3*n+8)*(n+2) scheduled certificate closures.",
        "Replacing ordinary closure by consistency-aware preparation preserves "
        "the projection of every consistent witness whenever the strengthened "
        "check succeeds. Every successful ordinary check also passes the "
        "strengthened check.",
    ],
    "replay": (
        "After milestone 57, rebuild AutarkyProbeLower.lean and "
        "AutarkyComponentLower.lean in that order to expose the buffered step "
        "lemmas. Compile the four listed modules with work/check-research-lean.ps1 "
        "-Source. Run py -3.12 -B outputs/autarky_projection_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the recorded theorems with standard axioms. "
        "Python compared 8220 source-target pairs to enumeration of all relaxed "
        "witnesses in the tested source. The buffered family at n=0..8 expanded "
        "2,3,4,5,6,7,8,9,10 keys. The guarded variant expanded "
        "2,4,8,16,32,64,128,256,512 keys and visited each designated prefix state. "
        "An experimental preparation-based checker took n+2 expansions on the "
        "guarded family at n=0..6. Lean evaluation reproduced eight expansions "
        "and 182 scheduled certificate closures on the buffered n=6 instance. "
        "On the guarded n=1 first branch it returned false in both directions "
        "for the ordinary check and true in both directions for the prepared check."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "The closure of A minus B detects a possible empty intersection. For "
        "each clause, close A after removing every head in B. If any retained "
        "trigger survives that closure, its greatest relaxed witness projects "
        "to an untouched support set for that clause while retaining the trigger. "
        "These witnesses establish completeness for this particular projection map."
    ),
    "convergence": (
        "The worklist retains a sublist with equivalent existence of a feasible "
        "child. Sublist inclusion preserves the previous additive signature "
        "potential. In the buffered prefix an omitted sign can only support its "
        "early row or a bridge. A retained anchor pays the early row, and a "
        "touched hub requires a positive hub sign by the core's positive row."
    ),
    "bitCost": (
        "The new charge counts ordinary closure calls for projection certificates. "
        "Each closure and each row scan has polynomial overhead on explicit "
        "dense encodings under the prior analytic implementation. The Lean "
        "proof certifies the number of calls and worklist expansions."
    ),
    "obstruction": (
        "The guarded family adds a private z for each prefix variable v, two "
        "ordinary bridges for z, and the clauses (not z or v or h+) and "
        "(not z or not v or j+). Its size is 7*n+7. This gives an analytic "
        "lower bound for the specified first-conflict projection policy, with "
        "finite replay and the general projection theorem checked separately."
    ),
    "analyticGuardedLowerBound": (
        "After any prefix choices the state keeps the positive anchor and both "
        "marks of each guard and hub. Every original row stays covered after a "
        "single mark deletion by the anchor or by an intact hub. Each new guard "
        "row keeps its negative guard unless that was the deleted mark, in "
        "which case it keeps its hub head. The negative anchor fails the unit "
        "probe, and these probe-fixed prefix states are exactly the states "
        "obtained by the early branches. Their directed support is one component "
        "because every nonhub mark reaches a positive hub via its opposite "
        "bridge, and the core connects both hubs in both polarities to all "
        "nonhub marks via the bridges. The original prefix rows fix the pivot "
        "order. To refute each direction of projection, take the chosen pivot "
        "mark, its positive guard, the positive anchor, and both marks of the "
        "hub opposite the hub head of its guard row. This is an allowed relaxed "
        "witness. The guard row with the other hub head uses the pivot as its "
        "sole support, which the sibling projection erases while retaining the "
        "guard trigger. All other touched guard rows have the chosen hub head; "
        "the original rows and the new bridges are covered. No consistent witness "
        "can touch the contradictory hub core or pick a nonhub without touching "
        "a hub. Thus rejection visits all 2^n distinct full prefix states."
    ),
    "nextTest": (
        "Install the checked preparation-based certificates in the worklist "
        "and account for the additional preparation work. Prove the guarded "
        "family's observed collapse for all n, and look for obstructions to "
        "this consistency-aware check. Then study target restrictions that "
        "drop retained triggers or repair their support while preserving a witness."
    ),
}
state["remaining"] = (
    "The projection worklist remains correct for arbitrary 3-SAT and provably "
    "eliminates the original buffered expansion. The guarded family has a new "
    "policy-specific exponential obstruction with finite replay and an analytic "
    "argument. The uniform fixed polynomial worst-case native time theorem and "
    "the unconditional P=NP proof remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
