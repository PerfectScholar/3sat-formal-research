"""Record the checked prepared projection and the two saturation paths."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
prepared_modules = [
    "outputs/AutarkyPreparedProjection.lean",
    "outputs/AutarkyHubCore.lean",
    "outputs/AutarkyGuardedProjection.lean",
    "outputs/AutarkyGuardedSearch.lean",
]
saturated_modules = [
    "outputs/AutarkySaturatedProjection.lean",
    "outputs/AutarkyDirectProjection.lean",
]


def record(artifact, argument, gap):
    history.insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })
    state["latest"] = artifact
    state["algorithmArgument"] = argument
    state["remaining"] = gap


if len(history) == 57 and state["latest"]["lean"][0] == "outputs/AutarkyProjection.lean":
    record(
        {
            "lean": prepared_modules,
            "experiment": "outputs/autarky_prepared_projection_experiment.py",
            "verifiedTheorems": [
                "Consistency-aware projection is sound for every consistent source witness. "
                "The charged implementation computes the same Boolean and counts scheduled closure calls.",
                "The worklist with charged preparation-based certificates is correct for arbitrary 3-SAT. "
                "One expansion charges at most 2*(L+1)*(m+1)*(2+2*k) certificate closure calls "
                "for L clauses, m eligible signs and k conflicts.",
                "For the guarded buffered family with 7*n+7 rows, the prepared worklist follows "
                "one prefix branch at each step and rejects within n+2 expanded keys.",
            ],
            "replay": (
                "Rebuild AutarkyProbeLower, AutarkyComponentLower and AutarkyProjectionSearch, then "
                "the listed sources in order with work/check-research-lean.ps1 -Source. "
                "Run py -3.12 -B outputs/autarky_prepared_projection_experiment.py."
            ),
            "checked": (
                "Lean 4.36.0-rc2 checked the declared theorems. Python checked 8220 projection pairs. "
                "At n=6 the guarded family used 8 expansions and 7796 certificate closure calls. "
                "The private-backup variant used 128 expansions and 424048 certificate closure calls, "
                "and all designated prefix keys were reached at sizes zero through six."
            ),
        },
        {
            "local": (
                "Run probe preparation on the difference and on each source with one target row's "
                "heads removed. Dropping a required hub sign in the guarded-buffered family "
                "makes the prepared state empty."
            ),
            "obstruction": (
                "Private backups replace the guarded row's hub head. In replay this leaves "
                "probe-supported marks without a successful projection in either direction. "
                "These tests use width-three autarky inputs."
            ),
            "nextTest": "Analyze reachable keys on actual 3-SAT saturation images.",
        },
        "The uniform fixed polynomial native time bound and the resulting P=NP proof are open.",
    )

if len(history) == 58 and state["latest"]["lean"] == prepared_modules:
    record(
        {
            "lean": saturated_modules,
            "analysis": "work/autarky-saturation-prefix-analysis.md",
            "experiment": "outputs/autarky_saturated_projection_experiment.py",
            "verifiedTheorems": [
                "In a probe-fixed state after star saturation, every selected sign is present "
                "exactly when the opposite sign of its saturation mate is present.",
                "Loss of both signs of an occurring original name makes a prepared state empty. "
                "Fixing the first two bits of a complete contradictory triple suffices.",
                "Every nonempty probe-fixed state on occurring signs of a saturated formula "
                "is one directed support component.",
                "Intersection cannot project a feasible sibling to one that fixes the opposite phase. "
                "A suitable probe-fixed witness with one center phase can also refute projection "
                "even if the source has no consistent witness.",
                "For an original-name first conflict, the executable worklist retains both children "
                "when each has such a fixed witness, with the shared positive center sign.",
                "Checking that clauses have width 1 through 3 and using saturation without "
                "the distinct-support compiler preserves arbitrary 3-SAT correctness. "
                "Lean verifies native polynomial time for the input check, and an earlier "
                "theorem verifies native polynomial time for saturation.",
            ],
            "replay": (
                "Rebuild AutarkySaturation and AutarkyPreparedProjection, followed by the listed "
                "sources with work/check-research-lean.ps1 -Source. "
                "Run py -3.12 -B outputs/autarky_saturated_projection_experiment.py."
            ),
            "checked": (
                "Lean 4.36.0-rc2 accepted the listed declarations with standard axioms. For n=1 "
                "the original entry point's 331-clause image has 49 reachable terminal prefix keys, "
                "with 12 direct checker calls sampled by pivot in replay. The direct entry point "
                "rejects the same source family with 4,6,6,6,6,6,6 expansions for n=0..6. "
                "The second connected direct family gives 6,36,216 distinct terminal prefix keys "
                "at n=1..3, with 10,70,430 direct projection checks across all those splits. "
                "Lean executed the direct entry point on the empty formula, a satisfiable unit "
                "formula, an empty clause, opposing units, and a width-four input."
            ),
        },
        {
            "local": (
                "Treat prepared fixed sets as projection obstructions even without sign consistency. "
                "On saturation a shared center sign still demands a head at every original/mate pair, "
                "which fails when both matching phases of the selected pivot are lost."
            ),
            "lowerBounds": (
                "The analytic argument gives at least 7^(2n) expansions on 56*n+275-clause "
                "images of the original 3-SAT compiler and at least 6^n on a different "
                "connected 21*n+28-clause family in the direct saturation image. In both "
                "cases the exact instantiation of all prefix states and input-size calculation "
                "are mathematical arguments with finite replay and separate checked local theorems."
            ),
            "convergence": (
                "Direct saturation avoids the compiler-created choices on the first source family. "
                "The core-empty theorem bounds the remaining three-name decision prefix. "
                "The second family shows that this change by itself has no uniform polynomial key bound."
            ),
            "nextTest": (
                "Test witness maps that preserve completeness while changing coordinated signs, "
                "and charge their discovery together with remaining states. Use actual direct "
                "saturation images when testing all-size obstructions."
            ),
        },
        "Both entry points are correct on arbitrary 3-SAT. A fixed polynomial worst-case "
        "native time bound for every encoded input and an unconditional P=NP proof are still missing.",
    )

if len(history) != 59 or state["latest"]["lean"] != saturated_modules:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
