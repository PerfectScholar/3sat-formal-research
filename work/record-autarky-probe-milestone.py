"""Record the checked batch normalization, aggregate charge, and probe-stable lower bound."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = [
    "outputs/AutarkyProbe.lean",
    "outputs/AutarkyProbeMemo.lean",
    "outputs/AutarkyProbeFixtures.lean",
    "outputs/AutarkyProbeLower.lean",
]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_probe_experiment.py",
    "verifiedTheorems": [
        "Each simultaneous unsupported-sign deletion preserves feasibility. "
        "The round is deflationary and monotone, and iteration reaches the greatest "
        "round-fixed subset of the starting mark set in at most its size plus one rounds.",
        "The prepared exact-key worklist decides arbitrary 3-SAT correctly through "
        "the prior saturation reduction. Its stop-or-branch certificate reuses the "
        "nonincreasing conflict counts of the ordinary worklist.",
        "Let B=(m+1)*(2+2*k) for m starting eligible marks and k starting conflicts. "
        "One expansion schedules at most 3*B+3 closure calls. For K actual expansions, "
        "root preparation and all expansion charges together are at most B+K*(3*B+3).",
        "On the earlier connected family the prepared root is empty. With positive "
        "fuel the worklist expands exactly one key.",
        "A different family has 3n+7 clauses of width at most three. Each prefix "
        "choice stays fixed under all tests of the batch normalizer because the "
        "positive anchor and one intact two-sign hub still cover every row. The "
        "worklist rejects and every completed rejection with the specified first-conflict "
        "rule expands at least 2^n distinct keys.",
    ],
    "replay": (
        "With the existing AutarkyEncoding and AmortizedBitSearch prerequisites, "
        "compile SharedResidualSearch, SharedResidualTrace, AutarkyConflictSearch, "
        "AutarkyMemoSearch, and AutarkyMemoLower in dependency order. Then compile "
        "the four listed modules in order with work/check-research-lean.ps1 -Source. "
        "Run py -3.12 -B outputs/autarky_probe_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the printed theorem audits with standard axioms. Python "
        "compared 1008 eligibility states against exhaustive consistent witnesses. "
        "The earlier family at n=6 had 58 root closure calls and one expanded key. "
        "The buffered examples for n=0..6 expanded 2, 4, 8, 16, 32, 64, and 128 keys. "
        "Reordering the four core clauses first gave two keys at all these sizes."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "In a normalized state, a sign must survive the closure after deleting its "
        "opposite to occur in a consistent witness. Remove all failures together. "
        "Surviving older fixed subsets are preserved even when there are additional "
        "conflicts in the larger state."
    ),
    "convergence": (
        "A strict round removes a mark. Each round schedules two base closures "
        "and two per still-conflicting name. All expanded keys are contained in the "
        "initial set of marks, giving a single charge budget for the entire trace."
    ),
    "bitCost": (
        "The checked aggregate budget counts closure calls. Reusing the prior "
        "analytic dense bit-vector implementation, the conservative conditional "
        "cost for input length N and K expanded keys is O((K+1)*N^6 + K^2*N), "
        "after polynomial parsing. This includes naive cache scans, but is an "
        "analytic implementation bound rather than a native Lean machine theorem."
    ),
    "obstruction": (
        "Greatest-set closure can cover rows with inconsistent pairs of marks. "
        "One deleted mark cannot remove the last surviving coverage for a row "
        "in the prepared prefix states. The exact-key lower bound for this search "
        "order concerns the autarky worklist on width-three inputs. It does not "
        "establish hardness across pivot orders or on the image of saturation."
    ),
    "nextTest": (
        "Study dependency components of the live implication rules and exclusion "
        "pairs after normalization. Try to certify that an available witness can "
        "be restricted to one component and charge the induced subproblems by a "
        "sum rather than independent choices by a product. Compare this structural "
        "test with the buffered family and with cores whose obstructions span "
        "multiple live components or overlap across many polarity choices."
    ),
}
state["remaining"] = (
    "The prepared worklist has a checked general 3-SAT correctness theorem. Its "
    "per-key closure budget is polynomial, but its exact first-conflict search "
    "still has an exponential key lower bound on width-three autarky inputs. "
    "No fixed polynomial worst-case native machine bound for arbitrary 3-SAT, "
    "or resulting unconditional P=NP proof, is established."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
