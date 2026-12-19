"""Record the verified polarity projection results after replay."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/polarity_projection.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/PolarityProjection.lean",
        "outputs/PolarityProjectionSearch.lean",
        "outputs/PolarityProjectionCNF.lean",
        "outputs/PolarityProjectionMinimal.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "For an AND, fixing only fresh variables that are used in opposing polarities across "
        "the children suffices: preserve every true signed occurrence of both witnesses while "
        "gluing. Unmentioned inherited variables can be removed from each child query.",
        "The set of opposing occurrences is inclusion-minimal for a join rule that uses only "
        "the two signed occurrence sets and must work for every formula pair with those sets.",
        "The recursive Boolean solver is exact for partial assignments, and normalized "
        "boundary assignments form sound cache keys.",
        "For node count N and inherited live width w, the complete tree-table schedule has "
        "between 2^w and N*2^w candidate checks. The local count is exactly 2^|fixed union clashes|.",
        "Native CNF compiles into a right-associated NNF tree of linear node count, and the "
        "solver is correct on every CNF. Width-three CNF has local clash count at most three.",
        "An ordered family of opposing unit clauses has local clash count at most one and "
        "live width at least the number n of distinct labels. The full schedule costs at least 2^n.",
    ],
    "replay": (
        "Run work/check-research-lean.ps1 -Source on outputs/PolarityProjection.lean, "
        "outputs/PolarityProjectionSearch.lean, outputs/PolarityProjectionCNF.lean and "
        "outputs/PolarityProjectionMinimal.lean. Run py -3.12 -B outputs/polarity_projection.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted all delivered modules with standard-axiom-only audits. "
        "Python compared 37662 partial assignments with direct truth tables on 320 NNF trees "
        "and 160 width-three CNFs. The largest same-sign example shared 96 variables at "
        "live width zero. The opposed-unit full table grew exponentially but the memoized "
        "short-circuit solver rejected them cheaply. A separate two-literal-clause family "
        "with a contradictory suffix caused exactly 2^n actual distinct queries at that "
        "suffix for tested n=1,4,8,12, reaching 4096 queries at n=12."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Collect signed support bottom-up. At an AND preserve the partial assignment and "
        "write bits only for unfixed variables with a cross-child sign conflict. Remove inherited "
        "variables absent from a child. A matching pair of child witnesses has no opposite "
        "literal demands, so setting the callers' fixed bits and honoring all true occurrences "
        "constructs a common witness. OR requires just one child."
    ),
    "convergence": (
        "Polynomial cost follows for the completely materialized tree schedule when inherited "
        "live width is logarithmic in the encoded tree size. An empty cross sign conflict "
        "permits witness gluing even with large same-sign overlap. Candidate count is formally "
        "bounded, while exact bit-level native cost and a polynomial bound for arbitrary inputs "
        "are still required."
    ),
    "obstruction": (
        "Uniform use of two signed occurrence sets can never omit any opposing variable, "
        "because other occurrences may be semantically inert. Local clash width bounded by three "
        "is automatic for ordered 3-CNF, yet inherited widths need not stay bounded. A specifically "
        "ordered example forces exponential queries for the Python memo keys and branch policy, "
        "even when a small proof of unsatisfiability exists. This does not bound stronger pruning "
        "or gate order changes."
    ),
    "nextTest": (
        "Allow a failed subquery to carry a verified smaller set of assumed boundary literals, "
        "and cache that partial contradiction across future states. Prove local rules for "
        "constructing these certificates at leaves and composing or discharging branch assumptions "
        "at AND/OR. Re-run the contradictory-suffix family, whose terminal contradiction depends "
        "on none of the inherited bits, then search for families that force growth under those "
        "specific rules, and account for lookup and discovery in the native cost model."
    ),
}
state["remaining"] = (
    "The executable Lean recurrence is correct for arbitrary CNF, but the recovered interface "
    "cannot support a fixed polynomial worst-case bound on all 3-SAT. Supply and verify a uniform "
    "deterministic algorithm with such a native bit-time bound, then apply the formal bridge to P=NP."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
