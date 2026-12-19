"""Record verified elimination and matching results after milestone 62."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
path = workspace / "work" / "goal-research-state.json"
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]

resolution_modules = [
    "ResidualResolution", "ResidualRename", "ResidualBlockCertificate", "ResidualWideClause",
    "ResidualEliminationSearch", "GridEliminationObstruction", "GridEliminationNative",
]
matching_modules = ["ResidualMatching", "BalancedGridBarrier", "BalancedGridNative"]
analysis = "work/residual-elimination-analysis.md"

for module in resolution_modules + matching_modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the checked Lean artifact for {module} before recording it.")


def record(expected_count, previous, modules, experiment, theorems, checked, argument, remaining):
    sources = [f"outputs/{module}.lean" for module in modules]
    if len(history) == expected_count and state["latest"]["lean"][0] == f"outputs/{previous}.lean":
        history.insert(0, {
            "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
        })
    elif len(history) != expected_count + 1 or state["latest"]["lean"] != sources:
        raise SystemExit("The ledger is outside the expected milestone sequence.")
    state["latest"] = {
        "lean": sources,
        "analysis": analysis,
        "experiment": f"outputs/{experiment}.py",
        "verifiedTheorems": theorems,
        "replay": (
            "Build the listed Lean sources in order with work/check-research-lean.ps1 -Source. "
            f"Run py -3.12 -B outputs/{experiment}.py."
        ),
        "checked": checked,
    }
    state["algorithmArgument"] = argument
    state["remaining"] = remaining


if len(history) < 63:
    record(
        61, "CanonicalResidual", resolution_modules, "residual_elimination_experiment",
        [
            "Resolving opposing tails and dropping tautologies and subsumed clauses gives exact existential "
            "projection for each assignment, with at most the square of the clause count in resolvents.",
            "The executable least-eligible projection preserves width and the clause cap, runs to a fixed "
            "point within the active variable count, and, with the fallback worklist, decides arbitrary 3-SAT.",
            "Already two width-three clauses can project to a relation needing a width-four clause without "
            "auxiliary variables.",
            "A six-row grid for each variable preserves both values at that variable and forces every "
            "occurring pivot in the padded exact-width-three key to leave a four-literal clause after "
            "subsumption. Its five least eligible local steps clear a grid with either root phase assigned.",
            "A deterministic native polynomial reduction proves NP-hardness of SAT on fixed points of "
            "this elimination stage, with output clauses of width exactly three.",
        ],
        "Lean 4.36.0-rc2 accepted the declarations with standard axioms. Python verified 21762 "
        "assignment queries and 400 solver answers, 1053 padded pivots, and 276 explicit lifts.",
        {
            "convergence": "The old distinct-boundary family takes 2*n+4 expansions and no binary split "
            "by the analytic layer count, replayed through n=64.",
            "obstruction": "The padded boundary family still forces at least 2^n terminal keys under "
            "the implemented policy. This is an analytic composition of verified local lemmas, with "
            "finite replay through n=4.",
            "nextTest": "Use clause-to-variable matching to test whether private grid rows can be removed "
            "without deciding the root, then construct a simultaneous fixed point if possible.",
        },
        "The new solver is correct for arbitrary 3-SAT. Its uniform fixed polynomial native "
        "worst-case time bound and the unconditional P=NP conclusion are still missing.",
    )

record(
    62, "ResidualResolution", matching_modules, "grid_matching_experiment",
    [
        "A matching to distinct selected names that covers every touched clause gives exact model "
        "projection onto the unselected names. It permits deletion of all touched clauses.",
        "The six-row grid has a matching using only private names. The two-sign grid has a six-cell "
        "simultaneous repair leaving the root and all other unassigned names unchanged.",
        "In the two-sign grid every nonempty cell subset touches more local clauses than its size. "
        "This rules out every nonempty matching repair on the padded key, even with arbitrary source rows.",
        "The two-sign padding preserves satisfiability and rules out every width-three elimination "
        "on normalized sources. An explicit deterministic native polynomial reduction maps 3-SAT to "
        "satisfiability on the joint fixed points of both rules.",
        "A solver correct on the joint fixed-point promise with a native fixed polynomial machine "
        "bound would imply P=NP via the existing Lean decision bridge.",
    ],
    "Lean 4.36.0-rc2 accepted the declarations with standard axioms and checked the 511 nonempty "
    "cell subsets. The Python replay verified repairs on 300 small formulas, checked 540 balanced "
    "pivots and 60 model lifts, and recovered the eight-row core of the basic padded boundary family "
    "through n=32. Four elimination-worklist expansions suffice on each recovered core.",
    {
        "convergence": "On the basic padded boundary family every maximum matching reserves the three "
        "core names for the core and saturates all other rows. Matching removes 21*n+18 clauses. "
        "The all-size argument and the incidence-scan budget are analytic; the implementation is replayed in Python.",
        "obstruction": "On the two-sign grid a subset in r touched rows and c touched columns contains at "
        "most r*c cells and touches 2*(r+c) clauses. The strict inequality persists in any extension "
        "using the padded variables. The joint fixed-point hardness is specific to the two certified rules.",
        "nextTest": "Find costed simultaneous repair certificates from observable boundary structure, "
        "and test whether they can control the number of residual states on the joint fixed-point images.",
    },
    "No uniform deterministic 3-SAT algorithm with a Lean-verified fixed polynomial native "
    "worst-case time bound is available. The unconditional P=NP consequence remains open.",
)

path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
