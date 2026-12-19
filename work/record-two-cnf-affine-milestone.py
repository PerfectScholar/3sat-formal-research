"""Record the verified signed 2-CNF affine hull and the mixed reduction."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/two_cnf_affine_hull.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/SignedImplicationModels.lean",
        "outputs/SignedImplicationHull.lean",
        "outputs/TwoCNFAffineHull.lean",
        "outputs/TwoCNFBoundary.lean",
        "outputs/MixedBinaryParityReduction.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "For any signed implication graph with a model, a literal is forced false exactly "
        "when it reaches its complement. An unforced complementary SCC pair can be flipped "
        "between two models with no changes outside that pair.",
        "The affine hull of signed implication models consists exactly of complementary "
        "literal values, within-SCC equalities, and the forced values from contrary paths.",
        "For a satisfiable native 2-CNF the hull in original variables is described by "
        "unary constants and equations on two variables. The empty hull agrees with "
        "the original width-two conflict criterion.",
        "A ternary parity row imposes a genuine affine consequence even though all "
        "Boolean projections onto one or two coordinates are full.",
        "Every m-clause exact-width-three formula projects exactly from 3m binary clauses "
        "and m ternary odd parity rows with fresh selectors. The entire binary part has "
        "full affine hull in the combined variables, regardless of the source.",
    ],
    "replay": (
        "Compile the pinned CslibFrontier TwoCNF dependency with "
        "work/check-twocnf-dependency.ps1. Use work/check-research-lean.ps1 -Source "
        "on the listed modules in their order, with their previously recorded imports compiled. "
        "Run py -3.12 -B outputs/two_cnf_affine_hull.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the delivered modules with only standard axioms. "
        "Python compared complete affine hulls on 256 two-variable CNFs and 1200 "
        "random CNFs. A 2048-variable case emitted 2048 rows and used 1024 reachability "
        "queries. It also compared 2030 projected assignments across 160 mixed "
        "binary-plus-parity encodings."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Extract signed implication SCCs and pair each class with its complement. For a "
        "free pair, selecting one representative makes all other variables in the pair "
        "satisfy an equality or disequality. For a forced pair, record each value as a unary "
        "row. The spanning proof obtains independent differences between two models by "
        "choosing either orientation and keeping the other class's strict successor cone true."
    ),
    "convergence": (
        "At most two reachability checks per pair and at most n emitted rows recover "
        "all affine information. With n Boolean variables and m clauses, usual adjacency-list "
        "graph work is O(n*(n+m)) by the direct per-pair search. Exactly one degree of "
        "freedom remains per unforced complementary pair. The graph visit response was "
        "checked in Python and is not yet a native formal bit-time result."
    ),
    "obstruction": (
        "Even a complete extraction of binary affine implications omits true ternary parity. "
        "A SAT-preserving selector transformation encodes an arbitrary ternary formula "
        "in binary CNF plus ternary parity, while its entire binary part alone has full hull. "
        "This confines the result to the affine envelope of genuine width-two relations "
        "and leaves nonlinear interaction between constraints to analyze."
    ),
    "nextTest": (
        "Analyze propagation alternating exact unconditional affine hulls of the binary and "
        "parity parts, and then stronger tests under a shared affine context. The selector "
        "construction gives a candidate fixed-point obstruction: each individual binary "
        "clause sees a single selector and a free source bit, so its projection under "
        "the parity product is full. Prove the no-change property in Lean, compare joint "
        "projection rules with larger components, and seek a completeness or representation "
        "lower-bound criterion that accounts for detecting useful interactions."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply the P=NP bridge. "
    "The graph theorem determines the entire 2-CNF affine hull. Mixed-source interactions "
    "and unrestricted ternary satisfiability remain unresolved."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
