"""Record local affine recovery and the 3-CNF affine-cover obstruction."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/local_affine_recognition.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/LocalAffineRecognition.lean",
        "outputs/AffineRejectionGraph.lean",
        "outputs/AffineRejectionGraphCNF.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "A nonempty truth table is affine exactly when it is closed under x+y-z, or when its "
        "cardinality equals the power of two given by the rank of its anchored differences. "
        "Its sound coordinate normals describe the affine hull and recover exactly a closed table.",
        "A wholly affine context entails an affine certificate precisely when its anchor lies "
        "in the certificate and its direction space is included. Each strict refinement "
        "between nonempty affine flats consumes at least one dimension.",
        "A linear projection of a flat is described exactly by the consequences whose "
        "normals factor through the projection.",
        "Any affine flat in the independent-AND graph projects isomorphically to an affine "
        "witness domain. Covering that graph exactly needs 2^n flats, and 2^n suffice.",
        "A native width-three CNF of at most 8n+1 clauses has existential rejection set "
        "exactly that graph on 3n retained bits. Its complete cover by affine flats has "
        "the exact minimum 2^n.",
    ],
    "replay": (
        "With AffineUnionProjection, AffineVolumeSAT, AffineWitnessCoverLower and "
        "PolarityRejectionParityCNF compiled, run work/check-research-lean.ps1 -Source "
        "on LocalAffineRecognition.lean, AffineRejectionGraph.lean and "
        "AffineRejectionGraphCNF.lean under outputs. Run "
        "py -3.12 -B outputs/local_affine_recognition.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted all delivered modules with standard-axiom-only audits. "
        "Python cross-checked all 256 ternary relations, 480 random CNFs and affine implication "
        "and projection problems, and 585 mismatch boundary assignments. In an unordered and "
        "relabeled 512-input parity chain, it inspected 4100 candidate local assignments across "
        "2050 input clauses, recovered all gate rows with no residual clauses, and Gaussian "
        "elimination returned precisely one projected parity row."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Group clauses by normalized variable scope and use dense indices. Enumerate the "
        "truth table of each scope, anchor a nonempty table, and compute its direction rank. "
        "Replace a rank-exact table with a basis of normal equations, output contradiction for "
        "an empty table, and retain every non-affine block. An affine-only component can be "
        "projected by eliminating hidden columns first and retaining visible row consequences."
    ),
    "convergence": (
        "For scope size at most three, inspect at most eight input tuples and eight potential "
        "normal masks per group before global elimination. Scope grouping, fixed-arity "
        "recognition and dense Gaussian elimination are polynomial on this route. A sequence "
        "of strict nonempty affine refinements has length no greater than its starting "
        "dimension. Native bit-time formalization of the compiled implementation remains open."
    ),
    "obstruction": (
        "The independent-AND graph needs exponentially many flats even as the projected "
        "rejection set of a linear-size 3-CNF. This is a lower bound on complete explicit "
        "unions of sound affine certificates. The graph still has a compact factored "
        "nonlinear predicate and the result does not give an algorithmic lower bound for 3-SAT."
    ),
    "nextTest": (
        "Implement local affine-hull propagation even for non-affine tables. Repeatedly "
        "intersect the global affine context with the lifted hulls of the local relations "
        "after restricting each to its currently possible projection. Use the verified "
        "dimension decrease to bound strict rounds, recover local fixed-point conditions, "
        "and distinguish affine fixed point from actual satisfiability using explicit "
        "counterexamples. Investigate adding small nonlinear factors only where needed "
        "and charge the cost of detecting them."
    ),
}
state["remaining"] = (
    "Supply a fixed native polynomial worst-case bound and correctness for one uniform "
    "deterministic solver on arbitrary 3-SAT, and apply the verified P=NP bridge. The recovered "
    "affine blocks and compact parity consequence leave non-affine residual search unresolved."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
