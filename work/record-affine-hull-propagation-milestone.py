"""Record verified convergence and the affine fixed-point obstruction."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/affine_hull_propagation.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/AffineHullPropagation.lean",
        "outputs/AffineHullBlindCNF.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "A step restricts a local table to the image of the current affine context, forms its "
        "affine hull, and pulls it back. Every satisfying assignment is preserved. A block "
        "is fixed exactly when this hull fills its current projection.",
        "Starting in nonempty dimension d, the sweep map is fixed after d+1 sweeps. The "
        "result is the greatest common fixed point inside the initial context and is independent "
        "of the order of the blocks. Each strict change consumes a positive rank budget "
        "and the empty context has budget zero.",
        "If every restricted local table equals its hull at the fixed point, the context "
        "equals the actual satisfying set inside the initial context.",
        "A single CNF clause with two distinct variables already spans the full affine cube. "
        "This yields no change at the top under any faithful choice of the local linear view.",
        "An arbitrary exact-width-three CNF of m clauses, allowing repeated literals, has a "
        "satisfiability-preserving width-three encoding of 10m clauses. It places each occurrence "
        "in its own directed three-implication cycle through an original variable and a private "
        "shadow. Distinct clause tokens have distinct supports. The full cube is a fixed "
        "point even on a constructed unsatisfiable instance.",
    ],
    "replay": (
        "With LocalAffineRecognition compiled, run work/check-research-lean.ps1 -Source "
        "on outputs/AffineHullPropagation.lean and outputs/AffineHullBlindCNF.lean. Run "
        "py -3.12 -B outputs/affine_hull_propagation.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the delivered results with only standard axioms. "
        "Python compared 360 random CNFs under possibly constrained initial affine sets "
        "with exhaustive truth tables; 346 were certified exact or inconsistent and "
        "14 remained unresolved. A reverse implication chain attained 32 strict "
        "nonempty refinements in 33 sweeps including the equality check. The seven-variable "
        "Fano NAE formula carries all 128 candidate assignments through the same-scope "
        "algorithm while having zero solutions. All 101 tested copy encodings remained "
        "at the full cube."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "For a scope with at most three coordinates, enumerate its at most eight tuples. "
        "Test live tuples against the current global rows by Gaussian consistency, form the "
        "local affine envelope, and intersect its lifted affine equations into the context. "
        "An empty live table certifies inconsistency."
    ),
    "convergence": (
        "For a nonempty context dimension d, budget d+1 ranks the contraction including "
        "the transition to empty. Each sweep is monotone and deflationary, recurrent "
        "stabilization is order-independent, and the closure tests at most the fixed-arity "
        "tables per sweep. The Python implementation uses dense triangular row bases. "
        "The native Turing machine cost theorem remains unproved."
    ),
    "obstruction": (
        "Termination alone leaves a residual with no newly detectable affine rows. Copy "
        "cycles show any exact-width-three source can be encoded so that even grouping all "
        "clauses by identical support finds nothing at all. A fresh copy and shadow per literal "
        "keep all the local clause scopes distinct. This is conditional on the chosen local "
        "observations and does not preclude global learning."
    ),
    "nextTest": (
        "Test enlarging the local observations to arbitrary groups of a fixed number r of "
        "clauses, rather than only identical support. A candidate adversarial family stretches "
        "each directed equality cycle so that an r-clause fragment contains no complete cycle "
        "and cannot connect two main-clause occurrence vertices through their original "
        "variable. Prove every acyclic implication component spans its Boolean cube via "
        "suffix assignments in topological order, then test if independently varying the "
        "components under each remaining disjunction preserves full span. Compare with "
        "deducing equality globally by strongly connected components and account for the "
        "cost of more general nonlinear relation discovery."
    ),
}
state["remaining"] = (
    "A uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified fixed "
    "polynomial native worst-case time and correctness is still required. The affine "
    "fixed-point algorithm provably converges and provably leaves arbitrary residual "
    "satisfiability in the copied family. Apply the verified P=NP bridge only after a "
    "complete solver and native bound are obtained."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
