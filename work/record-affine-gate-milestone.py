"""Record verified extraction, affine profiles, and the mixed-CNF boundary."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/affine_gate_rows.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/BinaryRowRemainder.lean",
        "outputs/AffineGateRows.lean",
        "outputs/AffineRelaxationExact.lean",
        "outputs/AffineGateFixtures.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "The row-echelon algorithm preserves row span and its linear remainder "
        "has exactly that span as its kernel. Dense materialization computes "
        "the same rows and has at most (n+1)*R row writes when there are R "
        "source rows and n variable coordinates plus one constant.",
        "From a Fin n CNF, the extraction tests 2*n^3 ordered signed ternary "
        "patterns. Every accepted augmented row vanishes on every CNF model. "
        "The n variable unit profiles and the constant profile suffice to "
        "check every equality or complement by comparison. The cached "
        "substitution preserves satisfiability of the original mixed formula.",
        "The constant profile is zero exactly when the affine relaxation is "
        "inconsistent. If the relaxation is consistent, zero profile "
        "characterizes all of its affine consequences. The resulting test "
        "decides conjunctions of ternary parity gates.",
        "In a mixed formula of four displayed XOR rows and one ordinary "
        "clause, identifying the last bit as the complement of the first "
        "requires all four displayed rows. The cached extractor and "
        "substitution find it.",
        "The explicit 8-variable, 56-clause instance has no model and "
        "the extraction emits zero rows. Its affine relaxation is consistent.",
    ],
    "replay": (
        "With AffineRowConsistency and ParityGateRecovery compiled, run "
        "work/check-research-lean.ps1 -Source on the listed modules in order, "
        "then py -3.12 -B outputs/affine_gate_rows.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 verified all four modules with only standard axioms. "
        "Python checked 120 affine systems, 2144 exact two-variable "
        "queries, and 5520 mixed formula evaluations. The four-XOR example "
        "yields 24 extracted rows including permutations, rank four, and "
        "96 row writes. It has eight affine models and seven CNF models."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Each detected signed XOR is represented by three signed variable "
        "coefficients and an augmented constant. Clauses that are not used "
        "to justify a recovered gate remain part of the native formula "
        "throughout the signed substitution."
    ),
    "convergence": (
        "Process each coordinate once. A pivot adds one row to the basis "
        "and zeros its coordinate in all pending rows. Reduce only the unit "
        "row of each variable and the constant unit row. All signed pair "
        "relations are determined by the cached profiles through linearity."
    ),
    "obstruction": (
        "Consistency of the extracted affine system is insufficient to "
        "decide a mixed input. The fixed unsatisfiable width-three fixture "
        "produces an empty affine system, even with both parity signs "
        "and all ordered variable triples tested."
    ),
    "nextTest": (
        "Build an exact mixed CNF/affine representation which removes "
        "validated gate blocks from the CNF, projects away variables appearing "
        "only in recovered affine constraints, and checks whether low-rank "
        "projections can reduce the unresolved non-affine constraints. "
        "Verify a witness map for projected auxiliary variables and compare "
        "native cost with the exact CNF expansion of the projected equations."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. Exact elimination over the detected "
    "affine rows does not decide the residual arbitrary CNF, and row "
    "writes and pattern scans do not constitute a native time proof."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
