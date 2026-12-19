"""Record the verified factoring and gate-projection results after replay."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/boolean_witness_factoring.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/BooleanWitnessFactoring.lean",
        "outputs/BooleanWitnessComposition.lean",
        "outputs/BooleanWitnessCircuitCNF.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Sub-supports meeting each block biject with products of nonempty local sub-supports. "
        "Their parity gives the conjunction of the block disjunctions.",
        "For n disjoint blocks of arity b, every matching squarefree expansion has exactly "
        "(2^b-1)^n nonzero monomials.",
        "A typed acyclic circuit over input wires and prior outputs has a unique trace satisfying the "
        "local guarded affine equations. Projecting out the trace leaves precisely the terminal check "
        "on the computed values.",
        "The two-variable blocks use 2n+1 gates and 4n+1 guarded affine rows. Their terminal value "
        "has exactly 3^n nonzero squarefree monomials.",
        "A native CNF with m clauses and L literal occurrences compiles into 1+3(L+m) local guarded "
        "affine rows, at most 12m+1 for width three. Asserting terminal value one preserves "
        "satisfiability, and the terminal function is identically zero exactly for unsatisfiable CNFs.",
    ],
    "replay": (
        "With AffinePivotDefect and BooleanWitnessAlgebra compiled, run work/check-research-lean.ps1 "
        "-Source on outputs/BooleanWitnessFactoring.lean, outputs/BooleanWitnessComposition.lean, "
        "and outputs/BooleanWitnessCircuitCNF.lean in that order. Run "
        "py -3.12 -B outputs/boolean_witness_factoring.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the delivered modules with standard-axiom-only audits. "
        "Python checked 8738 candidate traces exhaustively, cross-checked the product expansions "
        "with Mobius inversion on disjoint families up to eight pairs and 200 overlapping systems, "
        "checked 4926 assignments on 400 width-three CNFs, and validated 128 sampled traces "
        "of the 2049-gate circuit."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "The circuit type ensures that each wire can read only external inputs or previously "
        "defined outputs. A gate at a given input is chosen by one or two guarded affine checks. "
        "For the paired family, maintaining the prior product adds one OR and one AND gate per "
        "step. With disjoint variable scopes the explicit squarefree support count triples each "
        "step, while the circuit adds two gates."
    ),
    "convergence": (
        "With the input fixed and an acyclic set of deterministic gate definitions given, "
        "the trace recurrence is uniquely determined and its number of gate steps is bounded "
        "by the number of definitions. This supports reusable subexpressions without "
        "expanding their coefficient supports."
    ),
    "obstruction": (
        "A compact computed witness with fixed input gives no bound on existential search for "
        "the input. Asserting the final wire on the compiled circuit is exactly the original 3-SAT "
        "question; already uniform validation of the terminal equation output=0 on every input "
        "would decide 3-CNF unsatisfiability. The expansion lower bound is representation-specific. "
        "There is no claim of a native Turing bit-time bound for the Lean circuit evaluator."
    ),
    "nextTest": (
        "Move from trace projection to existential input projection. Develop a circuit "
        "criterion for sound local abstraction, beginning with disjoint input scopes below AND "
        "and bounded shared interfaces. Prove that solving a composed circuit agrees with "
        "consistent restrictions on the common interface, then test whether sharing equal "
        "interface states can control the recurrence across overlapping nodes. Any cost bound "
        "must pay for finding or constructing its decomposition and remain valid on unstructured "
        "compiled 3-CNF; compare the previous affine boundary-table results for redundancy."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic solver for arbitrary 3-SAT, verify its fixed polynomial "
    "native worst-case bit time and correctness, and apply the verified bridge to P=NP. "
    "The circuit result locates the unresolved step in existential input search and gives an "
    "exact obstruction to using uniform whole-cube validation as a free subroutine."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
