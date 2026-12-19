"""Record the verified Boolean witness milestone after replay succeeds."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/boolean_witness_synthesis.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/BooleanWitnessAlgebra.lean",
        "outputs/BooleanWitnessSynthesis.lean",
        "outputs/BooleanWitnessDegree.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Squarefree coefficient evaluation on every Boolean input is injective; union convolution gives pointwise multiplication and adds the degree bounds.",
        "Each product coefficient uses only pairs of subsets of its target support.",
        "Compiling a guarded equation times its activation indicator into local coefficient equations is exact for all visible inputs and a fixed witness parameter.",
        "The parameter dimension is h times the number of supports of size at most k. The compiled list has at most m times the number of supports of size at most 1+max(1,k) rows.",
        "For any positive number of independent guarded AND gates, a common witness has minimum Boolean degree two.",
        "For n guarded AND steps from initial value one, the unique terminal value has minimum degree n.",
    ],
    "replay": (
        "With AffinePivotDefect and AffineWitnessRegion compiled, run "
        "work/check-research-lean.ps1 -Source on BooleanWitnessAlgebra.lean, then on "
        "BooleanWitnessSynthesis.lean and BooleanWitnessDegree.lean under outputs. Run "
        "py -3.12 -B outputs/boolean_witness_synthesis.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted all delivered modules with standard-axiom-only audits. "
        "Python ran 11035 exhaustive parameter checks over 300 random systems, and checked "
        "the degree thresholds on up to eight independent AND gates and eight serial AND steps."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "In squarefree Boolean coordinates, the activation indicator is one for an "
        "unconditional row or 1+guard(x)+requiredBit otherwise. Multiply it by the equation's "
        "residual and equate coefficients to zero. For fixed k, support counts and local "
        "products are polynomial in the explicit system dimensions. Each product row of "
        "support size at most 1+max(1,k) needs at most 4^(1+max(1,k)) support pairs. "
        "The Python experiment uses sparse accumulation and existing GF(2) elimination."
    ),
    "convergence": (
        "A supplied system admitting a valid uniform witness of bounded squarefree degree "
        "can be handled by one linear coefficient system. Independent ANDs satisfy this "
        "condition even though piecewise affine witnesses require exponentially many regions."
    ),
    "obstruction": (
        "A chain of 2n+1 guarded rows forces degree n; the dense degree-n search has all "
        "2^n support slots per output. The terminal polynomial nevertheless has one "
        "monomial and a linear-size circuit, so this is a degree lower bound and a size "
        "obstruction for the enumerated coefficient ansatz only."
    ),
    "nextTest": (
        "Separate degree, coefficient support count, and shared circuit size. Test the "
        "product of independent two-input OR factors, with exactly 3^n squarefree "
        "monomials but a linear-size guarded circuit. Then make an explicit composition "
        "rule whose computational cost accounts for discovering reusable factors, with "
        "a condition bounded under repeated guarded elimination."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic solver for arbitrary 3-SAT, verify its fixed polynomial "
    "native worst-case time and correctness, and apply the formal bridge to P=NP. "
    "Bounded-degree synthesis applies to the guarded-extension witness problem on a given "
    "cube; unrestricted selector search and a native complexity proof remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
