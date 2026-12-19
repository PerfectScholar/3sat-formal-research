"""Record the calculus trace transfer and monomial expansion bounds."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/ternary_monitor_calculus.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/BooleanPolynomialCalculus.lean",
        "outputs/TernaryMonitorCalculus.lean",
        "outputs/TernaryMonitorSupport.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "The proof calculus has explicit lists of clause, linear-combination, "
        "variable-multiplication and Boolean-normalization lines. Logic and degree "
        "are checked for every line and a fragment can refer to earlier lines.",
        "A monitor proof of raw line degree d with L lines restricts to a sound "
        "original 3-CNF refutation of degree at most d using at most 2*L lines.",
        "An original refutation of degree d with L lines gives a monitor proof "
        "of degree max(6,d+2) or less using at most L+19*m lines. Each original "
        "clause is prepared once by a degree-six local derivation.",
        "Specializing a polynomial with s monomials and degree d produces at "
        "most s*2^d expanded monomials. For a family of actual monitor-variable "
        "substitutions a single degree-d monomial expands to exactly 2^d terms.",
    ],
    "replay": (
        "With earlier imports compiled, run work/check-research-lean.ps1 -Source "
        "on outputs/TernaryMonitorCertificates.lean and then on the listed modules "
        "in order. Run py -3.12 -B outputs/ternary_monitor_calculus.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted both transfers, native refutation soundness "
        "and the expanded support bounds. Python replayed 18 complete proof "
        "round trips and measured expansion to 4096 terms on a raw single-term "
        "line of a valid proof after twelve complemented substitutions."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Restriction sends each variable to zero, one, a variable, or its complement. "
        "A complement multiplication needs one variable multiplication and one "
        "linear combination. Gate initialization in the other direction cancels "
        "one selector factor before multiplying by the other two false literal factors."
    ),
    "convergence": (
        "Each source line maps into a bounded fragment that retains shared earlier "
        "lines. Initializing a gate clause once gives L+19*m reverse lines and "
        "specialization gives 2*L forward lines. These are line-count bounds in "
        "a calculus with an explicit Boolean-normalization rule."
    ),
    "obstruction": (
        "Degree and line count do not control expanded size for unrestricted degrees. "
        "The coefficient support can grow by the full factor 2^d even under this "
        "specific monitor substitution. The proof transfers do not find a proof "
        "from an arbitrary input and do not give a native bit-time guarantee."
    ),
    "nextTest": (
        "Analyze normalized substitution grouped by the distinct original literal "
        "labels of each product. Separate repeated occurrences, opposite signs "
        "that annihilate products, and surviving independent complements. "
        "Derive exact support counts from these data and identify structural "
        "conditions under which repeated constraints yield reusable computations "
        "with a verified gain in expanded size."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply the "
    "P=NP bridge. The current results transfer bounded proofs and quantify expansion, "
    "while efficient proof discovery for unrestricted inputs remains open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
