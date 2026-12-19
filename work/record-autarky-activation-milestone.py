"""Record the native autarky reductions and their guarded version."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = [
    "outputs/AutarkySaturation.lean",
    "outputs/AutarkyEncoding.lean",
    "outputs/AutarkyActivation.lean",
]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_activation_experiment.py",
    "reference": (
        "Marek and Truszczynski, Algorithmic Properties of Autarkies, "
        "Proposition 3.3 for the known NP-completeness classification and "
        "Section 4 for fixed-value autarkies. "
        "https://www.cs.uky.edu/~marek/papers.dir/04.dir/mt-autarkies.pdf"
    ),
    "verifiedTheorems": [
        "Every nonempty autarky of the star-and-complement construction "
        "assigns every occurring name. The star adds 2+6n clauses for n "
        "source names, preserves width at most three and extends either "
        "center value. The source normalization excludes the empty-clause "
        "case for the native reduction.",
        "Nonempty autarky existence for width-at-most-three CNFs is "
        "NP-complete in the native encoding. The reverse reduction uses "
        "one selection bit per literal, a disjoint exclusion pair for "
        "each variable, and hit implications for every occurrence.",
        "The always satisfiable activation query preserves width at most "
        "three and has a nonempty autarky containing the fixed positive "
        "literal at label 4 exactly when the source is in 3-SAT. A native "
        "polynomial solver on this satisfiable-input promise implies P=NP.",
    ],
    "replay": (
        "Prepare the NP closure dependency with work/check-autarky-np-dependency.ps1. "
        "Compile outputs/AffinePeriodHardness.lean and then the listed modules "
        "with work/check-research-lean.ps1 -Source. Run "
        "py -3.12 -B outputs/autarky_activation_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the recorded reduction, equivalence and "
        "classification theorems with standard axioms. The replay checked "
        "126837 partial states, 1488 choice-bit assignments and 69 guarded "
        "fixtures. It also reproduces why an unnormalized empty source row "
        "must be excluded in the saturation equivalence."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "A binary pair enforces opposite values and coupled participation. "
        "Two three-literal links force a variable in an autarky to activate "
        "a partner pair independent of its own value. A bidirectional "
        "star broadcasts participation to all nodes."
    ),
    "convergence": (
        "For a fixed choice of signs, the previous monotone closure still "
        "finds all eligible names. In the reverse SAT encoding, every "
        "constraint except the disjoint sign-exclusion pairs has at most "
        "one negative literal."
    ),
    "obstruction": (
        "An exact method that always discovers some nonempty autarky or "
        "certifies absence entails P=NP. The designated-literal version "
        "retains this obstruction on satisfiable inputs. In the hardness "
        "images every nonempty autarky assigns the entire formula, so "
        "the result concerns discovery rather than proper local removal."
    ),
    "nextTest": (
        "Study the conflict between the two choices for a variable after "
        "greatest-set closure on literal selection bits. Derive the exact "
        "search recurrence that branches only on a surviving exclusion "
        "pair, and test whether equal downstream conflicts can be shared "
        "without paying for every choice of polarity."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic 3-SAT solver with kernel-verified "
    "correctness and fixed polynomial worst-case native time, then apply "
    "the existing P=NP bridge. The current theorems characterize the exact "
    "autarky discovery subproblem."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
