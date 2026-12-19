"""Record the native 3-SAT reduction and its fixed-point target language."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/SupportBlindNative.lean"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": ["outputs/SupportBlindIndexed.lean", experiment],
    "experiment": experiment,
    "verifiedTheorems": [
        "The 13-clause shared-gadget reduction has an implementation on "
        "binary-encoded natural-name CNF, with at most 7*m+13 output clauses "
        "and exact projection of models onto source assignments for width <= 3.",
        "The implementation and the total language reduction are computable "
        "in polynomial time by a uniform deterministic multitape machine. "
        "Inputs outside width three map to a fixed unsatisfiable formula of "
        "the target shape.",
        "The distinct-support satisfiability language is NP-complete under "
        "the same CNF encoding. The shape admits a separate native polynomial "
        "test, used as a guard for the library 3-SAT certificate verifier.",
        "On the target formula renumbered using only occurring names, "
        "the current XOR detector extracts no affine equations and the "
        "full affine projection leaves all clauses in place.",
        "A polynomial solver whose correctness and runtime are guaranteed "
        "solely on inputs of the target shape implies P = NP.",
    ],
    "replay": (
        "Under PowerShell 7, run work/check-research-lean.ps1 -Source on "
        "outputs/SupportBlindIndexed.lean and outputs/SupportBlindNative.lean "
        "in that order, with existing artifact imports available. The second "
        "module also executes five #guard assertions. Replay the original "
        "small-instance model experiment via py -3.12 -B outputs/support_blind_reduction.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked both modules with standard axioms. "
        "Executable checks exercise sparse natural names up to 2^512, "
        "empty and short clauses, the total width guard and reordered "
        "equal supports with different literal signs. The original Python "
        "replay checked projection over 83802 assignments and 65 explicit lifts."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Use labels 0..7 for the shared gadget, 8+2*v for a source name, and "
        "9+2*(3*i+j) for occurrence (i,j). Compile zipIdx and fixed-size row "
        "constructors using the existing binary CNF, arithmetic, and list "
        "machine combinators. This avoids allocating according to max v."
    ),
    "convergence": (
        "After dense finite renumbering, the affine preprocessing transform "
        "returns this CNF and the empty affine system. The relabeling can be "
        "undone exactly. Reapplying the same preprocessing therefore cannot "
        "lower any potential depending only on those constraints."
    ),
    "obstruction": (
        "The fixed-point family contains a polynomial-time image of every "
        "3-SAT input and the shape language is NP-complete. A complete "
        "polynomial fallback on that family would prove P=NP. This is a "
        "conditional barrier for the current preprocessing step, without "
        "an unconditional lower bound on general SAT."
    ),
    "nextTest": (
        "Look for a recoverable structural signal after an arbitrary variable "
        "renaming and clause permutation, rather than using the numeric tags "
        "from the compiler. Test whether recognizing the constant gadget and "
        "propagating its forced bits, then contracting signed equivalences, "
        "recovers the embedded source up to relabeling. Charge recognition "
        "and contraction separately from deciding the arbitrary residual."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. The present native bound is for the "
    "reduction, which exposes a fixed-point family, and for its shape test."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
