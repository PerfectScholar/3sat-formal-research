"""Record the exact binary recognition classification and the relaxation obstruction."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualSemanticBinary",
    "ResidualSemanticBinaryVerifier",
    "ResidualSemanticBinaryRelaxation",
]
dependencies = [
    "BinaryCoreBarrier",
    "ResidualCrossingCore",
    "ResidualCrossingProjectionComplexity",
]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 74 and state["latest"]["lean"][-1] == "outputs/ResidualCrossingProjectionComplexity.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 75 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-semantic-binary-analysis.md",
    "experiment": "outputs/residual_semantic_binary_experiment.py",
    "verifiedTheorems": [
        "The guarded width-three CNF always has the all-false model. The switch can be true exactly when "
        "the source is satisfiable. The CNF is majority-closed exactly when the source is unsatisfiable.",
        "Exact binary representability, allowing existentially hidden names, is equivalent to "
        "coordinatewise majority closure. The binary summary uses only the original visible names.",
        "Recognition with width three and the all-false model known is coNP-complete in the native encoding. "
        "Three recorded models and a falsifying majority suffice to certify nonclosure using at most three "
        "times the encoded input length in witness bits.",
        "Native grouping transfers the recognition hardness to the projected formula from explicitly "
        "grouped crossing tails and preserves that formula exactly.",
        "A native polynomial sound binary relaxation exact on the representable guarded inputs yields "
        "P=NP even if it returns no exactness indication. Add the switch unit and decide the binary output.",
    ],
    "replay": "Check the three Lean modules and the exposed crossing projection dependency. Run "
    "py -3.12 -B outputs/residual_semantic_binary_experiment.py and the Lean evaluations in the analysis.",
    "checked": "Lean 4.36.0-rc2 accepted the named theorems with standard axioms. Python audited "
    "164 guarded reductions, including 45 unsatisfiable sources, and checked 333,456 target assignments. "
    "The Lean evaluation checks a majority refutation, an off-only fixture and a width failure.",
}
state["algorithmArgument"] = {
    "convergence": "Known satisfying assignments do not certify that all models admit a compact binary "
    "summary. The prior syntactic rule still pays for complete explicit binary residual decisions.",
    "obstruction": "Native semantic recognition is coNP-complete even on a known-model shape. A sound "
    "binary relaxation guaranteed exact on representable inputs would decide general 3-SAT after one unit "
    "query, regardless of whether the transformer reports which inputs were recognized.",
    "nextTest": "Study incomplete binary certificates together with exact residual remainders. Seek a "
    "uniform bound on total branch work charged to what such a certificate misses, including on the "
    "native guarded and crossing images.",
}
state["remaining"] = (
    "Uniform native polynomial correctness for arbitrary encoded 3-SAT remains unproved. The verified "
    "native bounds apply to grouped binary residuals, to reductions and to the complement verifier. "
    "The relaxation implication has an undischarged transformer hypothesis."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
