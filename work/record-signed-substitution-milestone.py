"""Record signed substitution, precision limits, and parity-aware recovery."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/signed_propagation_substitution.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/SignedPropagationSubstitution.lean",
        "outputs/SignedSubstitutionIteration.lean",
        "outputs/EquivalenceDiscoveryFixtures.lean",
        "outputs/ParityGateRecovery.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Two unit-propagation closures under opposite pivot values certify "
        "all detected equalities and complementary equalities simultaneously. "
        "The signed substitution fixes every original model, evaluates "
        "exactly after witness reconstruction, and has an additive bound "
        "on eliminated occurring variables. Clause count and maximum width "
        "do not increase.",
        "Deterministic repeated selection reaches a fixed point within the "
        "initial number of occurring variables. Every returned model "
        "reconstructs one of the original input. With n active variables "
        "and L input literal occurrences, a full scan has 2*n closure "
        "seeds and at most 2*n*L^2 rule visits.",
        "Consensus clauses are all eliminated with one pivot. In contrast, "
        "for any number of ternary XORs sharing both inputs, all outputs "
        "are equal on every model, while all singleton probes stall. "
        "Assuming any two distinct outputs disagree also yields a closed, "
        "conflict-free signed fact set.",
        "A clause-inclusion checker detects XOR constraints for a supplied "
        "input-output triple in at most four scans of the source clause list. "
        "Sharing both recovered inputs certifies output identification. "
        "For the parallel XOR family this computed batch and duplicate "
        "removal leave exactly the four clauses of one XOR gate.",
    ],
    "replay": (
        "With PropagationRepair, WitnessRepairIteration, JointPropagationRepair "
        "and PolarityRejectionParityCNF compiled, run work/check-research-lean.ps1 "
        "-Source on the listed modules in order, then py -3.12 -B "
        "outputs/signed_propagation_substitution.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the proofs with only standard axioms. "
        "Python checked 160 random CNFs, 285 discovered relations and "
        "24604 per-pivot evaluations. Two closures removed all 128 leaves "
        "in each equal and complementary equality fixture. It also checked "
        "4300 semantically contradictory but unrefuted XOR output pairs "
        "and recovered a single gate after reversing clause and literal order."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "For a pivot x, remember both singleton propagation closures. A target "
        "variable can be rewritten as x or its complement when the "
        "corresponding value is found under each assumption. Each accepted "
        "replacement has a common witness-reconstruction map."
    ),
    "convergence": (
        "A batch replaces all recognized variables with a single currently "
        "occurring label. Each such label disappears and no new label is "
        "created. Tautologies are discarded. Using the initial active "
        "variable count as fuel reaches a fixed point, and composing the "
        "substitutions reconstructs a witness after any number of rounds."
    ),
    "obstruction": (
        "Single-pivot propagation can retain no information beyond its seed "
        "in genuine 3-CNF, even when numerous equalities hold. The parallel "
        "XOR family also defeats directly refuting opposite output values. "
        "Recognizing a stronger relation from the original clause pattern "
        "can eliminate those same variables without choosing their common bit."
    ),
    "nextTest": (
        "Compile all recognized ternary XOR relations into a small affine "
        "system and reuse existing row-space machinery to derive signed "
        "equalities and contradictions without requiring identical input "
        "pairs. Certify how the consequences interact with residual "
        "non-affine clauses and charge detection, elimination, and repeated "
        "rewriting separately."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. The checked transformations preserve "
    "satisfiability but can reach a residual with no found substitution. "
    "The measured operation bound is a rule-visit count for a stage, not the "
    "native time bound for a general decision algorithm."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
