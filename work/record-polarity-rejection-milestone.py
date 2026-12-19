"""Record the verified reusable rejection and parity lower-bound results."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/polarity_rejection.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/PolarityRejection.lean",
        "outputs/PolarityRejectionVolume.lean",
        "outputs/PolarityRejectionParity.lean",
        "outputs/PolarityRejectionParityCNF.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Literal-cube rejection derivations are sound. A false constant requires no assumptions, "
        "a false literal requires its complementary bit, AND lifts either child rejection, "
        "OR combines both child certificates, and a split removes opposite assumptions.",
        "Any failed polarity-projection query has a derivation using a subset of its assumptions. "
        "Every accepting condition of a cached proof permits sound reuse. If a branch proof "
        "omits its newly assigned pivot, the same proof rejects the parent without the other branch.",
        "A consistent certificate fixing k bits covers exactly 2^(d-k) total assignments on d bits.",
        "A native 3-CNF with 4d+2 clauses has exact existential projection onto even parity "
        "of d retained bits. Any full cover of its rejected assignments using signed literal "
        "cubes needs at least 2^(d-1) entries for d>=1, attained by singleton assignments. "
        "The same rejected set is described by one linear equation over F2.",
    ],
    "replay": (
        "With PolarityProjectionSearch and BooleanWitnessCircuitCNF compiled, run "
        "work/check-research-lean.ps1 -Source on PolarityRejection.lean, "
        "PolarityRejectionVolume.lean, PolarityRejectionParity.lean and "
        "PolarityRejectionParityCNF.lean under outputs. Run py -3.12 -B outputs/polarity_rejection.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the delivered theorems with only standard axioms. "
        "Python checked 18666 partial queries on 240 NNF trees and audited 2141 proof nodes. "
        "For 12 inherited bits it reduced new computations of the contradictory suffix "
        "from 4096 to one and reused that proof at every possible incoming value. "
        "At 10 parity bits the explicit literal cache required 512 root cubes. "
        "An independent exhaustive 3-CNF check covered 127 retained assignments."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Represent a failed subquery at a fixed node by a proof of rejection under specific "
        "boundary literals. Match later states by subset inclusion and agreement. Resolve two "
        "rejected branches by dropping their complementary pivot literals and combining the "
        "remaining assumptions. If a proof has no pivot literal, propagate it immediately."
    ),
    "convergence": (
        "One k-bit certificate applies over 2^(d-k) full boundary signatures. The contradictory "
        "suffix in the prior counterexample has a proof with no inherited assumptions, so all "
        "incoming signatures share a derivation. Lookup cost and discovery of small certificates "
        "are separate from the exact coverage count."
    ),
    "obstruction": (
        "Any consistent literal certificate for the odd parity rejection relation has to pin "
        "every retained bit, as flipping a free bit yields an even, extendible input. "
        "Thus a complete literal cache at that projected interface is exponentially large, "
        "including for outputs of a linear-size 3-CNF. This lower bound applies to literal "
        "cover tables and does not imply a lower bound for arbitrary 3-SAT algorithms."
    ),
    "nextTest": (
        "Extend cache certificates to affine systems over F2. Formalize sound reuse on affine "
        "sets and test a deterministic way to learn the single parity row from a guarded "
        "chain, including representation and discovery cost. Then test the graph of independent "
        "AND gates as an affine-cover obstruction: previous affine-witness bounds show that "
        "any contained affine flat projects injectively to a domain of at most 2^n points. "
        "Try a linear-size CNF encoding of the complementary predicate and compare possible "
        "sharing or non-affine certificate representations under recursion."
    ),
}
state["remaining"] = (
    "Prove a fixed native polynomial worst-case bound for a deterministic uniform algorithm on "
    "arbitrary 3-SAT and complete the verified implication to P=NP. The learned rejection rules "
    "and complete literal-cover lower bound isolate a representation cost while leaving general "
    "certificate discovery and satisfiability search open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
