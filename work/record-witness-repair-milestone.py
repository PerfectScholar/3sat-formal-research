"""Record bounded local witness repairs, convergence, and strict obstructions."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/local_witness_repair.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/LocalWitnessRepair.lean",
        "outputs/WitnessRepairIteration.lean",
        "outputs/WitnessRepairChain.lean",
        "outputs/SignedGraphRepair.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "The Boolean checker discovers exactly the single-variable overwrites "
        "certifiable by at most r antecedent clauses per target clause. "
        "All passing overwrites preserve models after updating the chosen bit "
        "and make the corresponding restriction equisatisfiable.",
        "For m clauses of width at most three, one proposed overwrite scans "
        "at most m*(m+1)^r*2^(3*(r+1)) assignments. Restriction never increases "
        "clause count or maximum width.",
        "Iterated discovery reaches a fixed point within the initial number "
        "of occurring variables. It preserves satisfiability and its recorded "
        "overwrites lift any final witness. Equality is satisfiable but "
        "is a fixed point for every r; setting its two bits together works.",
        "On a chain with n links, setting the selector true is safe even "
        "though its last clause requires exactly n+1 supporting antecedents. "
        "The smaller searches fail and the n+1 search passes.",
        "A signed graph family has both polarities on every variable if the "
        "graph has an edge and no isolated vertices. Its rank lower bound "
        "survives in every order. One antecedent per clause certifies the "
        "central overwrite, after which the residual has two positive "
        "literals per clause and has the all-true witness.",
    ],
    "replay": (
        "With TernaryBalancedRank compiled, run work/check-research-lean.ps1 "
        "-Source on the Lean modules above in order, then py -3.12 -B "
        "outputs/local_witness_repair.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the statements with only standard axioms. "
        "Python checked 125 random inputs, 535 discovered overwrites and "
        "18692 pointwise restrictions. It replayed eight exact chain depths "
        "and 512 cut ranks of a signed graph and its unsigned precursor. "
        "The Python experiment deduplicates variable occurrences and uses "
        "subsets rather than enumerating equivalent premise lists."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "For each target clause c, select a short list of original clauses. "
        "If the selected clauses and the original c imply the overwritten c "
        "on their local variables, the overwrite preserves every original "
        "model after changing one coordinate. The target clause itself is "
        "an uncharged premise."
    ),
    "convergence": (
        "Enumerate the local assignments, then discard or shorten clauses "
        "by restriction. Each successful repair removes the chosen occurring "
        "variable and introduces none. Stop after no passing pair remains "
        "or after the initial active-variable count of fixes. Apply the "
        "recorded bits in reverse order to recover a full witness."
    ),
    "obstruction": (
        "A constant antecedent budget fails on arbitrarily long implication "
        "chains even for a valid global overwrite. A single-coordinate "
        "model-preserving overwrite cannot reduce a two-variable equality "
        "even with an unbounded certificate budget. Conversely, the "
        "signed expander family can have exponential exact representation "
        "while one local repair exposes an explicit witness."
    ),
    "nextTest": (
        "Replace short premise lists by shared derivations that can reuse "
        "implications along a chain and charge successful propagation "
        "instead of all premise subsets. Formalize joint overwrites on "
        "blocks with a computably bounded interface, using equality as "
        "a minimal separating fixture, then test whether an independently "
        "verifiable representation yields a native bit-cost bound."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. The present checker is a sound "
    "preprocessor. Its closure can contain nonempty satisfiable cores, and "
    "the verified count is an assignment-probe bound rather than a native "
    "machine-time theorem."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
