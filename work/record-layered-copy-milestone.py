"""Record the verified bounded-observation separation and SCC recovery."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/layered_copy_cnf.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/ImplicationAffineHull.lean",
        "outputs/LayeredCopyCNF.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "In a pure positive implication network, reachability exactly characterizes forced "
        "positive implications and mutual reachability exactly characterizes forced equality.",
        "The affine hull of the models of a pure implication network with a finite index of "
        "strongly connected components is exactly the subspace of class-constant assignments.",
        "For each radius r, an exact-width-three source formula on m clauses has an "
        "equisatisfiable 3-CNF of m*(1+6*(r+1)) clauses. Every observation using at most "
        "r chosen clauses has the full affine hull in the encoded variables.",
        "A sweep of faithful projections of arbitrary such bounded clause observations "
        "leaves the entire cube fixed. This holds independently of the selected groups.",
        "The global SCC classes of the constructed positive implication graph are exactly "
        "the original variables and their copies, so the recovered quotient is identifiable "
        "without the source labels and preserves satisfiability.",
        "For an arbitrary CNF, contracting positive implication edges supplied by actual "
        "clauses preserves satisfiability whenever each variable and its representative "
        "are mutually reachable.",
    ],
    "replay": (
        "With AffineHullPropagation and AffineHullBlindCNF compiled, run "
        "work/check-research-lean.ps1 -Source first on outputs/ImplicationAffineHull.lean and "
        "then outputs/LayeredCopyCNF.lean. Run py -3.12 -B outputs/layered_copy_cnf.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted both delivered modules with only standard axioms. "
        "Python checked 769 bounded clause samples by exhaustive local tables and 320 "
        "larger samples by explicit coordinate flips. It checked 240 arbitrary implication "
        "graphs by exhaustive comparison of their model hull with equality on SCC classes, "
        "and 1224 lifted assignments across 100 random contraction cases. A 19,900-clause "
        "case returned its 100 source clauses after two passes over 19,800 implication edges."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Take r+1 layers on each arm of each directed copy loop. Any r selected clauses "
        "omit a layer. Cutting that layer on both arms gives a partition that separates "
        "every literal occurrence owner and an increasing cyclically rotated rank on "
        "the surviving edges. A threshold within one owner lets one selected variable flip "
        "between models while all other owner constants can satisfy the disjunctions."
    ),
    "convergence": (
        "For pure implications, upward-closed reachability sets and their proper successors "
        "differ by a single SCC indicator. These directions span all assignments constant "
        "on SCCs. An SCC traversal recovers all such equality information in linear graph "
        "work, while the measured quotient leaves the original non-affine clauses."
    ),
    "obstruction": (
        "Any fixed clause-count cap misses every nontrivial affine consequence on a family "
        "that can carry arbitrary exact-width-three residual formulas. The lower result covers "
        "even adaptive grouping of input clauses from the full initial cube, with local "
        "affine hulls as the only source of information. Global implication inference can "
        "remove the specific copy obstruction and recovers the unsolved original formula."
    ),
    "nextTest": (
        "Move from pure positive implications to signed satisfiable 2-CNF. Test whether "
        "its entire affine hull is characterized by forced literals and signed SCC equality. "
        "For an unforced complementary SCC pair C and not-C, put their strict successor "
        "cones into the true set and their literal complements into the false set. "
        "Opposite literals in one cone would force a member of the pair; opposite literals "
        "across the two strict cones would contradict strictness. Preserve a base model away "
        "from these cones and vary the complementary pair to obtain a single class direction. "
        "Use this span certificate to derive an exact polynomial recovery route, then "
        "test what persists when ternary clauses are restored."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial worst-case native time bound, then apply the P=NP bridge. "
    "The SCC proof and bounded-local separation establish a reusable mechanism and its scope "
    "while leaving general ternary satisfiability search open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
