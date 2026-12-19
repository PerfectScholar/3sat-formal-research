"""Record induced-matching and all-order residual-rank lower bounds."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/balanced_cut_rank.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/InducedMatchingRank.lean",
        "outputs/BalancedCutRank.lean",
        "outputs/TernaryBalancedRank.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Each induced crossing matching of k edges restricts the graph formula "
        "to k disjoint positive pairs, forcing GF(2) residual rank at least 2^k.",
        "At degree at most D, each chosen edge conflicts with at most "
        "2*D*(D+1) candidate crossing edges. Every variable order on the "
        "original variables has a balanced cut. A uniform lower bound M on "
        "the crossing count gives rank at least 2^floor(M/(2*D*(D+1))).",
        "With one fresh variable, the padded formula has exactly three "
        "distinct variables per clause, at most 2*n*D clauses, and the original "
        "truth value for either value of the extra variable. Each cut has "
        "exactly the rank at its projected cut on the original variables. "
        "The rank lower bound holds in every order on the padded variables, "
        "also when M bounds the number of neighbors outside a balanced cut.",
        "The all-true assignment satisfies each padded graph formula.",
    ],
    "replay": (
        "With PairedClauseCut and AffineStreamOrderLower compiled, run "
        "work/check-research-lean.ps1 -Source on the Lean modules above in "
        "order, then py -3.12 -B outputs/balanced_cut_rank.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked all three modules with only standard axioms. "
        "Python tested 4661 direct GF(2) ranks, 9322 ternary evaluations, all "
        "12870 balanced cuts of the 4-cube, and 150 sampled balanced cuts of "
        "the 8-cube. Two ordinary crossing matchings of size two with extra "
        "edges give ranks two and three. A coordinate cut of the 8-cube "
        "exhibits 64 independent pairs. The unbounded bounded-degree expander "
        "family is an external existence input, as stated in Bova and "
        "Slivovsky, On Compiling Structured CNFs to OBDDs, Section 4.2."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Each crossing edge connects one processed variable and one unread "
        "variable. Choosing an induced matching and setting all remaining "
        "variables to one makes every clause outside the selected matching "
        "true, giving the full tensor product of two-bit OR tables."
    ),
    "convergence": (
        "Greedy selection removes candidates through the closed neighborhoods "
        "of both chosen endpoints and keeps at least crossing_count / "
        "(2*D*(D+1)) independent pairs. A balanced cut occurs in every order. "
        "Ternary padding introduces an irrelevant bit and preserves "
        "the residual ranks at projected cuts."
    ),
    "obstruction": (
        "Exact ordered linear truth-function compilation can be "
        "exponentially wide even with an optimal order. Bounded-degree "
        "expander existence supplies the growing instances. Every hard "
        "compiled example has the same explicit satisfying assignment, so "
        "this obstruction does not lower-bound SAT decision or witness search."
    ),
    "nextTest": (
        "Study reductions that preserve existence of a completion without "
        "preserving all residual truth values. Formalize joint safe branch "
        "subsumption under computable witness maps, compare it with "
        "syntactic pure-literal contraction on the padded graph family, "
        "and look for a signed family separating branch reduction cost "
        "from exact truth-function rank. Reuse SharedResidualSearch for "
        "cost certificates where applicable."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-"
    "certified correctness and a fixed polynomial native worst-case time "
    "bound, then apply the P=NP bridge. Exact ordered linear states with "
    "linear evaluation cannot be uniformly polynomial-width on all inputs. "
    "This model-specific lower bound leaves SAT decision open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
