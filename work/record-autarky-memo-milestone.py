"""Record the checked worklist bounds and the connected lower bound."""

import json
from pathlib import Path


path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
modules = [
    "outputs/SharedResidualTrace.lean",
    "outputs/AutarkyMemoSearch.lean",
    "outputs/AutarkyBlockMemo.lean",
    "outputs/AutarkyMemoLower.lean",
]
if state["latest"].get("lean") != modules:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": modules,
    "experiment": "outputs/autarky_memo_experiment.py",
    "verifiedTheorems": [
        "Closed sign sets instantiate the verified shared worklist certificate. "
        "The resulting deterministic procedure is correct for arbitrary 3-SAT. "
        "The powerset is a proof-only forward-closed pool and the executable "
        "worklist constructs states as it goes.",
        "Any completed rejecting worklist trace includes every reachable key. "
        "For n independent four-clause blocks, the 3n+1-state pool closes "
        "under the actual first-conflict step, all its states are reachable "
        "and distinct, and the trace has exactly 3n+1 expansions.",
        "For the ordered connected family with 5n+4 clauses of width at most "
        "three, every completed rejection expands at least 2^n distinct "
        "closed sign sets. Arbitrary choices on the first variable in each "
        "prefix pair survive through the prefix and inject into the trace.",
        "The two hub variables in the lower-bound family both fail the "
        "unsupported-sign probe. Once both positive hub signs are absent, "
        "every other sign also fails that probe.",
    ],
    "replay": (
        "With AmortizedBitSearch and AutarkyEncoding compiled, compile "
        "SharedResidualSearch and AutarkyConflictSearch before the listed "
        "modules with work/check-research-lean.ps1 -Source. Run py -3.12 -B "
        "outputs/autarky_memo_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked the recorded proofs with standard axioms. "
        "The replay compared 78 inputs, verified the four-clause count on "
        "sizes zero through nine, and checked every designated sign pattern "
        "on the connected examples at sizes one through six. At size six "
        "the original order used 12288 keys and the hub-first order used 15."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "The worklist stores complete closed sign sets and normalizes each "
        "child before testing equality. A conflict can emit two different "
        "states that rejoin after a later step. Rejection makes every "
        "reachable state relevant to the exact worklist's cost."
    ),
    "convergence": (
        "On the independent four-clause family, each block has its initial "
        "state and two intermediate sign states. Both intermediates move to "
        "the same tail of later blocks. On the connected construction, both "
        "hub signs keep all prefix choices supported until the pivot order "
        "reaches the hubs."
    ),
    "bitCost": (
        "Analytic conditional cost on the width-three formula, with N its "
        "encoded size and K the number of reachable keys: dense renumbering "
        "gives O(N)-bit states. Sequential bit-vector membership gives an "
        "O(N^4) upper bound per closure using at most O(N) rounds of the "
        "literal-and-row scan. At most two children per expansion and naive "
        "linear cache scans give O(K*N^4 + K^2*N) total after polynomial "
        "parsing, including binary fuel counters of O(N) bits. The Lean "
        "theorems certify node counts and correctness, not this machine-time "
        "implementation."
    ),
    "obstruction": (
        "Complete equality of keys has exponentially many classes for the "
        "specified first-conflict order, even on a connected family with "
        "short clauses. This is a lower bound for that worklist policy, "
        "not for alternative orderings or general SAT."
    ),
    "nextTest": (
        "Add the already sound unsupported-sign probe to the certified "
        "step and charge its scans and closure calls. Then characterize "
        "the surviving conflict graph or exact outside obligations. Test "
        "whether merging can be certified from interactions between "
        "components without retaining irrelevant prefix assignments."
    ),
}
state["remaining"] = (
    "The global exact worklist is correct for arbitrary 3-SAT, but the "
    "current first-conflict policy has an exponential key lower bound on "
    "its width-three inputs. The original goal requires a uniform general "
    "solver with a kernel-verified fixed polynomial worst-case native time "
    "bound and the P=NP bridge."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
