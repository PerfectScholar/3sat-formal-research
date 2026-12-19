# Balance and parity at the first NAE separator

The separator uses the shadow formed by removing boundary names from
the original canonical rows. For a boundary of size at most two, each
original triple has an interior vertex and belongs to exactly one shadow
component's patch. A global extension of a boundary assignment exists
exactly when every patch extends that assignment. The boundary extension
predicate also agrees with satisfiability of the actual restricted key.

In an edge-minimal non-two-colourable three-uniform hypergraph, a cut at a
single vertex leaves one component. Otherwise each patch would be a proper
colourable subgraph and its colours could be flipped to agree at the cut.
The one-name structural search therefore declines and the entry from
milestone 96 reaches `BalancedComponents.solvePiece`. If a two-name cut
disconnects the shadow, its patches are again individually colourable.
Each patch permits at least one of the two colour parities. Since the
patches do not glue, one patch demands equality and another demands
disequality. A third patch would contradict edge minimality. This applies
to any separator selected with budget two on at least five active names.
Under expansion through `k+2`, each side has more than `k` names, so the
earlier capped two-terminal projection cannot summarize either side.

For any chosen nonempty boundary of an NAE key, complementing every colour
pairs its assignments into equal satisfiability answers. The verified
alternative first step uses the powerset of the boundary with one fixed
vertex removed, reinserting that vertex with colour true in each candidate.
Its Boolean answer matches the existing step on NAE keys and its candidate
count is exactly `2^(|D|-1)`. The alternative is a separate function. This
count concerns the first boundary menu. The cost of deciding each patch,
short-circuit behaviour and the complete solver's running time remain open.

The 13-vertex fixture gives a balanced two-name cut with side sizes five
and six. It checks all single-edge deletions and both projected relations.
There is also a mathematical construction outside Lean for any prescribed
incidence girth. Start with a high-girth minimal non-two-colourable
hypergraph and remove one triple. Every colouring of the remainder makes
its three vertices equal. Retain an inclusion-minimal set of edges forcing
equality of two of them. Use this gadget for equality of `x,y`. In a second
copy force `x=z` for a private `z` and add the triple `x,y,z`, which forces
`x≠y`. Removing an edge from either equality gadget permits unequal
colours at its terminals, and removing the added triple also permits the
two sides to agree. This proves edge minimality of the combined instance.
In the original gadget every path between the chosen terminals would
close into a cycle with the removed triple. A new cycle in the combined
instance either uses such a path and the added triple or crosses both
gadgets via `x,y`. The original girth bound is thus preserved. If the
gadget uses `g` vertices, the combined instance has `2g-1` vertices and
the two interiors have sizes `g-2` and `g-1`, making the cut balanced.

## Replay

Build `ResidualNAESeparatorGluing`, `ResidualNAESeparatorParity`, and
`ResidualNAESeparatorPhases` in that order with
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`, after the
dependencies from milestone 96. Run the finite fixture with
`python -X utf8 -B outputs/residual_nae_separator_fixture.py`.
