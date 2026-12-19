# Boundary assignments forced by edge minimality

For any boundary, its internal edges must already be mixed. Every other
edge belongs to exactly one shadow component's patch. The boundary
assignment extends to the full hypergraph exactly when it satisfies the
internal edges and extends to all patches.

For an edge-minimal non-two-colourable instance, remove an edge in a
particular patch and take a colouring of what remains. Its boundary
assignment satisfies the internal edges and is admitted by all other
patches. The original patch must reject it. Complementation fixes a chosen
boundary vertex to true, so different patches inject into the legal
complement representatives. A nonempty boundary of size \(t\) therefore
has at most \(2^{t-1}\) components. For three boundary names which form an
original edge, the all-equal representative is excluded and the bound is
three.

For a boundary of size at most three, if all edge subsets up to size
\(L\) have at least twice as many vertices plus one, each patch has more
than \(L\) edges. Otherwise the extension theorem would allow its
private rejected assignment. Taking an \(L\)-edge subset forces
\(|S|+|D|\ge 2L+1\) for every component \(S\) and \(L>0\). For a balanced
active boundary with \(2|D|<n\), there must be at least two components, so
\(n+|D|\ge 4L+2\).

For any canonical CNF, the existing empty-row test after conditioning
already rejects exactly the assignments that violate a boundary-only
row. The NAE filter is equivalent to this guard on complement
representatives. The tighter menu thus accounts for immediate rejections.
The proofs give no bound for deciding a patch's boundary relation.

## Replay

Build `ResidualNAESeparatorGluing`, `ResidualNAESeparatorParity`,
`ResidualNAESeparatorPhases`, `ResidualBoundaryRows`,
`ResidualNAEBoundaryObstructions`, and `ResidualNAESeparatorExpansion` in
that order using `./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
Run `python -X utf8 -B outputs/residual_nae_separator_fixture.py`. Two
fixtures attain four and three components respectively. For each, the
script verifies edge minimality by exhaustive local boundary relations,
checks that the displayed cut is balanced, and exhausts all smaller cuts.
