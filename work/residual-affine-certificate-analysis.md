# Affine refutations from bounded clause checks

The earlier bounded search uses a whole refutation with a fixed
number of branch decisions on each path. An affine refutation can
combine many equations even when no such short whole-formula
refutation exists. This stage checks the individual clauses needed
to establish those equations, then uses the verified sparse XOR-SAT
compiler and its dense Gaussian elimination.

## Discovering equations under normalization

A three-literal clause supplies a candidate support and right-hand
side. The extractor checks for all four falsifying rows of that
parity equation, allowing subclauses to establish those rows. Any
model of the CNF satisfies all extracted equations.

In the support-blind normalizer, each occurrence gets its own
variable. The normalized formula has distinct supports, so the
direct extractor produces no equations. The older inverse can
suggest source clauses with the original shared variables. Each
suggestion is checked by appending units that falsify the whole
clause and using the complete depth-two refutation scan. Every
model of the original formula satisfies every accepted suggestion.
This validation applies on arbitrary formulas, including inputs
where the inverse gives an incorrect suggestion.

Lean verifies the depth-two proof on each of the eight signed
single-clause templates. The decisions use the same two variables
of the shared gadget. Unit propagation then establishes the wire
bits or derives contradiction inside the gadget. A new occurrence
relabeling lemma transports this proof to any row index and any
triple of distinct source names, even when other clauses precede
or follow the row. This proves rejection for the normalized image
of any formula containing a contradictory set of complete
ternary parity blocks. Injective renaming and clause-list
permutation are admissible. Independent flips of the normalized
wire signs are outside this recovery theorem.

The implementation tests affine certificates on the input and on
the result of the two-layer recovery. It then uses the previous
bounded and exact decision paths. Lean verifies the fixed polynomial
bit-time bound for the partial decision and correctness of the
integrated decision. The native XOR-SAT implementation compresses
only occurring binary labels. The fixed-depth validator charges
search for the pivots, including failed attempts. The inverse offers
at most one clause per input row.

## Edge assignments and decision depth

Lean checks that setting one variable restricts each parity equation
exactly. The right-hand side changes by the product of the assigned
value and the parity of that variable's occurrences. An even
aggregate occurrence count conserves the sum of right-hand sides.
The summed affine contradiction therefore survives either value of
every edge. Inside a vertex cut a crossing edge occurs once.
Changing its assigned bit toggles the charge on both sides.

The following branch-depth argument is analytic. An equation at a
vertex becomes a unit exactly when one edge remains. Removing
leaves does not destroy a cycle. On an even connected component a
model exists by assigning all edges outside a spanning tree first
and then solving the leaf equations. The final vertex equation
follows from the even total charge. On an odd connected component,
an assigned nonbridge edge leaves the component odd. Assigning a
bridge sends the odd charge to one of the two components. Its two
values exchange the odd and even sides. Thus at a bridge a
refutation must budget for the harder odd side.

For a path of `m` vertex-disjoint cycles joined by bridges, a
decision on a cycle edge destroys one cycle. A decision on a bridge
allows the odd side to retain at least half the cycles. Once a
single odd cycle remains, it requires one more decision before
unit propagation can close it. Balanced bridge choices attain
depth `1 + ceil(log2(m))`. The same tracking argument gives that
lower bound on a cubic path of `m` copies of the complete graph
on four vertices, using subdivisions to create the bridge
endpoints. Mark one cycle per block. A nonbridge assignment
destroys at most one marked cycle, and a bridge assignment can
keep at least half on the odd side. A balanced bridge schedule
followed by at most three independent cycle-edge decisions in
the final block gives the upper bound `3 + ceil(log2(m))`.
The latter family is entirely ternary. The graph-depth recurrence
and these growing-family bounds have not been formalized in Lean.

## Replay

Use the pinned Lean 4.36.0-rc2 toolchain and prior build artifacts.
The pinned library XOR-SAT module requires the following additional
modules if their artifacts are absent. Build them in this order
using the same library-root and LEAN_PATH procedure in
`work/residual-probe-analysis.md`.

1. `CslibFrontier.Logics.Polymorphism`
2. `CslibFrontier.Foundations.Data.BitString.Parity`
3. `CslibFrontier.Logics.Propositional.CSP.Affine`
4. `CslibFrontier.Computability.PolyTime.CSP.AffineEquation`
5. `CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense`
6. `CslibFrontier.Foundations.Data.List.EraseDupsBy`
7. `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy`
8. `CslibFrontier.Computability.Complexity.Problems.XORSAT`

Use `./work/check-research-lean.ps1 -Source outputs/<module>.lean`
for the research modules.

1. `SupportBlindNative`
2. `ResidualAffineCertificate`
3. `ResidualAffineCertificateNative`
4. `ResidualAffineNormalized`
5. `ResidualAffineParity`
6. `ResidualAffineLadder`

Run `py -3.12 -B outputs/residual_affine_certificate_experiment.py`.
The ladder instances have 6, 8, 10 and 12 vertices. The graph
recurrence gives depths 4, 5, 6 and 6. For the first two ladders,
the replay independently checks the depth boundary with a direct
bounded CNF scan. On the 8-vertex ladder, the direct affine
checker recovers eight equations from 32 clauses. Its normalized
image has 237 clauses and no directly visible equation. The replay
checks 32 recovered suggestions, each via all four phases of the
two gadget decisions, and recovers the contradiction there too.
Flipping one occurrence copy removes a literal from one suggestion
in this replay. The general soundness check still applies to those
suggestions. The cubic chain samples with one, two and three blocks
give graph depths 3, 4 and 5.
