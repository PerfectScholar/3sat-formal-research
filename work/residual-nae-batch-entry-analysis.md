# The augmented fallback reaches balanced-separator search

The actual fallback input may keep tautologies and different
literal orders of original clauses. Every row has width at most
three. Every original row is present. Each other row is true on
every assignment or has the same literal set as an original row.

With a single pin, the background from the pin and its incident
edges satisfies every starting binary clause. An original row
whose edge omits the pin still has every assignment available on its
three names. Lean proves that contextual saturation keeps such a row
pending even when other pending rows are tautological, so the
single-pin shortcut declines. A common pivot would have to occur
in every original triple, which would supply a two-colouring.

Without a pin, the binary core contains only tautologies. A pair
containing an original row, including a reordered copy, cannot be
represented by an equivalent binary CNF under that core. The
two-row majority obstruction applies after replacing each copy by
its original, and a tautological mate has the same effect as
repeating the original row. Thus pair saturation can move
tautologies into the binary core, while every original row remains
pending. Single-row and pair saturation preserve the total row
count.

If the source hypergraph has $m$ edges, the closure and its later
preparation produce at most $(12m+2)^3-1$ rows. This uses the
polynomial count of ordered short clauses and the raw occurrence
bound $6m$. At least $2m$ original rows remain pending. For
$m\ge16$ the native batch capacity is bounded by
$(12m+2)^6<9^m=3^{2m}$, so batch enumeration declines even with
the extra rows counted. Sixteen is a sufficient threshold.

The next repair search removes tautologies and looks for an
equisatisfiable deletion by names. On a minimal non-two-colourable
hypergraph, any such deletion must preserve every original row.
After tautologies are removed, each retained row uses the names
of an original row, so any accepted repair would have no effect.
This contradicts the strict reduction certified for accepted
repairs. The exact pipeline therefore reaches the interface search
on the original canonical key.

An interface accepted by the verifier must have active names on
each side. Each side then omits an edge of the minimal obstruction
and is satisfiable by itself. The two local certificates preserve
these decisions and would give a global colouring, so the
interface search declines. The exact pipeline calls the balanced
batch-separator solver on the original key. That key has one
incidence component. A component missing a name would be contained
in a proper induced subformula, which is colourable by minimality.
The component solver must have an unsatisfiable component since
every original row has three literals. Thus that component contains
all active names, and the first separator search receives the full
original key.

For every fixed projection cap the finite existence premise is the
same Erdős–Hajnal result used previously. Lean takes expansion
through $\max(16,k+2)$ and a non-two-colourable hypergraph, extracts
a minimal subgraph and establishes the handoff. The balanced
separator search and any later branches still require a total
worst-case cost bound.

## Replay

With the dependencies from milestone 95, use
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
Rebuild `ResidualBinaryBackground`, `ResidualBinaryPairScanSize`,
`ResidualNAEBinaryBarrier` and `ResidualNAEIntegratedBarrier`.
Then check `ResidualNAEAugmented`, `ResidualNAEAugmentedBatch`,
`ResidualNAECapacity`, `ResidualNAEInterfaceEntry` and
`ResidualNAEAugmentedFixtures`.

The fixture exercises two values of a pin outside a reordered
original row, refusal of a mixed pair with a tautological row, and
acceptance of a pair of tautological rows. This comparison
distinguishes actual local actions without estimating the number
of later branches.
