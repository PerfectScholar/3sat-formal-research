# Duplicate-free obstruction to frequency-based autarkies

## Deduplication

The new partial decider removes exact repeated clause lists before running
the frequency-based preparation and the existing binary shortcuts. This
preserves every assignment's evaluation, preserves the width-three
language, and has a native deterministic polynomial bound. Two formulas
with the same set of signed clause lists have identical post-deduplication
occurrence counts even if the remaining clause order differs. For an old
sign-changed padded formula already having no repeated rows, deduplication
leaves the previous recovery theorem applicable.

## Distinct voting rows

One main block carries the previous parity-flipped padding of the
source. Every other block is a copy of the parity-flipped padding of the
empty CNF. Blocks are labeled disjointly by pairing their index and the
original variable name. Each guard block has two designated anchor
coordinates that a satisfying assignment can set false.

For each nonanchor name, add one negative ternary row per selected
external guard block. A row consists of that name and the two anchors
of the external block. The target is outside the anchor pair's block.
The target's positive appearances are confined to its own block. The
number of voting rows at the target exceeds the length of either kind
of block. Each voting row has a different support since the nonanchor
name identifies the target and either anchor identifies the external
block. Within-copy rows use one block, so they share no support with
voting rows. The final list has no repeated rows, and distinct rows
have distinct three-variable supports on the normalized inputs.

The default polarity is false off the two local anchors. One override
therefore permits at most three true coordinates in any block. But any
nonempty compatible autarky restricts to a nonempty autarky in one of
the parity-flipped blocks, which requires at least four true
coordinates. All candidates fail. Each occurring name also retains
monochromatic rows of both signs from its own block, making both
uniform passes fixed.

## Projection and the remaining language

Every main-block model extends using guards with false anchors, and
every full model restricts to a main-block model. Undoing the
coordinate parity and label shift gives the original source relation
exactly. A requested phase on one guard can be satisfied while retaining
at least one false anchor in that guard. This allows the earlier
majority-closure obstruction on the protected main block to transfer
to every satisfiable single-variable phase of the enlarged formula.

Two clauses from different blocks prevent a common pivot. Distinct
ternary supports and the size bound force the binary-group shortcut
to decline as well. A native deterministic polynomial reduction
therefore carries 3-SAT into the language of satisfiable, duplicate-free
formulas with distinct three-variable supports on which the partial
decider returns no answer. This scope is tied to the implemented
preparation and shortcuts. Exact projection explains why discarding
just the added structure still leaves the original 3-SAT instance.

## Replay

Compile the following sources in order using
`./work/check-research-lean.ps1 -Source <file>`.

1. `outputs/ResidualUniqueAutarky.lean`
2. `outputs/ResidualUniqueAutarkyBlocks.lean`
3. `outputs/ResidualUniqueAutarkyShape.lean`
4. `outputs/ResidualUniqueAutarkyNative.lean`
5. `outputs/ResidualUniqueAutarkyPhase.lean`
6. `outputs/ResidualUniqueAutarkyBarrier.lean`

Run `py -3.12 -B outputs/residual_unique_autarky_experiment.py`. The
replay checks 706 candidate profiles using the exact factored per-block
vote counts, 192 materialized voting supports and 148 guard pins.
The full reduction is large even on these examples. Its three
calculated row counts are 1,368,898,154, 1,542,360,217 and 1,997,685,675.
The Python replay does not allocate or run the full expanded images.
The unbounded correctness, distinct-support and actual native machine
time claims are checked in Lean.

The following small Lean evaluation returns
`(2, some true, some false, some false)`.

```lean
import ResidualUniqueAutarky
open Cslib.Logic.PL CanonicalResidual.AutarkyProfile
def q : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]
#eval ((repeated q).dedup.length, tryUnique (repeated q), tryUnique [[],[]],
  tryUnique [[(0,true),(1,true),(2,true),(3,true)]])
```
