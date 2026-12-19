# Recovering the source from two layers of auxiliary clauses

For each occurring variable (h), form its link graph. Two different
vertices (v,w), neither equal to (h), are adjacent when a clause
contains all three names. The proposed domain is (h) together with the
vertices adjacent to every other vertex. Test both values of (h).
For another proposed name, select true if it has a positive occurrence
in a clause containing (h). Accept a proposal only when it satisfies
every original clause touched by its domain.

## Recognition and its scope

For the older inner padding, two distinct nonhub names have an edge
exactly when at least one is a fence name. When at least two source
names occur, each source name has a nonneighbor, and every fence name
is universal. Each nonhub fence name has one consistent sign across
its hub clauses. Trying both hub values therefore supplies the
translated version of the known all-true fence autarky. Lean proves
this for arbitrary injective renaming, coordinate polarity changes,
clause order, literal order, and duplicate rows. These changes do not
need to be known to the procedure.

The outer alignment can erase different domains in different trials.
Each trial computes the inner proposals on its own remainder before
combining deletions across trials. A certificate remains valid on
subformulas, so the domains of distinct trials can be erased in
sequence, even when they assign overlapping names differently. On
the old family, the correctly oriented trial leaves either the whole
main block or the empty formula. After the inner check, every retained
clause comes from the source, with the appropriate renaming and
polarity. Other valid proposals may erase additional source rows.

The two-layer reduction is equisatisfiable on arbitrary inputs and
returns a sublist of the earlier alignment output. Its preprocessing,
including unsuccessful tests, and its partial decision have native
multitape fixed polynomial bounds. The full decision still calls the
previous exact fallback. The SAT language on the recovered range is
NP-hard by a native polynomial reduction from encoded 3-SAT. The
range-hardness theorem makes no claim about whether each particular
input there reaches the fallback.

## Obstruction

The all-true fence extends every source model. Adding any clause
containing a positive fence literal therefore preserves the exact
visible source projection. In the control with a single negative
ternary source clause, adding three such clauses makes all three
source names universal in the hub link. The added clauses cover every
pair of source names, and the old spokes remain present. The exact
projection theorem applies to any collection of such redundant rows.
The 231-row padded instance is a fixed point in the Python replay.
The companion seven-name control has thirteen rows before the three
redundant additions and sixteen after them. Lean checks that its
source projection is unchanged, that the inner pass clears the
thirteen-row version to one clause, and that the sixteen-row version
is a fixed point.

## Replay

Build these modules in order with
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
The pinned dependencies and other prior artifacts are built as in
`work/residual-guard-alignment-analysis.md`.

1. `AutarkyPadding`
2. `ResidualGuardDiscoveryNative`
3. `ResidualGuardAlignmentNative`
4. `ResidualFenceLinks`
5. `ResidualFenceRecovery`
6. `ResidualFenceLinksNative`
7. `ResidualTwoLayerRecovery`
8. `ResidualTwoLayerNative`
9. `ResidualFenceLimit`

Run `py -3.12 -B outputs/residual_two_layer_experiment.py`. The
Python replay uses three explicit analogues under four masks each,
with sparse 64-bit labels and shuffled rows and literals. It also
checks that duplicating seven rows of each isolated main block
does not change the recognized fence domain.

| Input rows | Outer recovery | Two-layer recovery | Frequency pass after two-layer recovery |
| ---: | ---: | ---: | ---: |
| 16,386 | 0 | 0 | 0 |
| 16,663 | 4,600 | 3 | 0 |
| 17,323 | 5,239 | 19 | 17 |

The first three columns agree across all four masks. The last column
is measured on the unflipped inputs. Those final row counts match
the earlier replay on the same three sources, which applied the old
frequency pass after outer recovery.
The theorem adds a support-based guarantee of auxiliary elimination on
the prescribed family.
