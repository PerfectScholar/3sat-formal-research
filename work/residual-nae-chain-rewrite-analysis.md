# Native rewriting of ordered NAE chain blocks

The scanner takes a binary-encoded CNF. For `m` input clauses, it enumerates
`m(m+1)` pairs of start position and proposed square dimension. A candidate
must fit in the input before its interval is parsed. The scanner reads the
signed boundary literals and the old helper base from the interval, rebuilds
the whole ordered chain, and checks exact list equality. The pattern uses
consecutive old helper names and boundary names below that helper interval.
Both its clause order and its within-clause order are part of the check.

The frame must avoid the old helper interval. The replacement uses explicit
grid numbering starting above the sum of input variable occurrences. The
validated signed-boundary substitution preserves the projected relation of
the chain. Lean checks satisfiability on every CNF and width preservation on
3-CNF. The scanner finds an offer whenever any candidate passes the checks.
Recognition, fresh numbering and a single replacement all have native
polynomial-time certificates.

The chosen admission threshold is `d >= 14`. The old block has `d^2-3`
helper names and `2(d^2-2)` printed clauses. The new block has `8d+4`
helper names and `2d^2+4d+8` printed clauses. The whole input gains `4d+12`
clauses, and the local sum of helper names and printed clauses decreases.
At `d = 14` this is 77 fewer helper names, 68 more clauses and a net
decrease of nine in that local sum. The bound covers one replacement.
An iteration theorem still needs a global measure of actual active names
and encoded size, and a general SAT decision bound remains missing.

Replay the modules listed for milestone 110 with
`work/check-research-lean.ps1 -Source outputs/<name>.lean`. The fixture
contains nine executable guards. They cover discovery inside a frame,
bad chain reconstruction, leaked old helpers and signed binary names above
`2^80`. The earlier auxiliary-count fixtures also replay after the shared
construction definitions are made available to the new modules.
