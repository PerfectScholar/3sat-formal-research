# Native saturation of ordered NAE chain rewrites

The removed chain has exactly its boundary names plus its helper interval.
The frame and boundary may share names, and their union is counted once.
The old helper interval is disjoint from that union. The replacement uses
only retained names and its new helper interval. Combining this support
statement with the clause-count calculation proves that the whole-formula
potential strictly decreases on every accepted rewrite. The potential is
the number of distinct occurring names plus the printed clause count.

Let `B` be the initial number of literal occurrences plus the initial
clause count, and `L` the binary input length. Lean proves `B <= L`. There
are at most `B` successful rewrites. The implementation records when a scan
finds no candidate and retains the state in subsequent rounds. Its scan
horizon is `B+1`. The result has no accepted candidate, preserves
satisfiability, and preserves width at most three on 3-CNF inputs.

All states have at most `B` clauses and clause width at most `w = B+3`.
With `K = wB+8B+8`, a state whose names are below `N` rewrites to one whose
names are below `KN`. Thus after `j` rounds every name is below
`2^(L+jK)`. The encoded-state bound used by the native iteration theorem
is `B(2w(4E+5)+1)+3`, with `E = L+(B+1)K`. It is polynomial in the input
bit length. The native time certificate covers the whole preprocessing
run. A native polynomial solver just for its fixed 3-CNF outputs would
imply P = NP by composition.

The fixture places one chain between the first two rows and the rest of
another chain with the same boundary. The first rewrite joins the outer
rows, and the next scan detects that new contiguous interval. Each of
the two executed replacements decreases the global potential by nine
and adds 68 clauses. The fixed-point postcondition on this input is
instantiated from the general theorem. A small separate fixture executes
the finished flag and verifies that it leaves the formula unchanged.

Replay the modules listed for milestone 111 with
`work/check-research-lean.ps1 -Source outputs/<name>.lean`. The final module
contains nine executable guards. The previous rewrite fixture also replayed.
