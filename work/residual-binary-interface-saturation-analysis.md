# Joint saturation and the support of a boundary consequence

The scheduler tries the earlier bounded pivot and ordered NAE-chain
rules first. When neither applies, it tries a binary-interior
projection. Any replacement begins a fresh scan. All three moves
strictly decrease the sum of the number of occurring variable names and
the clause count. Binary-interior projection removes names and does not
increase the clause count. The existing encoded-size bound covers the
whole schedule, including failed searches and intermediate names.
Lean checks termination at a common fixed point, preservation of
satisfiability and width, and native polynomial running time.

In the cascading fixture, the earlier rules first decline. The
binary-interior projection changes 18 clauses to 13 and makes two
successive pivots available. The counts are then 12 and 10, with a final
scan confirming the common fixed point.

For the guarded odd cycle with `2k+1` interior names, the false-false
phase is impossible. Every one of the `4k+2` incident clauses is
necessary. Given an omitted clause, the witness alternates the interior
truth values around all the other edges. The two endpoints at the
omitted edge agree in the value satisfying its retained clause. The
same witness satisfies the external frame. Thus any selection from the
incident clauses that still excludes the phase must contain at least
`4k+2` clauses. For 129 interior names the bound is 258. This counts
original clauses needed to entail the boundary result.

There is a separate sufficient condition for the interface scan to
decline. If every pair of occurring names appears together in a clause,
any nonempty closed interior contains all names outside its boundary.
If every boundary pair leaves an untouched ternary clause, that clause
remains ternary in its boundary restrictions. This gives a structural
criterion for a common fixed point when the earlier rules also decline.

A native polynomial solver on the common fixed-point 3-CNF subtype
would imply P = NP. Replay milestone 117 with
`work/check-research-lean.ps1 -Source` on the listed modules.
