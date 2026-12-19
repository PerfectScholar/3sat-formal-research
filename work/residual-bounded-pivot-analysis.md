# Bounded existential projection exposes hidden NAE chains

For a pivot, retain the clauses that avoid it. Restrict its incident clauses
at each Boolean value and distribute the disjunction of the two restrictions.
Deduplicate literals within each resulting clause. The retained clauses and
this summary give the exact existential projection. After any number of steps
the remaining formula is true for an assignment exactly when that assignment
on the remaining variables extends to a model of the original input.

The search compares the product of the two restriction row counts with the
incident row count before generating the summary. It proceeds only when the
product is strictly smaller and each new clause has width at most three.
There are at most as many accepted steps as initial clauses. With input bit
length N the stage encoding is bounded by N(12N+7)+3. Each retained row is
either inherited or has width at most three, and every literal comes from the
input. Lean checks a fixed native polynomial bound for the full saturation.

A four-clause example exposes its complementary pair after two pivots.
A separate 776-clause example starts with no complementary pattern even under
subsumption. The same deterministic scan recovers all 388 clauses of a
dimension-14 NAE chain in the order the chain scanner expects. That scanner
then accepts the chain and its rewrite lowers the previous potential by nine.
The chain-recovery counts measure preprocessing. The experiment supplies no
bound on the decrease in total decision work.

A native polynomial solver for the pivot fixed points would imply P = NP.
To combine the two reductions generally, the next test is a joint saturation
bound and whether the joint fixed residuals retain the hidden constraints.

Replay milestone 113 with `work/check-research-lean.ps1 -Source` on the listed
Lean modules. The native and relation modules both depend on the base module.
