# Duplicate-free signed-incidence fixed points

For each occurring source name, add five private names and ten ternary
clauses. The six names use one index block. The ten clauses use the ten
different pairs of private names, with one positive and one negative private
literal in each clause. Every name has two distinct clauses of each sign.
The old names retain exactly their original solution relation. Assigning
all private names true extends each original model.

On an exact ternary source with distinct variable sets, the output also
has distinct variable sets. Physical duplicates are removed, and the
signed-incidence proof uses two distinct clauses for every required sign.
The output has at most ten extra clauses per occurring source name. The
count and complementary-pair tests both reject every possible move. The
attachment construction and its composition with the earlier ThreeSAT
normalizer have native polynomial-time certificates.

The obstruction is specific to those two tests. The existing uniform
autarky scan removes every attachment using either common truth value.
For each value, the source variables it assigns agree exactly with those
assigned by the same scan on the source alone. After one scan the output
is a permutation of that source result, relabeled and deduplicated.
The scan receives only the formula and the common truth value.

The sparse-label fixture adds 40 clauses to a four-clause source. Joint
preprocessing leaves all 44 clauses. One uniform scan removes exactly the
40 attachments. This also replays after injectively relabeling all names,
reversing clause order and reversing the literals in each clause.
The observed saving is removal of the added clauses.

Replay milestone 115 with `work/check-research-lean.ps1 -Source` for the four
listed modules.
