# Dense fixed points preserve the full 3-SAT decision task

Start with the distinct-support ternary normalization. Each source variable
has a block of six names from the earlier signed attachment. Flip slot zero
in each block, shift the names, and add a common variable. Add one clause
using that common variable and each pair of shifted names. Within a block,
links from slot zero are all negative. The other links are all positive.
Setting the common variable true, slot zero false, and the other auxiliary
slots true preserves the original solution relation exactly.

The output has distinct clause supports and no duplicate clauses, and every
pair of occurring names appears together. Two boundary names always leave
an untouched ternary clause. Every name has at least two distinct clauses
of each sign and appears in both an all-positive and an all-negative clause.
The three-rule scheduler and both uniform autarky scans therefore decline.
Lean checks the binary polynomial-time reduction and the implication from
a polynomial solver on this subtype to P = NP.

With n source names there are 6n+1 output names. Any autarky assigning an
occurring name needs at least n+1 assigned names. If it assigns the common
variable, one link per source block requires at least one further assignment
in that block. If it leaves the common variable unassigned, it must assign
some shifted name false, which forces all six names of every other block
to be assigned. The latter bound is 6(n-1)+1.

The sparse-label fixture turns one source clause into 184 clauses on 19
names. Its fixedness and the support bound are proved from the general
theorems. These bounds concern the size of an autarky, while the decision
cost of the dense residuals remains open.

Replay milestone 118 with `work/check-research-lean.ps1 -Source` on the
listed modules.
