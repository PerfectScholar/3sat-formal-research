# Clause twins and a joint phase found from incidences

Milestone 67 constructed a polynomial reduction from 3-SAT into
simultaneous fixed points of five preprocessing rules. Three disjoint
spare pairs defeated the phase scan because any proposed assignment
of at most two names left at least one pair intact. We tested whether the clauses
themselves supply a joint plan on those very same inputs.

## Information exposed by matching opposite tails

If both `C ∨ v` and `C ∨ ¬v` occur, they can be replaced by `C`.
`Twin.fold` adds all such bodies from one snapshot and removes rows
with a proper subclause in the augmented formula. Lean proves
assignment-by-assignment equivalence, no new variable names, and no
increase in maximum width. For m rows of width at most w the snapshot
produces at most m*w distinct bodies and at most m*(w+1) retained rows.
If every width-w row has a mate, every retained row has width below w.
These bounds count rows. The fold does not enumerate assignments.

A complete broadcast pair a,b has both rows `(a ∨ b ∨ v)` and
`(a ∨ b ∨ ¬v)` for every other active name v. With at least three
active names, its positive binary body occurs in the fold's augmented
set. This only entails the disjunction a ∨ b. The new planner offers
the single assignment setting all discovered endpoints true, then
uses the existing phase check. The check requires consistency, finds
and combines bounded neutral interiors, and tests whether every
surviving row contains an original subclause. Only a strict decrease
in active names is accepted. The earlier witness lifting proof handles
an assignment of any size. A unit clause forcing one endpoint false
is a replayed case in which the proposal is unsafe and the check
rejects it. Either way the fold is sound.

For v active names, Lean verifies at most v^2 eligible pair records.
The straightforward detection schedule inspects at most v^2 ordered
pairs and tests at most 2*v row memberships per pair. The planner
offers one phase. Its separator schedule has v*(v+1) fence-and-seed
candidates as before, each with at most 2^(k+1) assignment pairs for
fixed interior cap k. Matching tail flips can be done by scanning all
literal occurrences and checking row membership. A subset test on
each pair of augmented rows suffices for final subsumption. On an
explicit binary encoding, these counts give polynomial preprocessing
work at fixed k, with row scans and name comparisons included.
The bit-cost argument is analytical. The checked polynomial native
reduction below has a separate machine proof. The complete solver
retains its decision fallback.

## Passing the former five-rule obstruction

Lean proves that the original anchor pair and the three spare pairs are
the detector's only four edges on every canonical spare-pair formula.
For the exclusion direction, at least one of the private names 19,
20 and 21 is outside a proposed pair. Its required negative-tail
row has two positive literals. It cannot be a source row (its private
name is not a multiple of nine), a grid row (all signs there agree),
a positive anchor link, or a guard (its negative name is neither
original anchor). The only remaining rows give the four known pairs.

The shared positive plan is compatible with both anchor grids and
deletes all broadcast links. The source tiles are unchanged by the
six extra endpoint assignments. Every remaining private row belongs
to a tile of at most eight private names, with an independent witness
for either value of a live root. The batch separator check erases
these rows, and all surviving rows are original source rows under
the known injective renaming. Lean checks acceptance on all canonical
spare-pair inputs and on the native reduction of every encoded
input, including preservation of the source decision question.

The replay detects the four edges without using their labels as
hints. At n=32 the padded input has 8,771 rows. Folding alone leaves
1,522 rows. The separately checked shared phase uses 101 local checks,
projects 802 private names, and leaves exactly 104 renamed source
rows; the fallback then takes 68 elimination expansions and no
binary decisions. The subset theorem allows extra source deletions
on other inputs. The replay also matches the direct incidence scan
against indexed detection, verifies 9,600 assignments on 300 small
formulas, and exercises the rejected phase described above.

## A fixed point of the new rules

When there is exactly one signed clause per three-variable support,
no clause has an opposite-tail mate. A nonempty formula of this
shape has at least three active names, so no full broadcast pair
can be present. Equal widths also prevent proper subsumption.
Lean proves both new rules are inert on this shape. The existing
native distinct-support reduction transfers every 3-SAT instance
to that fixed-point promise in deterministic polynomial time.
The promise is specific to the two new tests. The earlier
five-way fixed-point property is not part of this theorem.

## Split-sign diagnostic

The replay also distributes positive-tail and negative-tail links
over separate sets of three disjoint pairs. A guard for each positive
endpoint reaches every source tile. Four instances had no full
broadcast or exact twin and passed the measured fixed-point checks for
width-three elimination, matching, the separator cap of eight and
logarithmically capped repair. In 163,458 one- and two-name phase
probes, an untouched pair carried the sign opposite the selected
variable, furnishing an uncovered binary row. On the same four
instances the checker accepted a supplied joint assignment of all
twelve endpoints and retained only renamed source rows. The replay
tested 80 lifts with the same rule for constructing a model.

These finite checks locate a discovery failure even on formulas
with a certificate that still passes. The construction suggests
studying consequences of clauses across distinct supports, including
complementary evidence distributed over several variable pairs.
A uniform native reduction to simultaneous fixed points for the
split-sign family remains to be established.
