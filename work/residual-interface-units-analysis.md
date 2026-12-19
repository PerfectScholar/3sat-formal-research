# Unit consequences for interface splitting

The interface checker from milestone 72 obtains positive marks from
signed broadcasts. Redundant negative crossings defeat that checker
even though they can be satisfied by one negative literal on a local
side. This milestone derives signed consequences of the offered phase
before applying the same witness reconstruction certificates.

## The executable closure

The rule compiler uses a deterministic sorted view of the finite
clause and literal sets. Each literal in a row has one rule whose
premises are the complements of the other literals. A model of the
local formula agreeing with the proposed marks agrees with every
literal in their least rule closure. Derived names stay in the active
names of the input. Contradictory marks fail the ordinary phase check.

The implementation uses the existing verified least-closure engine.
The number of sweeps is at most the rule count. A local formula with
`m` rows of width at most `w` compiles to at most `m*w` rules, giving
at most `(m*w)^2` rule examinations there. This count includes all
attempted sweeps. The sorted representation compares finite literal
lists and sets, with no dependence on the numerical value of a binary
label beyond its encoded comparison cost.

The solver shares the interface selector and recursive conjunction
from milestone 72. The new mark generator supplies a proof that its
names stay in the relevant side. Thus the same `v+1` visit bound and
`2*v^2*(v+1)` candidate bound apply. Accepted restrictions preserve
the current row-count and clause-width caps. The charged whole
interface schedule therefore checks at most
`2*(m*w)^2 * (2*v^2*(v+1))` unit rules from an initial key with `m`
rows, width `w`, and `v` names. The count includes both closures of
every offered candidate. Signed-pair discovery, fixed-cap phase
validation and the encoded cost of individual checks are separate.
The explicit-row overhead is polynomial analytically for a fixed
projection cap. The bound excludes the internal work of the complete
fallback invoked at interface leaves.

## Recovery of the entire original mask family

The original positive phase chooses twelve marks in the first two
tiles of a split copy. Six all-negative grid rows force the remaining
six marks there, with names 1, 5, 6, 10, 14, and 15. The closure proof
uses those rows in the unchanged local core. After the full
eighteen-name phase, the only surviving rows in the restricted copy
are source rows, distant tile rows of width three, or support rows of
width two. If the source has no empty or unit rows, none of these can
trigger another rule. This characterizes the closure exactly.

On the even side every added negative mask row has the newly forced
literal `(2,false)`. Inside that side the mask rows disappear under
the extended phase. The odd side contains none of the extra rows.
The old positive crossings are still covered and each new crossing
contains the negative mark. The support and seed cone recover the
same sides as before. The transported phase certificates reduce them
to subformulas of their renamed source rows. Lean proves this for the
native masked images of every input to the 3-SAT reduction, including
after entry preparation. The split makes no case enumeration over
separator values.

## A phase choice that consequences cannot change

There is a six-name example with one positive ternary row on each
side and one negative crossing. The two all-true assignments are
models of their local formulas and agree with the original marks.
Every consequence of those marks on its own side must hold on the
all-true model. Therefore any such consequence sets leave the crossing
uncovered, including the computed unit closure. A different phase on
the left sets name 0 false and certifies both empty outputs while
covering the crossing. The claim concerns the displayed partition and
initial phases. Other partitions and independent phase generators
may behave differently.

The example separates the cost of deriving consequences under a
specified hypothesis from the cost of choosing hypotheses that let
the two sides combine. Both costs have to be paid if the phase is
discovered from the input.

## Replay and scope

Run `py -3.12 -B outputs/residual_interface_units_experiment.py`.
The replay compares 1,920 closures and 392 accepted interface splits
with exhaustive small-model evaluation. On the 1,818-name fixture
it finds six additional marks and two sweeps on each side, restoring
the two 104-row outputs. It also reproduces the six-name phase failure
and the successful alternative.

Lean evaluated the new entry on five small CNFs and checked a
two-step literal implication in the executable closure. A separate
direct `#eval` of the masked native index was stopped after about
three minutes without a result. That run provides a performance
observation for the explicit implementation. The recovery theorem
was checked independently by the kernel.

The new solver decides arbitrary encoded 3-SAT correctly. A native
fixed polynomial worst-case bound for the full solver remains open.
