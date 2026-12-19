# Frequency-based polarity selection for autarkies

An autarky assigns some of the occurring names and satisfies every clause
it touches. For a fixed assignment of polarities, exhaustive deletion of
unsupported names computes the greatest compatible autarky domain. The
cost of choosing a polarity assignment is a separate question.

## Frequency selection and cost

The default polarity of a name is the sign that occurs in more clauses.
Ties choose false. The algorithm uses this default and also tries
reversing it at each occurring name in turn. Each selected domain is safe
under its own prescription. The union of the domains determines the
deleted clauses. The witnesses for the domains may disagree, so the
correctness proof erases them in sequence and lifts models in reverse
order. Each original autarky remains safe on a subformula.

A round also applies the previous uniform preparation. Each changing
round deletes at least one clause, so (m+1) rounds suffice for (m)
input clauses. The native multitape proof charges frequency counts,
candidate enumeration, discarded candidates, fixed-polarity pruning,
erasure, and all outer rounds. The final decision checks the original
width before any deletion. Its correctness theorem applies to all
encoded 3-SAT inputs. A separate native partial decider implements
preparation and the common-pivot, phase lookahead, and binary-group
shortcuts, including the cost of concluding that all three decline.

## Recovery beyond the eight flips

Every nonhub name in the auxiliary range of the previous padding has a
strict positive frequency margin. Source rows cannot mention these
names. The base fence supplies a positive occurrence and no negative
one. Each tester block contributes at least as many positive as negative
occurrences of the name. Coordinatewise sign changes exchange the two
counts at changed coordinates. The default therefore supplies the
correct auxiliary bits except possibly at the hub, which is covered by
the one-coordinate trials.

For any mask, the first round removes the entire auxiliary range and
the final list is a sublist of the shifted source with that same mask.
This result applies to arbitrary source CNF and arbitrary flips,
including flips of source coordinates. The algorithm receives only the
changed formula. The correctness statement allows additional safe
source rows to be deleted.

## Two limitations

In the parity-flipped padding with parameter (2n), for every occurring
name and each sign the tester bank supplies (n) clauses with that one
sign and pairwise disjoint partner pairs. Any nonempty autarky must use
both signs. Fix an assigned name with sign opposite to the requested
sign. Each test then needs a distinct partner of the requested sign.
Consequently any nonempty autarky contains at least (n) true names and
at least (n) false names. This rules out all prescriptions differing
from a uniform assignment on fewer than (n) occurring names for
these inputs. It applies even when such prescriptions are produced by
an unrestricted search.

Repeating only existing all-negative clauses can bias the default
toward false at every name while preserving the set of signed clauses
and all models. Each candidate then has at most one true coordinate.
The parity lower bound, with (n ge 2), rules out every candidate
autarky. Both uniform passes also stay fixed. This particular failure
depends on clause multiplicity. Deleting exact duplicates before
counting would remove the manipulation, and the result does not
analyze that modified selection rule.

A native polynomial many-one reduction first normalizes and protects
each source 3-SAT input, then applies the parity padding and adds
negative copies. A reduction image is satisfiable exactly when the
original input belongs to 3-SAT. On satisfiable images, the new
preparation is fixed and the common-pivot, lookahead, and group
shortcuts all decline. The two protected rows have disjoint supports.
Every satisfiable single-pivot phase still fails majority closure.
The binary-group allocation limit is exceeded. The language of
satisfiable 3-SAT inputs on which the native partial decider declines
is therefore NP-hard. This is a bound on the current route to the
fallback. Its deeper general solver has no verified polynomial bound.

## Replay

Compile these files in order with
`./work/check-research-lean.ps1 -Source <file>`.

1. `outputs/ResidualPureSweepNative.lean`
2. `outputs/ResidualUniformAutarky.lean`
3. `outputs/ResidualUniformAutarkyNative.lean`
4. `outputs/AutarkyPadding.lean`
5. `outputs/ResidualAutarkyProfile.lean`
6. `outputs/ResidualAutarkyProfileNative.lean`
7. `outputs/ResidualAutarkyProfileRecovery.lean`
8. `outputs/ResidualAutarkyPolarityLower.lean`
9. `outputs/ResidualAutarkyProfileBarrier.lean`

Run `py -3.12 -B outputs/residual_autarky_profile_experiment.py`. The
seeded replay compared 1,005 maximal domains with exhaustive subset
enumeration and lifted 79 residual models without changing surviving
names. All 45 arbitrary-flip controls lost the padding. Fifteen
eight-flip controls remained fixed by uniform preparation and were
reduced by the frequency preparation. At parameter two, their five
source controls ended with 0, 17, 0, 23, and 0 rows. Empty residuals are
satisfiable, and single-pivot lookahead rejected the two nonempty ones.
The parity replay verified 934 name-and-sign instances of the disjoint
pairs and two controls with repeated negative rows.

The following direct evaluations return `0`,
`(some true, some false, some false)`, and `(true, false, false)`.
The first formula has no compatible uniform autarky and is completely
removed by the candidate search.

```lean
import ResidualAutarkyProfileNative
open Cslib.Logic.PL CanonicalResidual.AutarkyProfile
def mixed : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]
#eval (step mixed).length
#eval (tryProfiles mixed, tryProfiles [[]], tryProfiles [[(0,true),(1,true),(2,true),(3,true)]])
#eval (decideWithProfiles 0 0 mixed, decideWithProfiles 0 0 [[]],
  decideWithProfiles 0 0 [[(0,true),(1,true),(2,true),(3,true)]])
```
