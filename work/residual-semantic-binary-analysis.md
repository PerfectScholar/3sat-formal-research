# Deciding when a width-three residual has an exact binary representation

Milestone 75 gives a native polynomial decider after an explicitly
grouped projection emits only binary rows. A width-three row may be
redundant or may have an equivalent binary formulation. This round
tests whether semantic recognition can replace the syntactic width
test uniformly.

## Reduction with a fixed known model

Normalize the source to exact width three with the existing native
normalization. Rename each source variable \(v\) to \(2v+4\).
Use a shared switch \(t\) and a fresh variable \(z_i\) for each
source clause \(a\lor b\lor c\). Add
\[
(\neg t\lor a\lor z_i),\qquad
(\neg z_i\lor b\lor c),\qquad
(\neg z_i\lor t).
\]
A monitor row \(\neg t\lor u\lor v\) uses two additional names.
The all-false assignment is always a model.

When the switch is off, a model has every \(z_i=0\), with all other
nonswitch bits free. When the switch is on, eliminating the fresh
variables yields exactly the normalized source clauses. In particular,
an on-model exists exactly when the source is satisfiable. Given a
source model, use the same source bits and fresh variable bits in two
on-models, with monitor values \((1,0)\) and \((0,1)\). Their
coordinatewise majority with the all-false model is on and has monitor
values \((0,0)\), so it is not a model.

If the source is unsatisfiable, the off-models form a coordinate
subcube and are closed under majority. A width-at-most-two CNF and
any of its existential projections are majority-closed. Conversely,
the existing binary summary theorem constructs a width-two formula on
the original variable names for a majority-closed relation. Thus
recognizing exact binary representability is coNP-hard even on
satisfiable width-three inputs with the all-false model known, and
allowing auxiliary variables does not enlarge the class.

## Native certificate and one-sided relaxation

The complement verifier accepts when the source violates the width
or zero-model conditions, or when three supplied satisfying
assignments have a majority that falsifies the formula. It needs at
most three times the input encoding length in witness bits. Lean
checks both the verifier and a native deterministic polynomial machine
bound for it. This completes the coNP classification. Applying the
grouping from milestone 75 preserves the projected formula exactly,
which transfers coNP-hardness to the explicit grouped input.

Even a sound binary relaxation that never claims exactness is subject
to a conditional obstruction. Suppose a native polynomial transformer
preserves every original model under existential projection and
is exact whenever the original is majority-closed. In its output,
force the original switch to true by a unit clause and run the pinned
native 2-SAT decider. On yes-instances, the relaxation preserves an
on-model. On no-instances, majority closure guarantees exactness, so
the added unit rules out every model. Lean checks that this procedure
would imply P = NP. It does not require the transformer to announce
whether it has found an exact representation.

These results constrain complete tests and complete relaxations on
the guarded inputs. They leave open sufficient certificates that
recognize some useful binary residuals and a fixed polynomial bound
on the unrestricted solver.

## Replay

Run `work/check-research-lean.ps1 -Source` on
`ResidualCrossingProjectionComplexity.lean` and the three
`ResidualSemanticBinary*.lean` modules. Build the main semantic
module first among the latter three. Run
`py -3.12 -B outputs/residual_semantic_binary_experiment.py`.
The replay includes repeated labels, opposite repeated-unit rows,
empty source input, and a binary label above \(10^{20}-1\).

The verifier can also be run directly in Lean using the compiled
modules.

~~~lean
import ResidualSemanticBinaryVerifier
open Cslib.Logic.PL CanonicalResidual.SemanticBinary

def row (b : Bool) : Clause Nat := [(8,b),(8,b),(8,b)]
def g := guarded [row true]
def h := guarded [row true,row false]
def activated (s : Nat) (v : Nat) : Bool := v == 0 || v == s || v == 20
def recorded := g.vars.map (activated 1) ++
  (g.vars.map (activated 2) ++ g.vars.map (fun _ => false))

#eval (g.eval (fun _ => false), verifier (g, recorded))
#eval (h.eval (fun _ => false), verifier (h, []))
#eval verifier ([[ (8,true), (8,true), (8,true), (8,true) ]], [])
~~~
