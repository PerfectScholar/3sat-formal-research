import ResidualAffineDenialOrbitNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Controls

open Cslib.Logic.PL
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)

def agreement (i : Nat) (b : Bool) : Eqn := ⟨[2*i+1,2*i+2],b⟩

def left (i : Nat) : Equations := [⟨[0,2*i+1],false⟩,agreement i false]
def right (i : Nat) : Equations := [⟨[0,2*i+2],true⟩,agreement i false]
def group (b : Bool) (i : Nat) : Denials := [left i,right i,[agreement i b]]

def test (b : Bool) (n : Nat) : Query := ([],(List.range n).flatMap (group b))

def legacy (q : Query) : Option Denials :=
  let s : AffineDenialHullFeedback.Agenda := ([],q.2)
  AffinePrivateDenialPair.choose (AffinePrivateDenialPair.frame s) (AffinePrivateDenialPair.normalized q.2)

def blocked (i : Nat) : Query :=
  ([],[left i,right i,[⟨[0],false⟩,⟨[2*i+1],false⟩,⟨[2*i+2],false⟩]])

def counts (q : Query) : Nat × Nat × Nat × Nat :=
  let compact := reduced q
  (q.2.length,q.2.flatten.length,compact.2.length,compact.2.flatten.length)

#eval (counts (test false 3),run (test false 3), (legacy (test false 3)).isSome)
#eval (counts (test true 3),run (test true 3), (legacy (test true 3)).isSome)
#eval ((tryPair (plan (blocked 1)) (blocked 1).2 (left 1) (right 1)).isSome,
  (counts (blocked 1),run (blocked 1)))

#guard counts (test false 3) == (9,15,3,3)
#guard counts (test true 3) == (9,15,3,3)
#guard !(legacy (test false 3)).isSome
#guard !(legacy (test true 3)).isSome
#guard !(tryPair (plan (blocked 1)) (blocked 1).2 (left 1) (right 1)).isSome
#guard run (test false 3) == some true
#guard run (test true 3) == some false

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Controls
