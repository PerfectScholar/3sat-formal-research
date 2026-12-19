import ResidualNAEQuadraticSignedBalancePrimitiveModFour

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.IntegerPairBarrier

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev Name := Fin 5
def equation {R : Type} [Ring R] (a : Name→R) : R :=
  3*(a 0+a 1+a 2+a 3)+2*a 4

def relation {R : Type} [Ring R] (a : Name→R) (i j : Name) (opposite : Bool) : Prop :=
  if opposite then a i+a j=1 else a i=a j

instance (a : Name→Int) (i j : Name) (b : Bool) : Decidable (relation a i j b) := by
  unfold relation
  infer_instance

def bit (b : Bool) : Int := if b then 1 else 0

theorem Boolean_impossible (a : Name→Bool) : equation (bit ∘ a)≠7 := by
  intro h
  unfold equation at h
  simp only [Function.comp_apply] at h
  cases e : a 4 <;> simp [bit,e] at h <;> omega

def third (i j : Name) : Name :=
  ([0,1,2,3] : List Name).find? (fun k=>k != i && k != j) |>.getD 0

/-- Integer witnesses for every distinct pair, under either hard relation.
They use small non-Boolean coordinates and require no modulus. -/
def witness (i j : Name) (opposite : Bool) (k : Name) : Int :=
  if i=4 ∨ j=4 then
    if k=4 then (if opposite then -1 else 2)
    else if k=i ∨ k=j then 2
    else if k=third i j then (if opposite then 1 else -1)
    else 0
  else
    if k=4 then 2
    else if k=j then (if opposite then 1 else 0)
    else if k=third i j then (if opposite then 0 else 1)
    else 0

theorem integer_pair_witnesses :
    ∀ (i j : Name) (opposite : Bool), i≠j→
      equation (witness i j opposite)=7 ∧ relation (witness i j opposite) i j opposite := by
  decide +kernel

theorem all_moduli_pair_witnesses (n : Nat) (i j : Name) (opposite : Bool) (ne : i≠j) :
    ∃ a : Name→ZMod n, equation a=7 ∧ relation a i j opposite := by
  let z := witness i j opposite
  obtain ⟨eq,rel⟩ := integer_pair_witnesses i j opposite ne
  let a : Name→ZMod n := fun k=>(z k:ZMod n)
  refine ⟨a,?_,?_⟩
  · simpa [equation,a,z] using congrArg (fun t : Int=>(t:ZMod n)) eq
  · cases opposite <;> simp only [relation,Bool.false_eq_true,ite_false,ite_true] at rel ⊢
    · simpa [a,z] using congrArg (fun t : Int=>(t:ZMod n)) rel
    · simpa [a,z] using congrArg (fun t : Int=>(t:ZMod n)) rel

#print axioms Boolean_impossible
#print axioms integer_pair_witnesses
#print axioms all_moduli_pair_witnesses

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.IntegerPairBarrier
