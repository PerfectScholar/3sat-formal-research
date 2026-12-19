import ResidualTernaryBoundaryLiftNative

namespace CanonicalResidual.TernaryMixedRelation.Lift

open Cslib.Logic.PL
open AffineScopedShortening (labels)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents

def names (w : Naming) : List Nat := labels w.1 ++ [w.2.1,w.2.2]

theorem nameAt_mem (w : Naming) (i : Slot) : nameAt w i ∈ names w := by
  fin_cases i <;> simp [nameAt,names,labels]

theorem compile_support (w : Naming) (t : Table) :
    (∀ e ∈ (compile w t).2.1,∀ v ∈ e.vars,v ∈ names w) ∧
    (∀ r ∈ (compile w t).2.2,∀ l ∈ r,l.1 ∈ names w) := by
  cases h : TripleProfile.compile w.1 t with
  | some s =>
    obtain ⟨_,aff,rows⟩ := TripleProfile.compile_shape h
    simp only [compile,h]
    refine ⟨fun e used v inside => ?_,fun r used l inside => ?_⟩
    · exact List.mem_append_left _ (aff e used ▸ inside)
    · exact List.mem_append_left _ ((rows r used).2 l inside)
  | none =>
    simp only [compile,h]
    constructor
    · intro e used v inside
      obtain ⟨row,_,rfl⟩ := List.mem_map.mp used
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
      exact nameAt_mem w i
    · intro r used l inside
      obtain ⟨row,_,rfl⟩ := List.mem_map.mp used
      obtain ⟨lit,_,rfl⟩ := List.mem_map.mp inside
      exact nameAt_mem w lit.1

#print axioms compile_support
end CanonicalResidual.TernaryMixedRelation.Lift
