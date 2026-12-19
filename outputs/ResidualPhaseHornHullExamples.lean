import ResidualPhaseHornHullPivot

namespace CanonicalResidual.ProjectionWidth.HornHull

open Cslib.Logic.PL
open PhaseJoin.Cofactor.HornBlock.Orientation (Renamable)

def accepts : Unate.Phases :=
  ([[(1,true),(2,true)],[(1,false),(0,false)],[(2,false),(3,false)]],
   [[(1,false),(3,true)],[(0,true),(3,false)]])

private def tight : CNF Nat :=
  [[(0,true),(2,false),(3,false)],[(1,false),(3,true),(0,false)],[(0,true),(1,true),(3,false)]]

def rejects : Unate.Phases :=
  ([[(0,true),(2,true)],[(2,false),(0,false)],[(1,false),(4,true)]],
   [[(3,false),(0,false)],[(0,true),(3,true)]])

theorem example_tight_exact (a : Nat → Bool) :
    tight.eval a = true ↔ Unate.model accepts a := by
  simp only [tight,Unate.model,accepts,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval,Bool.and_true,Bool.or_false]
  generalize a 0 = x
  generalize a 1 = y
  generalize a 2 = z
  generalize a 3 = w
  revert x y z w
  decide

theorem admitted_input_has_exact_summary : Unate.WidthThree accepts := by
  refine ⟨tight,?_,?_,example_tight_exact⟩
  · intro r hr
    simp only [tight,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · intro v hv
    change v ∈ [0,2,3,1,3,0,0,1,3] at hv
    have names : v ∈ [0,1,2,3] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
      tauto
    have all : ([0,1,2,3] : List Nat) ⊆ Unate.names accepts := by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide
    exact all names

theorem example_tight_no_orientation : ¬ Renamable tight := by
  rintro ⟨m,good⟩
  have a := good (PolarityChange.row m [(0,true),(2,false),(3,false)])
    (List.mem_map_of_mem (show [(0,true),(2,false),(3,false)] ∈ tight by decide))
  have b := good (PolarityChange.row m [(1,false),(3,true),(0,false)])
    (List.mem_map_of_mem (show [(1,false),(3,true),(0,false)] ∈ tight by decide))
  have c := good (PolarityChange.row m [(0,true),(1,true),(3,false)])
    (List.mem_map_of_mem (show [(0,true),(1,true),(3,false)] ∈ tight by decide))
  cases h₀ : m 0 <;> cases h₁ : m 1 <;> cases h₂ : m 2 <;> cases h₃ : m 3 <;>
    simp [PolarityChange.row,PolarityChange.lit,SignedPropagationSubstitution.signedValue,
      Clause.IsHorn,h₀,h₁,h₂,h₃] at a b c

theorem example_restriction_contradicts :
    restrict tight [(1,true),(2,true),(0,true),(3,false)] = [[]] := by decide

private def badAssignment (v : Nat) : Bool := (v == 1) || (v == 2)
private def repairs : List Nat := [0,1,3,4]

private theorem repair_witness (i : Nat) (hi : i ∈ repairs) :
    Unate.model rejects (Function.update badAssignment i (!badAssignment i)) := by
  unfold Unate.model
  simp only [repairs,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> decide

theorem rejected_input_has_no_exact_summary : ¬ Unate.WidthThree rejects := by
  have bad : ¬ Unate.model rejects badAssignment := by unfold Unate.model; decide
  intro exactRep
  apply bad ((representable_iff ..).mp exactRep badAssignment ?_)
  intro xs small _
  have omitted : ∃ i ∈ repairs, i ∉ xs := by
    by_contra! none
    have enough : repairs.length ≤ xs.length :=
      (show repairs.Nodup by decide).length_le_of_subset none
    have force : repairs.length = 4 := rfl
    omega
  obtain ⟨i,hi,off⟩ := omitted
  refine ⟨Function.update badAssignment i (!badAssignment i),repair_witness i hi,?_⟩
  intro j hj
  have different : j ≠ i := fun eq => off (eq ▸ hj)
  exact Function.update_of_ne different ..

theorem complementary_triples_obstruct_horn {f : CNF Nat} {x y z : Nat}
    (positive : [(x,true),(y,true),(z,true)] ∈ f)
    (negative : [(x,false),(y,false),(z,false)] ∈ f) : ¬ Renamable f := by
  rintro ⟨m,good⟩
  have a := good (PolarityChange.row m [(x,true),(y,true),(z,true)]) (List.mem_map_of_mem positive)
  have b := good (PolarityChange.row m [(x,false),(y,false),(z,false)]) (List.mem_map_of_mem negative)
  cases hx : m x <;> cases hy : m y <;> cases hz : m z <;>
    simp [PolarityChange.row,PolarityChange.lit,SignedPropagationSubstitution.signedValue,
      Clause.IsHorn,hx,hy,hz] at a b

end CanonicalResidual.ProjectionWidth.HornHull
