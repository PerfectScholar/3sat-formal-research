import ResidualPhaseRelativeBorderNeutralCycleDiscover
import ResidualPhaseRelativeBorderClauseRefutationUniform

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle

open Cslib.Logic.PL

def fourRing : List Gate := [(0,1,4),(1,2,5),(2,3,4),(3,0,5)]

theorem fourRing_shape : Shape fourRing := by
  unfold Shape
  decide

theorem fourRing_uniform : ConsequenceClosure.UniformTernary (rows fourRing) := by
  intro r hr
  obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
  simp only [gateRows,List.mem_cons,List.not_mem_nil,or_false] at used
  obtain ⟨b,rfl⟩ : ∃ b : Bool, r=signed g b := by
    rcases used with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have unique : [left g,right g,port g].Nodup := by
    have all : ∀ k∈fourRing, [left k,right k,port k].Nodup := by decide
    exact all g hg
  refine ⟨rfl,unique,b,?_⟩
  intro l hl
  simp only [signed,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

theorem fourRing_previous_front_fixed :
    ClauseRefutation.sweep (rows fourRing)=rows fourRing ∧
    ForcedBatch.restrict (rows fourRing)=rows fourRing ∧ Learn.step (rows fourRing)=rows fourRing :=
  ClauseRefutation.uniform_front_fixed fourRing_uniform

theorem fourRing_previous_pivots_fixed : NeutralPivot.sweep (rows fourRing)=rows fourRing := by
  apply (NeutralPivot.sweep_fixed_iff _).mpr
  decide

theorem fourRing_accepted : solve (rows fourRing)=some true := solve_rows fourRing_shape

def exterior : CNF Nat := [[(4,true)],[(5,false)]]

theorem fourRing_leaves_exterior : prepare (exterior ++ rows fourRing)=exterior := by decide

theorem extra_interior_clause_refused : tryErase ([[(0,true)]] ++ rows fourRing) fourRing=none := by decide

def reversedWithExterior : CNF Nat := exterior ++ rows fourRing.reverse

theorem reversed_in_order_refused : prepare reversedWithExterior=reversedWithExterior := by decide

theorem reversed_keeps_only_exterior : reorderPrepare reversedWithExterior=exterior := by
  exact reorderPrepare_of_permuted_ring (ring := fourRing) (by decide) (by decide)

theorem reversed_accepted : reorderSolve reversedWithExterior=some true := by
  rw [reorderSolve,reversed_keeps_only_exterior]
  have step : NeutralPivot.step exterior=[] := by decide
  have positive : 0<Learn.rank exterior := by
    have decrease := NeutralPivot.step_descends (f := exterior) (by rw [step]; decide)
    exact Nat.zero_lt_of_lt decrease
  obtain ⟨k,fuel⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have final : NeutralPivot.run exterior=[] := by
    rw [NeutralPivot.run,fuel,Function.iterate_succ_apply,step,
      Function.iterate_fixed (show NeutralPivot.step []=[] from rfl)]
  rw [NeutralPivot.solve,final]
  rfl

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle
