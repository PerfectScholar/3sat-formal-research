import ResidualNonGrowingPivotPacketBarrier
import ResidualHornPairAllDepthFixtures

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 6800000
set_option maxRecDepth 16000

def source : CNF Nat := CanonicalResidual.NAE.fanoTriples.map (List.map (·,true))

def flipped : CNF Nat := [[(1,true),(2,false),(3,true)]] ++ source.tail

private def witness (v : Nat) : Bool := [1,2,3].contains v

theorem source_shape : source.IsExactThreeDistinct := by decide +kernel

theorem flipped_shape : flipped.IsExactThreeDistinct := by decide +kernel

theorem source_unsat : ¬ source.NAESatisfiable := by
  rintro ⟨a,h⟩
  apply CanonicalResidual.NAE.fano_not_colored
  refine ⟨a,?_⟩
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have present : r.map (·,true) ∈ source := List.mem_map_of_mem hr
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨x,hx,xOn⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes _ present)
  obtain ⟨y,hy,yOff⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp no _ present)
  obtain ⟨u,hu,asX⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,asY⟩ := List.mem_map.mp hy
  subst x
  subst y
  exact ⟨u,List.mem_toFinset.mpr hu,v,List.mem_toFinset.mpr hv,xOn,by simpa using yOff⟩

theorem flipped_sat : flipped.NAESatisfiable := ⟨witness,by decide +kernel⟩

theorem recognized_pair : recognized (raw source) = true ∧ recognized (raw flipped) = true :=
  ⟨raw_recognized source source_shape,raw_recognized flipped flipped_shape⟩

theorem compiled_pair_answers : ¬ (raw source).Satisfiable ∧ (raw flipped).Satisfiable :=
  ⟨fun h => source_unsat ((raw_sat _ source_shape).mp h),
    (raw_sat _ flipped_shape).mpr flipped_sat⟩

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier.Replay
