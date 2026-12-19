import ResidualPhaseRelativeBorderPortChainOverlapClosure
import ResidualPhaseRelativeBorderPortChainOverlapBridge

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption

open Cslib.Logic.PL Cslib.Logic.PL.CSP

private def zeroWord : List Bool := [false,false,false]

private def left : Constraint Table Nat := BlindTriples.omitWord [0,1,2] [true,true,true]

private def right : Constraint Table Nat := BlindTriples.omitWord [2,1,0] zeroWord

theorem same_scope_still_needed :
    MixedClosure.byBinary [left,right]=[left,right] ∧
    zeroWord∈left.rel.rows ∧ Overlap.supported left zeroWord right=false ∧
    ScopeConjunction.check left zeroWord right=false := by
  have shape : ∀ c∈([left,right] : Tables), BlindTriples.IsOmission c := by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_,_,rfl,by decide,rfl,rfl⟩
    · exact ⟨_,_,rfl,by decide,rfl,rfl⟩
  exact ⟨(BlindTriples.common_fixed shape).1,by decide,by decide,by decide⟩

private def rootWord : List Bool := [false,false,false,false]

private def root : Constraint Table Nat := ⟨⟨4,[rootWord]⟩,[0,1,2,4]⟩

private def wider : Constraint Table Nat :=
  ⟨⟨4,[[true,false,false,false],[false,true,false,false],[false,false,true,false]]⟩,[0,1,2,3]⟩

theorem width_four_counterexample :
    BinaryInterface.trimRow (ProjectedPins.shadow [root,wider]) root rootWord=true ∧
    ScopeConjunction.check root rootWord wider=true ∧ Overlap.supported root rootWord wider=false := by
  refine ⟨(ProjectedPins.viable_exact (ProjectedPins.shadow_binary _) _).mpr ?_,by decide,by decide⟩
  refine ⟨fun _ => false,by decide,?_⟩
  intro l hl
  simp [root,rootWord] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> rfl

theorem reduced_declines_image {f : CNF Nat} (valid : f.IsExactThreeDistinct) (nonempty : f≠[]) :
    decideTables (Overlap.reduce f)=none := by
  have shape := Overlap.reduce_shape valid
  have aligned : AlignedTables (Overlap.reduce f) := by
    intro c hc
    obtain ⟨formed,arity,nodup⟩ := BlindTriples.omission_formed (shape c hc)
    exact ⟨formed,arity,nodup⟩
  have width : ∀ c∈Overlap.reduce f, c.scope.length≤3 := by
    intro c hc
    obtain ⟨_,_,len,_,_,rfl⟩ := shape c hc
    exact le_of_eq len
  rw [decideTables_equivalent aligned width]
  obtain ⟨overlap,binary,affine⟩ := Overlap.reduce_common_fixed valid
  have fixed : round Overlap.refine (Overlap.reduce f)=Overlap.reduce f := by
    rw [round,(MixedClosure.step_fixed_iff _).mpr ⟨binary,affine⟩,overlap]
  rw [joined,saturate,Function.iterate_fixed fixed,← BlindTriples.close_identity shape]
  exact BlindTriples.screens_decline shape (Overlap.reduce_nonempty nonempty)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption
