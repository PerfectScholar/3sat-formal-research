import ResidualCNFPinHallBatch
import ResidualCNFPinHallMonotone

namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open ChoiceCapacity.HallCore
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)

theorem trim_empty_of_full_match (p : Problem) (select : Index p → Nat)
    (different : Function.Injective select) (offered : ∀ i, Sum.inl (select i) ∈ colors (encode p) i) :
    trim p = [] := by
  classical
  obtain ⟨d,s,_,top,least,members⟩ := index_characterization p
  have bound (t : Finset (Index p)) : gap (colors (encode p)) t ≤ 0 := by
    let f : Index p → ConflictTransversal.ClassRelaxation.Color := fun i => Sum.inl (select i)
    have injective : Function.Injective f := fun _ _ eq => different (Sum.inl.inj eq)
    have inside : t.image f ⊆ neighbors (colors (encode p)) t := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_biUnion.mpr ⟨i,hi,offered i⟩
    have count := Finset.card_le_card inside
    rw [Finset.card_image_of_injective _ injective] at count
    unfold gap
    omega
  have small := bound s
  have zero : d = 0 := by omega
  have empty := least ∅ (by simp [gap,neighbors,zero])
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r occurs
  obtain ⟨i,ix,_⟩ := trim_rows.mp occurs
  exact Finset.notMem_empty i (empty ((members i).mp ix))

namespace Examples

open BoundaryStates (Fits)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

private def disjoints : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(3,false),(4,true),(5,true)]]

private theorem disappears : trim (disjoints,[]) = [] := by
  apply trim_empty_of_full_match _ (fun i => 3*i.val)
  · intro i j eq
    apply Fin.ext
    change 3*i.val = 3*j.val at eq
    omega
  · intro i
    have dep : i.val < 2 := i.isLt
    refine (row_color i _).mpr ⟨3*i.val,rfl,by simp,?_⟩
    have positions : i.val = 0 ∨ i.val = 1 := by omega
    rcases positions with first | second
    · refine ⟨true,?_⟩
      simp [rowAt,disjoints,first]
    · refine ⟨false,?_⟩
      simp [rowAt,disjoints,second]

theorem bare_ternary_accepted : run disjoints = some true := by
  simp only [run,runPinned,pinned, List.map_nil,disappears,pinRows,List.nil_append,decideSmall]
  rfl

theorem pair_entry_declines : PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.run disjoints = none := by
  decide +kernel

private def unit : Clause Nat := [(0,true)]
private def link : Clause Nat := [(0,false),(1,true)]
private def spare : Clause Nat := [(2,true),(3,true)]

private def source : CNF Nat := [unit,link,spare]

private def inputs : Problem := (source,[1])

private def coreWitness : Finset (Index inputs) := {⟨0,by decide⟩,⟨1,by decide⟩}

private theorem gap_certificate :
    (∀ s : Finset (Index inputs), gap (colors (encode inputs)) s ≤ (1 : Int)) ∧
    gap (colors (encode inputs)) coreWitness = (1 : Int) ∧
    (∀ s : Finset (Index inputs), gap (colors (encode inputs)) s = (1 : Int) → coreWitness ⊆ s) := by
  decide +kernel

private theorem core_indices (i : Index inputs) : i.val ∈ indices inputs ↔ i ∈ coreWitness := by
  obtain ⟨d,core,upper,top,least,found⟩ := index_characterization inputs
  have dBound := gap_certificate.1 core
  have oneBound := upper coreWitness
  have equal : d = 1 := by
    rw [top] at dBound
    rw [gap_certificate.2.1] at oneBound
    omega
  subst d
  have eq : core = coreWitness := Finset.Subset.antisymm
    (least _ gap_certificate.2.1) (gap_certificate.2.2 _ top)
  rw [eq] at found
  exact found i

theorem reserves_chain_only : trim inputs = [unit,link] := by
  have at0 : (indices inputs).contains 0 = true :=
    List.contains_iff_mem.mpr ((core_indices ⟨0,by decide⟩).mpr (by decide))
  have at1 : (indices inputs).contains 1 = true :=
    List.contains_iff_mem.mpr ((core_indices ⟨1,by decide⟩).mpr (by decide))
  have at2 : (indices inputs).contains 2 = false := Bool.eq_false_iff.mpr (fun h =>
    (show (⟨2,by decide⟩ : Index inputs) ∉ coreWitness by decide)
      ((core_indices ⟨2,by decide⟩).mp (List.contains_iff_mem.mp h)))
  change ([(unit,0),(link,1),(spare,2)].filter (fun q => (indices inputs).contains q.2)).map Prod.fst =
    [unit,link]
  simp only [List.filter_cons,at0,at1,at2,ite_true,Bool.false_eq_true,ite_false,List.filter_nil,List.map_cons,List.map_nil]

theorem signs_share_core : batch (inputs,[[(1,true)],[(1,false)],[(2,true)]]) =
    [some true,some false,none] := by
  unfold batch prepare
  rw [reserves_chain_only]
  decide +kernel

end Examples
end CanonicalResidual.CNFPinHall
