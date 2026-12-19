import ResidualLinearPacketCycleBatch
import AffineConditionalSyndromeMatchedFibreNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (HasRepresentatives matched matched_exact)

set_option maxHeartbeats 2800000

def options (ps : Picks) (r : Eqn) : Clause Nat :=
  (involved ps r).map fun p => (p.1.1,true)

def batchBody (ps : Picks) (rows : Equations) : CNF Nat :=
  let keys := trueKeys ps
  (rows.filter (fails keys)).map (options ps)

def conflictBody (ms : Menus) : CNF Nat := batchBody (catalogue ms) (fullBoard ms)

private theorem cover_indices (ms : Menus) :
    HasRepresentatives (conflictBody ms) ↔
      ∃ chosen : Fin (badRows ms).length → Pick,
        Function.Injective (fun i => (chosen i).1.1) ∧
          ∀ i,chosen i ∈ involved (catalogue ms) (badRows ms)[i.val] := by
  classical
  let index : Fin (badRows ms).length ≃ Fin (conflictBody ms).length :=
    finCongr (by simp [badRows,conflictBody,batchBody])
  have readAt (i : Fin (badRows ms).length) (n : Nat) :
      n ∈ (conflictBody ms)[(index i).val].map Prod.fst ↔
        ∃ p ∈ involved (catalogue ms) (badRows ms)[i.val],p.1.1 = n := by
    change n ∈ ((badRows ms).map (options (catalogue ms)))[(index i).val].map Prod.fst ↔ _
    have eq : (index i).val = i.val := rfl
    simp [List.getElem_map,eq,options,List.map_map,List.mem_map,Function.comp_def]
  constructor
  · rintro ⟨names,unique,read⟩
    have found (i : Fin (badRows ms).length) := (readAt i (names (index i))).mp (read (index i))
    choose p valid same using found
    refine ⟨p,fun i j eq => index.injective (unique ?_),valid⟩
    exact (same i).symm.trans (eq.trans (same j))
  · rintro ⟨p,unique,valid⟩
    refine ⟨fun j => (p (index.symm j)).1.1,fun i j eq => index.symm.injective (unique eq),?_⟩
    intro j
    have h := (readAt (index.symm j) (p (index.symm j)).1.1).mpr
      ⟨_,valid (index.symm j),rfl⟩
    simpa only [index.apply_symm_apply] using h

private theorem same_bool_of_both_omitted {s t b : Bool} (left : s ≠ b) (right : t ≠ b) :
    s = t := by cases s <;> cases t <;> cases b <;> simp_all

theorem cover_necessary {ms : Menus} (nd : (allEdges ms).Nodup) (sep : Separate ms)
    {bs : List Bool} {a : Potential} (fit : Fits (select ms bs) a) : HasRepresentatives (conflictBody ms) := by
  classical
  apply (cover_indices ms).mpr
  have point (i : Fin (badRows ms).length) : Missing ms bs (badRows ms)[i.val] :=
    missing_needed nd fit (List.getElem_mem i.isLt)
  choose p involvedAt omitted using point
  refine ⟨p,fun i j eq => ?_,involvedAt⟩
  change (p i).1.1 = (p j).1.1 at eq
  have sameBit : (p i).1.2 = (p j).1.2 :=
    same_bool_of_both_omitted (omitted i) (by rw [eq]; exact omitted j)
  have same := catalogue_determined (List.mem_filter.mp (involvedAt i)).1
    (List.mem_filter.mp (involvedAt j)).1 (Prod.ext eq sameBit)
  have sharedI := List.contains_iff_mem.mp (List.mem_filter.mp (involvedAt i)).2
  have sharedJ := List.contains_iff_mem.mp (List.mem_filter.mp (involvedAt j)).2
  rw [← same] at sharedJ
  have apart := sep.sublist (List.filter_sublist (l := fullBoard ms) (p := fails (trueKeys (catalogue ms))))
  rcases lt_trichotomy i.val j.val with earlier | equal | later
  · exact ((List.disjoint_left.mp (apart.rel_getElem_of_lt i.isLt j.isLt earlier)) sharedI sharedJ).elim
  · exact Fin.ext equal
  · exact ((List.disjoint_left.mp (apart.rel_getElem_of_lt j.isLt i.isLt later)) sharedJ sharedI).elim

theorem cover_sufficient {ms : Menus} (nd : (allEdges ms).Nodup) (sep : Separate ms)
    (found : HasRepresentatives (conflictBody ms)) : ∃ bs a,Fits (select ms bs) a := by
  classical
  obtain ⟨p,unique,live⟩ := (cover_indices ms).mp found
  let desired (n : Nat) := if h : ∃ i, (p i).1.1 = n then !(p (Classical.choose h)).1.2 else false
  let bs := (List.range ms.length).map desired
  have atPick (i : Fin (badRows ms).length) : bitAt bs (p i).1.1 = !(p i).1.2 := by
    have hi := catalogue_index (List.mem_filter.mp (live i)).1
    have offered : ∃ j, (p j).1.1 = (p i).1.1 := ⟨i,rfl⟩
    have same := unique (Classical.choose_spec offered)
    simp [bitAt,bs,hi,desired,offered,same]
  refine ⟨bs,missing_suffices nd sep ?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  let j : Fin (badRows ms).length := ⟨i,hi⟩
  refine ⟨p j,live j,?_⟩
  rw [atPick]
  cases (p j).1.2 <;> decide

theorem matching_exact {ms : Menus} (nd : (allEdges ms).Nodup) (sep : Separate ms) :
    matched (conflictBody ms) = true ↔ ∃ bs a,Fits (select ms bs) a :=
  (matched_exact _).trans ⟨cover_sufficient nd sep,fun ⟨_,_,fit⟩ => cover_necessary nd sep fit⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch
