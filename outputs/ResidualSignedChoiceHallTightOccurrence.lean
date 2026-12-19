import ResidualSignedChoiceHallTightClosureScan
import ResidualSignedChoiceHallOccurrenceBarrierNative

/-! In the occurrence reduction, original rows lie outside the cycle matching. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure

open Cslib.Logic.PL Relation
open OccurrenceBarrier (fromThreeSAT cycles varAt varAt_scope copy_offered cycle_single_true query query_options mem_rowSlots)
open PairSaturation (menu options)

set_option maxHeartbeats 1500000

theorem match_in_cycle_suffix (f : CNF Nat) : ∃ pick : Fin (fromThreeSAT f).2.2.length → Nat,
    Function.Injective pick ∧ (∀ i, pick i ∈ options (fromThreeSAT f) i false) ∧
    ∀ i, f.occurrenceClauses.length ≤ pick i := by
  classical
  let g := f.toThreeOccurrence
  let q := fromThreeSAT f
  have trial (i : Fin q.2.2.length) : ∃ j : Fin g.length, f.occurrenceClauses.length ≤ j.val ∧
      g[j.val] ∈ cycles f ∧ (varAt g i,false) ∈ g[j.val] := by
    have present : varAt g i ∈ g.distinctVars := (varAt_scope g).mp ⟨i,rfl⟩
    obtain ⟨c,inCycle,containsCopy⟩ := copy_offered f present false
    obtain ⟨m,fits,same⟩ := List.mem_iff_getElem.mp inCycle
    let j := m + f.occurrenceClauses.length
    have atJ : j < g.length := by
      change m + f.occurrenceClauses.length < (f.occurrenceClauses ++ cycles f).length
      simp only [List.length_append]
      omega
    have read : g[j] = c := by
      exact (List.getElem_append_right' f.occurrenceClauses fits).symm.trans same
    exact ⟨⟨j,atJ⟩,Nat.le_add_left _ _,read.symm ▸ inCycle,read.symm ▸ containsCopy⟩
  choose pick record using trial
  refine ⟨fun i => (pick i).val,?_,fun i => ?_,fun i => (record i).1⟩
  · intro i j same
    have equal : pick i = pick j := Fin.ext same
    have left := (record i).2.2
    have right := (record j).2.2
    rw [← equal] at right
    exact OccurrenceBarrier.varAt_injective g (cycle_single_true (a := fun _ => false) (record i).2.1 left right)
  · have hit : (pick i).val ∈ (OccurrenceBarrier.rowSlots f.toThreeOccurrence (varAt f.toThreeOccurrence i,false)).toFinset :=
      mem_rowSlots.mpr ⟨(pick i).isLt,(record i).2.2⟩
    exact (query_options f.toThreeOccurrence i false).symm ▸ hit

theorem original_prefix_option (f : CNF Nat) (i : Fin (fromThreeSAT f).2.2.length) :
    ∃ k < f.occurrenceClauses.length, k ∈ alternatives (options (fromThreeSAT f)) i := by
  let g := f.toThreeOccurrence
  have present : varAt g i ∈ g.distinctVars := (varAt_scope g).mp ⟨i,rfl⟩
  have original := (OccurrenceBarrier.split_copy_scope f).mp present
  obtain ⟨lit,inFlat,eq⟩ := List.mem_map.mp original
  obtain ⟨c,inBase,inClause⟩ := List.mem_flatten.mp inFlat
  obtain ⟨k,within,same⟩ := List.mem_iff_getElem.mp inBase
  have inFull : k < g.length := by
    change k < (f.occurrenceClauses ++ cycles f).length
    simp only [List.length_append]
    omega
  have atRow : g[k] = c := by
    exact (List.getElem_append_left' within (cycles f)).symm.trans same
  refine ⟨k,within,?_⟩
  have offered : k ∈ options (fromThreeSAT f) i lit.2 := by
    have hit : k ∈ (OccurrenceBarrier.rowSlots f.toThreeOccurrence (varAt f.toThreeOccurrence i,lit.2)).toFinset := by
      refine mem_rowSlots.mpr ⟨inFull,?_⟩
      change (varAt g i,lit.2) ∈ g[k]
      rw [atRow,← eq]
      exact inClause
    exact (query_options f.toThreeOccurrence i lit.2).symm ▸ hit
  cases b : lit.2
  · exact Finset.mem_union.mpr (Or.inl (b ▸ offered))
  · exact Finset.mem_union.mpr (Or.inr (b ▸ offered))

theorem raw_occurrence_no_tight (f : CNF Nat) :
    (∀ s, Tight (options (fromThreeSAT f)) s → s = ∅) ∧ ordinary (fromThreeSAT f) = true ∧ reserved (fromThreeSAT f) = [] := by
  let q := fromThreeSAT f
  obtain ⟨pick,one,lo,suffix⟩ := match_in_cycle_suffix f
  have valid (i : Fin q.2.2.length) : pick i ∈ alternatives (options q) i := Finset.mem_union.mpr (Or.inl (lo i))
  have empty : closed (options q) pick = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i live
    obtain ⟨k,before,offered⟩ := original_prefix_option f i
    exact mem_closed.mp live ⟨i,.refl,k,offered,fun j eq => by have after := suffix j; omega⟩
  refine ⟨fun s tight => ?_,(ordinary_exact q).mpr ⟨pick,one,valid⟩,?_⟩
  · have allowed := tight_subset_closed one valid tight
    rw [empty] at allowed
    exact Finset.subset_empty.mp allowed
  · have result := reserved_exact one valid
    rw [empty] at result
    have no : (reserved q).toFinset = ∅ := result.trans (by simp [DeficitComponents.support])
    change reserved q = []
    cases hs : reserved q with
    | nil => rfl
    | cons head rest =>
      rw [hs] at no
      have absent : head ∈ (∅ : Finset Nat) := no ▸ List.mem_toFinset.mpr List.mem_cons_self
      exact (Finset.notMem_empty _ absent).elim

theorem empty_reservation_identity {q : SignQuery} (matchable : ordinary q = true) : shrink q [] = q := by
  obtain ⟨pick,_,allowed⟩ := (ordinary_exact q).mp matchable
  have retain : keepRows q [] = q.2.2.zipIdx := by
    apply List.filter_eq_self.mpr
    intro p present
    obtain ⟨bound,atRow⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp present)
    let i : Fin q.2.2.length := ⟨p.2,bound⟩
    have read : q.2.2.getD i.val ([],[]) = p.1 := by simp [List.getD_eq_getElem?_getD,i,bound,atRow]
    have taken := allowed i
    change pick i ∈ (menu q (i.val,false)).toFinset ∪ (menu q (i.val,true)).toFinset at taken
    have inPair : pick i ∈ join p.1 := by
      rw [Finset.mem_union] at taken
      simp only [menu,read,Bool.false_eq_true,ite_false,ite_true,List.mem_toFinset] at taken
      exact List.mem_append.mpr taken
    have notAll : (join p.1).all ([ ] : List Nat).contains ≠ true := by
      intro all
      have no := List.all_eq_true.mp all (pick i) inPair
      simp at no
    simpa only [survivor,Bool.not_eq_true',Bool.eq_false_iff] using notAll
  have same (xs : List Nat) : trim [] xs = xs := by simp [trim]
  simp only [shrink,same,retain,Prod.mk.eta,List.zipIdx_map_fst]

theorem raw_occurrence_unchanged (f : CNF Nat) :
    shrink (fromThreeSAT f) (reserved (fromThreeSAT f)) = fromThreeSAT f := by
  obtain ⟨_,matchable,noReserved⟩ := raw_occurrence_no_tight f
  rw [noReserved]
  exact empty_reservation_identity matchable

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure
