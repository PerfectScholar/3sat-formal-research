
import ResidualPrivateWireRecoverySigned
import ResidualPrivateWireContractionImage

namespace CanonicalResidual.PrivateWireContraction.Recovery

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open ChainMatching.Resource.PrivateTickets (reduce source)
open ChainMatching.Resource.PrivateTickets.MixedOrientation (normalized)
open ChainMatching.Resource.PrivateTickets.MixedOrientation.Image
  (coordinate coordinate_inj hard_image_signed hard_source_mixed preSpread preSpread_width)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
  (numbered_split)
open ConflictTransversal (checkedSource)
open ConflictTransversal.ClassRelaxation.SeparateRows (spread)

private theorem numbered_nonempty {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) : [] ∉ toThreeSATThree f := by
  rw [numbered_split width]
  intro empty
  obtain ⟨r,hr,val⟩ := List.mem_map.mp empty
  have zero : r.length = 0 := by
    have eq := congrArg List.length val
    simpa only [Clause.relabel,List.length_map,List.length_nil] using eq
  rcases List.mem_append.mp hr with old | link
  · have observed : r.length ∈ f.map List.length :=
      f.map_length_occurrenceClauses ▸ List.mem_map_of_mem old
    rw [zero] at observed
    obtain ⟨row,used,size⟩ := List.mem_map.mp observed
    exact nonempty (List.length_eq_zero_iff.mp size ▸ used)
  · obtain ⟨v,_,on⟩ := List.mem_flatMap.mp link
    have size := CNF.length_of_mem_implicationCycle (f.occurrenceCopies v) on
    omega

theorem checked_numbered {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) : preSpread f = toThreeSATThree f := by
  have accept : ThreeSATThree.syntaxCheck (toThreeSATThree f) = true := by
    rw [ThreeSATThree.syntaxCheck_iff,numbered_split width]
    refine ⟨?_,CNF.count_vars_relabel_le_of_injOn _ _
      ThreeSATThree.numberCopy_injective.injOn (CNF.count_vars_toThreeOccurrence_le f)⟩
    intro r hr
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
    exact (List.length_map ..).le.trans (CNF.width_toThreeOccurrence (by decide : 2 ≤ 3) width _ used)
  have noEmpty := numbered_nonempty width nonempty
  unfold preSpread checkedSource
  split
  · rfl
  · rename_i no
    change ¬ ((ThreeSATThree.syntaxCheck (toThreeSATThree f) && !(toThreeSATThree f).contains []) = true) at no
    exact (no (by simp [accept,noEmpty])).elim

theorem preSpread_count_ne_two {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) (n : Nat) : (preSpread f).vars.count n ≠ 2 := by
  rw [checked_numbered width nonempty,numbered_split width,CNF.vars_relabel]
  intro two
  have seen : n ∈ f.toThreeOccurrence.vars.map ThreeSATThree.numberCopy :=
    List.count_pos_iff.mp (by omega)
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp seen
  rw [List.count_map_of_injective _ _ ThreeSATThree.numberCopy_injective,
    CNF.count_vars_toThreeOccurrence] at two
  omega

theorem actual_recovery {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) :
    (prepare (normalized (reduce f))).Perm (restoreCore (coordinate (source f)) (preSpread f)) := by
  rw [hard_image_signed]
  change (prepare ((spread (preSpread f)).map (recolor (coordinate (source f))))).Perm _
  apply signed_recovery (preSpread_width f) (preSpread_count_ne_two width nonempty)
  intro a ha b hb same
  exact coordinate_inj (hard_source_mixed f) ha hb same

theorem actual_exact_row_count {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) :
    (prepare (normalized (reduce f))).length = f.length + f.vars.length := by
  have eq := (actual_recovery width nonempty).length_eq
  simpa only [restoreCore,List.length_map,checked_numbered width nonempty,length_toThreeSATThree f width] using eq

private def twoOccurrences : CNF Nat := [[(0,true)],[(0,false)]]
private def threeOccurrences : CNF Nat := [[(0,true)],[(0,false)],[(0,true)]]

theorem two_occurrences_ambiguous :
    let f := spread twoOccurrences
    let second := project f ((1,true),(3,true))
    let endState := project second ((5,true),(7,true))
    first f = some ((0,false),(1,true)) ∧ prepare f = [[(3,false)],[(3,true)]] ∧
      valid f ((1,true),(3,true)) = true ∧ valid second ((5,true),(7,true)) = true ∧
      endState = [[(0,true)],[(0,false)]] ∧ first endState = none := by
  decide +kernel

theorem three_occurrences_restore :
    first (spread threeOccurrences) = some ((1,true),(3,true)) ∧
      prepare (spread threeOccurrences) = [[(0,true)],[(0,false)],[(0,true)]] := by
  decide +kernel

private def admitted (f : CNF Nat) : Bool :=
  (f.all fun r => decide (r.length ≤ 3)) && !f.contains []

private theorem admitted_iff (f : CNF Nat) :
    admitted f = true ↔ (∀ r ∈ f, (r : Clause Nat).length ≤ 3) ∧ [] ∉ f := by
  simp [admitted,List.all_eq_true]

private def replaceRejected (f : CNF Nat) : CNF Nat :=
  if admitted f then f else twoOccurrences

private theorem replaceRejected_poly : ComputableInPolyTime replaceRejected encCNF encCNF := by
  have width := computableInPolyTime_all_length_le 3
  have noEmpty := bool_not.comp (contains (id' (encIn := encCNF)) (const ([] : Clause Nat)))
  exact (bool_and' width noEmpty).ite id' (const twoOccurrences)

private theorem replaceRejected_admitted (f : CNF Nat) : admitted (replaceRejected f) = true := by
  by_cases check : admitted f = true
  · simp [replaceRejected,check]
  · simpa [replaceRejected,check] using (show admitted twoOccurrences = true by decide)

private theorem replaceRejected_exact (f : CNF Nat) : replaceRejected f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  by_cases check : admitted f = true
  · simp [replaceRejected,check]
  · rw [replaceRejected,ite_eq_right check]
    have rejected : ¬ f ∈ ThreeSAT := by
      intro yes
      obtain ⟨a,model⟩ := yes.2
      have noEmpty : [] ∉ f := by
        intro h
        have impossible := (CNF.eval_eq_true_iff ..).mp model [] h
        simp at impossible
      exact check ((admitted_iff f).mpr ⟨yes.1,noEmpty⟩)
    have bad : ¬ twoOccurrences ∈ ThreeSAT := by
      intro yes
      obtain ⟨a,model⟩ := yes.2
      cases bit : a 0 <;> simp [twoOccurrences,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit] at model
    exact iff_of_false bad rejected

def RecoveredSAT : Set (CNF Nat) :=
  {g | (∃ f : CNF Nat, ((∀ r ∈ f, (r : Clause Nat).length ≤ 3) ∧ [] ∉ f) ∧
    g = PrivateWireContraction.Image.projectedHard f) ∧ g.Satisfiable}

attribute [local irreducible] ComputableInPolyTime PrivateWireContraction.Image.projectedHard in
theorem recovered_image_hard : NPHard encCNF RecoveredSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨PrivateWireContraction.Image.projectedHard ∘ replaceRejected,
    PrivateWireContraction.Image.projectedHard_poly.comp replaceRejected_poly,fun f => ?_⟩
  let y := PrivateWireContraction.Image.projectedHard (replaceRejected f)
  have witness : ∃ x : CNF Nat, ((∀ r ∈ x, (r : Clause Nat).length ≤ 3) ∧ [] ∉ x) ∧
      y = PrivateWireContraction.Image.projectedHard x :=
    ⟨_,(admitted_iff _).mp (replaceRejected_admitted f),rfl⟩
  change f ∈ ThreeSAT ↔ (∃ x : CNF Nat, ((∀ r ∈ x, (r : Clause Nat).length ≤ 3) ∧ [] ∉ x) ∧
    y = PrivateWireContraction.Image.projectedHard x) ∧ y.Satisfiable
  rw [and_iff_right witness]
  exact ((PrivateWireContraction.Image.projectedHard_exact _).trans (replaceRejected_exact f)).symm

#print axioms preSpread_count_ne_two
#print axioms actual_recovery
#print axioms actual_exact_row_count
#print axioms two_occurrences_ambiguous
#print axioms three_occurrences_restore
#print axioms recovered_image_hard

end CanonicalResidual.PrivateWireContraction.Recovery
