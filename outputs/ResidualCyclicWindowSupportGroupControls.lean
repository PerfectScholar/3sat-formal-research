import ResidualCyclicWindowSupportGroup
import ResidualCyclicWindowDegreeBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors

set_option maxRecDepth 26000
set_option maxHeartbeats 65000000

private def chordKey : Scope := (0,6,10)

private def pairedChords : Formula :=
  [[(0,false),(6,true),(10,false)],[(0,false),(6,false),(10,true)]]

private def allSigns : Formula :=
  states.map (fun s => [(0,s.1),(6,s.2.1),(10,s.2.2)])

private def neighbors : List Nat := [1,2,3,6,10,14,15,16]

private theorem chord_key_has_no_local_row {n : Nat} (wide : 14 ≤ n)
    {r : Clause Nat} (used : r ∈ circulant n) : onScope chordKey r = false := by
  apply Bool.eq_false_of_not_eq_true
  intro found
  obtain ⟨i,_,b,rfl⟩ := root_triple used
  have check := List.all_eq_true.mp found
  have first : i ∈ scopeNames chordKey :=
    List.contains_iff_mem.mp (check (i,b) List.mem_cons_self)
  have second : (i+1)%n ∈ scopeNames chordKey :=
    List.contains_iff_mem.mp (check ((i+1)%n,b) (by simp))
  have ix : i = 0 ∨ i = 6 ∨ i = 10 := by simpa [scopeNames,chordKey] using first
  have jx : (i+1)%n = 0 ∨ (i+1)%n = 6 ∨ (i+1)%n = 10 := by
    simpa [scopeNames,chordKey] using second
  rw [Nat.mod_eq_of_lt (by omega : i+1<n)] at jx
  omega

private theorem grouped_circulant_core {n : Nat} (wide : 14 ≤ n) {rows : Formula}
    (fit : ∀ r ∈ rows, onScope chordKey r = true) :
    (groupSplit (rows ++ circulant n) chordKey).2.2 = circulant n := by
  change ((rows ++ circulant n).filter (fun r => !(onScope chordKey r))) = circulant n
  have clear : rows.filter (fun r => !(onScope chordKey r)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨hr,yes⟩ := List.mem_filter.mp used
    simp [fit r hr] at yes
  have kept : (circulant n).filter (fun r => !(onScope chordKey r)) = circulant n :=
    List.filter_eq_self.mpr (fun r hr => by simp [chord_key_has_no_local_row wide hr])
  simp only [List.filter_append,clear,kept,List.nil_append]

theorem presented_unchanged (f : Formula) : Presentation (Function.Embedding.refl Nat) f f := by
  have perm (r : Clause Nat) : (r.relabel (Function.Embedding.refl Nat)).Perm r := by
    have unchanged : r.relabel (Function.Embedding.refl Nat) = r := by
      unfold Clause.relabel
      calc
        _ = r.map id := List.map_congr_left (fun l _ => by cases l; rfl)
        _ = r := by simp
    rw [unchanged]
  exact ⟨fun r hr => ⟨r,hr,perm r⟩,fun r hr => ⟨r,hr,perm r⟩⟩

theorem grouped_circulant_total {n : Nat} (wide : 14 ≤ n) {rows : Formula}
    (fit : ∀ r ∈ rows, onScope chordKey r = true) : ∃ b, groupProbe (rows ++ circulant n) = some b := by
  have active (v : Nat) (bound : v<n) : v ∈ (rows ++ circulant n : Formula).distinctVars := by
    have live : v ∈ (circulant n).distinctVars := by simpa [circulant,cofactor_vars] using bound
    obtain ⟨r,used,sign,label⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ used,sign,label⟩)
  have keyUsed : chordKey ∈ scopeKeys (rows ++ circulant n : Formula).distinctVars :=
    key_listed (active 0 (by omega)) (active 6 (by omega)) (active 10 (by omega))
  apply (groupProbe_scope _).mpr
  refine ⟨chordKey,keyUsed,?_⟩
  rw [grouped_circulant_core wide fit]
  exact cycleProbe_layout_total (layout_of_presentation wide (presented_unchanged _))

private theorem paired_fits : ∀ r ∈ pairedChords, onScope chordKey r = true := by
  intro r used
  simp only [pairedChords,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> decide

theorem shared_chord_six_assignments : (allowedScope chordKey pairedChords).length = 6 := by
  decide

def packedWitness : Formula := pairedChords ++ circulant 17

private theorem every_single_deletion_high_degree :
    (splits packedWitness).all (fun job => neighbors.all (adjacent job.2 0)) = true := by
  decide

theorem single_clause_cannot_recover_chords : extraProbe packedWitness = none := by
  cases result : extraProbe packedWitness with
  | none => rfl
  | some decision =>
    obtain ⟨i,hi,b,answer⟩ := (extraProbe_scope packedWitness).mp ⟨decision,result⟩
    have used : splitAt packedWitness i ∈ splits packedWitness :=
      List.mem_map_of_mem (List.mem_range.mpr hi)
    have adjacency := List.all_eq_true.mp every_single_deletion_high_degree _ used
    have blocked := cycleProbe_many_neighbors (xs := neighbors) (u := 0) (by decide) (by decide)
      (List.all_eq_true.mp adjacency)
    rw [blocked] at answer
    cases answer

theorem grouped_chord_strict_gain : groupProbe packedWitness = some true := by
  obtain ⟨b,found⟩ := grouped_circulant_total (n := 17) (by decide) paired_fits
  have sat : packedWitness.Satisfiable :=
    ⟨fun v => v%4 == 1 || v%4 == 2,by decide⟩
  rw [← (groupProbe_exact found).mpr sat]
  exact found

private theorem all_signs_fit : ∀ r ∈ allSigns, onScope chordKey r = true := by
  intro r used
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem grouped_all_signs_rejected {n : Nat} (wide : 14 ≤ n) :
    groupProbe (allSigns ++ circulant n) = some false := by
  obtain ⟨b,found⟩ := grouped_circulant_total wide all_signs_fit
  have unsat : ¬ CNF.Satisfiable (allSigns ++ circulant n) := by
    rintro ⟨a,model⟩
    let bits : State := (!a 0,!a 6,!a 10)
    let row : Clause Nat := [(0,bits.1),(6,bits.2.1),(10,bits.2.2)]
    have inHead : row ∈ allSigns := List.mem_map_of_mem (states_complete bits)
    have no : row.eval a = false := by
      cases h0 : a 0 <;> cases h6 : a 6 <;> cases h10 : a 10 <;>
        simp [row,bits,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h6,h10]
    have yes := (CNF.eval_eq_true_iff ..).mp model row (List.mem_append_left _ inHead)
    exact Bool.false_ne_true (no.symm.trans yes)
  have negative : b = false := Bool.eq_false_of_not_eq_true (fun yes => unsat ((groupProbe_exact found).mp yes))
  simpa only [negative] using found

#print axioms grouped_circulant_total
#print axioms shared_chord_six_assignments
#print axioms single_clause_cannot_recover_chords
#print axioms grouped_chord_strict_gain
#print axioms grouped_all_signs_rejected

end CanonicalResidual.SettledCutBarriers.CyclicWindow
