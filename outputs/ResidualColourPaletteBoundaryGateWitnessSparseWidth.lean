import ResidualColourPaletteBoundaryGateWitnessSparseEntry
import ResidualChoiceWidthTwoGraph

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse

open Cslib.Logic.PL
open Support (Scope)
open WitnessSplit (Covered)
open CanonicalResidual.ProjectionWidth.ChoicePair

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

def ids (number : Row → Nat) (g : Graph) : Finset Nat := (g.1.map number).toFinset

def relation (number : Row → Nat) (ls : Links) : WidthGraph.Rel :=
  fun i j => ∃ r t : Row,number r = i ∧ number t = j ∧ adjacent (ls,(r,t)) = true

abbrev HasWidthTwo (number : Row → Nat) (g : Graph) : Prop :=
  WidthGraph.WidthTwo (ids number g) (relation number g.2)

private theorem reverse_adjacent (ls : Links) (r t : Row) :
    adjacent (ls,(r,t)) = true ↔ adjacent (ls,(t,r)) = true := by
  simp only [adjacent_exact,or_comm]

private theorem relation_symmetric (number : Row → Nat) (ls : Links) :
    Std.Symm (relation number ls) := by
  constructor
  rintro i j ⟨r,t,ri,tj,hit⟩
  exact ⟨t,r,tj,ri,(reverse_adjacent ls r t).mp hit⟩

private theorem mem_ids {number : Row → Nat} {g : Graph} {i : Nat} :
    i ∈ ids number g ↔ ∃ r ∈ g.1, number r = i := by
  simp only [ids,List.mem_toFinset,List.mem_map]

theorem near_count {number : Row → Nat} (one : Function.Injective number) {g : Graph}
    (unique : g.1.Nodup) (r : Row) :
    (WidthGraph.near (ids number g) (relation number g.2) (number r)).card = (neighbors (g,r)).length := by
  have same : ((neighbors (g,r)).map number).toFinset =
      WidthGraph.near (ids number g) (relation number g.2) (number r) := by
    ext i
    simp only [List.mem_toFinset,List.mem_map,WidthGraph.mem_near,mem_ids,neighbors,List.mem_filter,
      Bool.and_eq_true,bne_iff_ne]
    constructor
    · rintro ⟨t,⟨ht,away,edge⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,fun same => away (one same),r,t,rfl,rfl,edge⟩
    · rintro ⟨⟨t,ht,rfl⟩,different,a,b,ar,bt,edge⟩
      have aeq := one ar
      have beq := one bt
      subst a
      subst b
      exact ⟨t,⟨ht,fun eq => different (congrArg number eq),edge⟩,rfl⟩
  have separated : ((neighbors (g,r)).map number).Nodup :=
    (List.filter_sublist.nodup unique).map one
  rw [← same,List.toFinset_card_of_nodup separated,List.length_map]

private theorem fill_ids {number : Row → Nat} (one : Function.Injective number) (full : Links) (g : Graph) (r : Row) :
    ids number (fill ((full,g),r)) = (ids number g).erase (number r) := by
  ext i
  simp only [mem_ids,fill,remaining,List.mem_filter,bne_iff_ne,Finset.mem_erase]
  constructor
  · rintro ⟨t,⟨ht,away⟩,rfl⟩
    exact ⟨fun exactEq => away (one exactEq),t,ht,rfl⟩
  · rintro ⟨away,t,ht,rfl⟩
    exact ⟨t,⟨ht,fun exactEq => away (congrArg number exactEq)⟩,rfl⟩

private theorem fill_source {full : Links} {g : Graph} {r a b : Row}
    (found : adjacent ((fill ((full,g),r)).2,(a,b)) = true) :
    adjacent (g.2,(a,b)) = true ∨
      (adjacent (g.2,(r,a)) = true ∧ adjacent (g.2,(r,b)) = true) := by
  have fromPair (u v : Row) (stored : (u,v) ∈ (fill ((full,g),r)).2) :
      adjacent (g.2,(u,v)) = true ∨
      (adjacent (g.2,(r,u)) = true ∧ adjacent (g.2,(r,v)) = true) := by
    have kept : keep ((g,r),(u,v)) = true := (List.mem_filter.mp stored).2
    simp only [keep,Bool.and_eq_true,Bool.or_eq_true] at kept
    tauto
  rcases adjacent_exact.mp found with forward | back
  · exact fromPair a b forward
  · exact (fromPair b a back).elim
      (fun edge => Or.inl ((reverse_adjacent _ _ _).mp edge))
      (fun arms => Or.inr ⟨arms.2,arms.1⟩)

theorem fill_width {number : Row → Nat} (one : Function.Injective number) {g : Graph}
    (unique : g.1.Nodup) (width : HasWidthTwo number g) (full : Links) {r : Row}
    (used : r ∈ g.1) (small : (neighbors (g,r)).length ≤ 2) : HasWidthTwo number (fill ((full,g),r)) := by
  have cap := (near_count one unique r).trans_le small
  have present : number r ∈ ids number g := mem_ids.mpr ⟨r,used,rfl⟩
  have after := WidthGraph.width_fill_of_low width (relation_symmetric number g.2) present cap
  apply WidthGraph.under_subgraph after
  · rw [fill_ids one]
  · rintro i _ j _ _ ⟨a,b,ai,bj,found⟩
    rcases fill_source found with old | ⟨left,right⟩
    · exact Or.inl ⟨a,b,ai,bj,old⟩
    · exact Or.inr ⟨⟨a,r,ai,rfl,(reverse_adjacent _ _ _).mp left⟩,⟨r,b,rfl,bj,right⟩⟩

theorem sweep_exhausts_width {number : Row → Nat} (one : Function.Injective number) {g : Graph}
    (unique : g.1.Nodup) (width : HasWidthTwo number g) : (sweep g).1 = [] := by
  let tick (v : Graph) := advance (links g.1,v)
  have reduces (n : Nat) (v : Graph) (fits : v.1.length ≤ n)
      (clean : v.1.Nodup) (shape : HasWidthTwo number v) : (tick^[n] v).1 = [] := by
    induction n generalizing v with
    | zero => exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    | succ n ih =>
      by_cases empty : v.1 = []
      · have steady : tick v = v := by simp [tick,advance,pick,empty]
        simpa only [Function.iterate_fixed steady] using empty
      · obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ empty
        have live : (ids number v).Nonempty := ⟨number t,mem_ids.mpr ⟨t,ht,rfl⟩⟩
        obtain ⟨i,iv,small⟩ := WidthGraph.exists_low shape live
        obtain ⟨r,hr,rfl⟩ := mem_ids.mp iv
        have can := decide_eq_true ((near_count one clean r).symm.trans_le small)
        cases h : pick v with
        | none => exact (List.find?_eq_none.mp h r hr can).elim
        | some p =>
          have hit : v.1.find? (fun r => decide ((neighbors (v,r)).length ≤ 2)) = some p := h
          have used := List.mem_of_find?_eq_some hit
          have degree := of_decide_eq_true (List.find?_some
            (p := fun r => decide ((neighbors (v,r)).length ≤ 2)) hit)
          have strict : (tick v).1.length < v.1.length := by
            simp only [tick,advance,h,Option.elim_some,fill,remaining]
            exact List.length_filter_lt_length_iff_exists.mpr ⟨p,used,by simp⟩
          have shape' : HasWidthTwo number (tick v) := by
            simpa only [tick,advance,h,Option.elim_some] using
              fill_width one clean shape (links g.1) used degree
          rw [Function.iterate_succ_apply]
          exact ih _ (by omega) ((advance_rows ..).nodup clean) shape'
  exact reduces _ _ le_rfl unique width

theorem solve_complete_width {s : Scope} (number : Row → Nat) (one : Function.Injective number)
    (width : HasWidthTwo number (graph (s,WitnessPath.close (s.2,WitnessPath.initial s)))) :
    ∃ b,solve s = some b ∧ (b = true ↔ Covered s.1 s.2) := by
  let es := WitnessPath.close (s.2,WitnessPath.initial s)
  have done : ∃ b,solve s = some b := by
    change ∃ b,(if WitnessPath.killed (s.2,es) then some false
      else if (sweep (graph (s,es))).1.isEmpty then some true else none) = some b
    by_cases dead : WitnessPath.killed (s.2,es) = true
    · exact ⟨false,by rw [ite_eq_left dead]⟩
    · have distinct : (graph (s,es)).1.Nodup := List.nodup_dedup ..
      have all := sweep_exhausts_width one distinct width
      have confirmed : (sweep (graph (s,es))).1.isEmpty = true := List.isEmpty_iff.mpr all
      exact ⟨true,by rw [ite_eq_right dead,ite_eq_left confirmed]⟩
  obtain ⟨b,hb⟩ := done
  exact ⟨b,hb,solve_exact hb⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse
