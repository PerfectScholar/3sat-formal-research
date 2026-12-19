import ResidualCNFParityEliminationMatchingDeficitNative
import ResidualSignedChoiceHallOccurrenceBarrier
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel

/-! The cyclic copy clauses reserve one distinct row per copy. When source names
have at least two occurrences there are no singleton self-link clauses. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
  (Copy cycles copy_offered cycle_single_true)

set_option maxHeartbeats 2400000
set_option maxRecDepth 12200

def RepeatedNames (f : CNF Nat) : Prop := ∀ v ∈ f.vars, 2 ≤ f.vars.count v

def DistinctClauseNames (f : CNF Nat) : Prop := ∀ r ∈ f,(r.map Prod.fst).Nodup

def BothSigns (f : CNF Nat) : Prop :=
  ∀ v ∈ f.vars, ∀ b : Bool, ∃ i : Fin f.length,(v,b) ∈ f[i.val]

def HasRowReservation (f : CNF Nat) : Prop :=
  ∃ chooseRow : {v : Nat // v ∈ f.vars.toFinset} → Fin f.length,
    Function.Injective chooseRow ∧ ∀ v, (v.val,false) ∈ f[(chooseRow v).val]

theorem numbered_split {f : CNF Nat} (width : WidthThree f) :
    toThreeSATThree f = f.toThreeOccurrence.relabel ThreeSATThree.numberCopy := by
  have check : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr))
  simp [toThreeSATThree,check]

private theorem path_distinct {V : Type} {first current : V} {rest : List V}
    (different : current ≠ first) (clean : (current :: rest).Nodup) (away : first ∉ rest) :
    ∀ c ∈ CNF.implicationPath first current rest, (c.map Prod.fst).Nodup := by
  induction rest generalizing current with
  | nil =>
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    simpa using different
  | cons next tail ih =>
    intro c hc
    have dis := List.nodup_cons.mp clean
    have nextAway : next ≠ first := fun eq => away (eq ▸ List.mem_cons_self)
    rcases List.mem_cons.mp hc with rfl | later
    · have sep : current ≠ next := fun eq => dis.1 (eq.symm ▸ List.mem_cons_self)
      simpa using sep
    · exact ih nextAway dis.2 (fun t => away (List.mem_cons_of_mem _ t)) c later

private theorem cycle_distinct {V : Type} {xs : List V} (two : 2 ≤ xs.length) (clean : xs.Nodup) :
    ∀ c ∈ CNF.implicationCycle xs, (c.map Prod.fst).Nodup := by
  cases xs with
  | nil => simp at two
  | cons first rest =>
    cases rest with
    | nil => simp at two
    | cons next tail =>
      have dis := List.nodup_cons.mp clean
      have apart : first ≠ next := fun eq => dis.1 (eq.symm ▸ List.mem_cons_self)
      intro c hc
      rcases List.mem_cons.mp hc with rfl | other
      · simpa using apart
      · exact path_distinct (Ne.symm apart) dis.2
          (fun t => dis.1 (List.mem_cons_of_mem _ t)) c other

theorem split_distinct_clause_names {f : CNF Nat} (width : WidthThree f) (repeated : RepeatedNames f) :
    DistinctClauseNames (toThreeSATThree f) := by
  rw [numbered_split width]
  intro r used
  obtain ⟨old,oldUse,rfl⟩ := List.mem_map.mp used
  have sourceClean : (old.map Prod.fst).Nodup := by
    rcases List.mem_append.mp oldUse with original | link
    · have nd := CNF.nodup_vars_occurrenceClauses f
      rw [CNF.vars,List.map_flatten] at nd
      exact (List.nodup_flatten.mp nd).1 _ (List.mem_map_of_mem original)
    · obtain ⟨v,here,cycle⟩ := List.mem_flatMap.mp link
      have two : 2 ≤ (f.occurrenceCopies v).length :=
        (CNF.length_occurrenceCopies f v).symm ▸ repeated v (CNF.mem_distinctVars.mp here)
      have clean : (f.occurrenceCopies v).Nodup := (CNF.nodup_vars_occurrenceClauses f).filter _
      exact cycle_distinct two clean _ cycle
  simpa only [Clause.relabel,List.map_map,Function.comp_def,Prod.map] using
    sourceClean.map ThreeSATThree.numberCopy_injective

theorem split_both_signs {f : CNF Nat} (width : WidthThree f) :
    BothSigns (toThreeSATThree f) := by
  rw [numbered_split width]
  intro v hv b
  rw [CNF.vars_relabel] at hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨r,cycle,has⟩ := copy_offered f (CNF.mem_distinctVars.mpr hx) b
  have inSplit : r ∈ f.toThreeOccurrence := List.mem_append_right _ cycle
  have atR : r.relabel ThreeSATThree.numberCopy ∈ f.toThreeOccurrence.relabel ThreeSATThree.numberCopy :=
    List.mem_map_of_mem inSplit
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp atR
  refine ⟨⟨i,hi⟩,read.symm ▸ ?_⟩
  exact List.mem_map_of_mem has

theorem split_row_reservation {f : CNF Nat} (width : WidthThree f) :
    HasRowReservation (toThreeSATThree f) := by
  classical
  rw [numbered_split width]
  let g := f.toThreeOccurrence
  let h := g.relabel ThreeSATThree.numberCopy
  have prev (v : {v : Nat // v ∈ h.vars.toFinset}) : ∃ x ∈ g.vars, ThreeSATThree.numberCopy x = v.val := by
    have seen := List.mem_toFinset.mp v.property
    have read : v.val ∈ g.vars.map ThreeSATThree.numberCopy := by
      simpa only [h,CNF.vars_relabel] using seen
    exact List.mem_map.mp read
  let read (v : {v : Nat // v ∈ h.vars.toFinset}) := (prev v).choose
  have key (v : {v : Nat // v ∈ h.vars.toFinset}) : (read v) ∈ g.vars ∧ ThreeSATThree.numberCopy (read v) = v.val :=
    (prev v).choose_spec
  have reserve (v : {v : Nat // v ∈ h.vars.toFinset}) :
      ∃ i : Fin g.length, g[i.val] ∈ cycles f ∧ (read v,false) ∈ g[i.val] := by
    obtain ⟨r,used,lit⟩ := copy_offered f (CNF.mem_distinctVars.mpr (key v).1) false
    have inG : r ∈ g := List.mem_append_right _ used
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp inG
    exact ⟨⟨i,hi⟩,eq.symm ▸ used,eq.symm ▸ lit⟩
  let pick (v : {v : Nat // v ∈ h.vars.toFinset}) :
      Fin h.length := Fin.cast (by simp [h,CNF.relabel]) (reserve v).choose
  refine ⟨pick,?_,?_⟩
  · intro u v equal
    have positions := congrArg (fun i : Fin h.length => i.val) equal
    have same : (reserve u).choose = (reserve v).choose := Fin.ext positions
    have other := (reserve v).choose_spec.2
    rw [←same] at other
    have copies := cycle_single_true (a := fun _ => false) (reserve u).choose_spec.1 (reserve u).choose_spec.2 other
    exact Subtype.ext ((key u).2.symm.trans ((congrArg ThreeSATThree.numberCopy copies).trans (key v).2))
  · intro v
    have lookup : h[(pick v).val] = (g[(reserve v).choose.val]).relabel ThreeSATThree.numberCopy := by
      simp only [h,CNF.relabel,List.getElem_map]
      rfl
    rw [lookup]
    have lit := List.mem_map_of_mem (f := Prod.map ThreeSATThree.numberCopy (id : Bool → Bool))
      (reserve v).choose_spec.2
    have equal : Prod.map ThreeSATThree.numberCopy (id : Bool → Bool) (read v,false) = (v.val,false) :=
      Prod.ext (key v).2 rfl
    rw [equal] at lit
    exact lit

theorem split_numVars {f : CNF Nat} (width : WidthThree f) : (toThreeSATThree f).numVars = f.vars.length := by
  rw [numbered_split width,CNF.numVars_relabel ThreeSATThree.numberCopy_injective,CNF.numVars_toThreeOccurrence]

def repeatRows (f : CNF Nat) : CNF Nat := f ++ f

theorem repeatRows_width {f : CNF Nat} (width : WidthThree f) : WidthThree (repeatRows f) := by
  intro r used
  exact width r (List.mem_append.mp used |>.elim id id)

theorem repeatRows_repeated (f : CNF Nat) : RepeatedNames (repeatRows f) := by
  intro v used
  rw [repeatRows,CNF.vars_append,List.mem_append] at used
  have pos := List.count_pos_iff.mpr (used.elim id id)
  simp only [repeatRows,CNF.vars_append,List.count_append]
  omega

theorem repeatRows_threeSAT (f : CNF Nat) : repeatRows f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change (WidthThree (repeatRows f) ∧ (repeatRows f).Satisfiable) ↔ WidthThree f ∧ f.Satisfiable
  have equal (a : Nat → Bool) : (repeatRows f).eval a = f.eval a := by simp [repeatRows,CNF.eval_append]
  exact ⟨fun ⟨width,⟨a,h⟩⟩ => ⟨fun r hr => width r (List.mem_append_left _ hr),⟨a,(equal a).symm ▸ h⟩⟩,
    fun ⟨width,⟨a,h⟩⟩ => ⟨repeatRows_width width,⟨a,equal a ▸ h⟩⟩⟩

theorem repeatRows_poly : ComputableInPolyTime repeatRows encCNF encCNF :=
  listAppend' id' id'

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
