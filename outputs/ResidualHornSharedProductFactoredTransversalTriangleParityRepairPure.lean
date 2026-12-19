import ResidualHornSharedProductFactoredTransversalTriangleParityRepairPruning
import ResidualPureSweepNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching
  (demand demands needsZero demands_forward disjoint_choices_lift)

set_option maxRecDepth 17000
set_option maxHeartbeats 2300000

def positiveRepairRow (r : Clause Nat) : Clause Nat := r.map (fun l => (l.1,true))

def repairFrame (q : Query) : CNF Nat :=
  demands (reflectedBoard q) ++ (repairCore q).map positiveRepairRow

def closedRepairFrame (q : Query) : CNF Nat := PureSweep.prepare (repairFrame q)

private theorem positive_repair_rows_eval {f g : CNF Nat} (subset : g ⊆ f)
    (signs : repairSigns f = true) (a : Assignment) :
    (show CNF Nat from g.map positiveRepairRow).eval a = true ↔ g.eval (reflectAssignment f a) = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro good r hr
    obtain ⟨_,present,hit⟩ := (Clause.eval_eq_true_iff ..).mp (good _ (List.mem_map_of_mem hr))
    obtain ⟨l,source,rfl⟩ := List.mem_map.mp present
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,source,(repair_literal signs (subset hr) source a).mpr hit⟩
  · intro good r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp (good c hc)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(l.1,true),List.mem_map_of_mem hl,
      (repair_literal signs (subset hc) hl a).mp hit⟩

theorem repair_frame_exact {q : Query} (ready : repairReady q = true) :
    (repairFrame q).Satisfiable ↔ Satisfiable q := by
  have parts : (q.1.flatMap AffineEquation.vars).Nodup ∧ repairSigns q.2 = true := by
    simpa [repairReady] using ready
  have sub : repairCore q ⊆ q.2 := List.filter_sublist.subset
  have evalPositive := positive_repair_rows_eval sub parts.2
  have separated : ((reflectedBoard q).flatMap AffineEquation.vars).Nodup := by
    simpa [reflectedBoard,List.flatMap_map,reflectParityRow] using parts.1
  refine (Iff.trans ?_ (parity_repair_pruning_exact parts.1 parts.2) :
    (repairFrame q).Satisfiable ↔ Satisfiable q)
  simp only [CNF.Satisfiable,repairFrame,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨a,neg,pos⟩
    obtain ⟨b,fit,up⟩ := disjoint_choices_lift separated neg
    have keeps : (show CNF Nat from (repairCore q).map positiveRepairRow).eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
      obtain ⟨_,present,found⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp pos _ hr)
      obtain ⟨l,source,rfl⟩ := List.mem_map.mp present
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(l.1,true),List.mem_map_of_mem source,up _ found⟩
    exact ⟨_,(reflected_board_exact q b).mp fit,(evalPositive b).mp keeps⟩
  · rintro ⟨a,board,core⟩
    let b := reflectAssignment q.2 a
    have undo : reflectAssignment q.2 b = a := by
      funext v
      dsimp [b,reflectAssignment]
      cases a v <;> cases referenceBit q.2 v <;> rfl
    have affine : (reflectedBoard q).Holds b := (reflected_board_exact q b).mpr (undo.symm ▸ board)
    exact ⟨b,demands_forward affine,(evalPositive b).mpr (undo.symm ▸ core)⟩

theorem closed_repair_frame_exact {q : Query} (ready : repairReady q = true) :
    (closedRepairFrame q).Satisfiable ↔ Satisfiable q :=
  (PureSweep.prepare_sat _).trans (repair_frame_exact ready)

theorem closed_frame_maximal (q : Query) {g : CNF Nat} (sub : g ⊆ repairFrame q)
    (balanced : PureSweep.BothSigns g) : g ⊆ closedRepairFrame q := by
  have persist (n : Nat) : g ⊆ PureSweep.sweep^[n] (repairFrame q) := by
    induction n with
    | zero => exact sub
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      refine List.mem_filter.mpr ⟨ih hr,List.all_eq_true.mpr ?_⟩
      intro l hl
      obtain ⟨c,hc,opposite⟩ := balanced l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩) (!l.2)
      exact (PureSweep.occurs_iff _ _).mpr ⟨c,ih hc,opposite⟩
  exact persist _

theorem closed_frame_uses_both_banks (q : Query) {v : Nat} (live : v ∈ (closedRepairFrame q).vars) :
    (∃ e ∈ (reflectedBoard q).filter needsZero, demand e ∈ closedRepairFrame q ∧ v ∈ e.vars) ∧
    (∃ r ∈ repairCore q, positiveRepairRow r ∈ closedRepairFrame q ∧ ∃ l ∈ r, l.1 = v) := by
  have signs := PureSweep.prepare_both (repairFrame q) v live
  have form {r : Clause Nat} (h : r ∈ closedRepairFrame q) :
      r ∈ demands (reflectedBoard q) ∨ r ∈ (repairCore q).map positiveRepairRow :=
    List.mem_append.mp ((PureSweep.prepare_sublist _).subset h)
  constructor
  · obtain ⟨r,hr,use⟩ := signs false
    rcases form hr with negative | positive
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp negative
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp use
      have same : w = v := congrArg Prod.fst eq
      exact ⟨e,he,hr,same ▸ hw⟩
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp positive
      obtain ⟨l,_,eq⟩ := List.mem_map.mp use
      exact (Bool.false_ne_true (congrArg Prod.snd eq).symm).elim
  · obtain ⟨r,hr,use⟩ := signs true
    rcases form hr with negative | positive
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp negative
      obtain ⟨w,_,eq⟩ := List.mem_map.mp use
      exact (Bool.false_ne_true (congrArg Prod.snd eq)).elim
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp positive
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp use
      exact ⟨c,hc,hr,l,hl,congrArg Prod.fst eq⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
