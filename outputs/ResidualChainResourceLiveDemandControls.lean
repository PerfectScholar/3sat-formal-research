import ResidualChainResourceLiveDemandNative
import ResidualChainResourceBinaryDemandControls
import ResidualChainResourceMatchingOrder

namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Controls

open Cslib.Logic.PL Cslib.Complexity
open BinaryDemand (discharge discharge_exact query)
open Hardness (ticket)

set_option maxHeartbeats 450000
set_option maxRecDepth 7000

attribute [local irreducible] TwoSAT.solve BinaryDemand.discharge attempt

private abbrev base := BinaryDemand.Controls.raw false
private abbrev target := BinaryDemand.Controls.target

def moved : CNF Nat :=
  let root : Clause Nat := [(Hardness.flag 4 0,true)]
  root :: base.erase root

private def residual : Demands :=
  let f := BinaryDemand.Controls.source false
  (f.take 4 ++ f.drop 5).map fun r => (r.map ticket).reverse

private def movedRows : Demands := target :: residual

theorem moved_demands : demands moved = movedRows := by decide +kernel

theorem moved_table : collisionTable moved = collisionTable base := by decide +kernel

private theorem moved_ready : checked moved = true := by decide +kernel

private def evidence (i x : Nat) : Bool :=
  let positives : Demands := [[],[ticket (2,true),ticket (3,false),ticket (0,false)],
    [ticket (2,true),ticket (3,true),ticket (0,false)],[ticket (1,true),ticket (0,false)],
    [ticket (0,true),ticket (3,false),ticket (5,true),ticket (6,true)],[ticket (1,true),ticket (2,true)]]
  (positives.getD i []).contains x

private theorem no_discharge {f : CNF Nat} {rows : Demands} {r : List Nat} {a : Nat → Bool}
    (yes : (query (collisionTable f) rows r).eval a = true) : discharge (collisionTable f) rows r = false := by
  have model := (TwoSAT.solve_eq_true_iff _).mpr ⟨BinaryDemand.width_query (BinaryDemand.table_width f),⟨a,yes⟩⟩
  simp [BinaryDemand.discharge,model]

private theorem full_context_replay : (movedRows.zipIdx.drop 1).all (fun z =>
    (query (collisionTable moved) (witnesses movedRows.zipIdx z) z.1).eval (evidence z.2)) = true := by
  rw [moved_table]
  decide +kernel

private theorem prefix_replay : movedRows.zipIdx.all (fun z =>
    (query (collisionTable moved) (movedRows.take z.2) z.1).eval (evidence z.2)) = true := by
  rw [moved_table]
  decide +kernel

private theorem prior_retains : BinaryDemand.trimmed moved = movedRows := by
  unfold BinaryDemand.trimmed BinaryDemand.trim
  rw [moved_demands]
  have all : ∀ z ∈ movedRows.zipIdx, BinaryDemand.keep (collisionTable moved) movedRows z = true := by
    intro z hz
    have no := no_discharge (List.all_eq_true.mp prefix_replay z hz)
    simp [BinaryDemand.keep,no]
  rw [List.filter_eq_self.mpr all,List.zipIdx_map_fst]

private theorem moved_attempt_declines : attempt moved movedRows = none := by
  have ha : (0,ticket (0,true),true) ∈ offerPool movedRows := by decide +kernel
  have hb : (5,ticket (0,false),true) ∈ offerPool movedRows := by decide +kernel
  have hc : (1,ticket (0,true),true) ∈ offerPool movedRows := by decide +kernel
  have ab : clash (collisionTable moved) (ticket (0,true)) (ticket (0,false)) = true := by decide +kernel
  have bc : clash (collisionTable moved) (ticket (0,false)) (ticket (0,true)) = true := by decide +kernel
  have ac : clash (collisionTable moved) (ticket (0,true)) (ticket (0,true)) = false := by decide +kernel
  exact inconsistent_classes_decline ha hb hc (by decide) (by decide) (by decide) ab bc ac

theorem prefix_misses_moved : BinaryDemand.trimmed moved = demands moved ∧ BinaryDemand.inspect moved = none := by
  refine ⟨prior_retains.trans moved_demands.symm,?_⟩
  rw [BinaryDemand.inspect,prior_retains,moved_attempt_declines]
  rfl

private theorem first_cuts : discharge (collisionTable moved) (witnesses movedRows.zipIdx (target,0)) target = true := by
  rw [moved_table]
  have allLater : witnesses movedRows.zipIdx (target,0) =
      BinaryDemand.Controls.earlier false ++ [[ticket (7,true),ticket (6,true),ticket (0,false)]] := by
    simp only [BinaryDemand.Controls.earlier,BinaryDemand.Controls.raw,Hardness.demands_encode]
    decide +kernel
  rw [allLater]
  exact discharge_mono (fun r hr => List.mem_append_left _ hr) BinaryDemand.Controls.target_discharge

private theorem run_stays (table : CNF Nat) (rows queue : Entries)
    (cannot : ∀ z ∈ queue, discharge table (witnesses rows z) z.1 = false) : run table queue rows = rows := by
  induction queue with
  | nil => rfl
  | cons z tail ih =>
    have one : cut table rows z = rows := by simp [cut,cannot z (List.mem_cons_self ..)]
    change run table tail (cut table rows z) = rows
    rw [one]
    exact ih (fun r hr => cannot r (List.mem_cons_of_mem _ hr))

theorem live_retains_residual : trimmed moved = residual := by
  unfold trimmed trim final
  rw [moved_demands]
  let tail := movedRows.zipIdx.drop 1
  have order : movedRows.zipIdx = (target,0) :: tail := by rfl
  have first : cut (collisionTable moved) movedRows.zipIdx (target,0) = tail := by
    rw [cut]
    simp only [first_cuts]
    rfl
  have othersFail : ∀ z ∈ tail, discharge (collisionTable moved) (witnesses tail z) z.1 = false := by
    intro z hz
    have larger := no_discharge (List.all_eq_true.mp full_context_replay z hz)
    apply Bool.eq_false_of_not_eq_true
    intro deletes
    have sub : witnesses tail z ⊆ witnesses movedRows.zipIdx z :=
      witnesses_mono (List.drop_sublist (i := 1) (l := movedRows.zipIdx)).subset z
    exact Bool.false_ne_true (larger.symm.trans (discharge_mono sub deletes))
  have rest : run (collisionTable moved) movedRows.zipIdx movedRows.zipIdx = tail := by
    conv_lhs => arg 2; rw [order]
    change run (collisionTable moved) tail (cut (collisionTable moved) movedRows.zipIdx (target,0)) = tail
    rw [first]
    exact run_stays _ _ _ othersFail
  rw [rest]
  rfl

private theorem old_payload : BinaryDemand.trimmed base = residual := by
  rw [BinaryDemand.Controls.trim_replay]
  simp only [BinaryDemand.Controls.raw,Hardness.demands_encode,residual]
  rfl

private theorem old_match : attempt base (BinaryDemand.trimmed base) = some true := by
  have yes := BinaryDemand.Controls.binary_pool_recovers.2.2
  cases found : attempt base (BinaryDemand.trimmed base) with
  | none => simp [BinaryDemand.inspect,found] at yes
  | some b =>
    cases b
    · simp [BinaryDemand.inspect,found,DemandTrim.accept] at yes
    · rfl

theorem live_decides_moved : inspect moved = some true := by
  have tableOnce : attempt moved (trimmed moved) = attempt base (BinaryDemand.trimmed base) := by
    rw [live_retains_residual,old_payload,attempt,attempt,moved_table]
  simp [inspect,tableOnce,old_match,DemandTrim.accept,moved_ready]

private def collisionSource : CNF Nat := [[(9,false),(10,false)]]
private def duplicateRows : Demands := [[10],[9],[9]]

private theorem duplicate_table : collisionTable collisionSource = collisionSource := by decide +kernel

private theorem duplicate_can_drop : discharge collisionSource [[10],[9]] [9] = true := by
  rw [← duplicate_table]
  apply (discharge_exact collisionSource _ _).mpr
  intro a _ all
  exact all [9] (by simp) (by decide +kernel)

private theorem left_survives : discharge collisionSource [[9],[9]] [10] = false := by
  have model : (query (collisionTable collisionSource) [[9],[9]] [10]).eval (fun x => x == 9) = true := by
    decide +kernel
  simpa only [duplicate_table] using no_discharge model

private theorem right_survives : discharge collisionSource [[10]] [9] = false := by
  have model : (query (collisionTable collisionSource) [[10]] [9]).eval (fun x => x == 10) = true := by
    decide +kernel
  simpa only [duplicate_table] using no_discharge model

def snapshot (table : CNF Nat) (rows : Demands) : Demands :=
  (rows.zipIdx.filter fun z => !discharge table (witnesses rows.zipIdx z) z.1).map Prod.fst

theorem simultaneous_loses_constraint : snapshot collisionSource duplicateRows = [[10]] ∧
    trim collisionSource duplicateRows = [[10],[9]] := by
  simp [snapshot,trim,final,run,duplicateRows,cut,witnesses,others,left_survives,duplicate_can_drop,right_survives]

theorem snapshot_can_change_answer : (project collisionSource (snapshot collisionSource duplicateRows)).Satisfiable ∧
    ¬ (project collisionSource duplicateRows).Satisfiable := by
  rw [simultaneous_loses_constraint.1]
  constructor
  · exact ⟨fun x => x == 10,by decide +kernel⟩
  · rintro ⟨a,yes⟩
    rw [project,CNF.eval_append,Bool.and_eq_true,duplicate_table,positiveRows_eval] at yes
    obtain ⟨x,hx,onX⟩ := yes.2 [9] (by simp [duplicateRows])
    obtain ⟨y,hy,onY⟩ := yes.2 [10] (by simp [duplicateRows])
    have xIs : x = 9 := by simpa using hx
    have yIs : y = 10 := by simpa using hy
    subst x
    subst y
    simpa [collisionSource,CNF.eval_cons,Clause.eval_cons,Literal.eval,onX,onY] using yes.1

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Controls
