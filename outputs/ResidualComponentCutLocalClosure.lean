import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsWidthLower
import ResidualScopeGuardResolutionChains
import ResidualBoundedPivot

/-! Narrow learning and bounded existential projection admit the same row proofs. -/
namespace CanonicalResidual.ComponentCutLocalClosure

open Cslib.Logic.PL
open SemanticSupport
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width
open ProjectionWidth.NarrowAffine (narrow narrow_mem pairRows_mem resolve_sound)

abbrev Stage := Bool × CNF Nat

def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ RowBound f 3 := by
  simp [widthCheck,List.all_eq_true]

def learned (f : CNF Nat) : CNF Nat := (GuardResolutionChains.strengthen f).dedup

def start (f : CNF Nat) : Stage :=
  if widthCheck f then (false,f.dedup) else (true,f)

def step (s : Stage) : Stage :=
  if s.1 then s else
    let g := learned s.2
    match BoundedPivot.pick g with
    | none => (true,g)
    | some v => (false,(BoundedPivot.output (g,v)).dedup)

def prepareState (f : CNF Nat) : Stage := step^[f.distinctVars.length+1] (start f)

def prepare (f : CNF Nat) : CNF Nat := (prepareState f).2

theorem step_stopped {s : Stage} (done : s.1 = true) : step s = s := by simp [step,done]

theorem step_none {s : Stage} (active : s.1 = false)
    (miss : BoundedPivot.pick (learned s.2) = none) : step s = (true,learned s.2) := by
  simp [step,active,miss]

theorem step_some {s : Stage} {v : Nat} (active : s.1 = false)
    (found : BoundedPivot.pick (learned s.2) = some v) :
    step s = (false,(BoundedPivot.output (learned s.2,v)).dedup) := by
  simp [step,active,found]

private theorem learn_round {input : Fact Nat → Prop} {w : Nat} (three : 3 ≤ w)
    {p : GuardResolutionChains.Query} {old : CNF Nat}
    (source : RowsFrom input w p.1) (prior : RowsFrom input w old) :
    RowsFrom input w (GuardResolutionChains.step p old) := by
  have current : RowsFrom input w (p.1 ++ old) := fun r hr =>
    (List.mem_append.mp hr).elim (source r) (prior r)
  intro r used
  have seen := List.contains_iff_mem.mp (List.mem_filter.mp used).2
  rcases List.mem_append.mp seen with keep | generated
  · exact prior r keep
  · obtain ⟨c,hc,d,hd,got⟩ := narrow_mem.mp generated
    obtain ⟨width,l,_,_,rfl⟩ := pairRows_mem.mp got
    exact infer_two ((clause_width _).trans (width.trans three)) (current c hc) (current d hd)
      (fun _ left right => resolve_sound l left right)

theorem learned_rows {input : Fact Nat → Prop} {w : Nat} (three : 3 ≤ w)
    {f : CNF Nat} (rows : RowsFrom input w f) : RowsFrom input w (learned f) := by
  let p := GuardResolutionChains.prepare f
  have learns (i : Nat) : RowsFrom input w (GuardResolutionChains.atRound p i) := by
    induction i with
    | zero => simp [GuardResolutionChains.atRound,RowsFrom]
    | succ i ih =>
      change RowsFrom input w ((GuardResolutionChains.step p)^[i+1] [])
      rw [Function.iterate_succ_apply']
      exact learn_round three rows ih
  have closed : RowsFrom input w (GuardResolutionChains.close p) := by
    simpa only [GuardResolutionChains.close,GuardResolutionChains.settle_eq,GuardResolutionChains.atRound]
      using learns p.2.length
  intro r used
  have prior := List.mem_dedup.mp (show r ∈ (GuardResolutionChains.strengthen f).dedup from used)
  rcases List.mem_append.mp prior with old | new
  · exact rows r old
  · exact closed r (List.mem_filter.mp new).1

theorem project_rows {input : Fact Nat → Prop} {w : Nat}
    {p : BoundedPivot.Input} (summary : RowBound (BoundedPivot.summary p) w)
    (rows : RowsFrom input w p.1) : RowsFrom input w (BoundedPivot.output p) := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact rows r (List.mem_filter.mp old).1
  · have width := summary r new
    obtain ⟨raw,listed,rfl⟩ := List.mem_map.mp new
    obtain ⟨l,lo,tail⟩ := List.mem_flatMap.mp listed
    obtain ⟨h,hi,rfl⟩ := List.mem_map.mp tail
    obtain ⟨c,hc,_,left⟩ := restrict_source lo
    obtain ⟨d,hd,_,right⟩ := restrict_source hi
    apply infer_two ((clause_width _).trans width)
      (rows c (List.mem_filter.mp hc).1) (rows d (List.mem_filter.mp hd).1)
    intro a first second
    apply (Clause.eval_eq_true_iff ..).mpr
    cases phase : a p.2
    · obtain ⟨lit,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp (left a phase first)
      exact ⟨lit,List.mem_dedup.mpr (List.mem_append_left _ used),bit⟩
    · obtain ⟨lit,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp (right a phase second)
      exact ⟨lit,List.mem_dedup.mpr (List.mem_append_right _ used),bit⟩

theorem pivot_rows {input : Fact Nat → Prop} {w : Nat} (three : 3 ≤ w)
    {p : BoundedPivot.Input} (eligible : BoundedPivot.admissible p = true)
    (rows : RowsFrom input w p.1) : RowsFrom input w (BoundedPivot.output p) :=
  project_rows (fun r used => ((BoundedPivot.admissible_parts eligible).2 r used).trans three) rows

theorem step_rows {input : Fact Nat → Prop} {w : Nat} (three : 3 ≤ w)
    {s : Stage} (rows : RowsFrom input w s.2) : RowsFrom input w (step s).2 := by
  cases done : s.1 with
  | true => rwa [step_stopped done]
  | false =>
    have all := learned_rows three rows
    cases h : BoundedPivot.pick (learned s.2) with
    | none => rwa [step_none done h]
    | some v =>
      have projected := pivot_rows three (BoundedPivot.picked_admissible h) all
      rw [step_some done h]
      intro r used
      exact projected r (List.mem_dedup.mp used)

theorem prepare_rows {f : CNF Nat} {w : Nat} (three : 3 ≤ w) (width : RowBound f 3) :
    RowsFrom (ClauseInputs f) w (prepare f) := by
  have trace (i : Nat) : RowsFrom (ClauseInputs f) w ((step^[i]) (start f)).2 := by
    induction i with
    | zero =>
      have rows := row_input (fun r used => (width r used).trans three)
      rw [Function.iterate_zero_apply,start,ite_eq_left ((widthCheck_iff f).mpr width)]
      exact fun r used => rows r (List.mem_dedup.mp used)
    | succ i ih => rw [Function.iterate_succ_apply']; exact step_rows three ih
  exact trace _

theorem learned_width {f : CNF Nat} (width : RowBound f 3) : RowBound (learned f) 3 := by
  intro r used
  have inRows := List.mem_dedup.mp (show r ∈ (GuardResolutionChains.strengthen f).dedup from used)
  rcases List.mem_append.mp inRows with old | new
  · exact width r old
  · exact (of_decide_eq_true (List.mem_filter.mp new).2 : r.length ≤ 2).trans (by decide)

private theorem dedup_sat (f : CNF Nat) : CNF.Satisfiable f.dedup ↔ f.Satisfiable := by
  apply exists_congr
  intro a
  simp [CNF.eval_eq_true_iff]

theorem learned_sat (f : CNF Nat) : (learned f).Satisfiable ↔ f.Satisfiable := by
  exact (dedup_sat (GuardResolutionChains.strengthen f)).trans
    (exists_congr (fun a => by rw [GuardResolutionChains.strengthen_eval]))

theorem step_sat (s : Stage) : (step s).2.Satisfiable ↔ s.2.Satisfiable := by
  cases done : s.1 with
  | true => rw [step_stopped done]
  | false =>
    cases h : BoundedPivot.pick (learned s.2) with
    | none => rw [step_none done h]; exact learned_sat s.2
    | some v =>
      rw [step_some done h]
      exact (dedup_sat (BoundedPivot.output (learned s.2,v))).trans
        ((BoundedPivot.output_sat (learned s.2,v)).trans (learned_sat s.2))

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have trace (i : Nat) : ((step^[i]) (start f)).2.Satisfiable ↔ f.Satisfiable := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply,start]
      split
      · exact dedup_sat f
      · rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih
  exact trace _

end CanonicalResidual.ComponentCutLocalClosure
