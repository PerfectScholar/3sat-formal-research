import ResidualPhaseRelativeBorder
import ResidualPhaseHullSplitExamples
import ResidualBinaryRepairLower

namespace CanonicalResidual.ProjectionWidth.RelativeBorder

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows outsideRows)

def exampleRegion : Region := ((0,1,2),[3])

private def exampleLocal : CNF Nat := [[(0,true),(3,true)],[(3,false),(1,true),(2,true)]]

private def exampleOutside : CNF Nat := [[(0,false),(1,true)]]

def exampleFormula : CNF Nat := exampleLocal ++ exampleOutside

private theorem example_local : localRows exampleFormula exampleRegion.2 = exampleLocal := rfl

private theorem example_outside : outsideRows exampleFormula exampleRegion.2 = exampleOutside := rfl

private theorem example_core : core exampleFormula exampleRegion = exampleOutside := rfl

private theorem example_closed : Closed exampleFormula exampleRegion := by
  refine ⟨by simp [Distinct,exampleRegion],?_,?_⟩
  · simp [exampleRegion,names]
  · rw [example_local]
    simp [exampleLocal,exampleRegion,names]
    tauto

private theorem local_eval (a : Nat → Bool) :
    exampleLocal.eval a = ((a 0 || a 3) && (!a 3 || (a 1 || a 2))) := by
  simp [exampleLocal,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem outside_eval (a : Nat → Bool) : exampleOutside.eval a = (!a 0 || a 1) := by
  simp [exampleOutside,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem pins (s : Phase) :
    pin exampleLocal exampleRegion.1 s =
      (if s.1 then [] else [[(3,true)]]) ++ (if s.2.1 || s.2.2 then [] else [[(3,false)]]) := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> rfl

theorem example_local_projection (s : Phase) :
    (pin exampleLocal exampleRegion.1 s).Satisfiable ↔ (s.1 || (s.2.1 || s.2.2)) = true := by
  rw [pin_sat example_closed.1]
  constructor
  · rintro ⟨a,model,rfl⟩
    rw [local_eval] at model
    change (a 0 || (a 1 || a 2)) = true
    cases h : a 3 <;> simp [h] at model <;> simp [model]
  · intro model
    let a := patch exampleRegion.1 (fun _ => !s.1) s
    have phase : phaseOf exampleRegion.1 a = s := phase_patch example_closed.1 s _
    have x : a 0 = s.1 := congrArg Prod.fst phase
    have y : a 1 = s.2.1 := congrArg (fun t : Phase => t.2.1) phase
    have z : a 2 = s.2.2 := congrArg (fun t : Phase => t.2.2) phase
    have inner : a 3 = !s.1 := rfl
    refine ⟨a,?_,phase⟩
    rw [local_eval,x,y,z,inner]
    cases h : s.1
    · simpa [h] using model
    · simp

theorem example_live (s : Phase) : live exampleFormula exampleRegion s = true ↔ (!s.1 || s.2.1) = true := by
  rw [live_iff example_closed.1,example_core]
  constructor
  · rintro ⟨a,model,rfl⟩
    change (!a 0 || a 1) = true
    simpa only [outside_eval] using model
  · intro model
    let a := patch exampleRegion.1 (fun _ => false) s
    have phase : phaseOf exampleRegion.1 a = s := phase_patch example_closed.1 s _
    have x : a 0 = s.1 := congrArg Prod.fst phase
    have y : a 1 = s.2.1 := congrArg (fun t : Phase => t.2.1) phase
    exact ⟨a,by simpa only [outside_eval,x,y] using model,phase⟩

theorem example_ready : Ready (phaseAnswers exampleFormula exampleRegion) := by
  rintro ⟨s,b⟩ hs
  rw [← (mem_phaseAnswers.mp hs).2,example_local,pins]
  apply HullSplit.all_rows_share_total (v := 3)
  · rcases s with ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> simp
  · rcases s with ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> simp

def exampleSummary : CNF Nat := [[(1,true),(2,true)]]

theorem example_relative_summary : (summarize exampleFormula exampleRegion).isSome = true := by
  apply (summarize_iff example_closed).mpr
  refine ⟨example_ready,exampleSummary,by simp [WidthTwo,exampleSummary,names,exampleRegion],?_⟩
  intro a exterior
  rw [example_core,outside_eval] at exterior
  rw [example_local,example_local_projection]
  have left : exampleSummary.eval a = (a 1 || a 2) := by
    simp [exampleSummary,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  rw [left]
  change (a 1 || a 2) = true ↔ (a 0 || (a 1 || a 2)) = true
  cases h : a 0 <;> simp [h] at exterior ⊢
  simp [exterior]

private def off : Nat → Bool := fun _ => false

theorem example_no_unconditional_binary {g : CNF Nat} (width : ∀ r ∈ g, r.length ≤ 2)
    (rep : ∀ a, g.eval a = true ↔ (pin exampleLocal exampleRegion.1 (phaseOf exampleRegion.1 a)).Satisfiable) : False := by
  have baseFalse : g.eval off = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have nope := (example_local_projection _).mp ((rep off).mp yes)
    contradiction
  obtain ⟨r,hr,bad⟩ : ∃ r ∈ g, r.eval off = false := by
    by_contra! all
    have yes : g.eval off = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => Bool.eq_true_of_not_eq_false (all r hr)
    rw [yes] at baseFalse
    contradiction
  have requires (v : Nat) (hv : v ∈ names exampleRegion.1) : (v,true) ∈ r := by
    let a := Function.update off v true
    have on : a v = true := Function.update_self ..
    have satisfies : (pin exampleLocal exampleRegion.1 (phaseOf exampleRegion.1 a)).Satisfiable := by
      apply (example_local_projection _).mpr
      change (a 0 || (a 1 || a 2)) = true
      simp only [names,exampleRegion,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp [on]
    have repair := (CNF.eval_eq_true_iff ..).mp ((rep a).mpr satisfies) r hr
    exact BinaryBasis.required_literal bad repair (fun _ h => Function.update_of_ne h ..)
  have sub : ([(0,true),(1,true),(2,true)] : Clause Nat) ⊆ r := by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact requires _ (by decide)
  have lower : 3 ≤ r.length := (show ([(0,true),(1,true),(2,true)] : Clause Nat).Nodup by decide).length_le_of_subset sub
  exact (Nat.not_succ_le_self 2) (lower.trans (width r hr))

theorem example_infeasible_phases (z : Bool) : live exampleFormula exampleRegion (true,false,z) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro pass
  have bad := (example_live _).mp pass
  contradiction

theorem example_answer_count : (phaseAnswers exampleFormula exampleRegion).length = 6 := by
  have same : live exampleFormula exampleRegion = fun s => !s.1 || s.2.1 :=
    funext fun s => Bool.eq_iff_iff.mpr (example_live s)
  rw [phaseAnswers,List.length_map,same]
  rfl

theorem example_phaseAnswers_exact : phaseAnswers exampleFormula exampleRegion =
    ((phases.filter fun s => !s.1 || s.2.1).map fun s => (s,some (s.1 || (s.2.1 || s.2.2)))) := by
  have same : live exampleFormula exampleRegion = fun s => !s.1 || s.2.1 :=
    funext fun s => Bool.eq_iff_iff.mpr (example_live s)
  unfold phaseAnswers
  rw [← same]
  apply List.map_congr_left
  intro s hs
  have active := (List.mem_filter.mp hs).2
  let answer := HullSplit.solve (pin (localRows exampleFormula exampleRegion.2) exampleRegion.1 s)
  have present : (s,answer) ∈ phaseAnswers exampleFormula exampleRegion := mem_phaseAnswers.mpr ⟨active,rfl⟩
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (example_ready _ present)
  change answer = some b at hit
  have exactAt := HullSplit.solve_exact hit
  rw [example_local,example_local_projection] at exactAt
  change (s,answer) = _
  rw [hit,Bool.eq_iff_iff.mpr exactAt]

theorem example_refuses_empty_exterior : summarize exampleLocal exampleRegion = none := by
  cases hit : summarize exampleLocal exampleRegion with
  | none => rfl
  | some g =>
    have within : localRows exampleLocal exampleRegion.2 = exampleLocal := rfl
    have closed : Closed exampleLocal exampleRegion := by
      refine ⟨example_closed.1,example_closed.2.1,?_⟩
      rw [within,← example_local]
      exact example_closed.2.2
    exfalso
    apply example_no_unconditional_binary (g := g) (fun r hr => ((read_sound hit).2.1 r hr).1)
    intro a
    have exactAt := summarize_model hit closed a (by rfl)
    simpa only [within] using exactAt

end CanonicalResidual.ProjectionWidth.RelativeBorder
