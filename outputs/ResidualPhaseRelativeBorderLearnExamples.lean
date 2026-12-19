import ResidualPhaseRelativeBorderLearnJoint
import ResidualPhaseHullSplitExamples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Learn

open Cslib.Logic.PL Cslib.Complexity
open Obstruction (binary_width absorb_keeps)

def hidden : CNF Nat := [[(2,true),(0,true),(1,true)],[(2,false),(0,true),(1,true)],
  [(2,true),(0,true),(1,false)],[(2,false),(0,true),(1,false)],[(0,true),(3,true),(4,true)]]

def gateCore : CNF Nat := [[(0,true),(1,true)],[(0,true),(1,true)],[(0,true),(1,false)],[(0,true),(1,false)]]

def unitCore : CNF Nat := [[(0,true)],[(0,true)],[(0,true)],[(0,true)]]

private def link : Clause Nat := [(0,true),(3,true),(4,true)]

private theorem falsifies {r : Clause Nat} (consistent : Unate.consistent r = true) : ∃ a, r.eval a = false := by
  let a (v : Nat) := (r.contains (v,false))
  refine ⟨a,Bool.eq_false_of_not_eq_true ?_⟩
  intro yes
  obtain ⟨⟨v,s⟩,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  cases s
  · have yes : a v = true := List.contains_iff_mem.mpr used
    rw [yes] at bit
    contradiction
  · have no := (Unate.consistent_spec r).mp consistent (v,true) used
    exact no (List.contains_iff_mem.mp bit)

theorem hidden_binary_empty : HornHull.binaryPart hidden = [] := rfl

theorem hidden_previous_clean_fixed : GuardObstruction.clean hidden = hidden := by
  have stripped : Obstruction.strip hidden = hidden := by decide
  change HornHull.absorb (Obstruction.strip hidden) = hidden
  rw [stripped]
  apply List.filter_eq_self.mpr
  intro r hr
  have well : ∀ c∈hidden, Unate.consistent c = true := by decide
  obtain ⟨a,no⟩ := falsifies (well r hr)
  have relaxed : (HornHull.binaryPart hidden).eval a = true := by rw [hidden_binary_empty]; rfl
  exact (List.mem_filter.mp (absorb_keeps hr relaxed no)).2

theorem hidden_sweep : sweep hidden = gateCore ++ [link] := by decide

private theorem forced_guard {a : Nat → Bool} (valid : gateCore.eval a = true) : a 0 = true := by
  cases x : a 0 <;> cases y : a 1 <;> simp_all [gateCore,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem hidden_first : step hidden = gateCore := by
  rw [step,hidden_sweep]
  have stripped : Obstruction.strip (gateCore ++ [link]) = gateCore ++ [link] := by decide
  have basis : HornHull.binaryPart (gateCore ++ [link]) = gateCore := rfl
  have implied : JointPivot.implies (gateCore,[link]) = true := by
    apply (JointPivot.implies_spec _ _ (by decide)).mpr
    intro a model
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,true),List.mem_cons_self,forced_guard model⟩
  change HornHull.absorb (Obstruction.strip (gateCore ++ [link])) = gateCore
  rw [stripped]
  change (gateCore ++ [link]).filter
    (fun r => HornHull.isBinary r || !JointPivot.implies (HornHull.binaryPart (gateCore ++ [link]),[r])) = gateCore
  rw [basis,List.filter_append]
  have kept : gateCore.filter (fun r => HornHull.isBinary r || !JointPivot.implies (gateCore,[r])) = gateCore := by
    apply List.filter_eq_self.mpr
    intro r hr
    have all : ∀ c∈gateCore, HornHull.isBinary c = true := by decide
    simp [all r hr]
  rw [kept]
  simp [implied,show HornHull.isBinary link = false from rfl]

theorem hidden_second : step gateCore = unitCore := by
  have shorter : sweep gateCore = unitCore := by decide
  rw [step,shorter]
  rfl

private theorem unit_fixed : step unitCore = unitCore := by
  have shorter : sweep unitCore = unitCore := by decide
  rw [step,shorter]
  rfl

private theorem at_most_two_idle {f : CNF Nat} (only : ∀v∈f.distinctVars, v < 2) : Search.detect f = none := by
  have pair : HullRegion.detect f = none := by
    cases h : HullRegion.detect f with
    | none => rfl
    | some out =>
      obtain ⟨q,_,hit⟩ := HullRegion.detect_spec h
      obtain ⟨⟨⟨diff,lOff,rOff,existsVar,active,_,_⟩,l,r⟩,_⟩ := HullRegion.attempt_read hit
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil q.2 existsVar
      have vOffL : v ≠ q.1.1 := fun eq => lOff (eq ▸ hv)
      have vOffR : v ≠ q.1.2 := fun eq => rOff (eq ▸ hv)
      have a := only _ l
      have b := only _ r
      have c := only _ (active hv)
      omega
  have triple : Search.detectThree f = none := by
    cases h : Search.detectThree f with
    | none => rfl
    | some out =>
      obtain ⟨q,listed,_⟩ := Search.detectThree_spec h
      obtain ⟨all,xy,yz⟩ := Search.mem_borders.mp (Search.mem_regions.mp listed).1
      have c := only q.1.2.2 (all _ (by simp [names]))
      omega
  simp [Search.detect,pair,triple]

private theorem gate_idle : Search.detect gateCore = none := by
  apply at_most_two_idle
  have words : gateCore.distinctVars = [0,1] := by decide
  rw [words]
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  omega

private theorem unit_idle : Search.detect unitCore = none := by
  apply at_most_two_idle
  have words : unitCore.distinctVars = [0] := by decide
  rw [words]
  intro v hv
  simp only [List.mem_singleton] at hv
  omega

theorem hidden_jointRun : jointRun hidden = unitCore := by
  have trial1 : jointStep hidden = gateCore := by simp [jointStep,hidden_first,Search.step,gate_idle]
  have trial2 : jointStep gateCore = unitCore := by simp [jointStep,hidden_second,Search.step,unit_idle]
  have stopped : jointStep unitCore = unitCore := by simp [jointStep,unit_fixed,Search.step,unit_idle]
  have count : hidden.distinctVars.length = 5 := by decide
  rw [CNF.length_distinctVars] at count
  have enough : 2 ≤ rank hidden := by unfold rank; omega
  have exactly : rank hidden = (rank hidden - 2) + 2 := by omega
  unfold jointRun
  rw [exactly,Function.iterate_add_apply]
  change (jointStep^[rank hidden - 2]) (jointStep (jointStep hidden)) = unitCore
  rw [trial1,trial2,Function.iterate_fixed stopped]

theorem hidden_solved : solve hidden = some true := by
  have ready : (HullSplit.solve unitCore).isSome = true := by
    apply HullSplit.all_rows_share_total (v := 0)
    · simp [unitCore]
    · simp [unitCore]
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp ready
  have sat : unitCore.Satisfiable := ⟨fun _ => true,rfl⟩
  have yes := (HullSplit.solve_exact hit).mpr sat
  simp [solve,hidden_jointRun,hit,yes]

end CanonicalResidual.ProjectionWidth.RelativeBorder.Learn
