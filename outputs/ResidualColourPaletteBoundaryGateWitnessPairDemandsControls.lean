import ResidualColourPaletteBoundaryGateWitnessPairDemandsSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Controls

open Cslib.Logic.PL Cslib.Complexity
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 2850000

def target : Clause Nat := [(4,true),(5,true),(6,true)]
def left : Clause Nat := [(0,true),(2,true),(3,true)]
def right : Clause Nat := [(1,true),(2,true),(3,true)]
def relay : Clause Nat := [(7,true),(4,true),(5,true)]

def source (clash : Bool) : CNF Nat :=
  [target,left,right,relay] ++ (left.zipIdx.flatMap fun p =>
    (relay.zipIdx.filter fun q => q.2 != p.2).map fun q =>
      [Std.Sat.Literal.negate p.1,Std.Sat.Literal.negate q.1]) ++
  if clash then [[(0,false),(1,false)]] else []

def scope (clash : Bool) : Scope := Roots.preparedScope (WitnessSplit.prepare (source clash))

def start (clash : Bool) : Prepared := Semantic.prepare (scope clash)
def targetRow : Row := (demand (target,0),0)
def leftRow : Row := (demand (left,1),1)
def rightRow : Row := (demand (right,2),2)
def indexed (clash : Bool) : Indexed := (start clash).2.2.zipIdx
def program (clash : Bool) : CNF Nat := rules ((start clash).2.1,indexed clash)

theorem unary_keeps_target (clash : Bool) : (start clash).2.2 = [targetRow.1,leftRow.1,rightRow.1] := by
  cases clash <;> decide +kernel

private theorem index_exact (clash : Bool) : indexed clash = [targetRow,leftRow,rightRow] := by
  unfold indexed
  rw [unary_keeps_target]
  rfl

theorem joint_implication : entailsTwo ((start true).2.1,leftRow.1,rightRow.1,targetRow.1) = true := by
  decide +kernel

theorem without_collision_no_joint_implication :
    entailsTwo ((start false).2.1,leftRow.1,rightRow.1,targetRow.1) = false := by decide +kernel

private theorem first_deletion :
    droppable ((program true,indexed true),targetRow) = true := by
  apply (droppable_exact (rules_horn _)).mpr
  intro a auth requirements
  have realRule : implication (leftRow.2,rightRow.2,targetRow.2) ∈ program true := by
    exact rule_mem (p := ((start true).2.1,indexed true))
      (by rw [index_exact]; simp) (by rw [index_exact]; simp) (by rw [index_exact]; simp)
      joint_implication
  have h₁ := (demands_eval ..).mp requirements leftRow (off_exact.mpr ⟨by rw [index_exact]; simp,by decide⟩)
  have h₂ := (demands_eval ..).mp requirements rightRow (off_exact.mpr ⟨by rw [index_exact]; simp,by decide⟩)
  have checked := (CNF.eval_eq_true_iff ..).mp auth _ realRule
  simp [implication,Clause.eval_cons,Literal.eval,h₁,h₂] at checked
  exact checked

theorem cut_to_two : ((prepare (scope true)).2.2).Sublist [leftRow.1,rightRow.1] := by
  have drop : trimOne ((program true,indexed true),targetRow) = [leftRow,rightRow] := by
    have branch : trimOne ((program true,indexed true),targetRow) = off (indexed true,targetRow.2) := by
      simp only [trimOne,first_deletion,ite_true]
    rw [branch,index_exact]
    rfl
  have shape : trim (program true,indexed true) =
      [leftRow,rightRow].foldl (fun rs r => trimOne ((program true,rs),r)) [leftRow,rightRow] := by
    let step (rs : Indexed) (r : Row) := trimOne ((program true,rs),r)
    change (indexed true).foldl step (indexed true) = [leftRow,rightRow].foldl step [leftRow,rightRow]
    calc
      _ = [targetRow,leftRow,rightRow].foldl step (indexed true) :=
        congrArg (fun rs : Indexed => rs.foldl step (indexed true)) (index_exact true)
      _ = _ := by simp only [List.foldl_cons,step,drop]
  change ((trim (program true,indexed true)).map Prod.fst).Sublist _
  rw [shape]
  exact (fold_trim_sublist (program true) [leftRow,rightRow] [leftRow,rightRow]).map Prod.fst

private def zeroTarget (v : Nat) : Bool := v == 1 || v == 3 || v == 15

theorem without_collision_retains_target : targetRow.1 ∈ (prepare (scope false)).2.2 := by
  by_contra missing
  have good : (binary (scope false)).eval zeroTarget = true := by decide +kernel
  have live : ((prepare (scope false)).2.2).eval zeroTarget = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have kept : r ∈ (start false).2.2 := (retained_sublist (start false)).subset hr
    rw [unary_keeps_target] at kept
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kept
    rcases kept with same | rfl | rfl
    · exact (missing (same ▸ hr)).elim
    · decide +kernel
    · decide +kernel
  have positive : ∀ d ∈ (start false).2.2,d.eval (fun _ => false) = false := by
    intro d hd
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    exact demand_zero u
  have allRows := (prune_eval (b := binary (scope false)) (rs := (start false).2.2)
    (compiled_binary _) (compiled_zero _) positive good).mp live
  have targetHit := (CNF.eval_eq_true_iff ..).mp allRows targetRow.1 (by rw [unary_keeps_target]; simp)
  have targetOff : targetRow.1.eval zeroTarget = false := by decide +kernel
  exact Bool.false_ne_true (targetOff.symm.trans targetHit)

theorem actual_entry : run (source true) = some true := by
  have short : ((prepare (scope true)).2.2).length ≤ 2 := cut_to_two.length_le
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (attempt_total short)
  have yes := (attempt_exact hit).mpr (show (source true).Satisfiable from
    ⟨fun v => v == 2 || v == 4,by decide +kernel⟩)
  simp [run,hit,yes]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Controls
