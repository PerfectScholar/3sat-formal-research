import ResidualSemanticSupportPrivateWitnessConnectorNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Controls

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxHeartbeats 1300000
set_option maxRecDepth 18500

def hard : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(2,false),(3,false)],[(1,false)],[(2,false)]]

def right : CNF Nat := [[(8,true),(9,true)]]
def rest : CNF Nat := hard ++ right
def redundant : Clause Nat := [(3,true),(8,true)]
def essential : Clause Nat := [(3,false),(8,true)]
def oppositeDemand : Clause Nat := [(3,false),(8,false)]
def joint : CNF Nat := rest ++ [essential,oppositeDemand]

theorem hard_forces (a : Nat → Bool) (known : hard.eval a = true) : a 3 = true := by
  have every := (CNF.eval_eq_true_iff ..).mp known
  have neg1 := every [(1,false)] (by simp [hard])
  have neg2 := every [(2,false)] (by simp [hard])
  have p1 : a 1 = false := by simpa [Clause.eval_cons,Literal.eval] using neg1
  have p2 : a 2 = false := by simpa [Clause.eval_cons,Literal.eval] using neg2
  have pos := every [(1,true),(2,true),(3,true)] (by simp [hard])
  simpa [Clause.eval_cons,Literal.eval,p1,p2] using pos

theorem original_split (a : Nat → Bool) (known : rest.eval a = true) : a 3 = true := by
  have halves : hard.eval a = true ∧ right.eval a = true := by
    simpa only [rest,CNF.eval_append,Bool.and_eq_true] using known
  exact hard_forces a halves.1

theorem redundant_keeps_models (a : Nat → Bool) :
    (rest ++ [redundant]).eval a = rest.eval a := by
  rw [CNF.eval_append]
  cases h : rest.eval a
  · rfl
  · simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,redundant,original_split a h]

theorem essential_restricts_models :
    rest.eval ([3,9] : Names).contains = true ∧
    essential.eval ([3,9] : Names).contains = false ∧
    (rest ++ [essential]).eval ([3,8] : Names).contains = true := by decide +kernel

theorem individually_satisfiable :
    (rest ++ [essential]).eval ([3,8] : Names).contains = true ∧
    (rest ++ [oppositeDemand]).eval ([3,9] : Names).contains = true := by decide +kernel

theorem joint_inconsistent : ¬ joint.Satisfiable := by
  rintro ⟨a,full⟩
  have facts : rest.eval a = true ∧ CNF.eval a [essential,oppositeDemand] = true := by
    simpa only [joint,CNF.eval_append,Bool.and_eq_true] using full
  have yes := original_split a facts.1
  have each := (CNF.eval_eq_true_iff ..).mp facts.2
  have a8 : a 8 = true := by
    simpa [essential,Clause.eval_cons,Literal.eval,yes] using each essential (by simp)
  have n8 : a 8 = false := by
    simpa [oppositeDemand,Clause.eval_cons,Literal.eval,yes] using each oppositeDemand (by simp)
  exact Bool.false_ne_true (n8.symm.trans a8)

theorem both_connectors_offered :
    (rest,[essential,oppositeDemand]) ∈ cuts 2 joint := by
  have picked : [rest.length,rest.length+1] ∈
      PairProjectionSupport.lists 2 (List.range joint.length) := by decide +kernel
  have split : cut joint [rest.length,rest.length+1] = (rest,[essential,oppositeDemand]) := by decide +kernel
  exact split ▸ List.mem_dedup.mpr (List.mem_map_of_mem picked)

theorem four_joint_selections :
    (choose 2 [essential,oppositeDemand]).length = 4 := by decide +kernel

private def countBlocks (s : Nat) (q : Split) : Nat × Nat :=
  let ps := Factored.plan (branches s q)
  ((ps.flatMap Prod.snd).length,(Factored.blockKeys ps).length)

/-- info: true -/
#guard_msgs in
#eval countBlocks 1 (rest,[[(3,false),(1,true),(8,true)]]) == (6,5)

/-- info: true -/
#guard_msgs in
#eval falsifier 3 rest redundant == some none &&
  (falsifier 3 rest essential).any (fun r => r.any (fun w => rest.eval w.contains && !essential.eval w.contains))

/-- info: true -/
#guard_msgs in
#eval (query 1 3 (rest,[essential])).any
  (fun r => r.any (fun w => (rest ++ [essential]).eval w.contains))

/-- info: true -/
#guard_msgs in
#eval query 2 3 (rest,[essential,oppositeDemand]) == some none

/-- info: true -/
#guard_msgs in
#eval (search 1 3 (rest ++ [essential])).any
  (fun r => r.any (fun w => (rest ++ [essential]).eval w.contains))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Controls
