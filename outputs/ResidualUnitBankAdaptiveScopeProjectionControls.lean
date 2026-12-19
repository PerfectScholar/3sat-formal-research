import ResidualUnitBankAdaptiveScopeProjectionNative
import ResidualNAEClosureFixtures

/-! A connected NAE family, and a projection which must retain a binary constraint. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection.Controls

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (scope equalScope equalScope_exact group consequence cache fetch)
open SwitchBarrier (guards propagate_guards)
open Barrier (build)

set_option maxHeartbeats 1500000

def row (o i : Nat) (b : Bool) : Clause Nat :=
  [(o,b),(o+2*i+1,b),(o+2*i+2,b)]

def fan (o n : Nat) : CNF Nat := (List.range n).flatMap fun i => [row o i true,row o i false]

private theorem fan_member {o n : Nat} {r : Clause Nat} :
    r ∈ fan o n ↔ ∃ i < n,∃ b,r = row o i b := by
  unfold fan
  simp only [List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,rfl | rfl⟩
    · exact ⟨i,hi,true,rfl⟩
    · exact ⟨i,hi,false,rfl⟩
  · rintro ⟨i,hi,b,rfl⟩
    exact ⟨i,hi,by cases b <;> simp⟩

theorem fan_exact_three (o n : Nat) : (fan o n).IsExactThreeDistinct := by
  intro r hr
  obtain ⟨i,_,b,rfl⟩ := fan_member.mp hr
  refine ⟨rfl,?_⟩
  simp [row]
  omega

private theorem row_hidden {o n i v : Nat} {b : Bool} (here : v ∈ scope (row o i b)) (notHub : v ≠ o) :
    ¬ shared (fan o n) (row o i b) v = true := by
  intro hit
  obtain ⟨q,hq,diff,there⟩ := shared_iff.mp hit
  obtain ⟨j,_,c,rfl⟩ := fan_member.mp hq
  have same : i = j := by
    simp only [scope,row,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at here there
    omega
  subst j
  have yes : equalScope (row o i b) (row o i c) = true :=
    equalScope_exact.mpr (fun _ => Iff.rfl)
  exact Bool.false_ne_true (diff.symm.trans yes)

private def opposed (o : Nat) (b : Bool) (v : Nat) : Bool := if v = o then !b else b

private theorem group_model {o n i : Nat} {b : Bool} :
    (group (fan o n) (row o i b)).eval (opposed o b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q hq
  have inF := (List.mem_filter.mp hq).1
  obtain ⟨j,_,c,rfl⟩ := fan_member.mp inF
  cases b <;> cases c <;>
    simp [row,opposed,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  all_goals omega

private theorem clause_lacks_boundary_model {o n i : Nat} {b : Bool} :
    (boundaryClause (fan o n) (row o i b)).eval (opposed o b) ≠ true := by
  intro yes
  obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp yes
  obtain ⟨used,isShared⟩ := List.mem_filter.mp hl
  have name := List.mem_map_of_mem (f := Prod.fst) used
  have hub : l.1 = o := by
    by_contra apart
    exact row_hidden name apart isShared
  have sign : l.2 = b := by
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> rfl
  simp [opposed,hub,sign] at ok

theorem fan_projection_empty (o n : Nat) : project (fan o n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hr,yes⟩ := List.mem_filter.mp used
  obtain ⟨i,_,b,rfl⟩ := fan_member.mp hr
  have width : ∀ r ∈ fan o n,r.length ≤ 3 := fun r h => (fan_exact_three o n r h).1.le
  exact clause_lacks_boundary_model ((entails_boundary width hr).mp yes _ group_model)

theorem fan_prepare_empty (o n : Nat) : prepare (fan o n) = [] := by
  have fixed : project ([] : CNF Nat) = [] := rfl
  cases n with
  | zero => rfl
  | succ n =>
    have live : o ∈ (fan o (n+1)).distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨row o 0 true,fan_member.mpr ⟨0,Nat.succ_pos n,true,rfl⟩,true,by simp [row]⟩)
    have pos := List.length_pos_of_mem live
    unfold prepare
    cases h : (fan o (n+1)).distinctVars.length with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply,fan_projection_empty,Function.iterate_fixed fixed]

private theorem leaf_empty : leaf [] = some true := by
  have hit : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩
  simp [leaf,narrow,hit]

theorem fan_decided (o n : Nat) : tryProjected (fan o n) = some true := by
  let f := fan o n
  have width : ∀ r ∈ f,r.length ≤ 3 := fun r hr => (fan_exact_three o n r hr).1.le
  have noUnit : f.findUnit? = none :=
    CNF.findUnit?_eq_none_iff.mpr (fun r hr => by rw [(fan_exact_three o n r hr).1]; decide)
  have settled : f.unitPropagate = f := by
    change (CNF.unitPropagateWithTrailAux f.length f).2 = f
    cases h : f.length <;> simp [CNF.unitPropagateWithTrailAux,noUnit]
  change tryProjected f = _
  simp [tryProjected,settled,(width_iff f).mpr width,show prepare f = [] from fan_prepare_empty o n,leaf_empty]

private def forcedBoundary : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,false),(3,true),(4,true)],[(1,false),(5,true),(6,true)]]

theorem nontrivial_boundary :
    project forcedBoundary = [[(0,true),(1,true)],[(0,true),(1,true)]] ∧
      prepare forcedBoundary = [] := by decide +kernel

theorem fano_fixed_core : project NAE.fano = NAE.fano ∧ prepare NAE.fano = NAE.fano := by
  have stable : project NAE.fano = NAE.fano := by decide +kernel
  exact ⟨stable,Function.iterate_fixed stable _⟩

private theorem bank_replay :
    fastObstruction (build (fan 0 2)) = guards ++ fan 3 2 := by
  rw [UnitAnchor.Controls.obstruction_on_build (Barrier.build_unit_shape (fan_exact_three 0 2))]
  rfl

private theorem gate_replay : (guards ++ fan 3 2).unitPropagate = fan 3 2 :=
  propagate_guards (by decide +kernel) (by decide +kernel)

private theorem old_scope_replay : SameScopeTrim.run (fan 3 2) = none := by decide +kernel
private theorem old_leaf_replay : leaf (guards ++ fan 3 2) = none := by decide +kernel
private theorem old_components_replay : components 0 (fan 3 2) = none := by decide +kernel

theorem bank_replay_extension :
    SwitchBarrier.MixedCore.solveWithScopes 0 (build (fan 0 2)) = none ∧
      solveWithProjection 0 (build (fan 0 2)) = some false := by
  have shape := Barrier.build_unit_shape (fan_exact_three 0 2)
  have fitting := (fits_iff _).mpr shape
  have sweep : PureSweep.sweep (fan 3 2) = fan 3 2 := by decide +kernel
  have notEmpty : (fan 3 2).isEmpty = false := rfl
  have small : NAE.SharedSelectors.widthCheck (fan 3 2) = true :=
    (width_iff _).mpr (fun r hr => (fan_exact_three 3 2 r hr).1.le)
  constructor
  · simp [SwitchBarrier.MixedCore.solveWithScopes,SwitchBarrier.MixedCore.solveByScope,SwitchBarrier.solveWithSweep,
      SwitchBarrier.sweepAnswer,fitting,bank_replay,gate_replay,old_scope_replay,sweep,notEmpty,solve,whole,
      old_leaf_replay,old_components_replay]
  · simp [solveWithProjection,solveByProjection,tryProjected,fitting,bank_replay,gate_replay,small,
      fan_prepare_empty,leaf_empty]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection.Controls
