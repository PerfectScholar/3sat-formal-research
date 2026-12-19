import ResidualGuardedLayerBankBranchComponentNative

/-! Arbitrarily many independent exterior polarity conflicts can be solved
with one branch name per component, while a global repair needs one per group. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Family

open Cslib.Logic.PL
open TwoTerminal (mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem block_walk)
open PhaseJoin.Cofactor
open PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 1700000

def exteriorRow (i : Nat) : Clause Nat := [(3*i,true),(3*i+1,true),(3*i+2,true)]

def guardTerm (i : Nat) : Clause Nat := [(3*i,false),(3*i+1,false)]

def singleton (i : Nat) : Query := ([exteriorRow i],[[guardTerm i]])

def family (n : Nat) : Query :=
  ((List.range n).map exteriorRow,(List.range n).map (fun i => [guardTerm i]))

private theorem ext_label {i : Nat} {l : Literal Nat} (hit : l ∈ exteriorRow i) : l.1/3 = i := by
  simp only [exteriorRow,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl <;> omega

private theorem term_label {i : Nat} {l : Literal Nat} (hit : l ∈ guardTerm i) : l.1/3 = i := by
  simp only [guardTerm,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl <;> omega

private theorem scope_label {n : Nat} {r : Clause Nat} (used : r ∈ scopes (family n)) {l t : Literal Nat}
    (first : l ∈ r) (second : t ∈ r) : l.1/3 = t.1/3 := by
  rcases List.mem_append.mp used with ext | guards
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ext
    exact (ext_label first).trans (ext_label second).symm
  · obtain ⟨p,inPlans,rfl⟩ := List.mem_map.mp guards
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inPlans
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at first second
    exact (term_label first).trans (term_label second).symm

theorem groups_homogeneous {n : Nat} {b : Names} (used : b ∈ groups (family n)) :
    ∃ i,∀ v ∈ b,v/3 = i := by
  obtain ⟨root,live,label⟩ := Blocks.block_cases (discover_mem.mp used)
  refine ⟨root/3,fun v hit => ?_⟩
  have walk := block_walk live label hit
  clear hit
  induction walk with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨_,r,used,⟨s,first⟩,⟨t,second⟩⟩ := edge
    exact (scope_label used first second).symm.trans ih

private theorem part_sub {n : Nat} {b : Names} {i : Nat} (label : ∀ v ∈ b,v/3 = i) :
    (part (family n) b).1 ⊆ (singleton i).1 ∧ (part (family n) b).2 ⊆ (singleton i).2 := by
  constructor
  · intro r used
    obtain ⟨inside,⟨l,here,hb⟩⟩ := mem_local.mp used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
    have eq := (ext_label here).symm.trans (label _ hb)
    subst j
    exact List.mem_singleton_self _
  · intro p used
    obtain ⟨inside,⟨l,here,hb⟩⟩ := mem_plan.mp used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at here
    have eq := (term_label here).symm.trans (label _ hb)
    subst j
    exact List.mem_singleton_self _

private theorem singleton_board (i : Nat) : board (singleton i) =
    [[(3*i,true),(3*i+1,true)],[(3*i,true),(3*i+2,true)],[(3*i+1,true),(3*i+2,true)],
      [(3*i,false)],[(3*i+1,false)]] := by
  simp [board,singleton,exteriorRow,guardTerm,Orientation.checks,Orientation.rowChecks,guardList,unitRows]

private theorem one_repair (i : Nat) : (exclude (board (singleton i)) [3*i]).Satisfiable := by
  refine ⟨fun v => v == 3*i+2,?_⟩
  simp [singleton_board,exclude,apart,CNF.eval_cons,CNF.eval_nil,
    Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem family_has_model (n : Nat) : ∃ a,Holds (family n) a := by
  let a : Assignment := fun v => v%3 == 2
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
  · intro r used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    have z : (3*i+2)%3 = 2 := by omega
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(3*i+2,true),by simp [exteriorRow],by simp [a,z]⟩
  · intro p used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    have x : (3*i)%3 = 0 := by omega
    have y : (3*i+1)%3 = 1 := by omega
    refine ⟨guardTerm i,List.mem_singleton_self _,fun l here => ?_⟩
    simp only [guardTerm,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl <;> simp [Literal.eval,a,x,y]

theorem every_group_repair (n : Nat) : ∀ b ∈ groups (family n),∃ xs : Names,
    xs.length ≤ 1 ∧ (exclude (board (part (family n) b)) xs).Satisfiable := by
  intro b used
  obtain ⟨i,label⟩ := groups_homogeneous used
  obtain ⟨row,plan⟩ := part_sub label (n := n)
  exact ⟨[3*i],le_rfl,repair_mono (board_mono row plan) (one_repair i)⟩

theorem run_at_one (n : Nat) : Components.run 1 (family n) = some true := by
  obtain ⟨b,hit⟩ := run_total (every_group_repair n)
  have yes := (Components.run_exact hit).mpr (family_has_model n)
  exact yes ▸ hit

theorem global_lower {n : Nat} {xs : Names} (repair : (exclude (board (family n)) xs).Satisfiable) : n ≤ xs.length := by
  obtain ⟨a,model⟩ := repair
  have labels : List.range n ⊆ xs.map (fun v => v/3) := by
    intro i used
    have left : exteriorRow i ∈ (family n).1 := List.mem_map_of_mem used
    have right : [guardTerm i] ∈ (family n).2 := List.mem_map_of_mem used
    have boardLinks : [(3*i,true),(3*i+1,true)] ∈ board (family n) := by
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨_,left,by simp [exteriorRow,Orientation.rowChecks_cons]⟩
    have negative {l : Literal Nat} (h : l ∈ guardTerm i) : [l] ∈ board (family n) := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨l,List.mem_flatMap.mpr ⟨[guardTerm i],right,by simpa using h⟩,rfl⟩
    have evaluate {r : Clause Nat} (inBoard : r ∈ board (family n)) (avoid : ∀ l ∈ r,l.1 ∉ xs) :
        r.eval a = true := (CNF.eval_eq_true_iff ..).mp model r (exclude_mem.mpr ⟨inBoard,avoid⟩)
    have needed : 3*i ∈ xs ∨ 3*i+1 ∈ xs := by
      by_contra! miss
      have pos := evaluate boardLinks (by simpa using miss)
      have nx := evaluate (negative (l := (3*i,false)) (by simp [guardTerm])) (by simpa using miss.1)
      have ny := evaluate (negative (l := (3*i+1,false)) (by simp [guardTerm])) (by simpa using miss.2)
      simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false] at pos nx ny
      simp_all
    rcases needed with hit | hit
    · exact List.mem_map.mpr ⟨3*i,hit,by omega⟩
    · exact List.mem_map.mpr ⟨3*i+1,hit,by omega⟩
  simpa only [List.length_range,List.length_map] using List.nodup_range.length_le_of_subset labels

theorem global_declines {k n : Nat} (small : k < n) : Board.run k (family n) = none := by
  cases h : recover k (board (family n)) with
  | none => simp [Board.run,h]
  | some out =>
    obtain ⟨few,model⟩ := recover_sound h
    have bound := global_lower ⟨out.2.contains,model⟩
    omega

private theorem normalized_guard (i : Nat) : prune [guardTerm i] = [guardTerm i] := by
  have unique : (guardTerm i).Nodup := by simp [guardTerm]
  have noFlip : SignedPropagationSubstitution.tautology (guardTerm i) = false := by
    simp [SignedPropagationSubstitution.tautology,guardTerm,PropagationRepair.opposite]
  simp [prune,candidates,List.dedup_eq_self.mpr unique,noFlip,dominates]

theorem normalize_family (n : Nat) : normalize (family n) = family n := by
  simp [normalize,family,List.map_map,Function.comp_def,normalized_guard]

theorem checked_at_one (n : Nat) : Components.checked 1 (source (family n),family n) = some true := by
  simpa [Components.checked,Components.solve,normalize_family] using run_at_one n

theorem prior_solve_declines {k n : Nat} (small : k < n) : Board.solve k (family n) = none := by
  simpa [Board.solve,normalize_family] using global_declines small

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Family
