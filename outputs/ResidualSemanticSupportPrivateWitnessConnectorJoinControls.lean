import ResidualSemanticSupportPrivateWitnessConnectorJoinEntry

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Controls

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)

set_option maxHeartbeats 1750000
set_option maxRecDepth 18500

def equalPair : Factor := ([0,1],[[],[0,1]])
def unequalPair : Factor := ([0,1],[[0],[1]])

private def values (f : Factor) (v : Nat) : Bool × Bool :=
  (f.2.any (fun w => !w.contains v),f.2.any (fun w => w.contains v))

theorem joint_overlap_not_unary :
    values equalPair 0 = values unequalPair 0 ∧
    values equalPair 1 = values unequalPair 1 ∧
    solve [equalPair,unequalPair] = some false := by decide +kernel

def cycle (different : Bool) : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],
   [(1,false),(2,true)],[(1,true),(2,false)],[(0,false),(2,!different)],[(0,true),(2,different)]]

theorem opposite_cycle_answers :
    (cycle false).eval (fun _ => true) = true ∧ ¬ (cycle true).Satisfiable := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨a,m⟩
  cases hx : a 0 <;> cases hy : a 1 <;> cases hz : a 2 <;>
    simp [cycle,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz] at m

/-- info: true -/
#guard_msgs in
#eval raw (cycle false) == none && raw (cycle true) == none

def window (i : Nat) (bit : Bool) : Clause Nat := [(i,bit),(i+1,bit),(i+2,bit)]

def chain (n : Nat) : CNF Nat := (List.range n).flatMap (fun i => [window i true,window i false])

private theorem window_names_unique (i : Nat) : ([i,i+1,i+2] : Names).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,by simp⟩⟩
  · intro bad
    have arithmetic : i = i+1 ∨ i = i+2 := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using bad
    omega
  · intro bad
    have arithmetic : i+1 = i+2 := List.mem_singleton.mp bad
    omega

theorem window_scope (i : Nat) (b : Bool) : rowScope (window i b) = [i,i+1,i+2] := by
  change ([i,i+1,i+2] : Names).dedup = _
  exact List.dedup_eq_self.mpr (window_names_unique i)

private theorem window_on_chain {r : Clause Nat} {n : Nat} (here : r ∈ chain n) :
    ∃ i b, r = window i b := by
  obtain ⟨i,_,located⟩ := List.mem_flatMap.mp here
  simp only [List.mem_cons,List.not_mem_nil,or_false] at located
  rcases located with h | h
  · exact ⟨i,true,h⟩
  · exact ⟨i,false,h⟩

theorem chain_width (n : Nat) : ∀ r ∈ chain n, r.length ≤ 3 := by
  intro r hr
  obtain ⟨i,b,rfl⟩ := window_on_chain hr
  simp [window]

theorem chain_intervals (n : Nat) : ∀ r ∈ chain n, Interval (rowScope r) := by
  intro r hr
  obtain ⟨i,b,rfl⟩ := window_on_chain hr
  rw [window_scope]
  use i,i+3
  intro v
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

def alternating (v : Nat) : Bool := decide (v % 2 = 0)

theorem chain_model (n : Nat) : (chain n).eval alternating = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,b,rfl⟩ := window_on_chain hr
  by_cases h : i % 2 = 0
  · have odd : (i+1) % 2 ≠ 0 := by omega
    cases b <;> simp [window,Clause.eval_cons,Literal.eval,alternating,h,odd]
  · have even : (i+1) % 2 = 0 := by omega
    cases b <;> simp [window,Clause.eval_cons,Literal.eval,alternating,h,even]

theorem unbounded_ternary_chain (n : Nat) : raw (chain n) = some true := by
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp (raw_total_on_intervals _ (chain_intervals n))
  have sat : chain n ∈ ThreeSAT := ⟨chain_width n,alternating,chain_model n⟩
  rw [(raw_exact found).mpr sat] at found
  exact found

theorem chain_row_count (n : Nat) : (chain n).length = 2*n := by
  simp [chain,List.length_flatMap,Nat.mul_comm]

theorem flat_chain_branch_count (n : Nat) :
    (Connector.branches (2*n) ([],chain n)).length = 3^(2*n) := by
  have distinct : ∀ r ∈ chain n,r.Nodup := by
    intro r hr
    obtain ⟨i,b,rfl⟩ := window_on_chain hr
    exact List.Nodup.of_map Prod.fst (window_names_unique i)
  have packed := Connector.branch_query_count (q := ([],chain n)) (s := 2*n)
    (Nat.le_of_eq (chain_row_count n)) distinct
  have widths : (chain n).map List.length = List.replicate (2*n) 3 := by
    rw [← chain_row_count n,← List.map_const]
    apply List.map_congr_left
    intro r hr
    obtain ⟨i,b,rfl⟩ := window_on_chain hr
    rfl
  simpa only [widths,List.prod_replicate] using packed

/-- info: true -/
#guard_msgs in
#eval raw (chain 8) == some true

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Controls
