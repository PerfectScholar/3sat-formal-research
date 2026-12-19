import ResidualCyclicWindowBalancedScheduleNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.SchedulePadding

open Cslib.Logic.PL
open CommonNeighbors (adjacent adjacent_iff)
open CanonicalResidual.NAE.LowOccurrence (Formula)

def row (x y : Nat) : Clause Nat := [(x,true),(x,false),(y,true)]

def nextNames (n x : Nat) : List Nat := [x+1,x+2].filter (fun y => decide (y<n))

def sweep (n : Nat) : Formula := (List.range n).flatMap fun x => (nextNames n x).map (row x)

def twice (n : Nat) : Formula := sweep n ++ sweep n

def input (n : Nat) : CopyQuery := (twice n,List.range n,[])

theorem row_mem_sweep {n x y : Nat} (lt : x < y) (close : y ≤ x+2) (last : y < n) :
    row x y ∈ sweep n := by
  have name : y = x+1 ∨ y = x+2 := by omega
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (lt.trans last),List.mem_map_of_mem ?_⟩
  simp [nextNames,name,last]

theorem sweep_row {n : Nat} {c : Clause Nat} (used : c ∈ sweep n) :
    ∃ x y, x < y ∧ y ≤ x+2 ∧ y < n ∧ c = row x y := by
  obtain ⟨x,_,part⟩ := List.mem_flatMap.mp used
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp part
  simp [nextNames] at hy
  obtain ⟨bump,last⟩ := hy
  exact ⟨x,y,by omega,by omega,last,rfl⟩

theorem twice_row {n : Nat} {c : Clause Nat} (used : c ∈ twice n) :
    ∃ x y, x < y ∧ y ≤ x+2 ∧ y < n ∧ c = row x y :=
  sweep_row ((List.mem_append.mp used).elim id id)

theorem row_true (x y : Nat) (a : Nat → Bool) : (row x y).eval a = true := by
  cases h : a x <;> simp [row,Clause.eval_cons,Literal.eval,h]

theorem sweep_true (n : Nat) (a : Nat → Bool) : (sweep n).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨x,y,_,_,_,rfl⟩ := sweep_row hr
  exact row_true x y a

theorem twice_true (n : Nat) (a : Nat → Bool) : (twice n).eval a = true := by
  simp [twice,sweep_true]

theorem sweep_vars {n : Nat} (enough : 2 ≤ n) (z : Nat) : z ∈ (sweep n).vars ↔ z < n := by
  constructor
  · intro hz
    obtain ⟨c,hc,bit,used⟩ := CNF.mem_vars.mp hz
    obtain ⟨x,y,lt,_,last,rfl⟩ := sweep_row hc
    simp [row] at used
    rcases used with h | h | h <;> omega
  · intro hz
    by_cases succ : z+1 < n
    · have edge : row z (z+1) ∈ sweep n := row_mem_sweep (by omega) (by omega) succ
      exact CNF.mem_vars.mpr ⟨_,edge,true,by simp [row]⟩
    · have edge : row (z-1) z ∈ sweep n := row_mem_sweep (by omega) (by omega) hz
      exact CNF.mem_vars.mpr ⟨_,edge,true,by simp [row]⟩

theorem twice_vars {n : Nat} (enough : 2 ≤ n) (z : Nat) : z ∈ (twice n).vars ↔ z < n := by
  rw [twice,CNF.vars_append,List.mem_append,or_self]
  exact sweep_vars enough z

theorem twice_numVars {n : Nat} (enough : 2 ≤ n) : (twice n).numVars = n := by
  rw [← CNF.length_distinctVars]
  calc
    (twice n).distinctVars.length = (List.range n).length := by
      apply Nat.le_antisymm
      · exact (CNF.nodup_distinctVars _).length_le_of_subset (fun z hz =>
          List.mem_range.mpr ((twice_vars enough z).mp (CNF.mem_distinctVars.mp hz)))
      · exact List.nodup_range.length_le_of_subset (fun z hz =>
          CNF.mem_distinctVars.mpr ((twice_vars enough z).mpr (List.mem_range.mp hz)))
    _ = n := List.length_range

private theorem within_window {n x y : Nat} (lt : x < y) (gap : y ≤ x+2) (last : y < n) :
    contained (bagAt (List.range n) x) (row x y) = true := by
  have label (i : Nat) (hi : i<n) : nameAt (List.range n) i = i := by
    rw [nameAt,List.length_range,Nat.mod_eq_of_lt hi,List.getD_eq_getElem _ _ (by simpa using hi)]
    exact List.getElem_range _
  have xHere : x ∈ names (bagAt (List.range n) x) := by
    simp [bagAt,names,label x (lt.trans last)]
  have yHere : y ∈ names (bagAt (List.range n) x) := by
    have near : y = x+1 ∨ y = x+2 := by omega
    rcases near with h | h
    · subst y
      simp [bagAt,names,label (x+1) last]
    · subst y
      simp [bagAt,names,label (x+2) last]
  simpa [contained,row,List.contains_iff_mem] using And.intro xHere (And.intro xHere yHere)

private theorem near_names {n u v : Nat} (next : adjacent (twice n) u v = true) :
    v ∈ [u-2,u-1,u+1,u+2] := by
  obtain ⟨distinct,c,hc,hu,hv⟩ := adjacent_iff.mp next
  obtain ⟨x,y,lt,gap,_,rfl⟩ := twice_row hc
  simp [row] at hu hv
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hu with (h | h) <;> rcases hv with (k | k) <;> omega

theorem input_certificate {n : Nat} (enough : 4 ≤ n) : copyCertificate (input n) = true := by
  have wide : ((twice n).all (fun r => decide (r.length ≤ 3))) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨x,y,_,_,_,rfl⟩ := twice_row hr
    exact rfl
  have cover : covers (twice n) (List.range n) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨x,y,lt,gap,last,rfl⟩ := twice_row hr
    exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem (List.mem_range.mpr (by
      rw [List.length_range]
      exact lt.trans last)),within_window lt gap last⟩
  have localOrder : valid (twice n) (List.range n) = true := by
    have nd : (List.range n).dedup = List.range n := List.dedup_eq_self.mpr List.nodup_range
    simp [valid,enough,cover,nd]
  have degree : ((twice n).distinctVars.all (fun v => decide ((neighborNames (twice n) v).length ≤ 4))) = true := by
    apply List.all_eq_true.mpr
    intro u _
    apply decide_eq_true
    have nd : (neighborNames (twice n) u).Nodup := (CNF.nodup_distinctVars _).filter _
    exact nd.length_le_of_subset (fun _ hz => near_names (List.mem_filter.mp hz).2)
  simp [copyCertificate,input,wiredFormula,cycleWires,wide,localOrder,degree]

theorem input_yes {n : Nat} (enough : 4 ≤ n) : input n ∈ cyclicWiredSAT := by
  exact ⟨input_certificate enough,fun _ => false,
    by simpa [input,wiredFormula,cycleWires] using twice_true n (fun _ => false)⟩

theorem input_quotient (n : Nat) : wireQuotient (input n) = twice n :=
  CNF.relabel_id _

#print axioms sweep_vars
#print axioms input_certificate
#print axioms input_yes
#print axioms input_quotient

end CanonicalResidual.SettledCutBarriers.CyclicWindow.SchedulePadding
