import ResidualUnitBankAdaptiveSharedGateMajorityPocketPairCofactor

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Family

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Binary)

set_option maxHeartbeats 850000

def target : Pair := ((0,true),(1,true))
def headRow : Clause Nat := [(0,true),(1,true),(4,true)]
def endRow (n : Nat) : Clause Nat := [(0,true),(1,true),(n+4,false)]
def gateRow (b : Bool) : Clause Nat := [(2,false),(3,b)]
def edge (i : Nat) : Clause Nat := [(i+4,false),(i+1+4,true),(2,true)]
def links (n : Nat) : CNF Nat := (List.range n).map edge
def source (n : Nat) : CNF Nat := [headRow,endRow n,gateRow false,gateRow true] ++ links n

def startUnit : Clause Nat := [(4,true)]
def endUnit (n : Nat) : Clause Nat := [(n+4,false)]
def arc (i : Nat) : Clause Nat := [(i+4,false),(i+1+4,true)]
def board (n : Nat) : CNF Nat := [startUnit,endUnit n,gateRow false,gateRow true] ++ links n
def binaryBoard (n : Nat) : CNF Nat := [startUnit,endUnit n,gateRow false,gateRow true] ++ (List.range n).map arc

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f ++ g).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem links_away (n v : Nat) (small : v < 2) : v ∉ (links n).vars := by
  intro used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp only [edge,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  rcases hb with eq | eq | eq <;> omega

theorem cofactor_eq (n : Nat) : cofactor (source n) target = board n := by
  change (source n).restrictList [(0,false),(1,false)] = board n
  rw [CNF.restrictList_cons,CNF.restrictList_cons,CNF.restrictList_nil,source,restrict_append,
    CNF.restrict_eq_self_of_notMem_vars (links_away n 0 (by decide)),restrict_append,
    CNF.restrict_eq_self_of_notMem_vars (links_away n 1 (by decide))]
  have neq₁ : n+4 ≠ 1 := by omega
  simp [CNF.restrict,headRow,endRow,gateRow,board,startUnit,endUnit,neq₁]

private theorem gate_forces {a : Nat → Bool} (lo : (gateRow false).eval a = true)
    (hi : (gateRow true).eval a = true) : a 2 = false := by
  cases h₂ : a 2 <;> cases h₃ : a 3 <;> simp [gateRow,Clause.eval_cons,Literal.eval,h₂,h₃] at lo hi ⊢

private theorem gate_in_short (n : Nat) (b : Bool) : gateRow b ∈ CrossDenials.smallRows (board n) := by
  cases b <;> simp [CrossDenials.smallRows,board,gateRow]

private theorem edge_cuts (n i : Nat) : Shortening.cut (CrossDenials.smallRows (board n)) (edge i) = arc i := by
  let base := CrossDenials.smallRows (board n)
  have small : Binary base := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have absent : Shortening.single base (i+4,false) (i+1+4,true) (2,true) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,good,_,_,on⟩ := (Shortening.single_iff small _ _ _).mp yes
    have off := gate_forces ((CNF.eval_eq_true_iff ..).mp good _ (gate_in_short n false))
      ((CNF.eval_eq_true_iff ..).mp good _ (gate_in_short n true))
    exact Bool.false_ne_true (off.symm.trans (by simpa [Literal.eval] using on))
  change Shortening.cut base (edge i) = arc i
  simp only [edge,arc,Shortening.cut,absent,Bool.false_eq_true,ite_false]

theorem first_cofactor_pass (n : Nat) : Shortening.step (board n) = binaryBoard n := by
  change ([startUnit,endUnit n,gateRow false,gateRow true] ++ links n).map
    (Shortening.cut (CrossDenials.smallRows (board n))) = binaryBoard n
  simp only [List.map_append,List.map_cons,List.map_nil]
  rw [Shortening.cut_keeps_short _ (r := startUnit) (by simp [startUnit]),
    Shortening.cut_keeps_short _ (r := endUnit n) (by simp [endUnit]),
    Shortening.cut_keeps_short _ (r := gateRow false) (by simp [gateRow]),
    Shortening.cut_keeps_short _ (r := gateRow true) (by simp [gateRow])]
  have pathSame : (links n).map (Shortening.cut (CrossDenials.smallRows (board n))) =
      (List.range n).map arc := by
    rw [links,List.map_map]
    exact List.map_congr_left (fun i _ => edge_cuts n i)
  rw [pathSame]
  rfl

private theorem binary_board (n : Nat) : Binary (binaryBoard n) := by
  intro r hr
  simp only [binaryBoard,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | path
  all_goals try simp [startUnit,endUnit,gateRow]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp path
  simp [arc]

private theorem closed_board (n : Nat) : Shortening.close (board n) = binaryBoard n := by
  have stable : Shortening.step (binaryBoard n) = binaryBoard n := by
    unfold Shortening.step
    exact (List.map_congr_left (fun r hr => Shortening.cut_keeps_short _ (binary_board n r hr))).trans
      (List.map_id _)
  have count : (board n).length = n+3+1 := by simp [board,links]
  rw [Shortening.close,count,Function.iterate_succ_apply,first_cofactor_pass,Function.iterate_fixed stable]

theorem binary_board_unsat (n : Nat) : ¬ (binaryBoard n).Satisfiable := by
  rintro ⟨a,model⟩
  have picked := (CNF.eval_eq_true_iff ..).mp model
  have start : a 4 = true := by
    simpa [startUnit,Clause.eval_cons,Literal.eval] using (picked startUnit (by simp [binaryBoard]))
  have last : a (n+4) = false := by
    simpa [endUnit,Clause.eval_cons,Literal.eval] using (picked (endUnit n) (by simp [binaryBoard]))
  have all (i : Nat) (bound : i ≤ n) : a (i+4) = true := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have here := ih (by omega)
      have written : arc i ∈ binaryBoard n := List.mem_append_right _
        (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
      simpa [arc,Clause.eval_cons,Literal.eval,here] using (picked _ written)
  exact Bool.false_ne_true (last.symm.trans (all n le_rfl))

theorem whole_pair_refuted (n : Nat) : rejects (source n) target = true := by
  apply (rejects_iff_core _ _).mpr
  unfold core
  rw [cofactor_eq,closed_board]
  have all : CrossDenials.smallRows (binaryBoard n) = binaryBoard n :=
    List.filter_eq_self.mpr (fun r hr => decide_eq_true (binary_board n r hr))
  rw [all]
  exact binary_board_unsat n

def word (bits : Nat → Bool) (w z : Bool) (v : Nat) : Bool :=
  if v = 2 then w else if v = 3 then z else if 4 ≤ v then bits (v-4) else false

private theorem read_word (bits : Nat → Bool) (w z : Bool) (i : Nat) : word bits w z (i+4) = bits i := by
  have above : 4 ≤ i+4 := by omega
  have ne₂ : i+4 ≠ 2 := by omega
  have ne₃ : i+4 ≠ 3 := by omega
  simp [word,above,ne₂,ne₃]

private theorem witness_subset {g : CNF Nat} {n : Nat} (sub : g ⊆ source n)
    (b : Nat → Bool) (w z : Bool)
    (first : headRow ∈ g → b 0 = true) (last : endRow n ∈ g → b n = false)
    (gate : ∀ z' : Bool, gateRow z' ∈ g → w = false ∨ z = z')
    (path : ∀ i, i < n → edge i ∈ g → b i = false ∨ b (i+1) = true ∨ w = true) :
    (word b w z) 0 = false ∧ (word b w z) 1 = false ∧ g.eval (word b w z) = true := by
  refine ⟨rfl,rfl,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  have origin := sub hr
  simp only [source,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at origin
  rcases origin with (rfl | rfl | rfl | rfl) | along
  · simpa [headRow,Clause.eval_cons,Literal.eval,show word b w z 0 = false from rfl,
      show word b w z 1 = false from rfl,show word b w z 4 = b 0 from rfl] using first hr
  · simpa [endRow,Clause.eval_cons,Literal.eval,read_word,show word b w z 0 = false from rfl,
      show word b w z 1 = false from rfl] using last hr
  · simpa [gateRow,Clause.eval_cons,Literal.eval,show word b w z 2 = w from rfl,
      show word b w z 3 = z from rfl] using gate false hr
  · simpa [gateRow,Clause.eval_cons,Literal.eval,show word b w z 2 = w from rfl,
      show word b w z 3 = z from rfl] using gate true hr
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp along
    simpa [edge,Clause.eval_cons,Literal.eval,read_word,show word b w z 2 = w from rfl] using
      path i (List.mem_range.mp hi) hr

theorem missing_row_model {g : CNF Nat} {n : Nat} (positive : 0 < n) (sub : g ⊆ source n)
    (missing : ∃ r ∈ source n,r ∉ g) : ∃ a : Nat → Bool, a 0 = false ∧ a 1 = false ∧ g.eval a = true := by
  obtain ⟨r,listed,omitted⟩ := missing
  simp only [source,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with (rfl | rfl | rfl | rfl) | along
  · exact ⟨_,witness_subset sub (fun _ => false) false false (fun h => (omitted h).elim) (fun _ => rfl)
      (fun _ _ => .inl rfl) (fun _ _ _ => .inl rfl)⟩
  · exact ⟨_,witness_subset sub (fun _ => true) false false (fun _ => rfl) (fun h => (omitted h).elim)
      (fun _ _ => .inl rfl) (fun _ _ _ => .inr (.inl rfl))⟩
  · exact ⟨_,witness_subset sub (fun i => decide (i = 0)) true true (fun _ => rfl)
      (fun _ => decide_eq_false (Nat.ne_of_gt positive))
      (fun z used => by cases z; exact (omitted used).elim; exact .inr rfl) (fun _ _ _ => .inr (.inr rfl))⟩
  · exact ⟨_,witness_subset sub (fun i => decide (i = 0)) true false (fun _ => rfl)
      (fun _ => decide_eq_false (Nat.ne_of_gt positive))
      (fun z used => by cases z; exact .inr rfl; exact (omitted used).elim) (fun _ _ _ => .inr (.inr rfl))⟩
  · obtain ⟨k,within,rfl⟩ := List.mem_map.mp along
    have below := List.mem_range.mp within
    refine ⟨_,witness_subset sub (fun i => decide (i ≤ k)) false false (fun _ => decide_eq_true (Nat.zero_le k))
      (fun _ => decide_eq_false (by omega)) (fun _ _ => .inl rfl) ?_⟩
    intro i _ used
    by_cases hi : i ≤ k
    · have different : i ≠ k := by rintro rfl; exact omitted used
      exact .inr (.inl (decide_eq_true (by omega)))
    · exact .inl (decide_eq_false hi)

theorem source_nodup (n : Nat) : (source n).Nodup := by
  unfold source
  apply List.nodup_append.mpr
  refine ⟨by simp [headRow,endRow,gateRow],List.nodup_range.map ?_,?_⟩
  · intro i j equal
    have leading := congrArg (fun r : Clause Nat => r.head?.map Prod.fst) equal
    simpa [edge] using leading
  · intro r hr s hs equal
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    subst r
    have not₂ : i+4 ≠ 2 := by omega
    simp [edge,headRow,endRow,gateRow,not₂] at hr

theorem support_lower_bound {g : CNF Nat} {n : Nat} (positive : 0 < n) (sub : g ⊆ source n)
    (no : ¬ ∃ a : Nat → Bool,a 0 = false ∧ a 1 = false ∧ g.eval a = true) : n+4 ≤ g.length := by
  have all : source n ⊆ g := by
    intro r used
    by_contra away
    exact no (missing_row_model positive sub ⟨r,used,away⟩)
  have enough := (source_nodup n).length_le_of_subset all
  simp [source,links] at enough
  omega

theorem binary_before_shortening_sat (n : Nat) (positive : 0 < n) :
    (CrossDenials.smallRows (cofactor (source n) target)).Satisfiable := by
  rw [cofactor_eq]
  have tail : (links n).filter (fun r => decide (r.length ≤ 2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp [edge]
  have first : CrossDenials.smallRows (board n) = [startUnit,endUnit n,gateRow false,gateRow true] := by
    simp only [CrossDenials.smallRows,board,List.filter_append,tail,List.append_nil]
    rfl
  rw [first]
  refine ⟨word (fun i => decide (i = 0)) false false,?_⟩
  simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,startUnit,endUnit,gateRow,word,
    Nat.ne_of_gt positive,show n+4 ≠ 2 by omega,show n+4 ≠ 3 by omega]

theorem original_sat (n : Nat) : (source n).Satisfiable := by
  refine ⟨fun v => v == 0, (CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  simp only [source,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | along
  all_goals try simp [headRow,endRow,gateRow,Clause.eval_cons,Literal.eval]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp along
  simp [edge,Clause.eval_cons,Literal.eval]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Family
