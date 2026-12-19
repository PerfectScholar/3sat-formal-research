import ResidualTernaryBoundaryGridLimit

/-! The grid's explicit batch list is large while its exact phase description is small. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

theorem raw_size (m : Nat) : (raw m).length = 2*m*m := by
  calc
    (raw m).length = (bank m).length := by simp [raw,bank]
    _ = _ := bank_size m

theorem raw_bits (m : Nat) : (encCNF (raw m)).length ≤ (2*m*m)*(72*m+31) := by
  have row (c : Clause Nat) (used : c ∈ raw m) : (BatchBinary.encRow c).length ≤ 36*m+15 := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨⟨i,j,b⟩,inside,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hi,hj⟩ := (coordinates_mem m i j b).mp inside
    have each (l : Literal Nat) (hl : l ∈ literals (triple (i,j,b))) : (BatchBinary.encLit l).length ≤ 6*m+2 := by
      have names : l.1 ≤ 3*m := by
        simp only [literals,triple,List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [leftName,rightName] <;> omega
      rcases l with ⟨v,s⟩
      change v ≤ 3*m at names
      have bound : (encNat v).length ≤ v := length_encNat_eq_size v ▸ Nat.size_le_self v
      simp only [BatchBinary.encLit,length_encPair]
      cases s <;> change 2*(encNat v).length+1+1 ≤ 6*m+2 <;> omega
    have upper := length_encList_le BatchBinary.encLit (literals (triple (i,j,b))) each
    change (BatchBinary.encRow (literals (triple (i,j,b)))).length ≤ 3*(2*(6*m+2)+1) at upper
    omega
  have upper := length_encList_le BatchBinary.encRow (raw m) row
  change (encCNF (raw m)).length ≤ (raw m).length * (2*(36*m+15)+1) at upper
  rwa [raw_size,show 2*(36*m+15)+1 = 72*m+31 by omega] at upper

theorem threshold_list_not_polynomial (c d : Nat) : ∃ m : Nat,
    c*((encCNF (raw m)).length+1)^d < (choices (2*m) (prepare (raw m)).2).length := by
  let m := c+d+104
  let n := 2*m*m
  have large : 104 ≤ m := by dsimp [m]; omega
  have atLeast : 1 ≤ m := by omega
  have growth : 2*m ≤ n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*m) atLeast
  have above : c < n := (show c < 2*m by dsimp [m]; omega).trans_le growth
  have pos : 0 < n := Nat.zero_lt_of_lt above
  have extra : 72*m+31+1 ≤ n := by
    have product : 104*m ≤ n := Nat.mul_le_mul_right m (by omega)
    exact (show 72*m+31+1 ≤ 104*m by omega).trans product
  have code : (encCNF (raw m)).length+1 ≤ n^2 := by
    calc
      _ ≤ n*(72*m+31)+1 := Nat.add_le_add_right (raw_bits m) 1
      _ ≤ n*(72*m+31+1) := calc
        _ ≤ n*(72*m+31)+n := Nat.add_le_add_left pos _
        _ = _ := (Nat.mul_succ n _).symm
      _ ≤ n*n := Nat.mul_le_mul_left n extra
      _ = _ := (pow_two n).symm
  refine ⟨m,?_⟩
  calc
    c*((encCNF (raw m)).length+1)^d ≤ c*(n^2)^d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left code d)
    _ = c*n^(2*d) := by rw [pow_mul]
    _ < n*n^(2*d) := Nat.mul_lt_mul_of_pos_right above (by positivity)
    _ = n^(2*d+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ n^(2*m) := Nat.pow_le_pow_right pos (by dsimp [m]; omega)
    _ ≤ _ := threshold_candidates m

private theorem raw_reads (m : Nat) (a : Assignment) : (raw m).eval a = true ↔
    ∀ i < m, ∀ j < m, ∀ b : Bool, Model (block (i,j,b)) a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i hi j hj b
    have seen := (coordinates_mem m i j b).mpr ⟨hi,hj⟩
    exact (DistinctPrefix.single_model _ _).mpr (h _ (List.mem_map_of_mem (List.mem_map_of_mem seen)))
  · intro h c used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    obtain ⟨⟨i,j,b⟩,cell,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hi,hj⟩ := (coordinates_mem m i j b).mp cell
    exact (DistinctPrefix.single_model _ _).mp (h i hi j hj b)

private theorem opposite_anchor (i j : Nat) (a : Assignment) :
    (∀ b : Bool, Model (block (i,j,b)) a) ↔ a (leftName i) = !(a 0) ∨ a (rightName j) = !(a 0) := by
  simp only [block_model]
  generalize a (leftName i) = x
  generalize a (rightName j) = y
  generalize a 0 = z
  cases x <;> cases y <;> cases z <;> decide

theorem rectangle_exact (m : Nat) (a : Assignment) : (raw m).eval a = true ↔
    (∀ i < m, a (leftName i) = !(a 0)) ∨ (∀ j < m, a (rightName j) = !(a 0)) := by
  rw [raw_reads]
  constructor
  · intro both
    by_cases first : ∀ i < m, a (leftName i) = !(a 0)
    · exact .inl first
    · push Not at first
      obtain ⟨i,hi,missing⟩ := first
      exact .inr (fun j hj => ((opposite_anchor i j a).mp (both i hi j hj)).resolve_left missing)
  · intro sides i hi j hj
    exact (opposite_anchor i j a).mpr (sides.elim (fun h => .inl (h i hi)) (fun h => .inr (h j hj)))

private def arm (m : Nat) (side : Nat → Nat) (b : Bool) : CNF Nat :=
  [(0,b)] :: (List.range m).map fun i => [(side i,!b)]

def compact (m : Nat) : List (CNF Nat) :=
  [arm m leftName false,arm m rightName false,arm m leftName true,arm m rightName true]

private theorem arm_exact (m : Nat) (side : Nat → Nat) (b : Bool) (a : Assignment) :
    (arm m side b).eval a = true ↔ a 0 = b ∧ ∀ i < m, a (side i) = !b := by
  simp [arm,CNF.eval_cons,Clause.eval_cons,CNF.eval_eq_true_iff]

theorem compact_exact (m : Nat) (a : Assignment) :
    (∃ g ∈ compact m, g.eval a = true) ↔ (raw m).eval a = true := by
  rw [rectangle_exact]
  simp only [compact,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,arm_exact]
  cases a 0 <;> simp

theorem compact_budget (m : Nat) : (compact m).length = 4 ∧
    (compact m).flatten.length = 4*(m+1) ∧ ∀ r ∈ (compact m).flatten, r.length = 1 := by
  refine ⟨rfl,?_,?_⟩
  · simp [compact,arm,List.flatten_cons,Nat.mul_succ]
    omega
  · intro r used
    obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp used
    simp only [compact,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rcases List.mem_cons.mp hr with rfl | mapped
    all_goals first | rfl | obtain ⟨_,_,rfl⟩ := List.mem_map.mp mapped; rfl

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid
