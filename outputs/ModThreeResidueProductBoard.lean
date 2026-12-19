import ModThreeResidueHullProducts

/-! Emit a single affine test for each ternary residue and deduplicate
its commutative product names before materializing positive witnesses. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board

open Cslib.Logic.PL Cslib.Complexity
open Glue (Cell Valid accepts readCell assemble)

set_option maxHeartbeats 7200000
set_option maxRecDepth 21000

abbrev Key := Nat × Nat
abbrev Variable := Nat ⊕ Key
abbrev Equation := List (Variable × F) × F
abbrev Input := List Key × List Equation

def key (x y : Nat) : Key := if x ≤ y then (x,y) else (y,x)

theorem key_comm (x y : Nat) : key x y = key y x := by
  by_cases h : x = y
  · simp [h]
  · by_cases xy : x ≤ y
    · have nyx : ¬ y ≤ x := fun hy => h (Nat.le_antisymm xy hy)
      simp [key,xy,nyx]
    · simp [key,xy,Nat.le_of_lt (Nat.lt_of_not_ge xy)]

def ports (c : Cell) : List Key := [key c.x c.y,key c.x c.z,key c.y c.z]

def equation (c : Cell) : Equation :=
  let s := (1-2*c.pole : F)
  ([(.inl c.x,s),(.inl c.y,s),(.inl c.z,s),
    (.inr (key c.x c.y),2),(.inr (key c.x c.z),2),(.inr (key c.y c.z),2)],1-c.pole*c.pole)

def compile (cs : List Cell) : Input := ((cs.flatMap ports).dedup,cs.map equation)

def product (a : Nat → Bool) (p : Key) : Bool := a p.1 && a p.2

theorem product_key (a : Nat → Bool) (x y : Nat) :
    product a (key x y) = (a x && a y) := by
  unfold key
  split <;> simp [product,Bool.and_comm]

def evaluate (r : Equation) (a : Nat → Bool) (p : Key → Bool) : F :=
  (r.1.map fun t => t.2 * bit (t.1.elim a p)).sum

def Consistent (q : Input) (a : Nat → Bool) (p : Key → Bool) : Prop :=
  ∀ k ∈ q.1,p k = product a k

def Holds (q : Input) (a : Nat → Bool) (p : Key → Bool) : Prop :=
  ∀ r ∈ q.2,evaluate r a p = r.2

theorem equation_exact (c : Cell) (a : Nat → Bool) (p : Key → Bool)
    (ready : ∀ k ∈ ports c,p k = product a k) :
    evaluate (equation c) a p = (equation c).2 ↔
      Allowed c.pole (a c.x) (a c.y) (a c.z) := by
  have xy := (ready (key c.x c.y) (by simp [ports])).trans (product_key a c.x c.y)
  have xz := (ready (key c.x c.z) (by simp [ports])).trans (product_key a c.x c.z)
  have yz := (ready (key c.y c.z) (by simp [ports])).trans (product_key a c.y c.z)
  have sums : evaluate (equation c) a p =
      (1-2*c.pole)*bit (a c.x) + (1-2*c.pole)*bit (a c.y) + (1-2*c.pole)*bit (a c.z) +
        2*bit (a c.x && a c.y) + 2*bit (a c.x && a c.z) + 2*bit (a c.y && a c.z) := by
    simp only [evaluate,equation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Sum.elim_inl,Sum.elim_inr,xy,xz,yz,add_zero]
    ac_rfl
  rw [sums]
  exact quadratic_accepts c.pole (a c.x) (a c.y) (a c.z)

theorem key_membership {cs : List Cell} {k : Key} :
    k ∈ (compile cs).1 ↔ ∃ c ∈ cs,k ∈ ports c := by
  simp [compile,List.mem_flatMap]

private theorem acceptance_membership (cs : List Cell) (a : Nat → Bool) :
    accepts cs a ↔ ∀ c ∈ cs,Allowed c.pole (a c.x) (a c.y) (a c.z) := by
  constructor
  · intro good c used
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
    simpa only [readCell,List.getD_eq_getElem _ _ hi] using good i hi
  · intro good i hi
    simpa only [readCell,List.getD_eq_getElem _ _ hi] using
      good cs[i] (List.getElem_mem hi)

theorem compile_exact (cs : List Cell) (a : Nat → Bool) :
    (∃ p : Key → Bool,Consistent (compile cs) a p ∧ Holds (compile cs) a p) ↔ accepts cs a := by
  rw [acceptance_membership]
  constructor
  · rintro ⟨p,consistent,model⟩ c hc
    have declared : ∀ k ∈ ports c,p k = product a k := fun k hk =>
      consistent k (key_membership.mpr ⟨c,hc,hk⟩)
    exact (equation_exact c a p declared).mp (model _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · intro good
    refine ⟨product a,fun _ _ => rfl,?_⟩
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact (equation_exact c a _ (fun _ _ => rfl)).mpr (good c hc)

theorem compile_matches_assembly {n : Nat} {cs : List Cell} (valid : Valid n cs) :
    (∃ (a : Nat → Bool) (p : Key → Bool),Consistent (compile cs) a p ∧ Holds (compile cs) a p) ↔
      (assemble n cs).OneSatisfiable :=
  (exists_congr (compile_exact cs)).trans (Glue.assembled_exact valid).symm

theorem compile_size (cs : List Cell) :
    (compile cs).1.length ≤ 3 * cs.length ∧ (compile cs).2.length = cs.length ∧
      ∀ r ∈ (compile cs).2,r.1.length = 6 := by
  have raw : (cs.flatMap ports).length = 3 * cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [ports,ih,Nat.mul_succ]
  refine ⟨?_,by simp [compile],?_⟩
  · change (cs.flatMap ports).dedup.length ≤ _
    exact (List.Sublist.length_le (List.dedup_sublist _)).trans_eq raw
  · intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    rfl

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board
