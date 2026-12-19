import ResidualPairClauseSignSplitScope

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1800000

abbrev Slot := Option L × SignedEdge

def vertex (region index : Nat) : Nat := 8*region+index

def atEdge (region left right : Nat) : Edge := (vertex region left,vertex region right)

def blockRegion (i : Nat) : Nat := 3*i

def triangle (region : Nat) (c : Clause Nat) : List Slot :=
  [(c[0]?,(atEdge region 0 1,true)),
   (c[1]?,(atEdge region 1 2,false)),
   (c[2]?,(atEdge region 0 2,false))]

def theta (region : Nat) (x y head : Option L) : List Slot :=
  [(head,(atEdge region 0 1,true)),
   (x,(atEdge region 0 2,false)),
   (y,(atEdge region 0 3,false)),
   (none,(atEdge region 1 2,false)),
   (none,(atEdge region 1 3,false))]

def localSlots (b : ClauseBlock) (i : Nat) : List Slot :=
  match b.2 with
  | none => triangle (blockRegion i) b.1
  | some c => theta (blockRegion i) b.1[0]? c[0]? b.1[1]?

def on (a : Assignment) (l : Option L) : Bool := (l.map (Literal.eval a)).getD false

def Kept (a : Assignment) (p : Potential) (ss : List Slot) : Prop :=
  ∀ s ∈ ss, on a s.1 = false → edgeBit p s.2.1 = s.2.2

private theorem vertex_mod (region : Nat) {k : Nat} (small : k < 8) : vertex region k % 8 = k := by
  unfold vertex
  omega

theorem vertex_region (region : Nat) {k : Nat} (small : k < 8) : vertex region k / 8 = region := by
  unfold vertex
  omega

private theorem triangle_bits (u v w A B C : Bool) :
    ((A = false → (u ^^ v) = true) ∧ (B = false → (v ^^ w) = false) ∧
      (C = false → (u ^^ w) = false)) → (A || B || C) = true := by
  revert u v w A B C
  decide

private theorem triangle_fill (A B C : Bool) :
    (A || B || C) = true → ((A = false → (false ^^ !A) = true) ∧
      (B = false → ((!A) ^^ (!A && !B)) = false) ∧
      (C = false → (false ^^ (!A && !B)) = false)) := by
  revert A B C
  decide

theorem triangle_exact (region : Nat) (c : Clause Nat) (a : Assignment) :
    (∃ p, Kept a p (triangle region c)) ↔ (on a c[0]? || on a c[1]? || on a c[2]?) = true := by
  let A := on a c[0]?
  let B := on a c[1]?
  let C := on a c[2]?
  constructor
  · rintro ⟨p,h⟩
    have left := h _ (by simp [triangle] : (c[0]?,(atEdge region 0 1,true)) ∈ triangle region c)
    have mid := h _ (by simp [triangle] : (c[1]?,(atEdge region 1 2,false)) ∈ triangle region c)
    have right := h _ (by simp [triangle] : (c[2]?,(atEdge region 0 2,false)) ∈ triangle region c)
    exact triangle_bits (p (vertex region 0)) (p (vertex region 1)) (p (vertex region 2)) A B C ⟨left,mid,right⟩
  · intro truth
    let p (v : Nat) := if v%8 = 1 then !A else if v%8 = 2 then !A && !B else false
    have v₀ : p (vertex region 0) = false := by simp [p,vertex_mod region (by decide : 0 < 8)]
    have v₁ : p (vertex region 1) = !A := by simp [p,vertex_mod region (by decide : 1 < 8)]
    have v₂ : p (vertex region 2) = (!A && !B) := by simp [p,vertex_mod region (by decide : 2 < 8)]
    obtain ⟨left,mid,right⟩ := triangle_fill A B C truth
    refine ⟨p,fun s hs => ?_⟩
    simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [atEdge,edgeBit,v₀,v₁,v₂] <;> assumption

private theorem theta_bits (u v w t A B H : Bool) :
    ((H = false → (u ^^ v) = true) ∧ (A = false → (u ^^ w) = false) ∧
      (B = false → (u ^^ t) = false) ∧ (v ^^ w) = false ∧ (v ^^ t) = false) →
      ((A || H) && (B || H)) = true := by
  revert u v w t A B H
  decide

private theorem theta_fill (A B H : Bool) :
    ((A || H) && (B || H)) = true →
    ((H = false → (false ^^ !H) = true) ∧ (A = false → (false ^^ !H) = false) ∧
      (B = false → (false ^^ !H) = false) ∧ ((!H) ^^ (!H)) = false) := by
  revert A B H
  decide

theorem theta_exact (region : Nat) (x y head : Option L) (a : Assignment) :
    (∃ p, Kept a p (theta region x y head)) ↔ ((on a x || on a head) && (on a y || on a head)) = true := by
  let A := on a x
  let B := on a y
  let H := on a head
  constructor
  · rintro ⟨p,h⟩
    have edge₀ := h _ (by simp [theta] : (head,(atEdge region 0 1,true)) ∈ theta region x y head)
    have edge₁ := h _ (by simp [theta] : (x,(atEdge region 0 2,false)) ∈ theta region x y head)
    have edge₂ := h _ (by simp [theta] : (y,(atEdge region 0 3,false)) ∈ theta region x y head)
    have edge₃ := h _ (by simp [theta] : (none,(atEdge region 1 2,false)) ∈ theta region x y head) rfl
    have edge₄ := h _ (by simp [theta] : (none,(atEdge region 1 3,false)) ∈ theta region x y head) rfl
    exact theta_bits (p (vertex region 0)) (p (vertex region 1)) (p (vertex region 2))
      (p (vertex region 3)) A B H ⟨edge₀,edge₁,edge₂,edge₃,edge₄⟩
  · intro truth
    let p (v : Nat) := if v%8 = 0 then false else !H
    have v₀ : p (vertex region 0) = false := by simp [p,vertex_mod region (by decide : 0 < 8)]
    have v₁ : p (vertex region 1) = !H := by simp [p,vertex_mod region (by decide : 1 < 8)]
    have v₂ : p (vertex region 2) = !H := by simp [p,vertex_mod region (by decide : 2 < 8)]
    have v₃ : p (vertex region 3) = !H := by simp [p,vertex_mod region (by decide : 3 < 8)]
    obtain ⟨shared,left,right,fixed⟩ := theta_fill A B H truth
    refine ⟨p,fun s hs => ?_⟩
    simp only [theta,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [atEdge,edgeBit,v₀,v₁,v₂,v₃]
    · exact shared
    · exact left
    · exact right
    · exact fun _ => fixed
    · exact fun _ => fixed

private theorem eval_three (c : Clause Nat) (a : Assignment) (width : c.length ≤ 3) :
    c.eval a = (on a c[0]? || on a c[1]? || on a c[2]?) := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  · rfl
  · simp [on,Clause.eval_cons,Clause.eval_nil]
  · simp [on,Clause.eval_cons,Clause.eval_nil]
  · simp [on,Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]
  · simp at width
    omega

theorem local_exact {b : ClauseBlock} (shape : PairForm b) (i : Nat) (a : Assignment) :
    (∃ p, Kept a p (localSlots b i)) ↔ (rows b).eval a = true := by
  rcases shape with ⟨single,width⟩ | ⟨x,y,l,rfl⟩
  · have eq : rows b = [b.1] := by simp [rows,single]
    simp only [localSlots,single]
    rw [triangle_exact,eq]
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,eval_three _ _ width]
  · simp only [localSlots,rows,Option.toList_some,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
    change (∃ p, Kept a p (theta (blockRegion i) (some x) (some y) (some l))) ↔ _
    rw [theta_exact]
    simp [on,Clause.eval_cons,Clause.eval_nil]

theorem local_region {b : ClauseBlock} {i : Nat} {s : Slot} (used : s ∈ localSlots b i) :
    s.2.1.1/8 = blockRegion i ∧ s.2.1.2/8 = blockRegion i := by
  unfold localSlots at used
  split at used
  · simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> exact ⟨vertex_region _ (by decide),vertex_region _ (by decide)⟩
  · simp only [theta,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨vertex_region _ (by decide),vertex_region _ (by decide)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
