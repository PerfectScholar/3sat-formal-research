import AffineConditionalSyndromeSharedCutAdmission

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree

open Cslib Cslib.BitString

set_option maxHeartbeats 1700000

inductive Tree where
  | leaf (row : Options)
  | fork (left right : Tree)

def Tree.blocks : Tree → Blocks
  | .leaf row => [row]
  | .fork left right => left.blocks ++ right.blocks

/-- A subtree only retains sums that can be completed in the span of all its outside blocks. -/
def Tree.table (cap : Nat) (target : Bits) (outside : Blocks) : Tree → Option Options
  | .leaf row => limit cap target [zeroWord target] row outside
  | .fork left right => do
    let a ← left.table cap target (right.blocks ++ outside)
    let b ← right.table cap target (left.blocks ++ outside)
    limit cap target a b outside

def Matches (target : Bits) (inside outside : Blocks) (rows : Options) : Prop :=
  ∀ z : Word target.length,
    (∃ x ∈ rows, ofList target.length x = z) ↔
      z ∈ choices target.length inside ∧
        z + ofList target.length target ∈ span target.length outside.flatten

private theorem leaf_matches (target : Bits) (row : Options) (outside : Blocks) :
    Matches target [row] outside (advance target [zeroWord target] row outside) := by
  intro z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨⟨x,hx,u,hu,rfl⟩,compatible⟩ := advance_spec.mp hw
    obtain rfl := List.mem_singleton.mp hu
    refine ⟨⟨x,hx,0,rfl,?_⟩,compatible⟩
    rw [ofList_listXor_pair,read_zero,zero_add,add_zero]
  · rintro ⟨⟨x,hx,y,hy,rfl⟩,compatible⟩
    have zero : y = 0 := hy
    have read : ofList target.length (listXor target.length [zeroWord target,x]) =
        ofList target.length x + y := by rw [ofList_listXor_pair,read_zero,zero,zero_add,add_zero]
    refine ⟨_,advance_spec.mpr ⟨⟨x,hx,zeroWord target,by simp,rfl⟩,?_⟩,read⟩
    rwa [read]

theorem join_matches {target : Bits} {left right outside : Blocks} {a b : Options}
    (leftExact : Matches target left (right ++ outside) a)
    (rightExact : Matches target right (left ++ outside) b) :
    Matches target (left ++ right) outside (advance target a b outside) := by
  intro z
  rw [Occurrence.choices_append]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨⟨y,hy,x,hx,rfl⟩,compatible⟩ := advance_spec.mp hw
    exact ⟨⟨_,(leftExact _).mp ⟨x,hx,rfl⟩ |>.1,
      _,(rightExact _).mp ⟨y,hy,rfl⟩ |>.1,(ofList_listXor_pair ..).symm⟩,compatible⟩
  · rintro ⟨⟨x,hx,y,hy,rfl⟩,compatible⟩
    let t := ofList target.length target
    have xEq : x + t = y + ((x+y)+t) := by
      calc
        _ = (y+y)+(x+t) := by rw [FiberMass.vector_double,zero_add]
        _ = _ := by abel
    have yEq : y + t = x + ((x+y)+t) := by
      calc
        _ = (x+x)+(y+t) := by rw [FiberMass.vector_double,zero_add]
        _ = _ := by abel
    have child {inner : Blocks} {w : Word target.length} (member : w ∈ choices target.length inner) :
        w + ((x+y)+t) ∈ span target.length (inner ++ outside).flatten := by
      rw [List.flatten_append]
      exact (span _ _).add_mem
        (span_mono _ (fun _ => List.mem_append_left _) (choices_span member))
        (span_mono _ (fun _ => List.mem_append_right _) compatible)
    obtain ⟨xa,usedA,readA⟩ := (leftExact x).mpr ⟨hx,xEq ▸ child hy⟩
    obtain ⟨yb,usedB,readB⟩ := (rightExact y).mpr ⟨hy,yEq ▸ child hx⟩
    have read : ofList target.length (listXor target.length [xa,yb]) = x+y := by
      rw [ofList_listXor_pair,readA,readB]
    refine ⟨_,advance_spec.mpr ⟨⟨yb,usedB,xa,usedA,rfl⟩,?_⟩,read⟩
    rwa [read]

theorem Tree.table_exact {cap : Nat} {target : Bits} {outside : Blocks}
    {tree : Tree} {rows : Options} (ok : tree.table cap target outside = some rows) :
    Matches target tree.blocks outside rows ∧ rows.length ≤ cap ∧
      ∀ w ∈ rows, w.length = target.length := by
  induction tree generalizing outside rows with
  | leaf row =>
    obtain ⟨rfl,small⟩ := limit_some ok
    exact ⟨leaf_matches target row outside,small,fun _ => advance_width⟩
  | fork left right leftExact rightExact =>
    cases a : left.table cap target (right.blocks ++ outside) with
    | none => simp [Tree.table,a] at ok
    | some xs =>
      cases b : right.table cap target (left.blocks ++ outside) with
      | none => simp [Tree.table,a,b] at ok
      | some ys =>
        have result : limit cap target xs ys outside = some rows := by
          simpa [Tree.table,a,b] using ok
        obtain ⟨rfl,small⟩ := limit_some result
        exact ⟨join_matches (leftExact a).1 (rightExact b).1,small,fun _ => advance_width⟩

def Tree.bounded (k m : Nat) (outside : Blocks) : Tree → Prop
  | .leaf row => cutRank (span m row) (span m outside.flatten) ≤ k
  | .fork left right =>
    cutRank (span m (left.blocks ++ right.blocks).flatten) (span m outside.flatten) ≤ k ∧
      left.bounded k m (right.blocks ++ outside) ∧
      right.bounded k m (left.blocks ++ outside)

private theorem bound_next {target : Bits} {left right : Options} {inside outside : Blocks}
    (correct : Matches target inside outside (advance target left right outside)) :
    (advance target left right outside).length ≤
      2 ^ cutRank (span target.length inside.flatten) (span target.length outside.flatten) :=
  cut_count (advance_nodup ..) (fun _ => advance_width) _ _
    (fun w used => choices_span ((correct _).mp ⟨w,used,rfl⟩).1)
    (fun w used => ((correct _).mp ⟨w,used,rfl⟩).2)

theorem Tree.table_within_bound {cap k : Nat} {target : Bits} {outside : Blocks} {tree : Tree}
    (fits : 2 ^ k ≤ cap) (bounded : tree.bounded k target.length outside) :
    ∃ rows, tree.table cap target outside = some rows := by
  induction tree generalizing outside with
  | leaf row =>
    have rankLe : cutRank (span target.length [row].flatten) (span target.length outside.flatten) ≤ k := by
      simpa [Tree.bounded] using bounded
    have size := (bound_next (leaf_matches target row outside)).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) rankLe).trans fits)
    exact ⟨advance target [zeroWord target] row outside,by simp [Tree.table,limit,size]⟩
  | fork left right ihl ihr =>
    obtain ⟨rankLe,l,r⟩ := bounded
    obtain ⟨a,ha⟩ := ihl l
    obtain ⟨b,hb⟩ := ihr r
    have size := (bound_next (join_matches (Tree.table_exact ha).1 (Tree.table_exact hb).1)).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) rankLe).trans fits)
    exact ⟨advance target a b outside,by simp [Tree.table,ha,hb,limit,size]⟩

def Tree.attempt (cap : Nat) (target : Bits) (tree : Tree) : Option Bool :=
  (tree.table cap target []).map (fun xs => xs.contains target)

theorem Tree.attempt_sound {cap : Nat} {target : Bits} {tree : Tree} {v : Bool}
    (out : tree.attempt cap target = some v) : v = true ↔ RePair.HasSum (target,tree.blocks) := by
  cases rows : tree.table cap target [] with
  | none => simp [Tree.attempt,rows] at out
  | some ws =>
    obtain ⟨correct,_,width⟩ := Tree.table_exact rows
    have eq : ws.contains target = v := by simpa [Tree.attempt,rows] using out
    have close : ofList target.length target + ofList target.length target ∈ span target.length [].flatten := by
      rw [FiberMass.vector_double]
      exact (span target.length []).zero_mem
    have same : target ∈ ws ↔ ∃ x ∈ ws, ofList target.length x = ofList target.length target := by
      refine ⟨fun used => ⟨_,used,rfl⟩,?_⟩
      rintro ⟨x,used,read⟩
      have value : x = target := by rw [← ofFn_ofList (width x used),read,ofFn_ofList rfl]
      exact value ▸ used
    rw [← eq,List.contains_iff_mem,same,correct]
    exact and_iff_left close

theorem Tree.attempt_within_bound {cap k : Nat} {target : Bits} {tree : Tree}
    (fits : 2 ^ k ≤ cap) (bounded : tree.bounded k target.length []) :
    ∃ v, tree.attempt cap target = some v := by
  obtain ⟨rows,h⟩ := Tree.table_within_bound fits bounded
  exact ⟨rows.contains target,by simp [Tree.attempt,h]⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree
