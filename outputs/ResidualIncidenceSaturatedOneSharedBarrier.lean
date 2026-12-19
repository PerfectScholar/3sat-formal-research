import ResidualJointBoundaryOneShared
import ResidualIncidenceSaturatedTernaryHull

namespace CanonicalResidual.WideAuxiliary.JointBoundary.OneShared

open Cslib.Logic.PL

set_option maxHeartbeats 850000
set_option maxRecDepth 11000

def Fresh (p : Pair) (x : Nat) : Prop := x ≠ p.shared ∧ x ∉ p.left ∧ x ∉ p.right

def row (p : Pair) (side : Bool) : Clause Nat :=
  (p.shared,hot p side) :: (wing p side).sort.map fun v => (v,p.sign v)

theorem row_exact (p : Pair) (side : Bool) (a : Nat → Bool) :
    (row p side).eval a = true ↔
      a p.shared = hot p side ∨ ∃ v ∈ wing p side,a v = p.sign v := by
  let tail : Clause Nat := (wing p side).sort.map fun v => (v,p.sign v)
  have rest : tail.eval a = true ↔ ∃ v ∈ wing p side,a v = p.sign v := by
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,used,yes⟩
      obtain ⟨v,inside,rfl⟩ := List.mem_map.mp used
      exact ⟨v,(by simpa only [Finset.mem_sort] using inside),yes⟩
    · rintro ⟨v,used,yes⟩
      exact ⟨(v,p.sign v),List.mem_map_of_mem ((by simpa only [Finset.mem_sort] using used)),yes⟩
  change Clause.eval a ((p.shared,hot p side) :: tail) = true ↔ _
  simp [Clause.eval_cons,Literal.eval,Bool.or_eq_true,rest]

private theorem row_width {p : Pair} (shape : Shape p) (side : Bool) :
    (row p side).length = 4 := by
  simp only [row,List.length_cons,List.length_map,Finset.length_sort]
  have cardinal : (wing p side).card = 3 := by cases side <;> simp [wing,shape.1,shape.2.1]
  rw [cardinal]

private theorem row_away {p : Pair} {x : Nat} (fresh : Fresh p x) (side : Bool) :
    ∀ l ∈ row p side, l.1 ≠ x := by
  intro l used same
  rcases List.mem_cons.mp used with rfl | tail
  · exact fresh.1 same.symm
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
    have outside : x ∉ wing p side := by
      cases side
      · exact fresh.2.2
      · exact fresh.2.1
    exact outside (same ▸ (show v ∈ wing p side by simpa only [Finset.mem_sort] using hv))

private def split (x : Nat) (c : Clause Nat) : CNF Nat :=
  [(x,true) :: c.take 2,(x,false) :: c.drop 2]

def source (p : Pair) (x y : Nat) : CNF Nat :=
  split x (row p true) ++ split y (row p false)

private theorem split_eval (x : Nat) (c : Clause Nat) (a : Nat → Bool) :
    (split x c).eval a = true ↔
    (a x = true ∨ Clause.eval a (c.take 2) = true) ∧
    (a x = false ∨ Clause.eval a (c.drop 2) = true) := by
  simp [split,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.or_eq_true,Bool.and_eq_true]

private theorem clause_append (a : Nat → Bool) (r s : Clause Nat) :
    (r ++ s : Clause Nat).eval a = true ↔ r.eval a = true ∨ s.eval a = true := by
  simp only [Clause.eval_eq_true_iff,List.mem_append]
  constructor
  · rintro ⟨l,left | right,eval⟩
    · exact Or.inl ⟨l,left,eval⟩
    · exact Or.inr ⟨l,right,eval⟩
  · rintro (⟨l,h,eval⟩ | ⟨l,h,eval⟩)
    · exact ⟨l,Or.inl h,eval⟩
    · exact ⟨l,Or.inr h,eval⟩

private theorem row_halves (r : Clause Nat) (a : Nat → Bool) :
    r.eval a = true ↔ Clause.eval a (r.take 2) = true ∨ Clause.eval a (r.drop 2) = true := by
  simpa only [List.take_append_drop] using clause_append a (r.take 2) (r.drop 2)

private theorem split_implies (x : Nat) (r : Clause Nat) (a : Nat → Bool)
    (yes : (split x r).eval a = true) : r.eval a = true := by
  have both := (split_eval x r a).mp yes
  apply (row_halves r a).mpr
  cases h : a x <;> simp [h] at both ⊢ <;> tauto

private theorem split_choice (x : Nat) (r : Clause Nat) (a : Nat → Bool) (yes : r.eval a = true)
    (chooses : a x = !(Clause.eval a (r.take 2))) :
    (split x r).eval a = true := by
  have halves := (row_halves r a).mp yes
  apply (split_eval x r a).mpr
  rw [chooses]
  cases first : Clause.eval a (r.take 2) <;> simp_all

private theorem split_width {r : Clause Nat} (large : r.length ≤ 4) (x : Nat) :
    ∀ c ∈ split x r,c.length ≤ 3 := by
  intro c used
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp only [List.length_cons,List.length_take,List.length_drop] <;> omega

theorem source_width {p : Pair} (shape : Shape p) (x y : Nat) :
    ∀ r ∈ source p x y,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with first | second
  · exact split_width (row_width shape true).le x r first
  · exact split_width (row_width shape false).le y r second

theorem source_contains {p : Pair} {x y v : Nat} (used : v ∈ (source p x y).vars) :
    v = x ∨ v = y ∨ v = p.shared ∨ v ∈ p.left ∨ v ∈ p.right := by
  obtain ⟨r,hr,b,literal⟩ := CNF.mem_vars.mp used
  have one {side : Bool} {tag : Nat} {r : Clause Nat} (inSplit : r ∈ split tag (row p side))
      (seen : (v,b) ∈ r) : v = tag ∨ (v,b) ∈ row p side := by
    simp only [split,List.mem_cons,List.not_mem_nil,or_false] at inSplit
    rcases inSplit with rfl | rfl
    · rcases List.mem_cons.mp seen with same | inside
      · exact Or.inl (congrArg Prod.fst same)
      · exact Or.inr ((List.take_sublist ..).subset inside)
    · rcases List.mem_cons.mp seen with same | inside
      · exact Or.inl (congrArg Prod.fst same)
      · exact Or.inr ((List.drop_sublist ..).subset inside)
  have names {side : Bool} (seen : (v,b) ∈ row p side) :
      v = p.shared ∨ v ∈ p.left ∨ v ∈ p.right := by
    rcases List.mem_cons.mp seen with same | inside
    · exact Or.inl (congrArg Prod.fst same)
    · obtain ⟨u,hu,eq⟩ := List.mem_map.mp inside
      have step : u = v := congrArg Prod.fst eq
      subst u
      have contains : v ∈ wing p side := by simpa only [Finset.mem_sort] using hu
      cases side
      · exact Or.inr (Or.inr contains)
      · exact Or.inr (Or.inl contains)
  rcases List.mem_append.mp hr with left | right
  · exact (one left literal).elim Or.inl (fun h => Or.inr (Or.inr (names h)))
  · exact (one right literal).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (names h)))

theorem source_exact {p : Pair} {x y : Nat} (diff : x ≠ y) (fx : Fresh p x) (fy : Fresh p y) :
    RepresentsRelation (source p x y) {x,y} (Target p) := by
  have unaffected (side : Bool) {a b : Nat → Bool} (agree : ∀ v ∉ ({x,y} : Finset Nat), b v = a v) :
      (row p side).eval b = (row p side).eval a :=
    Clause.eval_congr fun l hl => agree _ (by simp [row_away fx side l hl,row_away fy side l hl])
  intro a
  constructor
  · rintro ⟨b,agree,model⟩ side
    rw [source,CNF.eval_append,Bool.and_eq_true] at model
    cases side
    · exact (row_exact p false a).mp ((unaffected false agree).symm ▸ split_implies y _ b model.2)
    · exact (row_exact p true a).mp ((unaffected true agree).symm ▸ split_implies x _ b model.1)
  · intro yes
    let leftBit := !(Clause.eval a ((row p true).take 2))
    let rightBit := !(Clause.eval a ((row p false).take 2))
    let b := Function.update (Function.update a y rightBit) x leftBit
    have agree (v : Nat) (outside : v ∉ ({x,y} : Finset Nat)) : b v = a v := by
      have offX : v ≠ x := fun eq => outside (by simp [eq])
      have offY : v ≠ y := fun eq => outside (by simp [eq])
      simp [b,Function.update_of_ne offX,Function.update_of_ne offY]
    have sameTake (side : Bool) :
        Clause.eval b ((row p side).take 2) = Clause.eval a ((row p side).take 2) := by
      apply Clause.eval_congr
      intro l kept
      have used := (List.take_sublist ..).subset kept
      exact agree _ (by simp [row_away fx side l used,row_away fy side l used])
    have keeps (side : Bool) : (row p side).eval b = true :=
      (unaffected side agree).trans ((row_exact p side a).mpr (yes side))
    have left : (split x (row p true)).eval b = true := split_choice _ _ _ (keeps true)
      (by rw [sameTake true]; simp [b,leftBit])
    have right : (split y (row p false)).eval b = true := split_choice _ _ _ (keeps false)
      (by rw [sameTake false]; simp [b,rightBit,Function.update_of_ne diff.symm])
    exact ⟨b,agree,by rw [source,CNF.eval_append,left,right]; rfl⟩

theorem source_aux_count {x y : Nat} (diff : x ≠ y) : ({x,y} : Finset Nat).card = 2 := by
  simp [diff]

theorem eval_of_empty_extends (g : CNF Nat) (a : Nat → Bool) :
    ExtendsBy g ∅ a ↔ g.eval a = true := by
  constructor
  · rintro ⟨b,same,yes⟩
    have eq : b = a := funext fun v => same _ (by simp)
    exact eq ▸ yes
  · exact fun yes => ⟨a,fun _ _ => rfl,yes⟩

open IncidenceSaturated in
theorem no_direct_projection {p : Pair} (shape : Shape p) {d : Input}
    (width : ∀ r ∈ d.1,r.length ≤ 3)
    (meaning : RepresentsRelation d.1 {d.2.1,d.2.2} (Target p)) :
    BinaryBranches.Direct.compile d = none := by
  cases hit : BinaryBranches.Direct.compile d with
  | none => rfl
  | some g =>
    have exact : RepresentsRelation g ∅ (Target p) := by
      intro a
      rw [eval_of_empty_extends,BinaryBranches.Direct.compile_exact hit a,← meaning a]
      simp [ExtendsBy,pairNames]
    have no := needs_two shape exact (BinaryBranches.Direct.compile_width hit width)
    simp at no

open IncidenceSaturated in
theorem source_direct_declines {p : Pair} (shape : Shape p) {x y : Nat}
    (different : x ≠ y) (fx : Fresh p x) (fy : Fresh p y) :
    BinaryBranches.Direct.compile (source p x y,x,y) = none :=
  no_direct_projection shape (source_width shape x y) (source_exact different fx fy)

end CanonicalResidual.WideAuxiliary.JointBoundary.OneShared
