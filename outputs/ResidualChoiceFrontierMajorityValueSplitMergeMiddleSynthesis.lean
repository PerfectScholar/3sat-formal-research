import ResidualChoiceFrontierMajorityValueSplitMergeMiddleOrders

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice

open Roles

def seedRow (f : Form) : List Nat → List Nat
  | [a,b,c] => if selected f a then [b,a,c] else if selected f b then [a,b,c] else [a,c,b]
  | r => r

def seed (f : Form) : Form := f.map (seedRow f)

def chooseMiddleOrder (f : Form) : Option Form := Roles.chooseOrder (seed f)

theorem seedRow_perm (f : Form) {r : List Nat} (width : r.length = 3) :
    r.Perm (seedRow f r) := by
  obtain ⟨a,b,c,rfl⟩ := triple_cases width
  by_cases ha : selected f a = true
  · simp only [seedRow,ite_eq_left ha]
    exact List.Perm.swap b a [c]
  by_cases hb : selected f b = true
  · simp [seedRow,ha,hb]
  · simp only [seedRow,ite_eq_right ha,ite_eq_right hb]
    apply List.Perm.cons
    exact List.Perm.swap c b []

theorem seed_rowPerms {f : Form} (width : Triples f) : RowPerms f (seed f) := by
  have build (rows : Form) (sub : rows ⊆ f) : RowPerms rows (rows.map (seedRow f)) := by
    induction rows with
    | nil => exact .nil
    | cons r rs ih =>
      exact .cons (seedRow_perm f (width r (sub List.mem_cons_self)).1)
        (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  exact build f (fun _ h => h)

private theorem reverse_or_same {x z u m v : Nat} (perm : [x,m,z].Perm [u,m,v])
    (um : u ≠ m) (uv : u ≠ v) (mv : m ≠ v) :
    [u,m,v] = [x,m,z] ∨ [u,m,v] = [x,m,z].reverse := by
  have ux : u = x ∨ u = z := by
    have h := perm.mem_iff.mpr (show u ∈ [u,m,v] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim Or.inl (fun h => Or.inr (h.resolve_left um))
  have vx : v = x ∨ v = z := by
    have h := perm.mem_iff.mpr (show v ∈ [u,m,v] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm mv)))
  rcases ux with h | h <;> rcases vx with k | k
  · exact (uv (h.trans k.symm)).elim
  · left
    simp [h,k]
  · right
    simp [h,k]
  · exact (uv (h.trans k.symm)).elim

private theorem seedRow_flip {f : Form} {d : Nat → Value} {r : List Nat} {u m v : Nat}
    (width : Triples f) (seen : r ∈ f) (p : r.Perm [u,m,v])
    (cu : d u = some true) (cm : d m = none) (cv : d v = some false)
    (agrees : ∀ x ∈ names f,d x = none ↔ selected f x = true) :
    [u,m,v] = seedRow f r ∨ [u,m,v] = (seedRow f r).reverse := by
  obtain ⟨a,b,c,rfl⟩ := triple_cases (width r seen).1
  have hperm := (seedRow_perm f (r := [a,b,c]) rfl).symm.trans p
  have distinct (x y : Nat) (diff : d x ≠ d y) : x ≠ y := fun same => diff (congrArg d same)
  have um := distinct u m (by rw [cu,cm]; decide)
  have uv := distinct u v (by rw [cu,cv]; decide)
  have mv := distinct m v (by rw [cm,cv]; decide)
  have onlyMiddle {x : Nat} (hx : x ∈ [a,b,c]) (selectedHere : selected f x = true) : x = m := by
    have mid := (agrees x (row_names seen hx)).mpr selectedHere
    have h := p.mem_iff.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with same | same | same
    · rw [same,cu] at mid
      contradiction
    · exact same
    · rw [same,cv] at mid
      contradiction
  by_cases ha : selected f a = true
  · have same := onlyMiddle (by simp : a ∈ [a,b,c]) ha
    simp only [seedRow,ite_eq_left ha] at hperm ⊢
    rw [same] at hperm ⊢
    exact reverse_or_same hperm um uv mv
  by_cases hb : selected f b = true
  · have same := onlyMiddle (by simp : b ∈ [a,b,c]) hb
    simp only [seedRow,ite_eq_right ha,ite_eq_left hb] at hperm ⊢
    rw [same] at hperm ⊢
    exact reverse_or_same hperm um uv mv
  · have h := p.mem_iff.mpr (show m ∈ [u,m,v] by simp)
    have picked (x : Nat) (hx : x ∈ [a,b,c]) (same : x = m) : selected f x = true :=
      (agrees x (row_names seen hx)).mp (same.symm ▸ cm)
    have same : c = m := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with eq | eq | eq
      · exact (ha (picked a (by simp) eq.symm)).elim
      · exact (hb (picked b (by simp) eq.symm)).elim
      · exact eq.symm
    simp only [seedRow,ite_eq_right ha,ite_eq_right hb] at hperm ⊢
    rw [same] at hperm ⊢
    exact reverse_or_same hperm um uv mv

theorem canonical_seed_flips {f g : Form} {d : Nat → Value} (width : Triples f)
    (rel : RowPerms f g) (directed : Directed g d)
    (agrees : ∀ x ∈ names f,d x = none ↔ selected f x = true) : Flips (seed f) g := by
  have part {xs ys : Form} (p : RowPerms xs ys) (subX : xs ⊆ f) (subY : ys ⊆ g) :
      Flips (xs.map (seedRow f)) ys := by
    induction p with
    | nil => exact .nil
    | @cons r t rs ts head tail ih =>
      obtain ⟨u,m,v,rfl,cu,cm,cv⟩ := directed t (subY List.mem_cons_self)
      exact .cons (seedRow_flip width (subX List.mem_cons_self) head cu cm cv agrees)
        (ih (fun _ h => subX (List.mem_cons_of_mem _ h)) (fun _ h => subY (List.mem_cons_of_mem _ h)))
  exact part rel (fun _ h => h) (fun _ h => h)

private theorem flips_rowPerms {f g : Form} (rel : Flips f g) : RowPerms f g := by
  induction rel with
  | nil => exact .nil
  | @cons a b _ _ head _ ih =>
    apply List.Forall₂.cons _ ih
    rcases head with rfl | rfl
    · exact List.Perm.refl _
    · exact (List.reverse_perm a).symm

private theorem rowPerms_trans {f g h : Form} (pre : RowPerms f g) (post : RowPerms g h) :
    RowPerms f h := by
  induction pre generalizing h with
  | nil => cases post; exact .nil
  | cons head tail ih =>
    cases post with
    | cons next rest => exact .cons (head.trans next) (ih rest)

theorem chooseMiddleOrder_sound {f g : Form} (width : Triples f)
    (hit : chooseMiddleOrder f = some g) : RowPerms f g ∧ Faithful g := by
  obtain ⟨rel,safe⟩ := Roles.chooseOrder_sound hit
  exact ⟨rowPerms_trans (seed_rowPerms width) (flips_rowPerms rel),safe⟩

theorem chooseMiddleOrder_exact {f : Form} (width : Triples f) :
    (∃ g,chooseMiddleOrder f = some g) ↔ ∃ g,RowPerms f g ∧ Faithful g := by
  constructor
  · rintro ⟨g,hit⟩
    exact ⟨g,chooseMiddleOrder_sound width hit⟩
  · intro witness
    obtain ⟨g,d,rel,safe,directed,selected⟩ := (canonical_middle_order_iff width).mp witness
    exact (Roles.chooseOrder_iff (rowPerms_triples (seed_rowPerms width) width)).mpr
      ⟨g,canonical_seed_flips width rel directed selected,safe⟩

theorem chooseMiddleOrder_pointwise {f g : Form} (width : Triples f)
    (hit : chooseMiddleOrder f = some g) (a : Nat → Bool) : Source f a ↔ Lifts g a := by
  obtain ⟨rel,safe⟩ := chooseMiddleOrder_sound width hit
  exact (rowPerms_source rel a).trans (safe a).symm

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice
