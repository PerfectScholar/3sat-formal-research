import ResidualChoiceFrontierMajorityValueSplitMergeOrderNative

/-! Local link rectangles and the equalities forced by shared pairs of names. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice

open Roles (Triples triple_cases)

def names (f : Form) : List Nat := f.flatten.dedup

def Link (f : Form) (x u v : Nat) : Prop :=
  x ≠ u ∧ x ≠ v ∧ u ≠ v ∧ ∃ r ∈ f,x ∈ r ∧ u ∈ r ∧ v ∈ r

def link (f : Form) (x u v : Nat) : Bool :=
  x != u && x != v && u != v && f.any (fun r => r.contains x && r.contains u && r.contains v)

theorem link_iff {f : Form} {x u v : Nat} : link f x u v = true ↔ Link f x u v := by
  simp [link,Link,List.any_eq_true,Bool.and_eq_true,and_assoc]

theorem Link.swap {f : Form} {x u v : Nat} (h : Link f x u v) : Link f x v u := by
  obtain ⟨xu,xv,uv,r,hr,hx,hu,hv⟩ := h
  exact ⟨xv,xu,uv.symm,r,hr,hx,hv,hu⟩

theorem Link.rotate {f : Form} {x u v : Nat} (h : Link f x u v) : Link f u v x := by
  obtain ⟨xu,xv,uv,r,hr,hx,hu,hv⟩ := h
  exact ⟨uv,xu.symm,xv.symm,r,hr,hu,hv,hx⟩

theorem link_names {f : Form} {x u v : Nat} (h : Link f x u v) :
    x ∈ names f ∧ u ∈ names f ∧ v ∈ names f := by
  obtain ⟨_,_,_,r,hr,hx,hu,hv⟩ := h
  exact ⟨List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,hr,hx⟩),
    List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,hr,hu⟩),
    List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,hr,hv⟩)⟩

theorem link_of_row {f : Form} {a b c : Nat} (width : Triples f) (h : [a,b,c] ∈ f) :
    Link f a b c := by
  have unique := (width _ h).2
  simp [List.nodup_cons] at unique
  exact ⟨unique.1.1,unique.1.2,unique.2,_,h,by simp,by simp,by simp⟩

theorem link_contains_row {f : Form} (width : Triples f) {x u v : Nat} (l : Link f x u v) :
    ∃ r ∈ f,r.Perm [x,u,v] := by
  obtain ⟨xu,xv,uv,r,hr,hx,hu,hv⟩ := l
  have small : [x,u,v].Nodup := by simp [xu,xv,uv]
  have sub : [x,u,v] ⊆ r := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  obtain ⟨w,perm,part⟩ := List.subperm_iff.mp (small.subperm sub)
  have same : [x,u,v] = w := part.eq_of_length_le (by rw [perm.length_eq,(width r hr).1]; exact le_rfl)
  exact ⟨r,hr,same.symm ▸ perm.symm⟩

def Neighbor (f : Form) (x u : Nat) : Prop := ∃ v,Link f x u v

def neighbor (f : Form) (x u : Nat) : Bool := (names f).any (link f x u)

theorem neighbor_iff {f : Form} {x u : Nat} : neighbor f x u = true ↔ Neighbor f x u := by
  simp only [neighbor,List.any_eq_true,link_iff,Neighbor]
  constructor
  · rintro ⟨v,_,h⟩
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨v,(link_names h).2.2,h⟩

def Sides (f : Form) (m : Nat) (d : Nat → Bool) : Prop :=
  ∀ u v,Neighbor f m u → Neighbor f m v → (Link f m u v ↔ d u ≠ d v)

def checksSides (f : Form) (m a : Nat) : Bool :=
  (names f).all fun u => (names f).all fun v =>
    !(neighbor f m u) || !(neighbor f m v) ||
      (link f m u v == (link f m a u != link f m a v))

def middleCandidate (f : Form) (m : Nat) : Bool := (names f).any (checksSides f m)

private theorem check_route {f : Form} {m a : Nat} :
    checksSides f m a = true ↔ Sides f m (link f m a) := by
  have eq (u v : Nat) :
      (link f m u v == (link f m a u != link f m a v)) = true ↔
        (Link f m u v ↔ link f m a u ≠ link f m a v) := by
    rw [beq_iff_eq,Bool.eq_iff_iff,link_iff,bne_iff_ne]
  constructor
  · intro ready u v hu hv
    obtain ⟨_,proofU⟩ := hu
    obtain ⟨_,proofV⟩ := hv
    have decision := List.all_eq_true.mp (List.all_eq_true.mp ready u (link_names proofU).2.1)
      v (link_names proofV).2.1
    change (!(neighbor f m u) || !(neighbor f m v) || _) = true at decision
    rw [neighbor_iff.mpr ⟨_,proofU⟩,neighbor_iff.mpr ⟨_,proofV⟩] at decision
    exact (eq u v).mp decision
  · intro d
    apply List.all_eq_true.mpr
    intro u _
    apply List.all_eq_true.mpr
    intro v _
    cases x : neighbor f m u <;> cases y : neighbor f m v
    · simp
    · simp
    · simp
    · have on := (eq u v).mpr (d u v (neighbor_iff.mp x) (neighbor_iff.mp y))
      simp [on]

theorem middleCandidate_sound {f : Form} {m : Nat} (hit : middleCandidate f m = true) :
    ∃ d : Nat → Bool,Sides f m d := by
  obtain ⟨a,_,works⟩ := List.any_eq_true.mp hit
  exact ⟨link f m a,check_route.mp works⟩

theorem middleCandidate_complete {f : Form} {m a : Nat} {d : Nat → Bool}
    (hc : Neighbor f m a) (h : Sides f m d) : middleCandidate f m = true := by
  obtain ⟨v,here⟩ := hc
  apply List.any_eq_true.mpr
  refine ⟨a,(link_names here).2.1,check_route.mpr ?_⟩
  intro u w hu hw
  rw [h u w hu hw]
  have color (x : Nat) (hx : Neighbor f m x) : link f m a x = (d a != d x) :=
    Bool.eq_iff_iff.mpr ((link_iff.trans (h a x ⟨v,here⟩ hx)).trans bne_iff_ne.symm)
  rw [color u hu,color w hw]
  cases d a <;> cases d u <;> cases d w <;> decide

def pairs (f : Form) : List (Nat × Nat) := (names f).flatMap fun u => (names f).map fun v => (u,v)

theorem pairs_iff {f : Form} {u v : Nat} : (u,v) ∈ pairs f ↔ u ∈ names f ∧ v ∈ names f := by
  simp [pairs,List.mem_flatMap,List.mem_map]

def aliasedByPair (f : Form) (x y : Nat) : Bool :=
  (pairs f).any fun p => link f x p.1 p.2 && link f y p.1 p.2

def aliasEdges (f : Form) : Edges := (pairs f).filter fun p => aliasedByPair f p.1 p.2
def Alias (f : Form) := Walk (aliasEdges f)

theorem alias_edge_iff {f : Form} {x y : Nat} :
    (x,y) ∈ aliasEdges f ↔ ∃ u v,Link f x u v ∧ Link f y u v := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,_,passed⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
    exact ⟨u,v,link_iff.mp (Bool.and_eq_true_iff.mp passed).1,
      link_iff.mp (Bool.and_eq_true_iff.mp passed).2⟩
  · rintro ⟨u,v,lx,ly⟩
    exact List.mem_filter.mpr ⟨pairs_iff.mpr ⟨(link_names lx).1,(link_names ly).1⟩,
      List.any_eq_true.mpr ⟨(u,v),pairs_iff.mpr (link_names lx).2,
        Bool.and_eq_true_iff.mpr ⟨link_iff.mpr lx,link_iff.mpr ly⟩⟩⟩

theorem share_pair_alias {f : Form} {x y u v : Nat}
    (xRow : Link f x u v) (yRow : Link f y u v) : Alias f x y :=
  Relation.ReflTransGen.single (.inl (alias_edge_iff.mpr ⟨u,v,xRow,yRow⟩))

theorem alias_symmetric (f : Form) {x y : Nat} (h : Alias f x y) : Alias f y x := by
  induction h with
  | refl => exact .refl
  | @tail u v _ e ih =>
    have reverse : Arc (aliasEdges f) v u := Or.symm e
    exact (Relation.ReflTransGen.single reverse).trans ih

theorem middle_link_align {f : Form} {m u v u' v' : Nat} (candidate : middleCandidate f m = true)
    (first : Link f m u v) (last : Link f m u' v') :
    (Alias f u u' ∧ Alias f v v') ∨ (Alias f u v' ∧ Alias f v u') := by
  obtain ⟨d,side⟩ := middleCandidate_sound candidate
  have um : Neighbor f m u := ⟨v,first⟩
  have vm : Neighbor f m v := ⟨u,first.swap⟩
  have un : Neighbor f m u' := ⟨v',last⟩
  have vn : Neighbor f m v' := ⟨u',last.swap⟩
  have firstColor := (side u v um vm).mp first
  have lastColor := (side u' v' un vn).mp last
  have aligned {a b : Nat} (one : Neighbor f m a) (two : Neighbor f m b)
      (toLast : Link f m a b) (same : d u = d a) :
      Alias f u a ∧ Alias f v b := by
    have aOppB := (side a b one two).mp toLast
    have cross : Link f m u b := (side u b um two).mpr (same.symm ▸ aOppB)
    exact ⟨share_pair_alias cross.rotate toLast.rotate,
      share_pair_alias first.swap.rotate cross.swap.rotate⟩
  by_cases same : d u = d u'
  · exact .inl (aligned un vn last same)
  · have twisted : d u = d v' := by
      cases h : d u <;> cases hu : d u' <;> cases hv : d v' <;>
        simp [h,hu,hv] at same lastColor ⊢
    exact .inr (aligned vn un last.swap twisted)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice
