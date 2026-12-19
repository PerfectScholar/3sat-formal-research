import ResidualChoiceFrontierMajorityValueSplitMergeMiddleLinks

/-! Every class eligible for the middle role sees a single unordered triple of classes. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice

open Roles (Triples triple_cases)

def view (f : Form) (x : Nat) : Option Nat :=
  (names f).find? (connected (aliasEdges f) x)
def representative (f : Form) (x : Nat) : Nat := (view f x).getD x

private theorem view_visible {f : Form} {x : Nat} (used : x ∈ names f) : ∃ r,view f x = some r := by
  cases h : view f x with
  | none =>
    have h' := (List.find?_eq_none.mp h) x used
    exact (h' ((connected_exact _ _ _).mpr .refl)).elim
  | some r => exact ⟨r,rfl⟩

theorem representative_alias (f : Form) (x : Nat) : Alias f x (representative f x) := by
  cases h : view f x with
  | none =>
    rw [representative,h]
    exact .refl
  | some r =>
    have hit : connected (aliasEdges f) x r = true := List.find?_some h
    rw [representative,h]
    exact (connected_exact _ _ _).mp hit

theorem representative_named {f : Form} {x : Nat} (used : x ∈ names f) :
    representative f x ∈ names f := by
  obtain ⟨r,hr⟩ := view_visible used
  simpa [representative,hr] using (List.mem_of_find?_eq_some hr : r ∈ names f)

theorem representative_agrees {f : Form} {x y : Nat} (hx : x ∈ names f) (same : Alias f x y) :
    representative f x = representative f y := by
  have equalView : view f x = view f y := by
    apply List.find?_congr
    intro v _
    apply Bool.eq_iff_iff.mpr
    rw [connected_exact,connected_exact]
    exact ⟨fun h => (alias_symmetric f same).trans h,fun h => same.trans h⟩
  obtain ⟨r,hr⟩ := view_visible hx
  simp [representative,hr,← equalView]

theorem representative_identifies {f : Form} {x y : Nat}
    (same : representative f x = representative f y) : Alias f x y := by
  have a := representative_alias f x
  have b := alias_symmetric f (representative_alias f y)
  rw [← same] at b
  exact a.trans b

def classCandidate (f : Form) (q : Nat) : Bool :=
  (names f).all fun v => !(representative f v == q) || middleCandidate f v
def hasClass (f : Form) (r : List Nat) (q : Nat) : Bool :=
  r.any fun v => representative f v == q
def pick (f : Form) (r : List Nat) : Option Nat :=
  (names f).find? fun q => classCandidate f q && hasClass f r q

theorem classCandidate_iff {f : Form} {q : Nat} : classCandidate f q = true ↔
    ∀ v ∈ names f,representative f v = q → middleCandidate f v = true := by
  simp [classCandidate,List.all_eq_true,or_iff_not_imp_left]

theorem hasClass_iff {f : Form} {r : List Nat} {q : Nat} :
    hasClass f r q = true ↔ ∃ x ∈ r,representative f x = q := by
  simp [hasClass,List.any_eq_true]

theorem pick_read {f : Form} {r : List Nat} {q : Nat} (h : pick f r = some q) :
    q ∈ names f ∧ classCandidate f q = true ∧ hasClass f r q = true := by
  change (names f).find? (fun q => classCandidate f q && hasClass f r q) = some q at h
  have test := List.find?_some (p := fun q => classCandidate f q && hasClass f r q) h
  exact ⟨List.mem_of_find?_eq_some h,(Bool.and_eq_true_iff.mp test).1,(Bool.and_eq_true_iff.mp test).2⟩

theorem pick_exists {f : Form} {r : List Nat} {q : Nat} (live : q ∈ names f)
    (pass : classCandidate f q = true) (here : hasClass f r q = true) : ∃ x,pick f r = some x := by
  cases h : pick f r with
  | none => exact ((List.find?_eq_none.mp h) q live (Bool.and_eq_true_iff.mpr ⟨pass,here⟩)).elim
  | some x => exact ⟨x,rfl⟩

def SameClasses (f : Form) (r s : List Nat) : Prop := ∀ q,hasClass f r q = hasClass f s q

theorem pick_same {f : Form} {r s : List Nat} (h : SameClasses f r s) : pick f r = pick f s := by
  apply List.find?_congr
  intro q _
  simp [h q]

theorem row_names {f : Form} {r : List Nat} (seen : r ∈ f) {x : Nat} (used : x ∈ r) :
    x ∈ names f := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,seen,used⟩)

theorem row_through {f : Form} (width : Triples f) {r : List Nat} (seen : r ∈ f)
    {x : Nat} (used : x ∈ r) : ∃ u v,Link f x u v ∧
      ∀ z,z ∈ r ↔ z = x ∨ z = u ∨ z = v := by
  obtain ⟨a,b,c,rfl⟩ := triple_cases (width r seen).1
  have l := link_of_row width seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with eq | eq | eq
  · subst x
    exact ⟨b,c,l,fun z => by simp⟩
  · subst x
    exact ⟨c,a,l.rotate,fun z => by simp; tauto⟩
  · subst x
    exact ⟨a,b,l.rotate.rotate,fun z => by simp; tauto⟩

private theorem classes_of_view {f : Form} {r : List Nat} {x u v : Nat}
    (showRow : ∀ z,z ∈ r ↔ z = x ∨ z = u ∨ z = v) (q : Nat) :
    hasClass f r q = true ↔
      representative f x = q ∨ representative f u = q ∨ representative f v = q := by
  rw [hasClass_iff]
  constructor
  · rintro ⟨z,used,h⟩
    rcases (showRow z).mp used with rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · intro h
    rcases h with hit | hit | hit
    · exact ⟨x,(showRow x).mpr (.inl rfl),hit⟩
    · exact ⟨u,(showRow u).mpr (.inr (.inl rfl)),hit⟩
    · exact ⟨v,(showRow v).mpr (.inr (.inr rfl)),hit⟩

theorem candidate_same_classes {f : Form} (width : Triples f) {x : Nat}
    (good : middleCandidate f x = true) {r s : List Nat} (hr : r ∈ f) (hs : s ∈ f)
    (xr : x ∈ r) (xs : x ∈ s) : SameClasses f r s := by
  obtain ⟨u,v,l1,first⟩ := row_through width hr xr
  obtain ⟨a,b,l2,second⟩ := row_through width hs xs
  intro q
  apply Bool.eq_iff_iff.mpr
  rw [classes_of_view first,classes_of_view second]
  rcases middle_link_align good l1 l2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [representative_agrees (link_names l1).2.1 h1,representative_agrees (link_names l1).2.2 h2]
  · rw [representative_agrees (link_names l1).2.1 h1,representative_agrees (link_names l1).2.2 h2]
    exact Iff.rfl.or or_comm

theorem class_candidate_same_classes {f : Form} (width : Triples f) {x y : Nat}
    {r s : List Nat} (hr : r ∈ f) (hs : s ∈ f) (xr : x ∈ r) (ys : y ∈ s)
    (same : Alias f x y) (good : classCandidate f (representative f x) = true) :
    SameClasses f r s := by
  have candidate {v : Nat} (related : Alias f x v) (used : v ∈ names f) : middleCandidate f v = true :=
    classCandidate_iff.mp good v used (representative_agrees (row_names hr xr) related).symm
  have transport {v : Nat} (path : Alias f x v) : ∀ t ∈ f,v ∈ t → SameClasses f r t := by
    induction path with
    | refl =>
      intro t ht used
      exact candidate_same_classes width (candidate .refl (row_names hr xr)) hr ht xr used
    | @tail v w before near past =>
      have links : ∃ a b,Link f v a b ∧ Link f w a b := by
        rcases near with fw | bw
        · exact alias_edge_iff.mp fw
        · obtain ⟨a,b,lw,lv⟩ := alias_edge_iff.mp bw
          exact ⟨a,b,lv,lw⟩
      obtain ⟨a,b,lv,lw⟩ := links
      obtain ⟨rv,hv,pv⟩ := link_contains_row width lv
      obtain ⟨rw,hw,pw⟩ := link_contains_row width lw
      have e1 := past rv hv (pv.mem_iff.mpr (by simp))
      have e2 (q : Nat) : hasClass f rv q = hasClass f rw q := by
        apply Bool.eq_iff_iff.mpr
        have rvView (z : Nat) : z ∈ rv ↔ z = v ∨ z = a ∨ z = b := pv.mem_iff.trans (by simp)
        have rwView (z : Nat) : z ∈ rw ↔ z = w ∨ z = a ∨ z = b := pw.mem_iff.trans (by simp)
        rw [classes_of_view rvView,classes_of_view rwView,
          representative_agrees (link_names lv).1 (Relation.ReflTransGen.single near)]
      intro t ht used q
      have cand := candidate (before.tail near) (link_names lw).1
      exact (e1 q).trans ((e2 q).trans (candidate_same_classes width cand hw ht
        (pw.mem_iff.mpr (by simp)) used q))
  exact transport same s hs ys

def selected (f : Form) (x : Nat) : Bool := f.any fun r => pick f r == some (representative f x)

theorem selection_read {f : Form} (width : Triples f) {r : List Nat} (hr : r ∈ f)
    {x : Nat} (hx : x ∈ r) :
    selected f x = true ↔ pick f r = some (representative f x) := by
  constructor
  · intro h
    obtain ⟨s,hs,one⟩ := List.any_eq_true.mp h
    have hit := beq_iff_eq.mp one
    obtain ⟨_,admissible,includes⟩ := pick_read hit
    obtain ⟨y,hy,eq⟩ := hasClass_iff.mp includes
    have same := class_candidate_same_classes width hr hs hx hy
      (representative_identifies eq.symm) admissible
    exact (pick_same same).trans hit
  · intro h
    exact List.any_eq_true.mpr ⟨r,hr,beq_iff_eq.mpr h⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice
