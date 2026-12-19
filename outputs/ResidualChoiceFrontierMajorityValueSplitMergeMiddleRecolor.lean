import ResidualChoiceFrontierMajorityValueSplitMergeMiddleClasses

/-! Canonical middle choices preserve existence of a valid three-role assignment. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice

open Roles (Triples triple_cases)

def Rainbow (f : Form) (d : Nat → Value) : Prop :=
  ∀ {a b c},Link f a b c → d a ≠ d b ∧ d a ≠ d c ∧ d b ≠ d c

def Ready (f : Form) (d : Nat → Value) : Prop :=
  Rainbow f d ∧ ∀ x ∈ names f,d x = none → middleCandidate f x = true

private theorem third_role (a b m n : Value) (ab : a ≠ b)
    (ma : m ≠ a) (mb : m ≠ b) (na : n ≠ a) (nb : n ≠ b) : m = n := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases m with _ | (_ | _) <;> rcases n with _ | (_ | _) <;> (first | contradiction | rfl)

private theorem one_none (a b c : Value) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    a = none ∨ b = none ∨ c = none := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases c with _ | (_ | _) <;> (first | contradiction | decide)

theorem alias_keeps_role {f : Form} {d : Nat → Value} (valid : Rainbow f d)
    {x y : Nat} (related : Alias f x y) : d x = d y := by
  apply walk_eq d _ related
  intro u v arc
  have on {x y : Nat} (h : (x,y) ∈ aliasEdges f) : d x = d y := by
    obtain ⟨a,b,lx,ly⟩ := alias_edge_iff.mp h
    have w := valid lx
    have z := valid ly
    exact third_role _ _ _ _ w.2.2 w.1 w.2.1 z.1 z.2.1
  exact arc.elim on (fun h => (on h).symm)

theorem representative_keeps_role {f : Form} {d : Nat → Value} (valid : Rainbow f d) (x : Nat) :
    d x = d (representative f x) := alias_keeps_role valid (representative_alias f x)

theorem row_injective {f : Form} {d : Nat → Value} (width : Triples f) (valid : Rainbow f d)
    {r : List Nat} (hr : r ∈ f) {x y : Nat} (hx : x ∈ r) (hy : y ∈ r) (eq : d x = d y) :
    x = y := by
  obtain ⟨u,v,link,describes⟩ := row_through width hr hx
  rcases (describes y).mp hy with rfl | rfl | rfl
  · rfl
  · exact ((valid link).1 eq).elim
  · exact ((valid link).2.1 eq).elim

theorem pick_exists_of_ready {f : Form} {d : Nat → Value} (width : Triples f) (valid : Ready f d)
    {r : List Nat} (hr : r ∈ f) : ∃ q,pick f r = some q := by
  obtain ⟨a,b,c,rfl⟩ := triple_cases (width r hr).1
  have colors := valid.1 (link_of_row width hr)
  have existsMiddle : ∃ x ∈ [a,b,c],d x = none := by
    rcases one_none _ _ _ colors.1 colors.2.1 colors.2.2 with h | h | h
    · exact ⟨a,by simp,h⟩
    · exact ⟨b,by simp,h⟩
    · exact ⟨c,by simp,h⟩
  obtain ⟨x,hx,mid⟩ := existsMiddle
  apply pick_exists (representative_named (row_names hr hx)) _ (hasClass_iff.mpr ⟨x,hx,rfl⟩)
  apply classCandidate_iff.mpr
  intro u hu same
  apply valid.2 u hu
  exact (alias_keeps_role valid.1 (representative_identifies same)).trans mid

def itsRow (f : Form) (x : Nat) : Option (List Nat) := f.find? (fun r => r.contains x)
def itsPick (f : Form) (x : Nat) : Option Nat := (itsRow f x).bind (pick f)

theorem itsPick_agrees {f : Form} (width : Triples f) {x : Nat}
    (candidate : middleCandidate f x = true) {r : List Nat} (used : r ∈ f) (inRow : x ∈ r) :
    itsPick f x = pick f r := by
  cases h : itsRow f x with
  | none =>
    exact ((List.find?_eq_none.mp h) r used (List.contains_iff_mem.mpr inRow)).elim
  | some s =>
    change f.find? (fun r => r.contains x) = some s at h
    have listed := List.mem_of_find?_eq_some h
    have containsName := List.find?_some (p := fun r : List Nat => r.contains x) h
    have eq := pick_same (candidate_same_classes width candidate listed used
      (List.contains_iff_mem.mp containsName) inRow)
    change (f.find? (fun r => r.contains x)).bind (pick f) = _
    rw [h]
    exact eq

def swapMiddle (p x : Value) : Value := if x = none then p else if x = p then none else x

theorem swapMiddle_involution (p x : Value) : swapMiddle p (swapMiddle p x) = x := by
  rcases p with _ | (_ | _) <;> rcases x with _ | (_ | _) <;> decide

theorem swapMiddle_injective (p : Value) : Function.Injective (swapMiddle p) :=
  fun _ _ h => (swapMiddle_involution p _).symm.trans
    ((congrArg (swapMiddle p) h).trans (swapMiddle_involution p _))

private theorem swapMiddle_own (p : Value) : swapMiddle p p = none := by
  rcases p with _ | (_ | _) <;> decide

def recolor (f : Form) (d : Nat → Value) (x : Nat) : Value :=
  if selected f x then none else
    match d x with
    | some b => some b
    | none => (itsPick f x).bind d

theorem recolor_on_row {f : Form} {d : Nat → Value} (width : Triples f) (ready : Ready f d)
    {r : List Nat} (hr : r ∈ f) {q : Nat} (picked : pick f r = some q)
    {x : Nat} (used : x ∈ r) : recolor f d x = swapMiddle (d q) (d x) := by
  obtain ⟨_,_,showClass⟩ := pick_read picked
  obtain ⟨v,hv,rep⟩ := hasClass_iff.mp showClass
  have roleV : d v = d q := (representative_keeps_role ready.1 v).trans (congrArg d rep)
  have know : selected f x = true ↔ d x = d q := by
    rw [selection_read width hr used,picked,Option.some.injEq]
    constructor
    · intro h
      exact (representative_keeps_role ready.1 x).trans (congrArg d h.symm)
    · intro eq
      have same := row_injective width ready.1 hr used hv (eq.trans roleV.symm)
      exact rep.symm.trans (congrArg (representative f) same.symm)
  by_cases isChosen : selected f x = true
  · rw [recolor,ite_eq_left isChosen,know.mp isChosen,swapMiddle_own]
  · have eq : selected f x = false := Bool.eq_false_iff.mpr isChosen
    have diff : d x ≠ d q := fun h => isChosen (know.mpr h)
    cases old : d x with
    | none =>
      have hit := itsPick_agrees width (ready.2 x (row_names hr used) old) hr used
      simp [recolor,eq,old,hit,picked,swapMiddle]
    | some b =>
      simp [recolor,eq,old,swapMiddle,show some b ≠ d q from old ▸ diff]

theorem recolor_exact_middle {f : Form} {d : Nat → Value} (width : Triples f) (valid : Ready f d)
    {x : Nat} (used : x ∈ names f) : recolor f d x = none ↔ selected f x = true := by
  obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp (List.mem_dedup.mp used)
  obtain ⟨q,hq⟩ := pick_exists_of_ready width valid hr
  rw [recolor_on_row width valid hr hq hx,selection_read width hr hx,hq,Option.some.injEq]
  rw [← swapMiddle_own (d q)]
  constructor
  · intro h
    have eq := swapMiddle_injective (d q) h
    obtain ⟨v,hv,rep⟩ := hasClass_iff.mp (pick_read hq).2.2
    have roleV := (representative_keeps_role valid.1 v).trans (congrArg d rep)
    have name := row_injective width valid.1 hr hx hv (eq.trans roleV.symm)
    exact ((congrArg (representative f) name).trans rep).symm
  · intro h
    have same := (representative_keeps_role valid.1 x).trans (congrArg d h.symm)
    rw [same]

theorem canonical_recolor_ready {f : Form} {d : Nat → Value}
    (width : Triples f) (valid : Ready f d) : Ready f (recolor f d) := by
  constructor
  · intro x y z row
    obtain ⟨r,hr,p⟩ := link_contains_row width row
    obtain ⟨q,hit⟩ := pick_exists_of_ready width valid hr
    have atX := recolor_on_row width valid hr hit (p.mem_iff.mpr (show x ∈ [x,y,z] by simp))
    have atY := recolor_on_row width valid hr hit (p.mem_iff.mpr (show y ∈ [x,y,z] by simp))
    have atZ := recolor_on_row width valid hr hit (p.mem_iff.mpr (show z ∈ [x,y,z] by simp))
    rw [atX,atY,atZ]
    have alone := valid.1 row
    have injective := swapMiddle_injective (d q)
    exact ⟨fun h => alone.1 (injective h),fun h => alone.2.1 (injective h),fun h => alone.2.2 (injective h)⟩
  · intro x used r
    obtain ⟨s,hs,test⟩ := List.any_eq_true.mp ((recolor_exact_middle width valid used).mp r)
    have cand := (pick_read (beq_iff_eq.mp test)).2.1
    exact classCandidate_iff.mp cand x used rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice
