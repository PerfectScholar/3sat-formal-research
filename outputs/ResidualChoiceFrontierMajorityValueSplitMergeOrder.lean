import ResidualChoiceFrontierMajorityValueSplitMergeRoles
import ResidualChoiceFrontierMajorityValueSplitMergeGraph

/-! Once the middles are fixed, any proper endpoint two-coloring realizes a faithful order if one exists. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles

open Cslib.Logic.PL Cslib.Complexity

def Flips (f g : Form) : Prop := List.Forall₂ (fun r s => s = r ∨ s = r.reverse) f g

theorem flips_forward {f g : Form} (rel : Flips f g) {r : List Nat} (used : r ∈ f) :
    r ∈ g ∨ r.reverse ∈ g := by
  induction rel with
  | nil => simp at used
  | @cons a b f g head tail ih =>
    rcases List.mem_cons.mp used with eq | below
    · subst r
      rcases head with rfl | rfl
      · exact .inl List.mem_cons_self
      · exact .inr List.mem_cons_self
    · exact (ih below).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem flips_symm {f g : Form} (rel : Flips f g) : Flips g f := by
  induction rel with
  | nil => exact .nil
  | cons head tail ih =>
    apply List.Forall₂.cons _ ih
    rcases head with rfl | rfl
    · exact .inl rfl
    · exact .inr (List.reverse_reverse _).symm

theorem flips_triple {f g : Form} (rel : Flips f g) {u m v : Nat} (used : [u,m,v] ∈ f) :
    [u,m,v] ∈ g ∨ [v,m,u] ∈ g := flips_forward rel used

theorem flips_width {f g : Form} (rel : Flips f g) (width : Triples f) : Triples g := by
  intro r used
  rcases flips_forward (flips_symm rel) used with same | rev
  · exact width r same
  · obtain ⟨small,unique⟩ := width _ rev
    exact ⟨by simpa using small,by simpa using unique⟩

theorem flips_source {f g : Form} (rel : Flips f g) (b : Nat → Bool) :
    Source f b ↔ Source g b := by
  have implies {left right : Form} (h : Flips left right) (valid : Source left b) :
      Source right b := by
    intro row used
    rcases flips_forward (flips_symm h) used with same | reverse
    · exact valid row same
    · obtain ⟨v,mem,bit⟩ := valid _ reverse
      exact ⟨v,List.mem_reverse.mp mem,bit⟩
  exact ⟨implies rel,implies (flips_symm rel)⟩

def Colors (f : Form) (a : Nat → Bool) : Prop :=
  ∀ r ∈ f,a (r.headD 0) ≠ a (r.getLastD 0)

private theorem colors_three {f : Form} {a : Nat → Bool} (valid : Colors f a)
    {u m v : Nat} (h : [u,m,v] ∈ f) : a u ≠ a v := valid _ h

private theorem colors_transfer {f g : Form} (rel : Flips f g) (width : Triples f)
    {a : Nat → Bool} (valid : Colors f a) : Colors g a := by
  intro row hr
  obtain ⟨u,m,v,rfl⟩ := triple_cases ((flips_width rel width) row hr).1
  rcases flips_triple (flips_symm rel) hr with same | swap
  · exact colors_three valid same
  · exact (colors_three valid swap).symm

private theorem starts_triple {f : Form} {x : Nat} (width : Triples f) (used : x ∈ starts f) :
    ∃ m y,[x,m,y] ∈ f := by
  obtain ⟨r,hr,first⟩ := List.mem_filterMap.mp used
  obtain ⟨u,m,v,rfl⟩ := triple_cases (width r hr).1
  have eq : u = x := Option.some.inj first
  exact ⟨m,v,eq ▸ hr⟩

private theorem ends_triple {f : Form} {x : Nat} (width : Triples f) (used : x ∈ ends f) :
    ∃ y m,[y,m,x] ∈ f := by
  obtain ⟨r,hr,last⟩ := List.mem_filterMap.mp used
  obtain ⟨u,m,v,rfl⟩ := triple_cases (width r hr).1
  have eq : v = x := Option.some.inj last
  exact ⟨u,m,eq ▸ hr⟩

theorem faithful_has_coloring {f : Form} (width : Triples f) (good : Faithful f) :
    Colors f (starts f).contains := by
  intro r hr
  obtain ⟨u,m,v,rfl⟩ := triple_cases (width r hr).1
  have yes : (starts f).contains u = true := List.contains_iff_mem.mpr (starts_here hr)
  have no : (starts f).contains v = false := Bool.eq_false_iff.mpr (fun h =>
    (faithful_roles width good).start_end (List.contains_iff_mem.mp h) (ends_here hr))
  change (starts f).contains u ≠ (starts f).contains v
  rw [yes,no]
  decide

def orientRow (a : Nat → Bool) (r : List Nat) : List Nat :=
  match r with
  | [u,m,v] => if a u then [u,m,v] else [v,m,u]
  | _ => r
def orient (f : Form) (a : Nat → Bool) : Form := f.map (orientRow a)

theorem orient_flips (f : Form) (a : Nat → Bool) : Flips f (orient f a) := by
  induction f with
  | nil => exact .nil
  | cons r f ih =>
    refine .cons ?_ ih
    rcases r with _ | ⟨u,_ | ⟨m,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩⟩
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · cases h : a u <;> simp [orientRow,h]
    · exact .inl rfl

private theorem oriented_end_colors {f : Form} {a : Nat → Bool} (width : Triples f) (safe : Colors f a)
    {s : List Nat} (used : s ∈ orient f a) :
    a (s.headD 0) = true ∧ a (s.getLastD 0) = false := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨u,m,v,rfl⟩ := triple_cases (width r hr).1
  have opposite := colors_three safe hr
  cases hu : a u <;> cases hv : a v
  · simp [hu,hv] at opposite
  · change a ((orientRow a [u,m,v]).headD 0) = true ∧ a ((orientRow a [u,m,v]).getLastD 0) = false
    have row : orientRow a [u,m,v] = [v,m,u] := by
      unfold orientRow
      change (if a u then [u,m,v] else [v,m,u]) = _
      simp [hu]
    rw [row]
    exact ⟨hv,hu⟩
  · have row : orientRow a [u,m,v] = [u,m,v] := by
      unfold orientRow
      change (if a u then [u,m,v] else [v,m,u]) = _
      simp [hu]
    rw [row]
    exact ⟨hu,hv⟩
  · simp [hu,hv] at opposite

private theorem orient_contains {f : Form} {a : Nat → Bool} {u m v : Nat}
    (offer : [u,m,v] ∈ f ∨ [v,m,u] ∈ f) (first : a u = true) (last : a v = false) :
    [u,m,v] ∈ orient f a := by
  apply List.mem_map.mpr
  rcases offer with same | swap
  · refine ⟨[u,m,v],same,?_⟩
    change (if a u then [u,m,v] else [v,m,u]) = _
    simp [first]
  · refine ⟨[v,m,u],swap,?_⟩
    change (if a v then [v,m,u] else [u,m,v]) = _
    simp [last]

theorem every_coloring_succeeds {f g : Form} (width : Triples f) (rel : Flips f g)
    (old : Faithful g) {a : Nat → Bool} (safe : Colors f a) : Faithful (orient f a) := by
  let new := orient f a
  have wideG := flips_width rel width
  have wideNew := flips_width (orient_flips f a) width
  have ⟨priorRoles,priorRect⟩ := (faithful_iff_roles_rectangle wideG).mp old
  have lookup {u m v : Nat} (h : [u,m,v] ∈ new) : [u,m,v] ∈ g ∨ [v,m,u] ∈ g := by
    rcases flips_triple (flips_symm (orient_flips f a)) h with same | swap
    · exact flips_triple rel same
    · exact (flips_triple rel swap).symm
  have record {u m v : Nat} (h : [u,m,v] ∈ g) (first : a u = true) (last : a v = false) :
      [u,m,v] ∈ new := orient_contains (flips_triple (flips_symm rel) h) first last
  have priorProper := colors_transfer rel width safe
  have now {u m v : Nat} (h : [u,m,v] ∈ new) : a u = true ∧ a v = false :=
    oriented_end_colors width safe h
  have on {u : Nat} (h : u ∈ starts new) : a u = true := by
    obtain ⟨m,v,row⟩ := starts_triple wideNew h
    exact (now row).1
  have off {v : Nat} (h : v ∈ ends new) : a v = false := by
    obtain ⟨u,m,row⟩ := ends_triple wideNew h
    exact (now row).2
  have oldMid {m : Nat} (h : Middle new m) : Middle g m := by
    obtain ⟨u,v,row⟩ := h
    exact (lookup row).elim middles_here middles_here
  have oldTipStart {x : Nat} (h : x ∈ starts new) : x ∈ starts g ∨ x ∈ ends g := by
    obtain ⟨m,v,row⟩ := starts_triple wideNew h
    exact (lookup row).imp starts_here ends_here
  have oldTipEnd {x : Nat} (h : x ∈ ends new) : x ∈ starts g ∨ x ∈ ends g := by
    obtain ⟨u,m,row⟩ := ends_triple wideNew h
    exact (lookup row).symm.imp starts_here ends_here
  apply roles_rectangle_faithful wideNew
  · constructor
    · intro x l r
      have clash := (on l).symm.trans (off r)
      contradiction
    · intro x tip middle
      exact (oldTipStart tip).elim (fun h => priorRoles.start_middle h (oldMid middle))
        (priorRoles.middle_end (oldMid middle))
    · intro x middle tip
      exact (oldTipEnd tip).elim (fun h => priorRoles.start_middle h (oldMid middle))
        (priorRoles.middle_end (oldMid middle))
  · intro u u' m v v' first last
    have ⟨onU,offV'⟩ := now first
    have ⟨onU',offV⟩ := now last
    rcases lookup first with forward | reverse <;> rcases lookup last with next | back
    · exact record (priorRect forward next) onU offV
    · have invalid := colors_three priorProper (priorRect forward back)
      exact (invalid (onU.trans onU'.symm)).elim
    · have invalid := colors_three priorProper (priorRect next reverse)
      exact (invalid (onU'.trans onU.symm)).elim
    · have row := priorRect back reverse
      exact orient_contains (flips_triple (flips_symm rel) row).symm onU offV

def apart (u v : Nat) : CNF Nat := [[(u,true),(v,true)],[(u,false),(v,false)]]
def colorCNF (f : Form) : CNF Nat := f.flatMap fun r => apart (r.headD 0) (r.getLastD 0)

private theorem apart_eval (u v : Nat) (a : Nat → Bool) :
    (apart u v).eval a = true ↔ a u ≠ a v := by
  cases q : a u <;> cases r : a v <;>
    simp [apart,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,q,r]

theorem colorCNF_exact (f : Form) (a : Nat → Bool) : (colorCNF f).eval a = true ↔ Colors f a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro good row hr
    apply (apart_eval _ _ a).mp
    exact (CNF.eval_eq_true_iff ..).mpr
      (fun c hc => good c (List.mem_flatMap.mpr ⟨row,hr,hc⟩))
  · intro p c hc
    obtain ⟨r,hr,one⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff ..).mp ((apart_eval _ _ a).mpr (p r hr)) c one

theorem colorCNF_rank (f : Form) : ∀ r ∈ colorCNF f,r.length ≤ 2 := by
  intro r hr
  obtain ⟨_,_,used⟩ := List.mem_flatMap.mp hr
  simp only [apart,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact le_rfl

def chooseOrder (f : Form) : Option Form :=
  if TwoSAT.solve (colorCNF f) then
    let g := orient f (TwoSAT.assignment (colorCNF f))
    if TernarySharing.checkTernary g == some true then some g else none
  else none

theorem chooseOrder_sound {f g : Form} (hit : chooseOrder f = some g) :
    Flips f g ∧ Faithful g := by
  cases can : TwoSAT.solve (colorCNF f)
  · simp [chooseOrder,can] at hit
  · let new := orient f (TwoSAT.assignment (colorCNF f))
    by_cases good : TernarySharing.checkTernary new = some true
    · have eq : new = g := by simpa [chooseOrder,can,new,good] using hit
      exact ⟨eq ▸ orient_flips _ _,eq ▸ (TernarySharing.checkTernary_exact good).mp rfl⟩
    · simp [chooseOrder,can,new,good] at hit

theorem chooseOrder_complete {f : Form} (width : Triples f)
    (existsOrder : ∃ g,Flips f g ∧ Faithful g) : ∃ g,chooseOrder f = some g := by
  obtain ⟨g,rel,good⟩ := existsOrder
  have chosenColor := faithful_has_coloring (flips_width rel width) good
  have returns : TwoSAT.solve (colorCNF f) = true := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨colorCNF_rank f,⟨(starts g).contains,(colorCNF_exact f _).mpr
      (colors_transfer (flips_symm rel) (flips_width rel width) chosenColor)⟩⟩
  have nativeColor := (colorCNF_exact f _).mp (Bool.and_eq_true_iff.mp returns).2
  let new := orient f (TwoSAT.assignment (colorCNF f))
  have valid : Faithful new := every_coloring_succeeds width rel good nativeColor
  have shape := flips_width (orient_flips f (TwoSAT.assignment (colorCNF f))) width
  obtain ⟨b,test⟩ := (TernarySharing.checkTernary_total new).mpr (fun r hr => (shape r hr).1.le)
  have bit := (TernarySharing.checkTernary_exact test).mpr valid
  have yes : TernarySharing.checkTernary new = some true := bit ▸ test
  exact ⟨new,by simp [chooseOrder,returns,new,yes]⟩

theorem chooseOrder_iff {f : Form} (width : Triples f) :
    (∃ g,chooseOrder f = some g) ↔ ∃ g,Flips f g ∧ Faithful g :=
  ⟨fun ⟨g,h⟩ => ⟨g,chooseOrder_sound h⟩,chooseOrder_complete width⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles
