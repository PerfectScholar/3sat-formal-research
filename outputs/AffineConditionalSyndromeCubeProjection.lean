import AffineConditionalSyndromeCubeCost
import ResidualTwoTerminalNative
import CslibFrontier.Foundations.Data.List.ListsUpTo

/-! Existentially eliminate three variables by retaining only six-literal exterior guards. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.CubeProjection

open Cslib.Logic.PL CubeCost CanonicalResidual

abbrev Ends := Nat × Nat × Nat

def names (e : Ends) : List Nat := [e.1,e.2.1,e.2.2]

def Distinct (e : Ends) : Prop := e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2

def inside (e : Ends) (r : Clause Nat) : Clause Nat := r.filter fun l => (names e).contains l.1

def exterior (e : Ends) (r : Clause Nat) : Clause Nat := r.filter fun l => !(names e).contains l.1

def read (e : Ends) (p : CubeCost.Point) (a : Nat → Bool) (v : Nat) : Bool :=
  if v = e.1 then p.1 else if v = e.2.1 then p.2.1 else if v = e.2.2 then p.2.2 else a v

theorem read_off (e : Ends) (p : CubeCost.Point) (a : Nat → Bool) (v : Nat) (hv : v ∉ names e) :
    read e p a v = a v := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false,not_or] at hv
  simp [read,hv.1,hv.2.1,hv.2.2]

private theorem inside_mem {e : Ends} {r : Clause Nat} {l : Literal Nat} :
    l ∈ inside e r ↔ l ∈ r ∧ l.1 ∈ names e := by simp [inside]

theorem exterior_mem {e : Ends} {r : Clause Nat} {l : Literal Nat} :
    l ∈ exterior e r ↔ l ∈ r ∧ l.1 ∉ names e := by simp [exterior]

private def requirement (r : Clause Nat) (v : Nat) : Option (Option Bool) :=
  if r.contains (v,false) then (if r.contains (v,true) then none else some (some true))
  else if r.contains (v,true) then some (some false) else some none

private def fits : Option Bool → Bool → Prop
  | none, _ => True
  | some x, b => b = x

private theorem req_none {r : Clause Nat} {v : Nat} (h : requirement r v = none) (b : Bool) :
    (v,b) ∈ r := by
  by_cases hf : (v,false) ∈ r <;> by_cases ht : (v,true) ∈ r <;>
    simp [requirement,hf,ht] at h
  cases b <;> assumption

private theorem req_some {r : Clause Nat} {v : Nat} {a : Option Bool}
    (h : requirement r v = some a) (b : Bool) : (v,b) ∉ r ↔ fits a b := by
  by_cases hf : (v,false) ∈ r <;> by_cases ht : (v,true) ∈ r <;>
    simp [requirement,hf,ht] at h
  all_goals subst a; cases b <;> simp [fits,hf,ht]

private theorem req_free {r : Clause Nat} {v : Nat} (h : requirement r v = some none) (b : Bool) :
    (v,b) ∉ r := (req_some h b).mpr trivial

private theorem req_fixed {r : Clause Nat} {v : Nat} {a : Bool} (h : requirement r v = some (some a)) :
    (v,!a) ∈ r := by
  by_contra no
  have eq := (req_some h (!a)).mp no
  cases a <;> contradiction

private def cube : Option Bool → Option Bool → Option Bool → Box
  | none, none, none => .empty
  | some a, none, none => .face 0 a
  | none, some b, none => .face 1 b
  | none, none, some c => .face 2 c
  | none, some b, some c => .edge (false,b,c) 0
  | some a, none, some c => .edge (a,false,c) 1
  | some a, some b, none => .edge (a,b,false) 2
  | some a, some b, some c => .vertex (a,b,c)

private def active (a b c : Option Bool) : Prop := a ≠ none ∨ b ≠ none ∨ c ≠ none

private theorem cube_exact (a b c : Option Bool) (p : CubeCost.Point) :
    p ∈ region (cube a b c) ↔ active a b c ∧ fits a p.1 ∧ fits b p.2.1 ∧ fits c p.2.2 := by
  obtain ⟨x,y,z⟩ := p
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;>
    cases x <;> cases y <;> cases z <;> simp [cube,active,fits,region,edgePoints,CubeCost.flip,coord]

def boxOf (e : Ends) (r : Clause Nat) : Box :=
  match requirement r e.1, requirement r e.2.1, requirement r e.2.2 with
  | some a, some b, some c => cube a b c
  | _,_,_ => .empty

private theorem avoids_iff (e : Ends) (different : Distinct e) (r : Clause Nat) (p : CubeCost.Point) :
    (inside e r).eval (read e p (fun _ => false)) = false ↔
      (e.1,p.1) ∉ r ∧ (e.2.1,p.2.1) ∉ r ∧ (e.2.2,p.2.2) ∉ r := by
  have at1 : read e p (fun _ => false) e.1 = p.1 := by simp [read]
  have at2 : read e p (fun _ => false) e.2.1 = p.2.1 := by simp [read,different.1.symm]
  have at3 : read e p (fun _ => false) e.2.2 = p.2.2 := by simp [read,different.2.1.symm,different.2.2.symm]
  rw [← Bool.not_eq_true,Clause.eval_eq_true_iff]
  constructor
  · intro none
    refine ⟨fun h => none ⟨(e.1,p.1),inside_mem.mpr ⟨h,by simp [names]⟩,at1⟩,
      fun h => none ⟨(e.2.1,p.2.1),inside_mem.mpr ⟨h,by simp [names]⟩,at2⟩,
      fun h => none ⟨(e.2.2,p.2.2),inside_mem.mpr ⟨h,by simp [names]⟩,at3⟩⟩
  · rintro ⟨left,mid,right⟩ ⟨⟨v,b⟩,hl,sat⟩
    obtain ⟨hr,hv⟩ := inside_mem.mp hl
    rcases (show v = e.1 ∨ v = e.2.1 ∨ v = e.2.2 by simpa [names] using hv) with h | h | h
    · subst v
      rw [at1] at sat
      exact left (sat.symm ▸ hr)
    · subst v
      rw [at2] at sat
      exact mid (sat.symm ▸ hr)
    · subst v
      rw [at3] at sat
      exact right (sat.symm ▸ hr)

private theorem local_active {e : Ends} {r : Clause Nat} {a b c : Option Bool}
    (touch : TwoTerminal.touches (names e) r = true)
    (h1 : requirement r e.1 = some a) (h2 : requirement r e.2.1 = some b)
    (h3 : requirement r e.2.2 = some c) : active a b c := by
  by_contra no
  have er : a = none ∧ b = none ∧ c = none := by simpa [active] using no
  obtain ⟨⟨v,s⟩,hl,hv⟩ := (TwoTerminal.touches_iff _ _).mp touch
  rcases (show v = e.1 ∨ v = e.2.1 ∨ v = e.2.2 by simpa [names] using hv) with h | h | h
  · exact req_free (er.1 ▸ h1) s (h ▸ hl)
  · exact req_free (er.2.1 ▸ h2) s (h ▸ hl)
  · exact req_free (er.2.2 ▸ h3) s (h ▸ hl)

theorem region_of {e : Ends} {r : Clause Nat} (different : Distinct e)
    (touch : TwoTerminal.touches (names e) r = true) (p : CubeCost.Point) :
    p ∈ region (boxOf e r) ↔ (inside e r).eval (read e p (fun _ => false)) = false := by
  rw [avoids_iff e different]
  cases h1 : requirement r e.1 <;> cases h2 : requirement r e.2.1 <;> cases h3 : requirement r e.2.2
  all_goals simp only [boxOf,h1,h2,h3]
  all_goals first
    | rw [cube_exact,req_some h1,req_some h2,req_some h3]
      simp only [local_active touch h1 h2 h3,true_and]
    | simp [region,req_none h1]
    | simp [region,req_none h2]
    | simp [region,req_none h3]

private def fixed (e : Ends) (a b c : Option Bool) : Clause Nat :=
  [a.map (fun v => (e.1,!v)), b.map (fun v => (e.2.1,!v)), c.map (fun v => (e.2.2,!v))].filterMap id

private theorem fixed_nodup (e : Ends) (different : Distinct e) (a b c : Option Bool) :
    (fixed e a b c).Nodup := by
  cases a <;> cases b <;> cases c <;>
    simp [fixed,List.filterMap_cons,Prod.ext_iff,different.1,different.2.1,different.2.2]

private theorem fixed_price (e : Ends) (a b c : Option Bool) (touch : active a b c) :
    (fixed e a b c).length + price (cube a b c) = 3 := by
  cases a <;> cases b <;> cases c <;> simp_all [fixed,cube,price,active]

theorem exterior_price {e : Ends} {r : Clause Nat} (different : Distinct e)
    (touch : TwoTerminal.touches (names e) r = true) (wide : r.length ≤ 3)
    (nonempty : ∃ p, p ∈ region (boxOf e r)) :
    (exterior e r).length ≤ price (boxOf e r) := by
  obtain ⟨p,used⟩ := nonempty
  cases h1 : requirement r e.1 <;> cases h2 : requirement r e.2.1 <;> cases h3 : requirement r e.2.2
  all_goals try solve | simp [boxOf,h1,h2,h3,region] at used
  rename_i a b c
  have sub : fixed e a b c ⊆ inside e r := by
    intro l hl
    obtain ⟨o,ho,yes⟩ := List.mem_filterMap.mp hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl
    · cases a with
      | none => simp at yes
      | some v =>
        have eq : (e.1,!v) = l := Option.some.inj yes
        exact eq ▸ inside_mem.mpr ⟨req_fixed h1,by simp [names]⟩
    · cases b with
      | none => simp at yes
      | some v =>
        have eq : (e.2.1,!v) = l := Option.some.inj yes
        exact eq ▸ inside_mem.mpr ⟨req_fixed h2,by simp [names]⟩
    · cases c with
      | none => simp at yes
      | some v =>
        have eq : (e.2.2,!v) = l := Option.some.inj yes
        exact eq ▸ inside_mem.mpr ⟨req_fixed h3,by simp [names]⟩
  have used := (fixed_nodup e different a b c).length_le_of_subset sub
  have both : (inside e r).length + (exterior e r).length = r.length := by
    simpa only [inside,exterior,List.length_append] using
      (List.filter_append_perm (fun l : Literal Nat => (names e).contains l.1) r).length_eq
  have priceBound := fixed_price e a b c (local_active touch h1 h2 h3)
  simp only [boxOf,h1,h2,h3]
  omega

def points : List CubeCost.Point :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem points_complete (p : CubeCost.Point) : p ∈ points := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def rejects (e : Ends) (p : CubeCost.Point) (r : Clause Nat) : Bool :=
  !((inside e r).eval (read e p (fun _ => false)))

def palette (e : Ends) (f : CNF Nat) : Clause Nat :=
  ((TwoTerminal.localRows f (names e)).flatMap (exterior e)).dedup

def admits (e : Ends) (f : CNF Nat) (g : Clause Nat) : Bool :=
  points.all fun p => (TwoTerminal.localRows f (names e)).any fun r =>
    (exterior e r).all g.contains && rejects e p r

def guards (e : Ends) (f : CNF Nat) : CNF Nat :=
  ((palette e f).listsUpTo 6).filter (admits e f)

def project (e : Ends) (f : CNF Nat) : CNF Nat :=
  TwoTerminal.outsideRows f (names e) ++ guards e f

private theorem clause_agrees {r : Clause Nat} {a b : Nat → Bool}
    (eq : ∀ l ∈ r, a l.1 = b l.1) : r.eval a = r.eval b := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_right fun hl => by rw [eq l hl]

private theorem row_split (e : Ends) (r : Clause Nat) (a : Nat → Bool) (p : CubeCost.Point) :
    r.eval (read e p a) =
      ((inside e r).eval (read e p (fun _ => false)) || (exterior e r).eval a) := by
  have outside : (exterior e r).eval (read e p a) = (exterior e r).eval a :=
    clause_agrees fun l hl => read_off e p a l.1 (exterior_mem.mp hl).2
  have internal : (inside e r).eval (read e p a) = (inside e r).eval (read e p (fun _ => false)) := by
    apply clause_agrees
    intro l hl
    have uses := (inside_mem.mp hl).2
    rcases (show l.1 = e.1 ∨ l.1 = e.2.1 ∨ l.1 = e.2.2 by simpa [names] using uses) with h | h | h
    all_goals simp [read,h]
  rw [← outside,← internal]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,yes⟩
    by_cases use : l.1 ∈ names e
    · exact Or.inl ⟨l,inside_mem.mpr ⟨hl,use⟩,yes⟩
    · exact Or.inr ⟨l,exterior_mem.mpr ⟨hl,use⟩,yes⟩
  · rintro (⟨l,hl,yes⟩ | ⟨l,hl,yes⟩)
    · exact ⟨l,(inside_mem.mp hl).1,yes⟩
    · exact ⟨l,(exterior_mem.mp hl).1,yes⟩

theorem admits_exact (e : Ends) (f : CNF Nat) (g : Clause Nat) :
    admits e f g = true ↔ ∀ p : CubeCost.Point, ∃ r ∈ TwoTerminal.localRows f (names e),
      exterior e r ⊆ g ∧ rejects e p r = true := by
  constructor
  · intro yes p
    have hit := (List.all_eq_true.mp yes) p (points_complete p)
    simp only [List.any_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hit
    obtain ⟨r,hr,sub,found⟩ := hit
    exact ⟨r,hr,fun l hl => sub l hl,found⟩
  · intro h
    apply List.all_eq_true.mpr
    intro p _
    simp only [List.any_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
    obtain ⟨r,hr,sub,found⟩ := h p
    exact ⟨r,hr,fun _ h => sub h,found⟩

theorem guards_length (e : Ends) (f : CNF Nat) :
    (guards e f).length ≤ ((palette e f).length+1)^6 :=
  (List.length_filter_le ..).trans (List.length_listsUpTo_le _ _)

theorem guard_width (e : Ends) (f : CNF Nat) {g : Clause Nat} (h : g ∈ guards e f) : g.length ≤ 6 :=
  (List.mem_listsUpTo.mp (List.mem_filter.mp h).1).1

theorem project_width {e : Ends} {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ project e f, r.length ≤ 6 := by
  intro r use
  rcases List.mem_append.mp use with retained | new
  · have small := wide r (TwoTerminal.mem_outside.mp retained).1
    omega
  · exact guard_width e f new

theorem project_no_local (e : Ends) (f : CNF Nat) :
    ∀ r ∈ project e f, ∀ l ∈ r, l.1 ∉ names e := by
  intro r used l hl
  rcases List.mem_append.mp used with kept | new
  · exact (TwoTerminal.mem_outside.mp kept).2 l hl
  · have name := (List.mem_listsUpTo.mp (List.mem_filter.mp new).1).2 l hl
    obtain ⟨row,_,on⟩ := List.mem_flatMap.mp (List.mem_dedup.mp name)
    exact (exterior_mem.mp on).2

private theorem active_cover {e : Ends} {f : CNF Nat} {a : Nat → Bool} (different : Distinct e)
    (outsideModel : (TwoTerminal.outsideRows f (names e)).eval a = true)
    (fails : ∀ p : CubeCost.Point, f.eval (read e p a) ≠ true) :
    ∃ rs : CNF Nat, Covers (boxOf e) rs ∧ ∀ r ∈ rs,
      r ∈ TwoTerminal.localRows f (names e) ∧
        (exterior e r).eval a = false ∧ ∃ p, p ∈ region (boxOf e r) := by
  let use (r : Clause Nat) := !((exterior e r).eval a) && points.any (fun p => rejects e p r)
  let rs := (TwoTerminal.localRows f (names e)).filter use
  have selected (r : Clause Nat) (hr : r ∈ rs) :
      r ∈ TwoTerminal.localRows f (names e) ∧
        (exterior e r).eval a = false ∧ ∃ p, p ∈ region (boxOf e r) := by
    obtain ⟨within,yes⟩ := List.mem_filter.mp hr
    obtain ⟨bad,has⟩ := Bool.and_eq_true_iff.mp yes
    have touched := (List.mem_filter.mp within).2
    obtain ⟨p,_,found⟩ := List.any_eq_true.mp has
    exact ⟨within,by simpa using bad, p,(region_of different touched p).mpr (by simpa [rejects] using found)⟩
  refine ⟨rs,fun p => ?_,selected⟩
  have bad : ∃ r ∈ f, r.eval (read e p a) ≠ true := by
    by_contra no
    apply fails p
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    by_contra bad
    exact no ⟨r,hr,bad⟩
  obtain ⟨r,hr,off⟩ := bad
  have touch : TwoTerminal.touches (names e) r = true := by
    by_contra miss
    have keep : r ∈ TwoTerminal.outsideRows f (names e) :=
      List.mem_filter.mpr ⟨hr,by simpa using miss⟩
    have yes := (CNF.eval_eq_true_iff ..).mp outsideModel r keep
    have retained := (TwoTerminal.mem_outside.mp keep).2
    exact off ((clause_agrees (fun l hl => read_off e p a l.1 (retained l hl))).trans yes)
  have tests : ((inside e r).eval (read e p (fun _ => false))) = false ∧ (exterior e r).eval a = false := by
    rw [row_split] at off
    simpa using off
  have here : r ∈ TwoTerminal.localRows f (names e) := List.mem_filter.mpr ⟨hr,touch⟩
  have localHit : rejects e p r = true := by simp [rejects,tests.1]
  have included : r ∈ rs :=
    List.mem_filter.mpr ⟨here,Bool.and_eq_true_iff.mpr
      ⟨by simp [tests.2],List.any_eq_true.mpr ⟨p,points_complete p,localHit⟩⟩⟩
  exact ⟨r,included,(region_of different touch p).mpr tests.1⟩

private theorem flat_length (e : Ends) (rs : CNF Nat) :
    (rs.flatMap (exterior e)).length = (rs.map (fun r => (exterior e r).length)).sum := by
  induction rs with
  | nil => rfl
  | cons c cs ih => simp [List.flatMap_cons,ih]

theorem guarded_failure {e : Ends} {f : CNF Nat} {a : Nat → Bool} (different : Distinct e)
    (wide : ∀ r ∈ f, r.length ≤ 3) (outsideModel : (TwoTerminal.outsideRows f (names e)).eval a = true)
    (fails : ∀ p : CubeCost.Point, f.eval (read e p a) ≠ true) : ∃ g ∈ guards e f, g.eval a ≠ true := by
  obtain ⟨bad,cover,selected⟩ := active_cover different outsideModel fails
  obtain ⟨picked,sub,cost,stillCovers⟩ := six_cover (boxOf e) bad cover
  let g := picked.flatMap (exterior e)
  have width : g.length ≤ 6 := by
    rw [flat_length]
    have price' (r : Clause Nat) (hr : r ∈ picked) :
        (exterior e r).length ≤ (price ∘ boxOf e) r := by
      obtain ⟨used,_,nonempty⟩ := selected r (sub hr)
      exact exterior_price different (List.mem_filter.mp used).2 (wide _ (List.mem_filter.mp used).1) nonempty
    exact (List.sum_le_sum (by simpa using price')).trans cost
  have accepted : admits e f g = true := (admits_exact ..).mpr fun p => by
    obtain ⟨r,hr,yes⟩ := stillCovers p
    have kept := (selected r (sub hr)).1
    exact ⟨r,kept,fun l hl => List.mem_flatMap.mpr ⟨r,hr,hl⟩,by
      simp [rejects,(region_of different (List.mem_filter.mp kept).2 p).mp yes]⟩
  refine ⟨g,List.mem_filter.mpr ⟨List.mem_listsUpTo.mpr ⟨width,?_⟩,accepted⟩,?_⟩
  · intro l hl
    obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hl
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,(selected r (sub hr)).1,used⟩)
  · intro yes
    obtain ⟨l,hl,witness⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hl
    have pass := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,witness⟩
    simp [(selected r (sub hr)).2.1] at pass

theorem project_exact {e : Ends} {f : CNF Nat} (different : Distinct e)
    (wide : ∀ r ∈ f, r.length ≤ 3) (a : Nat → Bool) :
    (project e f).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ names e, b v = a v) ∧ f.eval b = true := by
  rw [project,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨outsideModel,checked⟩
    by_contra no
    have fails (p : CubeCost.Point) : f.eval (read e p a) ≠ true :=
      fun yes => no ⟨read e p a,fun v hv => read_off e p a v hv,yes⟩
    obtain ⟨g,hg,off⟩ := guarded_failure different wide outsideModel fails
    exact off ((CNF.eval_eq_true_iff ..).mp checked g hg)
  · rintro ⟨b,agrees,yes⟩
    let p : CubeCost.Point := (b e.1,b e.2.1,b e.2.2)
    have pasted : read e p a = b := by
      funext v
      by_cases h1 : v = e.1
      · simp [read,h1,p]
      by_cases h2 : v = e.2.1
      · simp [read,h2,p,different.1.symm]
      by_cases h3 : v = e.2.2
      · simp [read,h3,p,different.2.1.symm,different.2.2.symm]
      rw [read_off e p a v (by simp [names,h1,h2,h3]),agrees v (by simp [names,h1,h2,h3])]
    refine ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_), (CNF.eval_eq_true_iff ..).mpr (fun g hg => ?_)⟩
    · obtain ⟨h,away⟩ := TwoTerminal.mem_outside.mp hr
      exact (clause_agrees (fun l hl => (agrees l.1 (away l hl)).symm)).trans
        ((CNF.eval_eq_true_iff ..).mp yes r h)
    · by_contra off
      have accepted := (List.mem_filter.mp hg).2
      obtain ⟨r,hr,sub,bad⟩ := (admits_exact ..).mp accepted p
      have prior := (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp hr).1
      rw [← pasted,row_split] at prior
      have outer : (exterior e r).eval a ≠ true := by
        intro on
        obtain ⟨l,hl,eq⟩ := (Clause.eval_eq_true_iff ..).mp on
        exact off ((Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,eq⟩)
      simp only [rejects,Bool.not_eq_true'] at bad
      rw [bad,Bool.false_or] at prior
      exact outer prior

theorem project_sat {e : Ends} {f : CNF Nat} (different : Distinct e) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (project e f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,holds⟩ := (project_exact different wide a).mp yes
    exact ⟨b,holds⟩
  · rintro ⟨b,yes⟩
    exact ⟨b,(project_exact different wide b).mpr ⟨b,fun _ _ => rfl,yes⟩⟩

theorem no_guards_of_palette {e : Ends} {f : CNF Nat} (no : admits e f (palette e f) = false) :
    guards e f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro g hg yes
  have alphabet := (List.mem_listsUpTo.mp hg).2
  have cover : admits e f (palette e f) = true := (admits_exact ..).mpr fun p => by
    obtain ⟨r,hr,sub,found⟩ := (admits_exact ..).mp yes p
    exact ⟨r,hr,fun l hl => alphabet l (sub hl),found⟩
  simp [no] at cover

def fastProject (e : Ends) (f : CNF Nat) : CNF Nat :=
  if admits e f (palette e f) then project e f else TwoTerminal.outsideRows f (names e)

theorem fastProject_eq (e : Ends) (f : CNF Nat) : fastProject e f = project e f := by
  cases status : admits e f (palette e f)
  · simp only [fastProject,status,Bool.false_eq_true,ite_false,project,no_guards_of_palette status,List.append_nil]
  · simp [fastProject,status]

end BooleanWitnessAlgebra.Conditional.Syndrome.CubeProjection
