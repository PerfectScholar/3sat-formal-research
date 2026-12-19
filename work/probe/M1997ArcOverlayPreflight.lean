import ResidualScopeGuardImplicationTable

namespace ProjectionArcOverlayPreflight

open Relation (ReflTransGen)

variable {V : Type} (original added : V → V → Prop) (endpoint : V → Prop)

def union (x y : V) : Prop := original x y ∨ added x y

def localArc (x y : V) : Prop :=
  endpoint x ∧ endpoint y ∧ (ReflTransGen original x y ∨ added x y)

theorem reach_between_endpoints
    (marks : ∀ {x y}, added x y → endpoint x ∧ endpoint y)
    {a b : V} (start : endpoint a) (finish : endpoint b) :
    ReflTransGen (union original added) a b ↔
      ReflTransGen (localArc original added endpoint) a b := by
  have decompose {z : V} (p : ReflTransGen (union original added) a z) :
      ∃ w, endpoint w ∧ ReflTransGen (localArc original added endpoint) a w ∧
        ReflTransGen original w z := by
    induction p with
    | refl => exact ⟨a,start,.refl,.refl⟩
    | @tail u v _ edge ih =>
      obtain ⟨w,hw,taken,suffix⟩ := ih
      rcases edge with old | new
      · exact ⟨w,hw,taken,suffix.tail old⟩
      · obtain ⟨hu,hv⟩ := marks new
        exact ⟨v,hv,(taken.tail ⟨hw,hu,Or.inl suffix⟩).tail ⟨hu,hv,Or.inr new⟩,.refl⟩
  constructor
  · intro p
    obtain ⟨w,hw,taken,suffix⟩ := decompose p
    exact taken.tail ⟨hw,finish,Or.inl suffix⟩
  · intro p
    induction p with
    | refl => exact .refl
    | tail _ edge ih =>
      rcases edge.2.2 with path | new
      · have replica {x y} (h : ReflTransGen original x y) :
            ReflTransGen (union original added) x y := by
          induction h with
          | refl => exact .refl
          | tail _ e ih => exact ih.tail (Or.inl e)
        exact (ih edge.1).trans (replica path)
      · exact (ih edge.1).tail (Or.inr new)

theorem uses_added_endpoint
    (marks : ∀ {x y}, added x y → endpoint x ∧ endpoint y)
    {a b : V} (p : ReflTransGen (union original added) a b) :
    ReflTransGen original a b ∨
      ∃ w, endpoint w ∧ ReflTransGen (union original added) a w ∧
        ReflTransGen (union original added) w b := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail u v initial edge ih =>
    rcases edge with old | new
    · rcases ih with onlyOld | ⟨w,hw,left,right⟩
      · exact Or.inl (onlyOld.tail old)
      · exact Or.inr ⟨w,hw,left,right.tail (Or.inl old)⟩
    · exact Or.inr ⟨u,(marks new).1,initial,.single (Or.inr new)⟩

#print axioms reach_between_endpoints
#print axioms uses_added_endpoint

open Cslib.Logic.PL

abbrev Lit := Literal Nat
abbrev Path (f : CNF Nat) := ReflTransGen f.Implies

private theorem literal_twice (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem union_arc (base extra : CNF Nat) (x y : Lit) :
    (base ++ extra).Implies x y ↔ union base.Implies extra.Implies x y := by
  constructor
  · rintro ⟨r,hr,left,right,only⟩
    exact (List.mem_append.mp hr).imp (fun used => ⟨r,used,left,right,only⟩)
      (fun used => ⟨r,used,left,right,only⟩)
  · rintro (⟨r,hr,left,right,only⟩ | ⟨r,hr,left,right,only⟩)
    · exact ⟨r,List.mem_append_left _ hr,left,right,only⟩
    · exact ⟨r,List.mem_append_right _ hr,left,right,only⟩

private theorem union_path (base extra : CNF Nat) (x y : Lit) :
    Path (base ++ extra) x y ↔ ReflTransGen (union base.Implies extra.Implies) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ((union_arc ..).mp e)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ((union_arc ..).mpr e)

private theorem added_vertices {f : CNF Nat} {x y : Lit} (edge : f.Implies x y) :
    x.1 ∈ f.vars ∧ y.1 ∈ f.vars := by
  obtain ⟨r,used,left,right,_⟩ := edge
  exact ⟨CNF.mem_vars.mpr ⟨r,used,x.negate.2,left⟩,CNF.mem_vars.mpr ⟨r,used,y.2,right⟩⟩

private theorem move_contradiction {f : CNF Nat} {c r : Lit} (first : Path f r c)
    (last : Path f c r.negate) (back : Path f r.negate r) :
    Path f c c.negate ∧ Path f c.negate c := by
  have reflected := CNF.reach_negate last
  rw [literal_twice r] at reflected
  exact ⟨last.trans (back.trans reflected),(CNF.reach_negate first).trans (back.trans first)⟩

/-- If the base is consistent, a new contradictory component has a vertex
from an added clause, and both searches can stay on added-clause endpoints. -/
theorem localized_conflict {base extra : CNF Nat} (live : base.Satisfiable)
    (thin : ∀ r ∈ base ++ extra,r.length ≤ 2) :
    ¬ (base ++ extra).Satisfiable ↔ [] ∈ extra ∨
      ∃ v ∈ extra.vars,
        ReflTransGen (localArc base.Implies extra.Implies (fun l : Lit => l.1 ∈ extra.vars))
          (v,true) (v,false) ∧
        ReflTransGen (localArc base.Implies extra.Implies (fun l : Lit => l.1 ∈ extra.vars))
          (v,false) (v,true) := by
  rw [CNF.not_satisfiable_iff_of_width_le_two thin]
  have route {x y : Lit} (hx : x.1 ∈ extra.vars) (hy : y.1 ∈ extra.vars) :
      Path (base ++ extra) x y ↔
        ReflTransGen (localArc base.Implies extra.Implies (fun l : Lit => l.1 ∈ extra.vars)) x y :=
    (union_path ..).trans (reach_between_endpoints base.Implies extra.Implies
      (fun l : Lit => l.1 ∈ extra.vars) (fun h => added_vertices h) (a := x) (b := y) hx hy)
  have new_on_path {x y : Lit} (h : Path (base ++ extra) x y) :
      Path base x y ∨ ∃ w : Lit, w.1 ∈ extra.vars ∧
        Path (base ++ extra) x w ∧ Path (base ++ extra) w y := by
    rcases uses_added_endpoint base.Implies extra.Implies (fun l : Lit => l.1 ∈ extra.vars)
        (fun edge => added_vertices edge) ((union_path ..).mp h) with old | ⟨w,hw,left,right⟩
    · exact Or.inl old
    · exact Or.inr ⟨w,hw,(union_path ..).mpr left,(union_path ..).mpr right⟩
  have relocate {c r : Lit} (hc : c.1 ∈ extra.vars)
      (first : Path (base ++ extra) r c) (last : Path (base ++ extra) c r.negate)
      (back : Path (base ++ extra) r.negate r) :
      ∃ v ∈ extra.vars,
        ReflTransGen (localArc base.Implies extra.Implies (fun l : Lit => l.1 ∈ extra.vars))
          (v,true) (v,false) ∧
        ReflTransGen (localArc base.Implies extra.Implies (fun l : Lit => l.1 ∈ extra.vars))
          (v,false) (v,true) := by
    have both := move_contradiction first last back
    rcases c with ⟨v,b⟩
    cases b
    · exact ⟨v,hc,(route (x := (v,true)) (y := (v,false)) hc hc).mp both.2,
        (route (x := (v,false)) (y := (v,true)) hc hc).mp both.1⟩
    · exact ⟨v,hc,(route (x := (v,true)) (y := (v,false)) hc hc).mp both.1,
        (route (x := (v,false)) (y := (v,true)) hc hc).mp both.2⟩
  constructor
  · rintro (empty | ⟨v,left,right⟩)
    · rcases List.mem_append.mp empty with old | new
      · exact (CNF.not_satisfiable_of_nil_mem old live).elim
      · exact Or.inl new
    · apply Or.inr
      rcases new_on_path left with oldL | ⟨w,hw,first,last⟩
      · rcases new_on_path right with oldR | ⟨w,hw,first,last⟩
        · exact (CNF.not_satisfiable_of_reach (ℓ := (v,true)) oldL oldR live).elim
        · exact relocate (r := (v,false)) hw first last left
      · exact relocate (r := (v,true)) hw first last right
  · rintro (empty | ⟨v,hv,left,right⟩)
    · exact Or.inl (List.mem_append_right _ empty)
    · exact Or.inr ⟨v,(route (x := (v,true)) (y := (v,false)) hv hv).mpr left,
        (route (x := (v,false)) (y := (v,true)) hv hv).mpr right⟩

#print axioms localized_conflict

end ProjectionArcOverlayPreflight
