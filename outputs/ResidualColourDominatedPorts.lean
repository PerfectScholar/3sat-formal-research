import ResidualColourBinaryMenus
import ResidualColourOnePortPeel

/-! Two dominating boundary vertices reduce every interior colour domain to at most two. -/
namespace CanonicalResidual.ColourApexFold.DominatedPorts

open TwoPortProjection (Proposal Enclosed interior interior_member Phase phaseColour rewrite)

def Dominate (g : Graph) (ports : Edge) (r : List Nat) : Prop :=
  ∀ v ∈ r,adjacent g ports.1 v = true ∨ adjacent g ports.2 v = true

def dominated (p : Proposal) : Bool :=
  p.2.2.all fun v => adjacent p.1 p.2.1.1 v || adjacent p.1 p.2.1.2 v

theorem dominated_exact (p : Proposal) :
    dominated p = true ↔ Dominate p.1 p.2.1 p.2.2 := by
  simp only [dominated,Dominate,List.all_eq_true,Bool.or_eq_true_iff]

abbrev Context := Graph × Edge × Bool

def secondary (same : Bool) : Nat := if same then 0 else 1

def menu (q : Context) (v : Nat) : Edge :=
  if v == q.2.1.1 then (0,0)
  else if v == q.2.1.2 then (secondary q.2.2,secondary q.2.2)
  else if adjacent q.1 q.2.1.1 v || q.2.2 then (1,2)
  else (0,2)

def menus (q : Context) : BinaryMenus.Input :=
  (q.1,q.1.1.map fun v => (v,menu q v))

def inside (p : Proposal) : Graph := interior p.1 p.2.1 p.2.2

def solvePhase (q : Context) : Bool := BinaryMenus.solve (menus q)

def phaseCheck (p : Proposal × Bool) : Bool :=
  solvePhase (inside p.1,p.1.2.1,p.2)

private theorem menu_here (q : Context) {v : Nat} (used : v ∈ q.1.1) :
    BinaryMenus.menuAt (menus q).2 v = menu q v :=
  TileKeys.lookup_map _ _ used

private theorem first_pin (q : Context) (used : q.2.1.1 ∈ q.1.1) (b : Bool) :
    BinaryMenus.colour (menus q).2 q.2.1.1 b = 0 := by
  apply Fin.ext
  cases b <;> simp [BinaryMenus.colour,BinaryMenus.code,menu_here q used,menu]

private theorem second_pin (q : Context) (used : q.2.1.2 ∈ q.1.1) (apart : q.2.1.1 ≠ q.2.1.2) (b : Bool) :
    BinaryMenus.colour (menus q).2 q.2.1.2 b = phaseColour q.2.2 := by
  apply Fin.ext
  have skip : (q.2.1.2 == q.2.1.1) ≠ true := fun h => apart (beq_iff_eq.mp h).symm
  cases b <;> cases h : q.2.2 <;>
    simp [BinaryMenus.colour,BinaryMenus.code,menu_here q used,menu,skip,secondary,phaseColour,h]

private theorem avoid_zero (x : Fin 3) (off : x ≠ 0) : x = 1 ∨ x = 2 := by
  revert off
  fin_cases x <;> decide

private theorem avoid_one (x : Fin 3) (off : x ≠ 1) : x = 0 ∨ x = 2 := by
  revert off
  fin_cases x <;> decide

private theorem respects_menus {p : Proposal} (closed : Enclosed p.1 p.2.1 p.2.2)
    (covered : Dominate p.1 p.2.1 p.2.2) {same : Bool} {f : Nat → Fin 3}
    (proper : Proper (inside p) f) (first : f p.2.1.1 = 0) (last : f p.2.1.2 = phaseColour same) :
    BinaryMenus.Respects (menus (inside p,p.2.1,same)) f := by
  let q : Context := (inside p,p.2.1,same)
  have h₁ : p.2.1.1 ∈ (inside p).1 := interior_member.mpr (.inl rfl)
  have h₂ : p.2.1.2 ∈ (inside p).1 := interior_member.mpr (.inr (.inl rfl))
  intro v present
  change v ∈ (inside p).1 at present
  rcases interior_member.mp present with h | h | h
  · subst v
    exact .inl (first.trans (first_pin q h₁ false).symm)
  · subst v
    exact .inl (last.trans (second_pin q h₂ closed.distinct false).symm)
  · have notFirst : v ≠ p.2.1.1 := fun eq => closed.primaryOutside (eq ▸ h)
    have notLast : v ≠ p.2.1.2 := fun eq => closed.secondaryOutside (eq ▸ h)
    have a : (v == p.2.1.1) ≠ true := fun yes => notFirst (beq_iff_eq.mp yes)
    have b : (v == p.2.1.2) ≠ true := fun yes => notLast (beq_iff_eq.mp yes)
    have primaryLink : adjacent (inside p) p.2.1.1 v = adjacent p.1 p.2.1.1 v :=
      induced_adjacent h₁ present
    have secondaryLink : adjacent (inside p) p.2.1.2 v = adjacent p.1 p.2.1.2 v :=
      induced_adjacent h₂ present
    change f v = BinaryMenus.colour (menus q).2 v false ∨
      f v = BinaryMenus.colour (menus q).2 v true
    have ifMenu : BinaryMenus.menuAt (menus q).2 v =
        if adjacent p.1 p.2.1.1 v || same then (1,2) else (0,2) := by
      rw [menu_here q present,menu]
      change (if v == p.2.1.1 then (0,0)
        else if v == p.2.1.2 then _ else if adjacent (inside p) p.2.1.1 v || same then (1,2) else (0,2)) = _
      rw [ite_eq_right a,ite_eq_right b,primaryLink]
    cases near : adjacent p.1 p.2.1.1 v
    · have other := (covered v h).resolve_left (by simp [near])
      have differs := (proper _ h₂ v present (secondaryLink.trans other)).symm
      rw [last] at differs
      cases same
      · have x := avoid_one (f v) (by simpa [phaseColour] using differs)
        simpa [BinaryMenus.colour,BinaryMenus.code,ifMenu,near] using x
      · have x := avoid_zero (f v) (by simpa [phaseColour] using differs)
        simpa [BinaryMenus.colour,BinaryMenus.code,ifMenu,near] using x
    · have differs := (proper _ h₁ v present (primaryLink.trans near)).symm
      rw [first] at differs
      have x := avoid_zero (f v) differs
      simpa [BinaryMenus.colour,BinaryMenus.code,ifMenu,near] using x

theorem phase_exact {p : Proposal} (closed : Enclosed p.1 p.2.1 p.2.2)
    (covered : Dominate p.1 p.2.1 p.2.2) (same : Bool) :
    phaseCheck (p,same) = true ↔ Phase p.1 p.2.1 p.2.2 same := by
  let q : Context := (inside p,p.2.1,same)
  have scope : PairQuotient.ScopedEdges (inside p) := OnePortPeel.induced_scope _ _
  have h₁ : p.2.1.1 ∈ (inside p).1 := interior_member.mpr (.inl rfl)
  have h₂ : p.2.1.2 ∈ (inside p).1 := interior_member.mpr (.inr (.inl rfl))
  change BinaryMenus.solve (menus q) = true ↔ _
  rw [BinaryMenus.solve_exact scope]
  constructor
  · rintro ⟨f,proper,fit⟩
    refine ⟨f,proper,?_,?_⟩
    · rcases fit p.2.1.1 h₁ with h | h
      · exact h.trans (first_pin q h₁ false)
      · exact h.trans (first_pin q h₁ true)
    · rcases fit p.2.1.2 h₂ with h | h
      · exact h.trans (second_pin q h₂ closed.distinct false)
      · exact h.trans (second_pin q h₂ closed.distinct true)
  · rintro ⟨f,proper,first,last⟩
    exact ⟨f,proper,respects_menus closed covered proper first last⟩

def eligible (p : Proposal) : Bool :=
  !p.2.2.isEmpty && TwoPortProjection.closedCheck p && dominated p

theorem eligible_exact (p : Proposal) :
    eligible p = true ↔ p.2.2 ≠ [] ∧ Enclosed p.1 p.2.1 p.2.2 ∧ Dominate p.1 p.2.1 p.2.2 := by
  simp [eligible,dominated_exact,TwoPortProjection.closedCheck_exact,and_assoc]

def phases (p : Proposal) : Bool × Bool :=
  let g := inside p
  (solvePhase (g,p.2.1,true),solvePhase (g,p.2.1,false))

def project (p : Proposal) : Option (Option Graph) :=
  if eligible p then
    let b := phases p
    some (rewrite p.1 p.2.1 p.2.2 b.1 b.2)
  else none

theorem project_eq (p : Proposal) : project p =
    if eligible p then some (rewrite p.1 p.2.1 p.2.2 (phaseCheck (p,true)) (phaseCheck (p,false)))
    else none := rfl

theorem project_exact {p : Proposal} {out : Option Graph} (hit : project p = some out) :
    PairQuotient.Feasible out ↔ Colourable p.1 3 := by
  rw [project_eq] at hit
  split at hit
  · rename_i accepted
    have ⟨_,closed,covered⟩ := (eligible_exact p).mp accepted
    cases hit
    exact TwoPortProjection.rewrite_exact closed (phase_exact closed covered true) (phase_exact closed covered false)
  · contradiction

def badNeighbourhood (g : Graph) : Bool := g.1.any fun a => !OnePortPeel.check g (shadows g a)

theorem neighbourhood_two {g : Graph} {a : Nat} (live : a ∈ g.1) (h : Colourable g 3) :
    Colourable (induce g (shadows g a)) 2 := by
  obtain ⟨f,proper⟩ := h
  have away (x : Nat) (here : x ∈ shadows g a) : f x ≠ f a :=
    (proper a live x (mem_shadows.mp here).1 (mem_shadows.mp here).2).symm
  let small (v : Nat) : Fin 2 := if hv : v ∈ shadows g a then compress (f a) (f v) (away v hv) else 0
  refine ⟨small,fun x hx y hy link => ?_⟩
  change x ∈ shadows g a at hx
  change y ∈ shadows g a at hy
  have before : adjacent g x y = true := (induced_adjacent hx hy).symm.trans link
  have different := proper x (mem_shadows.mp hx).1 y (mem_shadows.mp hy).1 before
  simpa only [small,dite_eq_left hx,dite_eq_left hy] using compress_ne (away x hx) (away y hy) different

theorem bad_neighbourhood_sound {g : Graph} (hit : badNeighbourhood g = true) :
    ¬ Colourable g 3 := by
  intro model
  obtain ⟨a,live,notTwo⟩ := List.any_eq_true.mp hit
  have passes := (OnePortPeel.check_exact g (shadows g a)).mpr (neighbourhood_two live model)
  simp only [passes,Bool.not_true] at notTwo
  contradiction

end CanonicalResidual.ColourApexFold.DominatedPorts
