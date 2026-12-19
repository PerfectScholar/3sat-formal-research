import ResidualColourDomainClosure
import ResidualColourTileScan

namespace CanonicalResidual.ColourApexFold.ColourDomain

open TwoPortProjection (phaseColour)

def seeded (t : Table) (e : Edge) (same : Bool) : Table :=
  pin (pin t (e.1,0)) (e.2,(phaseColour same).val)

def atPhase (q : State) (e : Edge) (same : Bool) : Option Bool :=
  decideState (q.1,seeded q.2 e same)

def Pinned (g : Graph) (e : Edge) (same : Bool) : Prop :=
  ∃ f : Nat → Fin 3,Proper g f ∧ f e.1 = 0 ∧ f e.2 = phaseColour same

theorem seeded_exact (g : Graph) {e : Edge} (x : e.1 ∈ g.1) (y : e.2 ∈ g.1) (same : Bool) :
    Feasible (g,seeded (initialise g) e same) ↔ Pinned g e same := by
  unfold Feasible seeded Pinned
  apply exists_congr
  intro f
  rw [pin_exact (g := g) (p := (e.2,(phaseColour same).val)) y f,
    pin_exact (g := g) (p := (e.1,0)) x f,initialise_exact,and_assoc]
  constructor
  · rintro ⟨proper,one,two⟩
    exact ⟨proper,Fin.ext one,Fin.ext two⟩
  · rintro ⟨proper,one,two⟩
    exact ⟨proper,congrArg Fin.val one,congrArg Fin.val two⟩

private theorem proper_whole {g : Graph} {e : Edge} (x : e.1 ∈ g.1) (y : e.2 ∈ g.1) (f : Nat → Fin 3) :
    Proper (TwoPortProjection.interior g e g.1) f ↔ Proper g f := by
  have includes {v : Nat} (used : v ∈ g.1) : v ∈ (TwoPortProjection.interior g e g.1).1 :=
    TwoPortProjection.interior_member.mpr (.inr (.inr used))
  have within {v : Nat} (used : v ∈ (TwoPortProjection.interior g e g.1).1) : v ∈ g.1 := by
    rcases TwoPortProjection.interior_member.mp used with rfl | rfl | h
    · exact x
    · exact y
    · exact h
  exact ⟨fun h a ha b hb edge => h a (includes ha) b (includes hb)
      ((induced_adjacent (g := g) (includes ha) (includes hb)).trans edge),
    fun h a ha b hb edge => h a (within ha) b (within hb) ((induced_adjacent (g := g) ha hb).symm.trans edge)⟩

theorem colourable_phases {g : Graph} {e : Edge} (x : e.1 ∈ g.1) (y : e.2 ∈ g.1) :
    Colourable g 3 ↔ Pinned g e true ∨ Pinned g e false := by
  constructor
  · rintro ⟨f,proper⟩
    have h := (TwoPortProjection.phase_orbit g e g.1 (f e.1) (f e.2)).mpr
      ⟨f,(proper_whole x y f).mpr proper,rfl,rfl⟩
    obtain ⟨p,correct,first,last⟩ := h
    have model : Pinned g e (decide (f e.1 = f e.2)) := ⟨p,(proper_whole x y p).mp correct,first,last⟩
    by_cases equal : f e.1 = f e.2
    · exact .inl (by simpa only [equal,decide_true] using model)
    · exact .inr (by simpa only [decide_eq_false_iff_not.mpr equal] using model)
  · rintro (⟨f,h,_,_⟩ | ⟨f,h,_,_⟩) <;> exact ⟨f,h⟩

def combine (a b : Option Bool) : Option Bool :=
  if a == some true || b == some true then some true
  else if a == some false && b == some false then some false else none

private theorem combine_accepts (a b : Option Bool) :
    combine a b = some true → a = some true ∨ b = some true := by
  revert a b
  decide +kernel

private theorem combine_rejects (a b : Option Bool) :
    combine a b = some false → a = some false ∧ b = some false := by
  revert a b
  decide +kernel

def atPair (q : State) (e : Edge) : Option Bool :=
  combine (atPhase q e true) (atPhase q e false)

theorem at_pair_exact {g : Graph} {e : Edge} (x : e.1 ∈ g.1) (y : e.2 ∈ g.1) {answer : Bool}
    (found : atPair (g,initialise g) e = some answer) : answer = true ↔ Colourable g 3 := by
  cases answer
  · have results := combine_rejects _ _ found
    have neg (phase : Bool) (hit : atPhase (g,initialise g) e phase = some false) : ¬ Pinned g e phase :=
      fun yes => decide_state_rejects hit ((seeded_exact g x y phase).mpr yes)
    simp only [Bool.false_eq_true,false_iff,colourable_phases x y,not_or]
    exact ⟨neg true results.1,neg false results.2⟩
  · have results := combine_accepts _ _ found
    have pos (phase : Bool) (hit : atPhase (g,initialise g) e phase = some true) : Pinned g e phase :=
      (seeded_exact g x y phase).mp (decide_state_accepts hit)
    simp only [iff_true_left,colourable_phases x y]
    exact results.imp (pos true) (pos false)

def scan (q : State) : Option Bool :=
  (TileScan.orderedCuts q.1).findSome? (atPair q)

private theorem ordered_cuts_live {g : Graph} {e : Edge} (used : e ∈ TileScan.orderedCuts g) :
    e.1 ∈ g.1 ∧ e.2 ∈ g.1 := by
  rcases List.mem_append.mp used with forward | backward
  · have names := TwoPortProjection.Discovery.mem_pairs.mp forward
    exact ⟨names.1,names.2.1⟩
  · obtain ⟨f,inside,rfl⟩ := List.mem_map.mp backward
    have names := TwoPortProjection.Discovery.mem_pairs.mp inside
    exact ⟨names.2.1,names.1⟩

theorem scan_exact {g : Graph} {b : Bool} (found : scan (g,initialise g) = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨e,used,hit⟩ := List.exists_of_findSome?_eq_some found
  have live := ordered_cuts_live used
  exact at_pair_exact live.1 live.2 hit

theorem scan_complete {q : State} {e : Edge} {b : Bool}
    (used : e ∈ TileScan.orderedCuts q.1) (hit : atPair q e = some b) : scan q ≠ none := by
  intro empty
  have off := List.findSome?_eq_none_iff.mp empty e used
  rw [hit] at off
  contradiction

def solveGraph (g : Graph) : Option Bool :=
  let q : State := (g,initialise g)
  (decideState q).orElse fun _ => scan q

theorem solve_graph_exact {g : Graph} {b : Bool} (found : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  cases first : decideState (g,initialise g)
  · exact scan_exact (by simpa [solveGraph,first] using found)
  · rename_i before
    have same : before = b := by simpa [solveGraph,first] using found
    subst before
    cases b
    · simp only [Bool.false_eq_true,false_iff]
      rintro ⟨f,fit⟩
      exact decide_state_rejects first ⟨f,(initialise_exact g f).mpr fit⟩
    · simp only [iff_true_left]
      obtain ⟨f,fit⟩ := decide_state_accepts first
      exact ⟨f,(initialise_exact g f).mp fit⟩

theorem solve_graph_complete {g : Graph} {e : Edge} {b : Bool}
    (used : e ∈ TileScan.orderedCuts g) (hit : atPair (g,initialise g) e = some b) : solveGraph g ≠ none := by
  have scanned := scan_complete used hit
  intro empty
  cases first : decideState (g,initialise g) <;> simp [solveGraph,first,scanned] at empty

end CanonicalResidual.ColourApexFold.ColourDomain
