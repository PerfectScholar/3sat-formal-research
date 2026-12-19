import ResidualColourPortPhaseForce

/-! The local phase conditions glue through the one shared orbit. -/
namespace CanonicalResidual.ColourApexFold.PortPhaseForce

open TwoPortProjection (Enclosed Phase interior interior_member phaseColour phase_orbit)
open TwoPortProjection.Discovery (frame component mem_component mem_available)
open TilePartialScan (parts)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

theorem realizes_phase (g : Graph) (e : Edge) (r : List Nat) (same : Bool) :
    Realizes (interior g e r) e same ↔ Phase g e r same := by
  constructor
  · rintro ⟨f,fit,vote⟩
    rw [← vote]
    exact (phase_orbit g e r _ _).mpr ⟨f,fit,rfl,rfl⟩
  · rintro ⟨f,fit,first,last⟩
    exact ⟨f,fit,by rw [first,last]; cases same <;> decide⟩

private theorem closed_of_part {g : Graph} {e : Edge} {r : List Nat}
    (first : e.1 ∈ g.1) (last : e.2 ∈ g.1) (apart : e.1 ≠ e.2)
    (used : r ∈ parts (frame (g,e))) : Enclosed g e r := by
  obtain ⟨seed,_,rfl⟩ := listed_component used
  exact TwoPortProjection.Discovery.component_enclosed (q := (g,e)) (seed := seed) first last apart

private theorem part_unique {q : Cut} {r s : List Nat} {v : Nat}
    (hr : r ∈ parts (frame q)) (hs : s ∈ parts (frame q)) (vr : v ∈ r) (vs : v ∈ s) : r = s := by
  obtain ⟨a,_,rfl⟩ := listed_component hr
  obtain ⟨b,_,rfl⟩ := listed_component hs
  exact (TerminalCut.Ports.flood_same (mem_component.mp vr).2).trans
    (TerminalCut.Ports.flood_same (mem_component.mp vs).2).symm

theorem realizes_parts {g : Graph} {e : Edge} (first : e.1 ∈ g.1) (last : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) (same : Bool) :
    Realizes g e same ↔ Realizes (interior g e []) e same ∧
      ∀ r ∈ parts (frame (g,e)),Realizes (interior g e r) e same := by
  classical
  have emptyClosed : Enclosed g e [] :=
    ⟨first,last,apart,by simp,by simp,by simp,by simp⟩
  constructor
  · intro model
    exact ⟨local_restriction emptyClosed model,fun _ used =>
      local_restriction (closed_of_part first last apart used) model⟩
  · rintro ⟨boundary,regions⟩
    obtain ⟨base,baseProper,baseFirst,baseLast⟩ := (realizes_phase g e [] same).mp boundary
    have canonical (r : List Nat) (used : r ∈ parts (frame (g,e))) : Phase g e r same :=
      (realizes_phase g e r same).mp (regions r used)
    choose localColour localProper localFirst localLast using canonical
    let Own (v : Nat) := ∃ r ∈ parts (frame (g,e)),v ∈ r
    let paint (v : Nat) := if h : Own v then localColour h.choose h.choose_spec.1 v else base v
    have ownLeft : ¬ Own e.1 := by
      rintro ⟨r,used,live⟩
      exact (closed_of_part first last apart used).primaryOutside live
    have ownRight : ¬ Own e.2 := by
      rintro ⟨r,used,live⟩
      exact (closed_of_part first last apart used).secondaryOutside live
    have firstBase : paint e.1 = base e.1 := dite_eq_right ownLeft
    have lastBase : paint e.2 = base e.2 := dite_eq_right ownRight
    have onPart {v : Nat} {r : List Nat} (used : r ∈ parts (frame (g,e))) (live : v ∈ r) :
        paint v = localColour r used v := by
      have owner : Own v := ⟨r,used,live⟩
      have eq := part_unique owner.choose_spec.1 used owner.choose_spec.2 live
      simp only [paint,dite_eq_left owner]
      congr 1
    have local_agree {v : Nat} {r : List Nat} (used : r ∈ parts (frame (g,e)))
        (live : v ∈ (interior g e r).1) : paint v = localColour r used v := by
      rcases interior_member.mp live with h | h | h
      · rw [h,firstBase,baseFirst,localFirst r used]
      · rw [h,lastBase,baseLast,localLast r used]
      · exact onPart used h
    have fromPart (x y : Nat) {r : List Nat} (used : r ∈ parts (frame (g,e))) (hx : x ∈ r)
        (hy : y ∈ g.1) (edge : adjacent g x y = true) : paint x ≠ paint y := by
      have here : x ∈ (interior g e r).1 := interior_member.mpr (.inr (.inr hx))
      have there : y ∈ (interior g e r).1 := interior_member.mpr
        ((closed_of_part first last apart used).isolated x hx y hy edge)
      rw [local_agree used here,local_agree used there]
      exact localProper r used x here y there ((induced_adjacent here there).trans edge)
    have portOnly (v : Nat) (live : v ∈ g.1) (off : ¬ Own v) : v ∈ (interior g e []).1 := by
      apply interior_member.mpr
      by_cases atLeft : v = e.1
      · exact .inl atLeft
      by_cases atRight : v = e.2
      · exact .inr (.inl atRight)
      have enabled : v ∈ (frame (g,e)).1 := mem_available.mpr ⟨live,atLeft,atRight⟩
      exact (off ⟨_,TilePartialScan.component_listed enabled,mem_component.mpr ⟨enabled,.refl⟩⟩).elim
    refine ⟨paint,?_,by rw [firstBase,lastBase,baseFirst,baseLast]; cases same <;> decide⟩
    intro x hx y hy edge
    by_cases xOwn : Own x
    · obtain ⟨r,used,live⟩ := xOwn
      exact fromPart x y used live hy edge
    by_cases yOwn : Own y
    · obtain ⟨r,used,live⟩ := yOwn
      exact (fromPart y x used live hx ((adjacent_symm g x y).symm.trans edge)).symm
    have ⟨atX,atY⟩ := And.intro (portOnly x hx xOwn) (portOnly y hy yOwn)
    change (if h : Own x then _ else base x) ≠ (if h : Own y then _ else base y)
    rw [dite_eq_right xOwn,dite_eq_right yOwn]
    exact baseProper x atX y atY ((induced_adjacent atX atY).trans edge)

theorem phase_compiled_parts {g : Graph} {e : Edge} (first : e.1 ∈ g.1) (last : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) (same : Bool) :
    Realizes g e same ↔ Colourable (materialize ((interior g e [],e),same)) 3 ∧
      ∀ r ∈ parts (frame (g,e)),Colourable (materialize ((interior g e r,e),same)) 3 := by
  have localExact (r : List Nat) : Colourable (materialize ((interior g e r,e),same)) 3 ↔
      Realizes (interior g e r) e same :=
    materialize_exact (OnePortPeel.induced_scope _ _) (interior_member.mpr (.inl rfl))
      (interior_member.mpr (.inr (.inl rfl))) apart same
  rw [realizes_parts first last apart same,localExact]
  exact and_congr_right' (forall_congr' (fun r => imp_congr_right (fun _ => (localExact r).symm)))


theorem phase_refutation_is_local {g : Graph} {e : Edge} (first : e.1 ∈ g.1) (last : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) {same : Bool} (boundary : Realizes (interior g e []) e same) :
    (¬ Realizes g e same) ↔ ∃ r ∈ parts (frame (g,e)),¬ Realizes (interior g e r) e same := by
  classical
  rw [realizes_parts first last apart same]
  simp [boundary]

end CanonicalResidual.ColourApexFold.PortPhaseForce
