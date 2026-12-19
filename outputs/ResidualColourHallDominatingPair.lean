import ResidualColourHallFixedSupport

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

open TwoPortProjection (phaseColour)

def NarrowTable (q : State) : Prop := ∀ v ∈ q.1.1,(colours q.2 v).length ≤ 2

private theorem colours_missing {t : Table} {v c : Nat} (range : c < 3) (absent : (v,c) ∉ t) :
    (colours t v).length ≤ 2 := by
  have paletteHas : c ∈ palette := by interval_cases c <;> decide
  have small : (colours t v).length < palette.length := by
    change (palette.filter fun a => t.contains (v,a)).length < palette.length
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨c,paletteHas,fun h => absent (List.contains_iff_mem.mp h)⟩
  exact Nat.le_of_lt_succ small

private theorem narrow_subsets {q r : State} (vertices : r.1.1 ⊆ q.1.1)
    (table : r.2 ⊆ q.2) (prior : NarrowTable q) : NarrowTable r := by
  intro v live
  have inclusion : (colours r.2 v).toFinset ⊆ (colours q.2 v).toFinset := by
    intro c used
    obtain ⟨h,allowed⟩ := List.mem_filter.mp (List.mem_toFinset.mp used)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h,List.contains_iff_mem.mpr
      (table (List.contains_iff_mem.mp allowed))⟩)
  have covers := Finset.card_le_card inclusion
  have distinct : palette.Nodup := by decide
  have rUnique : (colours r.2 v).Nodup := distinct.filter _
  have qUnique : (colours q.2 v).Nodup := distinct.filter _
  rw [List.toFinset_card_of_nodup rUnique,List.toFinset_card_of_nodup qUnique] at covers
  exact covers.trans (prior v (vertices live))

private theorem narrow_shrink {q : State} (known : NarrowTable q) : NarrowTable (shrink q) :=
  narrow_subsets (survivors_sublist q).subset List.filter_sublist.subset known

theorem inspect_defined_of_narrow {q : State} (known : NarrowTable q) : inspect q ≠ none := by
  have all : narrow q = q.1.1 := List.filter_eq_self.mpr (fun v used => decide_eq_true (known v used))
  change (if emptyDomain q then some false
    else if BinaryMenus.solve (binary q) then
      if (narrow q).length == q.1.1.length then some true else none
    else some false) ≠ none
  rw [all]
  cases emptyDomain q <;> cases BinaryMenus.solve (binary q) <;> simp

theorem after_probes_defined_of_narrow {q : State} (known : NarrowTable q) : afterProbes q ≠ none := by
  have retained : closeProbes q ⊆ q.2 := (close_sublist (fun rows => tighten_sublist (q.1,rows)) q.2).subset
  have smaller : NarrowTable (q.1,closeProbes q) :=
    narrow_subsets (q := q) (r := (q.1,closeProbes q)) (fun _ h => h) retained known
  exact inspect_defined_of_narrow (narrow_shrink smaller)

private theorem only_pin {t : Table} {v c b : Nat} (used : (v,b) ∈ pin t (v,c)) : b = c := by
  have h := (List.mem_filter.mp used).2
  simpa using h

private theorem colour_single_of_only {t : Table} {v c : Nat} (range : c < 3) (existsC : (v,c) ∈ t)
    (only : ∀ k,(v,k) ∈ t → k = c) : colours t v = [c] := by
  have equation : colours t v = palette.filter (· == c) := by
    apply List.filter_congr
    intro k _
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => beq_iff_eq.mpr (only k (List.contains_iff_mem.mp h)),
      fun h => by obtain rfl := beq_iff_eq.mp h; exact List.contains_iff_mem.mpr existsC⟩
  rw [equation]
  interval_cases c <;> decide

private theorem force_omits_adjacent {g : Graph} {t : Table} {u v c : Nat}
    (live : u ∈ g.1) (pin : (u,c) ∈ t) (read : colours t u = [c])
    (edge : adjacent g u v = true) (fixed : force (g,t) = t) : (v,c) ∉ t := by
  intro used
  have single : (u,c) ∈ singles (g,t) :=
    List.mem_filter.mpr ⟨pin,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr live,beq_iff_eq.mpr read⟩⟩
  have hit : adjacentSingle g (singles (g,t)) (v,c) = true :=
    List.any_eq_true.mpr ⟨(u,c),single,by simpa using edge⟩
  have preserves : (v,c) ∈ force (g,t) := fixed.symm ▸ used
  have good := (List.mem_filter.mp preserves).2
  change (!adjacentSingle g (singles (g,t)) (v,c)) = true at good
  rw [hit] at good
  contradiction

def Dominates (g : Graph) (e : Edge) : Prop :=
  ∀ v ∈ g.1, v = e.1 ∨ v = e.2 ∨ adjacent g e.1 v = true ∨ adjacent g e.2 v = true

theorem dominating_phase_accepted {g : Graph} {e : Edge} {same : Bool}
    (a : e.1 ∈ g.1) (b : e.2 ∈ g.1) (covers : Dominates g e)
    (pinned : Pinned g e same) : atPhase (g,initialise g) e same = some true := by
  let q : State := (g,seeded (initialise g) e same)
  let t := forced q
  let c := (phaseColour same).val
  obtain ⟨paint,fit⟩ := (seeded_exact g a b same).mpr pinned
  have fixed : force (g,t) = t := close_fixed (fun rows => force_sublist (g,rows)) q.2
  have values := (forced_exact q paint).mpr fit
  have outer := (pin_exact (g := g) (t := pin (initialise g) (e.1,0)) (p := (e.2,c)) b paint).mp fit
  have first := ((pin_exact (g := g) (t := initialise g) (p := (e.1,0)) a paint).mp outer.1).2
  have containsA : (e.1,0) ∈ t := by simpa only [first] using values.2 e.1 a
  have containsB : (e.2,c) ∈ t := by simpa only [outer.2] using values.2 e.2 b
  have onlyA (k : Nat) (h : (e.1,k) ∈ t) : k = 0 := by
    have before : (e.1,k) ∈ q.2 := (forced_sublist q).subset h
    exact only_pin (List.mem_filter.mp before).1
  have onlyB (k : Nat) (h : (e.2,k) ∈ t) : k = c :=
    only_pin ((forced_sublist q).subset h)
  have narrowA := colour_single_of_only (by decide) containsA onlyA
  have narrowB := colour_single_of_only (phaseColour same).isLt containsB onlyB
  have narrow : NarrowTable (g,t) := by
    intro v live
    rcases covers v live with h | h | h | h
    · subst v
      rw [narrowA]
      decide
    · subst v
      rw [narrowB]
      simp
    · exact colours_missing (by decide) (force_omits_adjacent a containsA narrowA h fixed)
    · exact colours_missing (phaseColour same).isLt (force_omits_adjacent b containsB narrowB h fixed)
  have defined : atPhase (g,initialise g) e same ≠ none :=
    after_probes_defined_of_narrow (narrow_shrink narrow)
  cases hit : atPhase (g,initialise g) e same with
  | none => exact (defined hit).elim
  | some value =>
    have yes := (phase_exact (g := g) (e := e) (same := same) a b hit).mpr pinned
    exact congrArg some yes

attribute [local irreducible] afterProbes atPhase in
theorem solve_core_accepts_dominating_pair {g : Graph} {e : Edge} (a : e.1 ∈ g.1) (b : e.2 ∈ g.1)
    (different : e.1 ≠ e.2) (covers : Dominates g e) (sat : Colourable g 3) :
    solveCore g = some true := by
  let q : State := (g,initialise g)
  have combined : atPair q e = some true := by
    have any : ∀ a b, a = some true ∨ b = some true → combine a b = some true := by decide +kernel
    change combine (atPhase q e true) (atPhase q e false) = some true
    apply any
    exact ((colourable_phases a b).mp sat).imp
      (dominating_phase_accepted a b covers) (dominating_phase_accepted a b covers)
  have scanDefined : scan q ≠ none := by
    intro missing
    have skip := List.findSome?_eq_none_iff.mp missing e (TileScan.orderedCuts_complete a b different)
    rw [combined] at skip
    contradiction
  have coreDefined : solveCore g ≠ none := by
    intro noneFound
    change (afterProbes q).orElse (fun _ => scan q) = none at noneFound
    cases h : afterProbes q
    · exact scanDefined (by simpa only [h,Option.orElse_none] using noneFound)
    · simp only [h,Option.orElse_some] at noneFound
      contradiction
  cases answer : solveCore g with
  | none => exact (coreDefined answer).elim
  | some value => exact congrArg some ((solve_core_exact (g := g) answer).mpr sat)

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
