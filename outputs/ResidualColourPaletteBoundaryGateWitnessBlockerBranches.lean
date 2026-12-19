import ResidualColourPaletteBoundaryGateWitnessSharedDefault

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBranch

open Cslib.Logic.PL
open Support (Table Scope)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow thin wide blocker offRow offRows binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

abbrev Panel := Scope × ChoiceRow

def blockers (q : Scope × Literal Nat) : ChoiceRow :=
  blocker ((q.1.1,WitnessBinary.alphabet (thin q.1.2)),q.2)

def letters (s : Scope) : ChoiceRow := WitnessBinary.alphabet (wide s.2)

def alternatives (q : Panel) : ChoiceRow :=
  (letters q.1).filter fun p => blockers (q.1,p) != q.2

def guaranteed (q : Panel) : ChoiceRow :=
  (letters q.1).filter fun p => (blockers (q.1,p)).all q.2.contains

def probe (q : Panel × Literal Nat) : Bool :=
  Support.allowedPair q.1.1.1 q.2 q.2 &&
    binary (q.1.1.1,offRows (q.1.1.2,q.1.2 ++ blockers (q.1.1,q.2)))

def possible (q : Panel) : ChoiceRow :=
  (letters q.1).filter fun p => probe (q,p)

def restrictRow (q : ChoiceRow × ChoiceRow) : ChoiceRow :=
  q.1.filter q.2.contains

def restrictRows (q : CNF Nat × ChoiceRow) : CNF Nat :=
  (wide q.1).map fun r => restrictRow (r,q.2)

def activeRows (q : Panel) : CNF Nat :=
  thin q.1.2 ++ restrictRows (q.1.2,alternatives q)

def safeRows (q : Panel) : CNF Nat :=
  offRows (q.1.2,q.2) ++ restrictRows (q.1.2,guaranteed q)

def prunedRows (q : Panel) : CNF Nat :=
  offRows (q.1.2,q.2) ++ restrictRows (q.1.2,possible q)

def answers (q : Panel) : Option Bool :=
  let active := (q.1.1,activeRows q)
  if WitnessBinary.fits active.2 then
    if binary active then some true
    else
      if !binary (q.1.1,offRows (q.1.2,q.2)) then some false
      else
        let safe := (q.1.1,safeRows q)
        if WitnessBinary.fits safe.2 && binary safe then some true
        else
          let residual := (q.1.1,prunedRows q)
          if WitnessBinary.fits residual.2 then some (binary residual) else none
  else none

def roots (s : Scope) : CNF Nat :=
  (((wide s.2).headD []).map fun p => blockers (s,p)).dedup

def solve (s : Scope) : Option Bool :=
  if WitnessBinary.fits s.2 then some (binary s)
  else (roots s).findSome? fun b => answers (s,b)

theorem restrict_row_mem {p : Literal Nat} {q : ChoiceRow × ChoiceRow} :
    p ∈ restrictRow q ↔ p ∈ q.1 ∧ p ∈ q.2 := by
  simp [restrictRow]

theorem letter_of_wide {s : Scope} {r : ChoiceRow} {p : Literal Nat}
    (hr : r ∈ wide s.2) (hp : p ∈ r) : p ∈ letters s :=
  WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨r,hr,hp⟩)

theorem probe_exact {q : Panel} {p : Literal Nat} :
    probe (q,p) = true ↔ Support.allowedPair q.1.1 p p = true ∧
      Covered q.1.1 (offRows (q.1.2,q.2 ++ blockers (q.1,p))) := by
  rw [probe,Bool.and_eq_true,WitnessDefault.binary_exact (WitnessDefault.off_width q.1.2 _)]

private theorem use_clique {t : Table} {rs : CNF Nat} {ps : ChoiceRow}
    (pairs : Witness.clique (t,ps) = true) (covers : ∀ r ∈ rs,∃ p ∈ r,p ∈ ps) :
    Covered t rs := by
  let used := ps.filter fun p => rs.flatten.contains p
  have selected {p : Literal Nat} : p ∈ used ↔ p ∈ ps ∧ p ∈ rs.flatten := by simp [used]
  refine ⟨used,fun _ hp => (selected.mp hp).2,(Witness.clique_exact _).mpr ?_,?_⟩
  · intro p hp q hq
    exact (Witness.clique_exact _).mp pairs p (selected.mp hp).1 q (selected.mp hq).1
  · intro r hr
    obtain ⟨p,hp,listed⟩ := covers r hr
    exact ⟨p,hp,selected.mpr ⟨listed,List.mem_flatten.mpr ⟨r,hr,hp⟩⟩⟩

private theorem restore {t : Table} {rs ns : CNF Nat} {as : ChoiceRow}
    (part : ∀ r ∈ thin rs,∃ u ∈ ns,u ⊆ r)
    (sat : Covered t (ns ++ restrictRows (rs,as))) : Covered t rs := by
  obtain ⟨ps,_,pairs,covers⟩ := sat
  refine use_clique pairs ?_
  intro r hr
  by_cases small : r.length ≤ 2
  · obtain ⟨u,hu,lift⟩ := part r (WitnessDefault.thin_mem.mpr ⟨hr,small⟩)
    obtain ⟨p,hp,pick⟩ := covers u (List.mem_append_left _ hu)
    exact ⟨p,lift hp,pick⟩
  · have wideRow := WitnessDefault.wide_mem.mpr ⟨hr,small⟩
    have kept : restrictRow (r,as) ∈ restrictRows (rs,as) := List.mem_map_of_mem wideRow
    obtain ⟨p,hp,pick⟩ := covers (restrictRow (r,as)) (List.mem_append_right _ kept)
    exact ⟨p,(restrict_row_mem.mp hp).1,pick⟩

private theorem off_part (rs : CNF Nat) (b : ChoiceRow) :
    ∀ r ∈ thin rs,∃ u ∈ offRows (rs,b),u ⊆ r :=
  fun r hr => ⟨offRow (b,r),List.mem_map_of_mem hr,fun _ hp => (WitnessDefault.off_row_mem.mp hp).1⟩

theorem safe_sound {q : Panel} (sat : Covered q.1.1 (safeRows q)) : Covered q.1.1 q.1.2 :=
  restore (off_part q.1.2 q.2) sat

theorem pruned_needs_base {q : Panel} (sat : Covered q.1.1 (prunedRows q)) :
    Covered q.1.1 (offRows (q.1.2,q.2)) := by
  obtain ⟨ps,_,pairs,covers⟩ := sat
  exact use_clique pairs (fun r hr => covers r (List.mem_append_left _ hr))

private theorem narrowed {q : Panel} {ps : ChoiceRow} (pairs : Witness.clique (q.1.1,ps) = true)
    (covers : ∀ r ∈ q.1.2,∃ p ∈ r,p ∈ ps) {bs : ChoiceRow}
    (absent : ∀ p ∈ ps,p ∈ WitnessBinary.alphabet (thin q.1.2) → p ∉ bs) :
    Covered q.1.1 (offRows (q.1.2,bs)) := by
  refine use_clique pairs ?_
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,hp,pick⟩ := covers u (WitnessDefault.thin_mem.mp hu).1
  exact ⟨p,WitnessDefault.off_row_mem.mpr ⟨hp,absent p pick
    (WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨u,hu,hp⟩))⟩,pick⟩

private theorem allowed_from_cover {q : Panel} {ps : ChoiceRow}
    (pairs : Witness.clique (q.1.1,ps) = true) (covers : ∀ r ∈ q.1.2,∃ p ∈ r,p ∈ ps)
    (quiet : ∀ p ∈ ps,p ∈ WitnessBinary.alphabet (thin q.1.2) → p ∉ q.2) {p : Literal Nat}
    (hp : p ∈ ps) : probe (q,p) = true := by
  have allows := (Witness.clique_exact _).mp pairs
  refine probe_exact.mpr ⟨allows p hp p hp,narrowed pairs covers ?_⟩
  intro l hl base ban
  rcases List.mem_append.mp ban with common | blocked
  · exact quiet l hl base common
  · have no := (WitnessDefault.blocker_mem.mp blocked).2
    have yes : WitnessSeparator.compatibleWith ((q.1.1,p),l) = true :=
      Bool.and_eq_true_iff.mpr ⟨allows p hp l hl,allows l hl p hp⟩
    exact Bool.noConfusion (no.symm.trans yes)

theorem branch_exact (q : Panel) : Covered q.1.1 q.1.2 ↔
    Covered q.1.1 (activeRows q) ∨ Covered q.1.1 (prunedRows q) := by
  constructor
  · rintro ⟨ps,_,pairs,covers⟩
    by_cases hit : ∃ p ∈ ps,p ∈ WitnessBinary.alphabet (thin q.1.2) ∧ p ∈ q.2
    · obtain ⟨p,hp,base,blocked⟩ := hit
      left
      refine use_clique pairs ?_
      intro r hr
      rcases List.mem_append.mp hr with narrow | changed
      · exact covers r (WitnessDefault.thin_mem.mp narrow).1
      · have fromWide : r ∈ (wide q.1.2).map (fun u => restrictRow (u,alternatives q)) := changed
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp fromWide
        obtain ⟨l,hl,pick⟩ := covers u (WitnessDefault.wide_mem.mp hu).1
        refine ⟨l,restrict_row_mem.mpr ⟨hl,List.mem_filter.mpr ⟨letter_of_wide hu hl,?_⟩⟩,pick⟩
        apply bne_iff_ne.mpr
        intro same
        have blockedBy : p ∈ blockers (q.1,l) := same.symm ▸ blocked
        have allows := (Witness.clique_exact _).mp pairs
        have yes : WitnessSeparator.compatibleWith ((q.1.1,l),p) = true :=
          Bool.and_eq_true_iff.mpr ⟨allows l pick p hp,allows p hp l pick⟩
        exact Bool.noConfusion (((WitnessDefault.blocker_mem.mp blockedBy).2).symm.trans yes)
    · have quiet : ∀ p ∈ ps,p ∈ WitnessBinary.alphabet (thin q.1.2) → p ∉ q.2 :=
        fun p hp hb bad => hit ⟨p,hp,hb,bad⟩
      right
      refine use_clique pairs ?_
      intro r hr
      rcases List.mem_append.mp hr with narrow | changed
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp narrow
        obtain ⟨l,hl,pick⟩ := covers u (WitnessDefault.thin_mem.mp hu).1
        exact ⟨l,WitnessDefault.off_row_mem.mpr ⟨hl,quiet l pick
          (WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨u,hu,hl⟩))⟩,pick⟩
      · have fromWide : r ∈ (wide q.1.2).map (fun u => restrictRow (u,possible q)) := changed
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp fromWide
        obtain ⟨l,hl,pick⟩ := covers u (WitnessDefault.wide_mem.mp hu).1
        exact ⟨l,restrict_row_mem.mpr ⟨hl,List.mem_filter.mpr
          ⟨letter_of_wide hu hl,allowed_from_cover pairs covers quiet pick⟩⟩,pick⟩
  · rintro (active | quiet)
    · exact restore (fun r hr => ⟨r,hr,List.Subset.refl _⟩) active
    · exact restore (off_part q.1.2 q.2) quiet

private theorem binary_of_fit {s : Scope} (fit : WitnessBinary.fits s.2 = true) :
    binary s = true ↔ Covered s.1 s.2 :=
  WitnessDefault.binary_exact (fun r hr => of_decide_eq_true (List.all_eq_true.mp fit r hr))

theorem answers_exact {q : Panel} {b : Bool} (got : answers q = some b) :
    b = true ↔ Covered q.1.1 q.1.2 := by
  by_cases fit : WitnessBinary.fits (activeRows q) = true
  · simp only [answers,ite_eq_left fit] at got
    have active := binary_of_fit (s := (q.1.1,activeRows q)) fit
    by_cases yes : binary (q.1.1,activeRows q) = true
    · rw [ite_eq_left yes] at got
      cases got
      exact ⟨fun _ => (branch_exact q).mpr (Or.inl (active.mp yes)),fun _ => rfl⟩
    · rw [ite_eq_right yes] at got
      have blocked : ¬ Covered q.1.1 (activeRows q) := fun cover => yes (active.mpr cover)
      by_cases noneOff : (!binary (q.1.1,offRows (q.1.2,q.2))) = true
      · rw [ite_eq_left noneOff] at got
        cases got
        have hfalse : binary (q.1.1,offRows (q.1.2,q.2)) = false := by
          simpa only [Bool.not_eq_true'] using noneOff
        have empty : ¬ Covered q.1.1 (offRows (q.1.2,q.2)) := by
          intro sat
          have check := WitnessDefault.binary_exact (s := (q.1.1,offRows (q.1.2,q.2)))
            (WitnessDefault.off_width q.1.2 q.2)
          exact Bool.noConfusion (hfalse.symm.trans (check.mpr sat))
        refine ⟨Bool.noConfusion,fun sat => ?_⟩
        rcases (branch_exact q).mp sat with a | o
        · exact (blocked a).elim
        · exact (empty (pruned_needs_base o)).elim
      · rw [ite_eq_right noneOff] at got
        by_cases passes : (WitnessBinary.fits (safeRows q) && binary (q.1.1,safeRows q)) = true
        · rw [ite_eq_left passes] at got
          cases got
          have ⟨shape,sat⟩ := Bool.and_eq_true_iff.mp passes
          exact ⟨fun _ => safe_sound ((binary_of_fit (s := (q.1.1,safeRows q)) shape).mp sat),fun _ => rfl⟩
        · rw [ite_eq_right passes] at got
          by_cases shape : WitnessBinary.fits (prunedRows q) = true
          · rw [ite_eq_left shape] at got
            cases got
            exact (binary_of_fit (s := (q.1.1,prunedRows q)) shape).trans ⟨fun x => (branch_exact q).mpr (Or.inr x),
              fun sat => ((branch_exact q).mp sat).resolve_left blocked⟩
          · rw [ite_eq_right shape] at got
            cases got
  · simp only [answers,ite_eq_right fit] at got
    cases got

theorem solve_exact {s : Scope} {b : Bool} (got : solve s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  unfold solve at got
  split at got
  · rename_i yes
    cases got
    exact binary_of_fit yes
  · obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some got
    exact answers_exact found

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBranch
