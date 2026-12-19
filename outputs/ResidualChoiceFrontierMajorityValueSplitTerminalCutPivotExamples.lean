import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPeel
import ResidualChoiceFrontierMajorityValueSplitTerminalCutLower

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot

open SignedSharing (Form Triple Source rowHolds)

theorem parallel_core_empty (n : Nat) : (core (parallelPaths n)).1 = [] := by
  cases h : (core (parallelPaths n)).1 with
  | nil => rfl
  | cons r rest =>
    have rmem : r ∈ (core (parallelPaths n)).1 := by simp [h]
    obtain ⟨i,hi,shape⟩ := List.mem_map.mp ((core_sublist _).subset rmem)
    subst r
    let f := (core (parallelPaths n)).1
    have seen : i+2 ∈ names f := mem_names.mpr ⟨_,rmem,by simp [mentions]⟩
    have exactBlock : Universal (incident f (i+2)) (i+2) := by
      intro b
      refine ⟨b 0,?_⟩
      intro r incidentRow
      obtain ⟨live,touch⟩ := List.mem_filter.mp incidentRow
      obtain ⟨j,_,row⟩ := List.mem_map.mp ((core_sublist _).subset live)
      subst r
      have exactIndex : j+2 = i+2 := by
        rcases (mentions_exact _ _).mp touch with same | clash | clash
        · exact same
        · change 0 = i+2 at clash
          omega
        · change 1 = i+2 at clash
          omega
      left
      simp only [exactIndex,setBit,ite_true]
      have zero : 0 ≠ i+2 := by omega
      rw [ite_eq_right zero]
    have pass : eligible f (0,1) (i+2) = true :=
      (eligible_exact ..).mpr ⟨by omega,by omega,exactBlock⟩
    have reject := (pick_none ..).mp (core_closed (parallelPaths n)) (i+2) seen
    change eligible f (0,1) (i+2) = false at reject
    rw [reject] at pass
    contradiction

theorem parallel_solved (n : Nat) : solve (parallelPaths n) = some true := by
  have reduced : core (parallelPaths n) = ([],0,1) := Prod.ext (parallel_core_empty n) rfl
  have ok : decide (([],0,1) : Query) = some true := by decide +kernel
  simp [solve,reduced,ok]

def positiveStar : Form := [(2,0,1),(2,0,3),(2,0,4)]

def negativeStar : Form := positiveStar ++ [(2,3,4)]

theorem stars_same_support : (support positiveStar).toFinset = (support negativeStar).toFinset := by
  decide +kernel

theorem positive_star_accepts : accepts (incident positiveStar 2) 2 = true := by
  decide +kernel

theorem negative_star_rejects : accepts (incident negativeStar 2) 2 = false := by
  decide +kernel

theorem negative_star_has_unliftable_assignment :
    let b := fun x : Nat => x == 0 || x == 1
    b 0 = true ∧ b 3 = false ∧ Source (erase negativeStar 2) b ∧
      ∀ v, ¬ Source negativeStar (setBit b 2 v) := by
  dsimp
  refine ⟨rfl,rfl,?_,?_⟩
  · intro r h
    simp [erase,negativeStar,positiveStar,mentions] at h
  · intro v model
    cases v
    · have test := model (2,0,1) (by simp [negativeStar,positiveStar])
      simp [rowHolds,setBit] at test
    · have test := model (2,3,4) (by simp [negativeStar])
      simp [rowHolds,setBit] at test

def cascade : Query := ([(2,0,1),(3,2,2)],0,1)

theorem cascade_first_pass : pick cascade.1 cascade.2 = some 3 ∧
    eligible cascade.1 cascade.2 2 = false := by decide +kernel

theorem cascade_empties : core cascade = ([],0,1) := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot
