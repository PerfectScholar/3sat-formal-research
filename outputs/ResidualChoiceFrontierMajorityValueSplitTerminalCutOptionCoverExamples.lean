import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options

open SignedSharing (Source)
open Merge (connected_exact Walk)

def sharedSample : Query := ([(2,3,4),(2,3,5),(2,3,6)],0,1)
def rotatedSample : Query := ([(4,2,3),(5,2,3),(6,2,3)],0,1)

theorem sample_supports :
    sharedSample.1.map (fun r => (Pivot.rowNames r).toFinset) =
      rotatedSample.1.map (fun r => (Pivot.rowNames r).toFinset) := by decide +kernel

theorem sample_covers :
    findCover 1 (prepare sharedSample).2 = some [(2,3)] ∧
    findCover 1 (prepare rotatedSample).2 = none ∧
    findCover 3 (prepare rotatedSample).2 = some [(2,4),(2,5),(2,6)] := by decide +kernel

private theorem sample_pinned :
    Pinned sharedSample ∧ Pinned rotatedSample := by
  let a (v : Nat) := v == 0
  have same (r : SignedSharing.Triple) (left : r.1 ≠ 0) (right : r.2.1 ≠ 0) :
      SignedSharing.rowHolds r a := Or.inl (by simp [a,left,right])
  constructor
  · refine ⟨a,?_,rfl,rfl⟩
    intro r hr
    simp only [sharedSample,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact same _ (by decide) (by decide)
  · refine ⟨a,?_,rfl,rfl⟩
    intro r hr
    simp only [rotatedSample,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact same _ (by decide) (by decide)

private theorem not_connected_empty : Merge.connected [] 0 1 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have trace := (connected_exact ..).mp yes
  have all {x y : Nat} (walk : Walk [] x y) : x = y := by
    induction walk with
    | refl => rfl
    | tail _ e _ => exact (e.elim List.not_mem_nil List.not_mem_nil).elim
  have same := all trace
  omega

theorem sample_output :
    solve 1 sharedSample = some true ∧ solve 1 rotatedSample = none ∧ solve 3 rotatedSample = some true := by
  have sharedCover : ∃ c,Covers (prepare sharedSample).2 c ∧ c.length ≤ 1 :=
    ⟨_,findCover_sound sample_covers.1⟩
  have rotatedCover : ∃ c,Covers (prepare rotatedSample).2 c ∧ c.length ≤ 3 :=
    ⟨_,findCover_sound sample_covers.2.2⟩
  have accepts {q : Query} {cap : Nat}
      (bounds : ∃ c,Covers (prepare q).2 c ∧ c.length ≤ cap) (yes : Pinned q) :
      solve cap q = some true := by
    obtain ⟨b,h⟩ := solve_complete_at_cover bounds
    rwa [(solve_sound h).mpr yes] at h
  have empty : (prepare rotatedSample).1 = [] := by decide +kernel
  refine ⟨accepts sharedCover sample_pinned.1,?_,accepts rotatedCover sample_pinned.2⟩
  change (if Merge.connected (prepare rotatedSample).1 0 1 then some false else
    (findCover 1 (prepare rotatedSample).2).map (useCover 1 (snapshot rotatedSample))) = none
  simp [empty,not_connected_empty,sample_covers.2.1]

def pinSample : Query := ([(0,1,3),(3,1,1),(2,0,1),(2,2,4)],0,1)

theorem pinSample_prepare : prepare pinSample = ([(0,3),(1,3)],[]) := by decide +kernel

theorem pinSample_early_return : solve 0 pinSample = some false := by
  have first : Merge.Arc [(0,3),(1,3)] 0 3 := .inl (by simp)
  have second : Merge.Arc [(0,3),(1,3)] 3 1 := .inr (by simp)
  have path := (Relation.ReflTransGen.single first).tail second
  have joined : Merge.connected (prepare pinSample).1 0 1 = true := by
    rw [pinSample_prepare]
    exact (connected_exact ..).mpr path
  change (if Merge.connected (prepare pinSample).1 0 1 then some false else
      (findCover 0 (prepare pinSample).2).map (useCover 0 (snapshot pinSample))) = some false
  simp [joined]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
