import ResidualWideRelativePairCutNative
import ResidualWideRelativeArticulationControls

namespace CanonicalResidual.WideRelativeCompletion.PairCut.Controls

open Cslib.Logic.PL Cslib.Complexity
open Entry.Exterior (Batch Ready)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def exterior : CNF Nat := [[(0,true),(3,true)],[(1,true),(4,true)]]

def meshed : Batch := (exterior,Components.Controls.listedSeparate.2)

def reinforced : Batch := (exterior ++ [[(2,true),(5,true)]],meshed.2)

private theorem empty_binary : ProjectedPins.Binary ([] : CNF Nat) := by
  intro _ h
  simp at h

private theorem exterior_binary : ProjectedPins.Binary exterior := by
  intro c seen
  simp only [exterior,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> decide

private theorem free_projection (ns : List Nat) (free : ∀ c ∈ exterior, ∃ v ∉ ns, (v,true) ∈ c)
    (pins : Clause Nat) : pins ∈ ProjectedPins.projection [] ns ↔ pins ∈ ProjectedPins.projection exterior ns := by
  rw [ProjectedPins.projection_exact empty_binary,ProjectedPins.projection_exact exterior_binary]
  constructor
  · rintro ⟨a,_,rfl⟩
    let upgrade (v : Nat) := if v ∈ ns then a v else true
    refine ⟨upgrade,?_,?_⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      obtain ⟨v,off,pos⟩ := free c hc
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),pos,by simp [upgrade,off]⟩
    · exact List.map_congr_left (fun v hv => congrArg (v,·) (ite_eq_left hv).symm)
  · rintro ⟨a,_,eq⟩
    exact ⟨a,rfl,eq⟩

theorem meshed_ready : Ready meshed := by
  have base : Ready Components.Controls.listedSeparate :=
    Components.Controls.listed_separate_eq.symm ▸ SharedPivot.Controls.separate_ready
  refine ⟨exterior_binary,?_⟩
  intro r seen
  have data := base.2 r seen
  have free : ∀ c ∈ exterior,∃ v ∉ r.1,(v,true) ∈ c := by
    change r ∈ Components.Controls.listedSeparate.2 at seen
    unfold Components.Controls.listedSeparate at seen
    intro c used
    simp only [exterior,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases List.mem_pair.mp seen with rfl | rfl <;> rcases used with rfl | rfl
    · exact ⟨3,by decide,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨4,by decide,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨0,by decide,List.mem_cons_self⟩
    · exact ⟨1,by decide,List.mem_cons_self⟩
  exact ⟨fun pins => (data.1 pins).trans (free_projection r.1 free pins),data.2⟩

/-- info: ([], 4, [1, 3], 0) -/
#guard_msgs in
#eval ((Articulation.catalogue meshed).map Prod.fst,(catalogue meshed).length,
  ((Cut.regions (Components.scaffold meshed,(0,1))).map List.length).mergeSort Nat.ble,
  (catalogue reinforced).length)

/-- info: (none, some true) -/
#guard_msgs in
#eval (Articulation.decide 2 meshed,scan 2 meshed)

end CanonicalResidual.WideRelativeCompletion.PairCut.Controls
