import ResidualWideRelativeArticulationNative
import ResidualWideRelativeComponentsControls

namespace CanonicalResidual.WideRelativeCompletion.Articulation.Controls

open Cslib.Logic.PL Cslib.Complexity
open Entry.Exterior (Batch Ready Model)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def bridge : CNF Nat := [[(0,true),(3,true)]]

def linked : Batch := (bridge,Components.Controls.listedSeparate.2)

def meshed : Batch := ([[(0,true),(3,true)],[(1,true),(4,true)]],linked.2)

private theorem empty_binary : ProjectedPins.Binary ([] : CNF Nat) := by
  intro _ h
  simp at h

private theorem bridge_binary : ProjectedPins.Binary bridge := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  decide

private theorem bridge_projection (ns : List Nat) (off : 3 ∉ ns ∨ 0 ∉ ns) (pins : Clause Nat) :
    pins ∈ ProjectedPins.projection [] ns ↔ pins ∈ ProjectedPins.projection bridge ns := by
  rw [ProjectedPins.projection_exact empty_binary,ProjectedPins.projection_exact bridge_binary]
  constructor
  · rintro ⟨a,_,rfl⟩
    rcases off with hs | hs
    · let upgraded (v : Nat) := if v = 3 then true else a v
      refine ⟨upgraded,by simp [bridge,CNF.eval_cons,Clause.eval_cons,Literal.eval,upgraded],?_⟩
      exact List.map_congr_left (fun x hx => congrArg (x,·) (ite_eq_right (fun e : x = 3 => hs (e ▸ hx))).symm)
    · let upgraded (v : Nat) := if v = 0 then true else a v
      refine ⟨upgraded,by simp [bridge,CNF.eval_cons,Clause.eval_cons,Literal.eval,upgraded],?_⟩
      exact List.map_congr_left (fun x hx => congrArg (x,·) (ite_eq_right (fun e : x = 0 => hs (e ▸ hx))).symm)
  · rintro ⟨a,_,eq⟩
    exact ⟨a,rfl,eq⟩

theorem linked_ready : Ready linked := by
  have listedReady : Ready Components.Controls.listedSeparate :=
    Components.Controls.listed_separate_eq.symm ▸ SharedPivot.Controls.separate_ready
  refine ⟨bridge_binary,?_⟩
  intro r seen
  have data := listedReady.2 r seen
  have off : 3 ∉ r.1 ∨ 0 ∉ r.1 := by
    change r ∈ Components.Controls.listedSeparate.2 at seen
    unfold Components.Controls.listedSeparate at seen
    rcases List.mem_pair.mp seen with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  exact ⟨fun pins => (data.1 pins).trans (bridge_projection _ off pins),data.2⟩

/-- info: ([0, 3], [2, 3], []) -/
#guard_msgs in
#eval (((catalogue linked).map Prod.fst).mergeSort Nat.ble,
  ((Cut.regions (Components.scaffold linked,0)).map List.length).mergeSort Nat.ble,
  (catalogue meshed).map Prod.fst)

/-- info: (none, some true) -/
#guard_msgs in
#eval (Components.decide 2 linked,scan 2 linked)

end CanonicalResidual.WideRelativeCompletion.Articulation.Controls
