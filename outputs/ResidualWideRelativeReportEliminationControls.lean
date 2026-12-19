import ResidualWideRelativeReportElimination
import ResidualWideRelativePairCutControls

namespace CanonicalResidual.WideRelativeCompletion.ReportElimination.Controls

open Cslib.Logic.PL
open Entry.Exterior (Batch Ready Report)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

abbrev reinforced := PairCut.Controls.reinforced

private theorem binary : ProjectedPins.Binary reinforced.1 := by
  intro c hc
  change c ∈ [[(0,true),(3,true)],[(1,true),(4,true)],[(2,true),(5,true)]] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

private theorem free_projection (ns : List Nat)
    (free : ∀ c ∈ reinforced.1, ∃ v ∉ ns, (v,true) ∈ c)
    (pins : Clause Nat) :
    pins ∈ ProjectedPins.projection [] ns ↔ pins ∈ ProjectedPins.projection reinforced.1 ns := by
  have empty : ProjectedPins.Binary ([] : CNF Nat) := by intro _ h; simp at h
  rw [ProjectedPins.projection_exact empty,ProjectedPins.projection_exact binary]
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

theorem reinforced_ready : Ready reinforced := by
  have ready : Ready Components.Controls.listedSeparate :=
    Components.Controls.listed_separate_eq.symm ▸ SharedPivot.Controls.separate_ready
  refine ⟨binary,?_⟩
  intro r seen
  have data := ready.2 r seen
  have free : ∀ c ∈ reinforced.1, ∃ v ∉ r.1, (v,true) ∈ c := by
    change r ∈ Components.Controls.listedSeparate.2 at seen
    unfold Components.Controls.listedSeparate at seen
    intro c used
    change c ∈ [[(0,true),(3,true)],[(1,true),(4,true)],[(2,true),(5,true)]] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases List.mem_pair.mp seen with rfl | rfl <;> rcases used with rfl | rfl | rfl
    · exact ⟨3,by decide,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨4,by decide,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨5,by decide,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨0,by decide,List.mem_cons_self⟩
    · exact ⟨1,by decide,List.mem_cons_self⟩
    · exact ⟨2,by decide,List.mem_cons_self⟩
  exact ⟨fun pins => (data.1 pins).trans (free_projection r.1 free pins),data.2⟩

def first : Report := reinforced.2.headD ([],[],[])

def extra : Report :=
  (first.1,first.2.1,first.2.2 ++ [[(0,true),(1,true),(2,false)],[(0,true),(1,false),(2,true)]])

def amended : Batch := (reinforced.1,extra :: reinforced.2.drop 1)

private theorem first_mem : first ∈ reinforced.2 := by decide

theorem amended_ready : Ready amended := by
  refine ⟨binary,?_⟩
  intro r used
  change r ∈ extra :: reinforced.2.drop 1 at used
  rcases List.mem_cons.mp used with rfl | tail
  · have data := reinforced_ready.2 first first_mem
    refine ⟨data.1,?_⟩
    intro pins positive
    change pins ∈ first.2.2 ++ [[(0,true),(1,true),(2,false)],[(0,true),(1,false),(2,true)]] at positive
    rcases List.mem_append.mp positive with kept | added
    · exact data.2 kept
    · rcases List.mem_pair.mp added with rfl | rfl <;> decide
  · exact reinforced_ready.2 r (List.mem_of_mem_drop tail)

theorem same_wiring :
    reinforced.1 = amended.1 ∧ reinforced.2.map Prod.fst = amended.2.map Prod.fst := by
  decide

/-- info: (true, true, true, true, true) -/
#guard_msgs in
#eval ((Articulation.catalogue reinforced).isEmpty,(PairCut.catalogue reinforced).isEmpty,
  (PairCut.catalogue amended).isEmpty,
  (eliminate reinforced first).isSome,(eliminate amended extra).isNone)

/-- info: some true -/
#guard_msgs in
#eval scan 2 reinforced

end CanonicalResidual.WideRelativeCompletion.ReportElimination.Controls
