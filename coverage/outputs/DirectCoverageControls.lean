
import DirectCoverageRunner

namespace CanonicalResidual.Coverage.DirectRecognition.Controls

open Cslib.Logic.PL ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit

def a : Vertex := (0,0)
def b : Vertex := (1,0)
def merged : Color := .inl 0
def isolates : Instance Vertex := ([[a],[b]],[])
def coarse : Labels := [(a,merged),(b,merged)]

private theorem hues (v : Vertex) (c : Color) :
    HasColor (isolates,coarse) v c ↔ (v = a ∨ v = b) ∧ c = merged := by
  simp only [HasColor,coarse,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  tauto

theorem coarse_shape : Shape (isolates,coarse) := by
  refine ⟨⟨?_,by decide +kernel,?_,?_⟩,?_,?_,?_,?_⟩
  · intro row h
    simp only [isolates,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> decide
  · simp [isolates]
  · intro v
    refine ⟨[],by simp,?_⟩
    simp [isolates,Adjacent]
  · intro v
    constructor
    · intro h
      exact ⟨merged,(hues v merged).mpr ⟨by simpa [isolates] using h,rfl⟩⟩
    · rintro ⟨c,h⟩
      simpa [isolates] using ((hues v c).mp h).1
  · intro v c d h j
    exact ((hues v c).mp h).2.trans ((hues v d).mp j).2.symm
  · simp [isolates,Adjacent]
  · intro c v w x y ex ex'
    have hv := ((hues v c).mp ex.2.1).1
    have hw := ((hues w c).mp ex.2.2.1).1
    have hx := ((hues x c).mp ex'.2.1).1
    have hy := ((hues y c).mp ex'.2.2.1).1
    have nv := ex.1
    have nx := ex'.1
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem canonical_beats_coarse : within (tagged isolates) 0 = true ∧
    within (isolates,coarse) 0 = false := by decide +kernel

def fourPath : Instance Vertex :=
  ([[(0,0)],[(1,0)],[(2,0)],[(3,0)]],[((0,0),(1,0)),((1,0),(2,0)),((2,0),(3,0))])

def threePath : Instance Vertex :=
  ([[(0,0)],[(1,0)],[(2,0)]],[((0,0),(1,0)),((1,0),(2,0))])

theorem path_cutoff : recognize fourPath = none ∧
    recognize threePath = some (tagged threePath) := by
  have checkFour : check fourPath = false := by decide +kernel
  have checkThree : check threePath = true := by decide +kernel
  simp [recognize,checkFour,checkThree]

def yesFormula : CNF Nat := [[(0,true),(1,true),(2,true)]]
def noFormula : CNF Nat := [[(0,true)],[(0,false)]]

theorem runnable_controls :
    normalizedSolve 0 yesFormula = some true ∧ normalizedSolve 0 noFormula = some false := by
  decide +native

end CanonicalResidual.Coverage.DirectRecognition.Controls

#print axioms CanonicalResidual.Coverage.DirectRecognition.Controls.canonical_beats_coarse
#print axioms CanonicalResidual.Coverage.DirectRecognition.Controls.runnable_controls

