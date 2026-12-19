import ResidualImplicationSyndromeScaffoldTriangleCell
import ResidualImplicationSyndromeScaffoldZeroSums

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Replay

open Cslib.Logic.PL
open Barrier (Triple render)
open ModThreeDense (F)

set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

def positive : List Triple := [(0,1,2),(0,3,4)]

def tetrahedron : List Triple := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

theorem positive_expanded_sat : (render (expand positive)).Satisfiable := by
  apply (expand_exact _).mpr
  refine ⟨fun i => i == 0,(boolean_exact positive _).mpr ?_⟩
  intro t ht
  simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> decide +kernel

theorem tetrahedron_inconsistent : ¬ ∃ a,Models tetrahedron a := by
  rintro ⟨a,model⟩
  have h0 := model (0,1,2) (by simp [tetrahedron])
  have h1 := model (0,1,3) (by simp [tetrahedron])
  have h2 := model (0,2,3) (by simp [tetrahedron])
  have h3 := model (1,2,3) (by simp [tetrahedron])
  simp only [sumAt] at h0 h1 h2 h3
  have conflict : 3 * (a 0 + a 1 + a 2 + a 3) = 4 := by
    linear_combination h0 + h1 + h2 + h3
  rw [show (3 : F) = 0 by decide +kernel,zero_mul,show (4 : F) = 1 by decide +kernel] at conflict
  exact (by decide +kernel : (0 : F) ≠ 1) conflict

theorem tetrahedron_expanded_unsat : ¬ (render (expand tetrahedron)).Satisfiable := by
  intro h
  obtain ⟨b,model⟩ := (expand_exact _).mp h
  exact tetrahedron_inconsistent ⟨_,(boolean_exact _ _).mp model⟩

theorem tetrahedron_expanded_compatible : compatible (expand tetrahedron) = true :=
  expand_compatible _

def run (label : String) (ts : List Triple) (rows names : Nat) : IO Unit := do
  let raw := render (expand ts)
  let some bank := Differences.ZeroSums.bankFor raw
    | throw (IO.userError s!"{label}: unexpected modular inconsistency")
  let oldPins := Differences.units bank
  let newLinks := Differences.ZeroSums.links bank
  let distinctSigs := bank.all fun x => bank.all fun y => x.1 == y.1 || x.2.coeffs != y.2.coeffs
  let numRows := (recover raw).length
  let numNames := raw.distinctVars.length
  let data := (numRows,numNames,distinctSigs,oldPins.length,newLinks.length)
  if data != (rows,names,true,0,0) then
    throw (IO.userError s!"{label}: unexpected recovered rows, names, pairwise distinct signatures, pins, links: {repr data}")
  IO.println s!"{label}: recovered rows, names, pairwise distinct signatures, pins, links: {repr data}"

def verify : IO Unit := do
  run "SAT expansion" positive 14 23
  run "UNSAT expansion" tetrahedron 28 40

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Replay
