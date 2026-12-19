import ResidualWidePairCapacityColour

namespace CanonicalResidual.WidePairSupport.Capacity.ColourImages.Replay

open Cslib.Logic.PL
open ColourApexFold (Graph adjacent)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (raw)

def path : Graph := ([0,1,2],[(0,1),(1,2)])

def wheel : Graph := ([0,1,2,3,4,5],[(0,1),(1,2),(2,3),(3,4),(4,0),
  (5,0),(5,1),(5,2),(5,3),(5,4)])

def triangle : Graph := ([0,1,2],[(0,1),(0,2),(1,2)])

def fourClique : Graph := ([0,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])

private theorem loopless_path : ColourApexFold.SquareParityPadding.Loopless path := by
  intro e h
  rcases List.mem_pair.mp h with rfl | rfl <;> decide

theorem path_sat : (raw path).Satisfiable := by
  apply (CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.raw_exact loopless_path).mpr
  refine ⟨fun i => if i = 1 then 1 else 0,?_⟩
  intro i hi j hj edge
  have iList : i = 0 ∨ i = 1 ∨ i = 2 := by simpa [path] using hi
  have jList : j = 0 ∨ j = 1 ∨ j = 2 := by simpa [path] using hj
  rcases iList with rfl | rfl | rfl <;> rcases jList with rfl | rfl | rfl <;>
    first | decide | cases edge

private theorem loopless_wheel : ColourApexFold.SquareParityPadding.Loopless wheel := by
  intro e h
  simp only [wheel,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem wheel_unsat : ¬ (raw wheel).Satisfiable := by
  intro yes
  obtain ⟨col,proper⟩ := (CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.raw_exact
    loopless_wheel).mp yes
  have bd (i : Nat) : (col i).val < 3 := (col i).isLt
  have edge (i j : Nat) (hi : i ∈ wheel.1) (hj : j ∈ wheel.1) (e : adjacent wheel i j = true) :
      (col i).val ≠ (col j).val :=
    fun eq => proper i hi j hj e (Fin.ext eq)
  have h0 := edge 0 5 (by decide) (by decide) (by decide)
  have h1 := edge 1 5 (by decide) (by decide) (by decide)
  have h2 := edge 2 5 (by decide) (by decide) (by decide)
  have h3 := edge 3 5 (by decide) (by decide) (by decide)
  have h4 := edge 4 5 (by decide) (by decide) (by decide)
  have r01 := edge 0 1 (by decide) (by decide) (by decide)
  have r12 := edge 1 2 (by decide) (by decide) (by decide)
  have r23 := edge 2 3 (by decide) (by decide) (by decide)
  have r34 := edge 3 4 (by decide) (by decide) (by decide)
  have r40 := edge 4 0 (by decide) (by decide) (by decide)
  have b0 := bd 0
  have b1 := bd 1
  have b2 := bd 2
  have b3 := bd 3
  have b4 := bd 4
  have b5 := bd 5
  omega

private def verifyOne (label : String) (g : Graph) (verdict : Option Bool) : IO Unit := do
  let f := raw g
  let p := prepare f
  let left := p.2.2
  let right := close p.2.1 left
  let answer := inspect f
  if left != right || answer != verdict then
    throw (IO.userError s!"{label}: expected {repr verdict}, got {repr answer}")
  IO.println s!"{label}: {left.length} ordered edges all retained, direct verdict {repr answer}"

#eval do
  verifyOne "Three-vertex path (SAT)" path none
  verifyOne "Odd wheel (UNSAT)" wheel none
  verifyOne "Triangle" triangle (some true)
  verifyOne "Four-clique" fourClique (some false)

end CanonicalResidual.WidePairSupport.Capacity.ColourImages.Replay
