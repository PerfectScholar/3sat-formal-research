import ResidualImplicationSyndromeScaffoldModNine

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Replay

open Cslib.Logic.PL
open Barrier (Triple render)
open ModNineDense (E F residue)

set_option maxHeartbeats 2800000
set_option maxRecDepth 17500

def obstruction : List Triple :=
  [(0,3,4),(0,6,14),(0,7,15),(0,8,11),(0,9,13),(1,5,10),(1,7,14),
    (2,8,12),(2,9,11),(3,6,13),(4,8,15),(5,7,9),(10,12,14)]

def obstructionResidue (v : Nat) : F :=
  ([1,2,2,2,1,2,1,0,0,2,0,0,2,1,2,0] : List F).getD v 0

theorem obstruction_mod3 : Models obstruction obstructionResidue := by
  intro t ht
  simp only [obstruction,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem obstruction_mod9 : ¬ ∃ a,Models9 obstruction a := by
  rintro ⟨a,h⟩
  have r0 := h (0,3,4) (by simp [obstruction])
  have r1 := h (0,6,14) (by simp [obstruction])
  have r2 := h (0,7,15) (by simp [obstruction])
  have r3 := h (0,8,11) (by simp [obstruction])
  have r4 := h (0,9,13) (by simp [obstruction])
  have r5 := h (1,5,10) (by simp [obstruction])
  have r6 := h (1,7,14) (by simp [obstruction])
  have r7 := h (2,8,12) (by simp [obstruction])
  have r8 := h (2,9,11) (by simp [obstruction])
  have r9 := h (3,6,13) (by simp [obstruction])
  have r10 := h (4,8,15) (by simp [obstruction])
  have r11 := h (5,7,9) (by simp [obstruction])
  have r12 := h (10,12,14) (by simp [obstruction])
  simp only [sum9] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  have conflict : -(9 : E) * a 0 = -3 := by
    linear_combination -2*r0-2*r1-2*r2-r3-2*r4-r5+r6-r7+r8+2*r9+2*r10+r11+r12
  rw [show (9 : E) = 0 by decide +kernel,neg_zero,zero_mul] at conflict
  exact (by decide +kernel : (0 : E) ≠ -3) conflict

theorem obstruction_strict : compatible obstruction = true ∧ compatible9 obstruction = false :=
  ⟨(compatible_exact _).mpr ⟨_,obstruction_mod3⟩,
    Bool.eq_false_iff.mpr (fun h => obstruction_mod9 ((compatible9_exact _).mp h))⟩

def partialLift : List Triple := [(0,1,5),(0,6,7),(1,2,7),(1,4,7),(2,3,5),(2,4,6),(5,6,7)]

def unliftable (v : Nat) : F := ([0,1,1,0,1,0,2,2] : List F).getD v 0

theorem partialLift_mod3 : Models partialLift unliftable := by
  intro t ht
  simp only [partialLift,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem partialLift_sat : (render partialLift).Satisfiable := by
  refine ⟨fun v => v == 1 || v == 3 || v == 6,(boolean_exact _ _).mpr ?_⟩
  intro t ht
  simp only [partialLift,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem partialLift_compatible9 : compatible9 partialLift = true := by
  obtain ⟨a,model⟩ := partialLift_sat
  exact (compatible9_exact _).mpr ⟨bit ∘ a,fun t ht =>
    recover9_sound model t ((recover_render partialLift t).mpr ht)⟩

private theorem residue_from_three : ∀ x y : E,3*x - 3*y = 0 → residue x = residue y := by
  decide +kernel

theorem chosen_residue_unliftable :
    ¬ ∃ a,Models9 partialLift a ∧ ∀ v,residue (a v) = unliftable v := by
  rintro ⟨a,h,low⟩
  have r0 := h (0,1,5) (by simp [partialLift])
  have r1 := h (0,6,7) (by simp [partialLift])
  have r2 := h (1,2,7) (by simp [partialLift])
  have r3 := h (1,4,7) (by simp [partialLift])
  have r5 := h (2,4,6) (by simp [partialLift])
  have r6 := h (5,6,7) (by simp [partialLift])
  simp only [sum9] at r0 r1 r2 r3 r5 r6
  have constraint : 3 * a 6 - 3 * a 1 = 0 := by
    linear_combination -r0+r1-r2-r3+r5+r6
  have eq := residue_from_three _ _ constraint
  rw [low,low] at eq
  exact (by decide +kernel : unliftable 6 ≠ unliftable 1) eq

def shortObstruction : List Triple := [(0,1,4),(0,2,3),(0,2,5),(1,2,4),(1,3,5),(3,4,5)]

def verify : IO Unit := do
  let g := render obstruction
  let some bank := Differences.ZeroSums.bankFor g
    | throw (IO.userError "The 13-row obstruction should have a modular bank")
  let pairFree := bank.all fun x => bank.all fun y => x.1 == y.1 || x.2.coeffs != y.2.coeffs
  let stages := (Counting.reject g,(Differences.units bank).length,(Differences.ZeroSums.links bank).length,reject g)
  let positive := compatible9 partialLift
  let wrapped := render (TriangleCell.expand shortObstruction)
  let some reduced := TriangleCell.Refold.rawFold wrapped
    | throw (IO.userError "The expanded obstruction did not refold")
  let folded := (wrapped.length,reduced.length,Counting.reject reduced,reject reduced,decideCNF 0 0 wrapped)
  if !pairFree || stages.1 || stages.2.1 != 0 || !stages.2.2.2 ||
      !positive || folded != (294,42,false,true,some false) then
    throw (IO.userError s!"Modulo-nine controls failed: {repr (pairFree,stages,positive,folded)}")
  IO.println s!"Thirteen rows, mod-3 reject/pins/links/mod-9 reject: {repr stages}"
  IO.println s!"Seven-row SAT control passed mod 9: {repr positive}"
  IO.println s!"Expanded obstruction, input/reduced clauses/mod-3 reject/mod-9 reject/verdict: {repr folded}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Replay
