import ResidualImplicationSyndromeScaffoldCounting

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Replay

open Cslib.Logic.PL
open Barrier (Triple render)
open ModThreeDense (F)

set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

def fano : List Triple :=
  [(1,2,3),(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)]

def missed : List Triple := [(0,3,4),(2,4,5),(0,2,4),(0,2,3),(0,1,5)]

def positive : List Triple := [(1,2,3),(1,4,5)]

theorem fano_count_inconsistent : ¬ ∃ a,Models fano a := by
  rintro ⟨a,all⟩
  have sum_eq : ((fano.map (sumAt · a)).sum : F) = 1 := by
    have eq : fano.map (sumAt · a) = fano.map (fun _ => (1 : F)) :=
      List.map_congr_left all
    rw [eq]
    decide +kernel
  have grouped : ((fano.map (sumAt · a)).sum : F) =
      3 * (a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7) := by
    simp only [fano,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sumAt]
    ring
  rw [grouped,show (3 : F) = 0 by decide,zero_mul] at sum_eq
  exact (by decide : (0 : F) ≠ 1) sum_eq

theorem fano_fixed : Barrier.Fixed (Grounded.prepareCNF (render fano)) :=
  Barrier.raw_fixed (by simp [Barrier.Distinct,Barrier.names,fano])

theorem fano_parity_consistent :
    Cslib.Complexity.XORSAT.Satisfiable (Grounded.prepareCNF (render fano)).1 :=
  ⟨fun _ => true,fano_fixed.2.2.2.1⟩

theorem fano_joint_declines :
    Joint.attempt (reduce (Grounded.prepareCNF (render fano))) = none :=
  Barrier.joint_declines_after_reduce (by simp [Barrier.Distinct,Barrier.names,fano]) (by simp [fano])

private def witness (v : Nat) : F := if v = 1 then 2 else if v = 0 ∨ v = 5 then 1 else 0

theorem missed_compatible : compatible missed = true := by
  refine (compatible_exact missed).mpr ⟨witness,?_⟩
  simp [Models,missed,sumAt,witness]; decide +kernel

private theorem impossible_bits :
    ∀ x y z : Bool, fromBool x + fromBool z + fromBool z = 1 →
      fromBool x + fromBool y + fromBool x = 1 → False := by decide +kernel

theorem missed_unsat : ¬ (render missed).Satisfiable := by
  rintro ⟨a,live⟩
  let v := fromBool ∘ a
  have model : Models missed v := (boolean_exact missed a).mp live
  have h₁ : v 0 + v 3 + v 4 = 1 := model (0,3,4) (by simp [missed])
  have h₂ : v 2 + v 4 + v 5 = 1 := model (2,4,5) (by simp [missed])
  have h₃ : v 0 + v 2 + v 4 = 1 := model (0,2,4) (by simp [missed])
  have h₄ : v 0 + v 2 + v 3 = 1 := model (0,2,3) (by simp [missed])
  have h₅ : v 0 + v 1 + v 5 = 1 := model (0,1,5) (by simp [missed])
  have ez : v 3 = v 2 := by linear_combination h₁ - h₃
  have ew : v 4 = v 3 := by linear_combination h₃ - h₄
  have ex : v 5 = v 0 := by linear_combination h₂ - h₃
  apply impossible_bits (a 0) (a 1) (a 2)
  · change v 0 + v 2 + v 2 = 1
    simpa only [ew,ez] using h₃
  · change v 0 + v 1 + v 0 = 1
    simpa only [ex] using h₅

theorem missed_all_single_coordinate_values (v : Nat) (r : F) :
    ∃ a,Models missed a ∧ a v = r :=
  any_coordinate missed missed_compatible v r

def verify : IO Unit := do
  let one := render fano
  let two := render missed
  let good := render positive
  let counts := ((recover one).length,(recover two).length,(recover good).length)
  let affine := Cslib.Complexity.XORSAT.solve (Grounded.prepareCNF one).1
  let fanoAnswer := decideCNF 0 0 one
  let checks := (reject one,reject two,reject good)
  if counts != (7,5,2) || !affine || fanoAnswer != some false || checks != (true,false,false) then
    throw (IO.userError s!"Unexpected count-refuter result: {repr (counts,affine,fanoAnswer,checks)}")
  IO.println s!"Recovered constraints; Fano XOR; Fano raw entry; modulo-3 rejections: {repr (counts,affine,fanoAnswer,checks)}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Replay
