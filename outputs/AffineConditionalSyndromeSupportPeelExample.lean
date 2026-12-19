import AffineConditionalSyndromeSupportPeelNative
import AffineConditionalSyndromeMatchedFibreExample

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SupportPeel

open Cslib Cslib.Logic.PL MatchedFibre
open CanonicalResidual.PhaseJoin.AffinePropagationBarrier (admissible)

def mixed : CNF Nat :=
  [[(0,true),(1,true),(2,false)],[(0,false),(1,true),(3,true)],
   [(1,false),(2,true),(4,false)],[(0,false),(2,false),(5,true)]]

theorem mixed_charges : costs [0,1,2] mixed.zipIdx = [1,2,2,2] ∧
    erase [0,1,2] mixed.zipIdx = [] ∧ remaining mixed = [] := by
  decide +kernel

theorem mixed_full (z : Word (Occurrence.marks mixed).length) :
    z ∈ choices (Occurrence.marks mixed).length (Occurrence.variableBlocks mixed ++ Occurrence.clauseBlocks mixed) := by
  apply SupportPeel.recognizes_full (f := mixed) ?_ z
  decide +kernel

def joined : CNF Nat :=
  repeated ++ [[(0,false),(1,false),(10,true)]] ++ (ring 5).relabel (fun i => i + 10)

theorem joined_charge : (costs [0,1,2] joined.zipIdx).sum = 6 := by
  decide +kernel

theorem joined_resolution : remaining joined = (ring 5).relabel (fun i => i + 10) ∧
    MatchedFibre.matched joined = false ∧ SupportPeel.recognizes joined = true := by
  have peeled : remaining joined = (ring 5).relabel (fun i => i + 10) := by decide +kernel
  refine ⟨peeled,by decide +kernel,?_⟩
  unfold SupportPeel.recognizes
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  rw [peeled,matched_exact]
  refine ⟨fun i => i.val+10,fun _ _ eq => Fin.ext (Nat.add_right_cancel eq),?_⟩
  intro i
  simp [ring,CNF.relabel,Clause.relabel]

theorem joined_full (z : Word (Occurrence.marks joined).length) :
    z ∈ choices (Occurrence.marks joined).length (Occurrence.variableBlocks joined ++ Occurrence.clauseBlocks joined) :=
  SupportPeel.recognizes_full joined_resolution.2.2 z

theorem joined_without_table :
    SupportPeel.probeSyndrome (joined,List.replicate (Occurrence.marks joined).length true) = some true := by
  simp [SupportPeel.probeSyndrome,joined_resolution.2.2]

theorem joined_solver : SupportPeel.probe joined = some true := by
  have widthAndMatch := Bool.and_eq_true_iff.mp joined_resolution.2.2
  have chosen : MatchedFibre.recognizes (remaining joined) = true :=
    Bool.and_eq_true_iff.mpr ⟨show admissible (remaining joined) = true by decide +kernel,widthAndMatch.2⟩
  simp [SupportPeel.probe,widthAndMatch.1,MatchedFibre.probeMatched,chosen]

def equality : CNF Nat :=
  [[(0,false),(1,false)],[(0,false),(1,true)],[(0,true),(1,false)],[(0,true),(1,true)]]

theorem equality_blocked : (costs [0,1] equality.zipIdx).sum = 8 ∧
    eligible [0,1] equality.zipIdx = false ∧ remaining equality = equality ∧ ¬ equality.Satisfiable := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rintro ⟨a,solves⟩
  let row : Clause Nat := [(0,!(a 0)),(1,!(a 1))]
  have used : row ∈ equality := by
    simp only [row]
    cases a 0 <;> cases a 1 <;> decide
  obtain ⟨l,hl,agree⟩ := (Clause.eval_eq_true_iff ..).mp
    ((CNF.eval_eq_true_iff ..).mp solves row used)
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl <;> simp at agree

end BooleanWitnessAlgebra.Conditional.Syndrome.SupportPeel
