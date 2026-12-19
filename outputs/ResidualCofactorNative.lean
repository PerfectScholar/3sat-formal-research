import ResidualCofactorSchedule
import ResidualPhaseGateEval

/-! A single unrestricted cofactor choice is computable on a supplied binary assignment. -/
namespace CanonicalResidual.PhaseJoin.Cofactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample assignment)

abbrev Query := Bucket.Query × Sample
abbrev encQuery := encPair Bucket.encQuery Gate.encSample

private def setBit (b : Bool) (p : Nat × Sample) : Sample :=
  Gate.fillSample ([(p.1,(0,0),Gate.rows fun _ _ => b)],p.2)

private theorem setBit_exact (b : Bool) (p : Nat × Sample) :
    assignment (setBit b p) = Function.update (assignment p.2) p.1 b := by
  rw [setBit,Gate.fillSample_exact]
  change Gate.applyBinding (assignment p.2) (p.1,(0,0),Gate.rows fun _ _ => b) = _
  simp [Gate.applyBinding,Gate.value]

private theorem setBit_poly (b : Bool) : ComputableInPolyTime (setBit b) (encPair encNat Gate.encSample) Gate.encSample := by
  have gate : ComputableInPolyTime (fun p : Nat × Sample => (p.1,(0,0),Gate.rows fun _ _ => b))
      (encPair encNat Gate.encSample) Gate.encBinding :=
    (fst encNat Gate.encSample).prod (const ((0,0),Gate.rows fun _ _ => b))
  exact Gate.fillSample_native.1.comp' ((cons' gate (const [])).prod (snd encNat Gate.encSample))

private def evalAt (b : Bool) (q : Query) : Bool :=
  eval q.1.1 (assignment (setBit b (q.1.2,q.2)))

private theorem evalAt_exact (b : Bool) (q : Query) :
    evalAt b q = restrict (eval q.1.1) q.1.2 b (assignment q.2) := by
  simp only [evalAt,setBit_exact,restrict]

private theorem evalAt_poly (b : Bool) : ComputableInPolyTime (evalAt b) encQuery encBool := by
  let p := fst Bucket.encQuery Gate.encSample
  let s := snd Bucket.encQuery Gate.encSample
  exact eval_poly.comp' (p.fst'.prod ((setBit_poly b).comp (p.snd'.prod s)))

def selectedBit : Query → Bool := evalAt true

def pointTest (q : Query) : Bool := evalAt true q || evalAt false q

theorem selectedBit_poly : ComputableInPolyTime selectedBit encQuery encBool := evalAt_poly true

theorem pointTest_poly : ComputableInPolyTime pointTest encQuery encBool := bool_or' (evalAt_poly true) (evalAt_poly false)

theorem pointTest_exact (q : Query) :
    pointTest q = eval q.1.1 (Function.update (assignment q.2) q.1.2 (selectedBit q)) := by
  unfold pointTest selectedBit
  rw [evalAt_exact true,evalAt_exact false,← eliminate_eq]
  rfl

theorem pointTest_projects (q : Query) : pointTest q = true ↔
    ∃ bit : Bool, eval q.1.1 (Function.update (assignment q.2) q.1.2 bit) = true := by
  simp only [pointTest,evalAt_exact,restrict,Bool.or_eq_true,Bool.exists_bool]
  exact or_comm

abbrev Program := Network × List Nat
abbrev encProgram := encPair encNetwork (encList encNat)

theorem program_size (p : Program) : (encProgram p).length =
    2*(encNetwork p.1).length+1+(encList encNat p.2).length := length_encPair p

end CanonicalResidual.PhaseJoin.Cofactor

#print axioms CanonicalResidual.PhaseJoin.Cofactor.selectedBit_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.pointTest_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.pointTest_projects
#print axioms CanonicalResidual.PhaseJoin.Cofactor.program_size
