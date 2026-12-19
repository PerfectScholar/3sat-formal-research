import ResidualFourChoiceCofactorLearningNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Tests

open Cslib.Logic.PL
open Replacement

def label : Nat := 2^96+17

def repeated : CNF Nat := List.replicate 6 [(label,true)]

def rawProbeCount (f : CNF Nat) : Nat :=
  let edges := read (compile f)
  ((PairLearning.cells (n := (compile f).length)).filter (PairLearning.eligible edges)).length

def needsProbe : CNF Nat := [[(label,true),(1,true),(2,true)],[(label,true),(1,true),(2,true)]]

def quad (x y z : Nat) (sign : Bool) : CNF Nat :=
  [(true,true),(true,false),(false,true),(false,false)].map
    fun signs => [(x,sign),(y,signs.1),(z,signs.2)]

def negative : CNF Nat := quad 0 1 2 true ++ quad 0 3 4 false

def duplicates : CNF Nat := [[(label,true),(label,true)]]

def row : Fin (compile duplicates).length := ⟨0,by change 0 < 1; decide⟩

theorem identical_literals_same_row_guard :
    (cofactor duplicates ((label,true),(label,true))).Satisfiable ∧
    ¬ ∃ w, original (read (compile duplicates)) w ∧
      w row = (false,false) ∧ w row = (false,true) := by
  constructor
  · exact (cofactor_exact ..).mpr ⟨fun _ => true,by decide,rfl,rfl⟩
  · rintro ⟨w,_,first,second⟩
    have impossible : (false,false) = (false,true) := first.symm.trans second
    cases impossible

#eval do
  let key := ((label,true),(label,true))
  let shared := (rawProbeCount repeated,(keys repeated).length,(cofactor repeated key).length)
  let positive := (binary needsProbe,fast needsProbe)
  let learned := negRows (reports binary negative)
  let rejected := (binary negative,fast negative,learned.contains [(0,false)],learned.contains [(0,true)])
  IO.println s!"occurrence probes, distinct keys, remaining rows: {repr shared}"
  IO.println s!"positive direct and factored: {repr positive}"
  IO.println s!"negative direct and factored, both unit denials: {repr rejected}"
  if shared != (21,1,0) || positive != (none,some true) ||
      rejected != (none,some false,true,true) then
    throw (IO.userError "Unexpected cofactor replay.")

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Tests
