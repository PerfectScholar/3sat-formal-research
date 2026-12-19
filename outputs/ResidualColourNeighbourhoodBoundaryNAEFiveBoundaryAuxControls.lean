import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxNative
import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxLabels

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL

set_option maxRecDepth 19000
set_option maxHeartbeats 3200000

private def ports : Names := [25,1048579,2,80,3000000037]
private def palette : Names := [25,56,56,2,1000000000039,80]
private def hole : Phase := (true,false,true,false)
private def table : List Phase := phaseBank.filter (fun p => p != hole)
private def request : Input := (ports,palette,table)
private def pair : Names := [56,1000000000039]

theorem two_labels_compiled : compile request = some (pair,emit ports 56 1000000000039 hole) := by
  decide +kernel

theorem one_label_declined : compile (ports,[56,25,56,2],table) = none := by
  decide +kernel

theorem full_table_declined : compile (ports,palette,phaseBank) = none := by decide +kernel

private def put (p : Phase) (anchor u v : Bool) (x : Nat) : Bool :=
  if x = 25 then anchor
  else if x = 1048579 then anchor ^^ p.1
  else if x = 2 then anchor ^^ p.2.1
  else if x = 80 then anchor ^^ p.2.2.1
  else if x = 3000000037 then anchor ^^ p.2.2.2
  else if x = 56 then u
  else if x = 1000000000039 then v
  else false

theorem forbidden_phase_has_no_extension :
    ¬ ∃ a : Nat → Bool, (∀ x ∉ pair, a x = put hole false false false x) ∧
      (emit ports 56 1000000000039 hole).evalNAE a = true := by
  intro extension
  have profile := (compile_exact two_labels_compiled (put hole false false false)).mpr extension
  change phase ports (put hole false false false) ∈ table at profile
  have point : phase ports (put hole false false false) = hole := rfl
  rw [point] at profile
  simp [table] at profile

#eval show IO Unit from do
  let some (used,formula) := compile request | throw (IO.userError "Five-terminal profile was declined")
  let bits : List Bool := [false,true]
  let mut passed := 0
  for anchor in bits do
    for profile in phaseBank do
      let out := bits.any (fun u => bits.any (fun v => formula.evalNAE (put profile anchor u v)))
      unless out == (profile != hole) do
        throw (IO.userError (reprStr (anchor,profile,out)))
      passed := passed + 1
  unless passed == 32 && used == pair && formula.length == 3 do
    throw (IO.userError (reprStr (passed,used,formula)))
  IO.println s!"reused private labels {reprStr used} and emitted {formula.length} ternary NAE rows"
  IO.println s!"exact verdicts on {passed} absolute boundary valuations"

#print axioms two_labels_compiled
#print axioms one_label_declined
#print axioms forbidden_phase_has_no_extension

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
