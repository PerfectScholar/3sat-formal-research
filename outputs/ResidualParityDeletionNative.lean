import ResidualParityReachNative
import ResidualParityDeletion

/-! Charge the checked reduction with both the CNF and parity proposal as inputs. -/
namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encIn := encPair encCNF encMarks
private abbrev encNames := encList encNat
private abbrev encRow := BatchBinary.encRow

set_option maxHeartbeats 650000 in
private theorem selected_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Mark => selected p.1 p.2) encIn encNames := by
  let marks := (fst encIn encNat).snd'
  let name := snd encIn encNat
  have test : ComputableInPolyTime (fun p : (CNF Nat × List Mark) × Nat =>
        p.1.2.contains (p.2,false) || p.1.2.contains (p.2,true)) (encPair encIn encNat) encBool :=
    bool_or' (contains marks (name.prod (const false))) (contains marks (name.prod (const true)))
  exact filterWithInput ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encMarks)) test

private theorem touches_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => UniformAutarky.touches p.1 p.2)
      (encPair encNames encRow) encBool := by
  let enc := encPair encNames encRow
  exact anyWithInput (snd encNames encRow)
    (contains (fst enc encMark).fst' (snd enc encMark).fst')

private theorem pays_poly :
    ComputableInPolyTime (fun p : List Mark × Clause Nat => p.2.any (fun l => p.1.contains l))
      (encPair encMarks encRow) encBool := by
  let enc := encPair encMarks encRow
  exact anyWithInput (snd encMarks encRow) (contains (fst enc encMark).fst' (snd enc encMark))

set_option maxHeartbeats 650000 in
private theorem verified_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Mark => verified p.1 p.2) encIn encBool := by
  let enc := encPair encIn encNames
  let data := fst enc encRow
  let row := snd enc encRow
  have scans : ComputableInPolyTime (fun p : (CNF Nat × List Mark) × List Nat =>
      p.1.1.all fun r => !UniformAutarky.touches p.2 r || r.any (fun l => p.1.2.contains l)) enc encBool :=
    allWithInput (fst encIn encNames).fst'
      (bool_or' (bool_not.comp (touches_poly.comp (data.snd'.prod row)))
        (pays_poly.comp (data.fst'.snd'.prod row)))
  exact scans.comp (id'.prod selected_poly)

theorem finish_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Mark => finish p.1 p.2) encIn (encOption encCNF) := by
  let f := fst encCNF encMarks
  let marks := snd encCNF encMarks
  have check := bool_and' (bool_not.comp (conflict_poly.comp marks)) verified_poly
  have out := UniformAutarky.erase_poly.comp (f.prod selected_poly)
  exact check.ite ((optionSome encCNF).comp out) (const none)

theorem tryReduce_poly :
    ComputableInPolyTime (fun p : CNF Nat × Problem => tryReduce p.1 p.2)
      (encPair encCNF encProblem) (encOption encCNF) := by
  let proposal := snd encCNF encProblem
  have fail := selfConflict_poly.comp proposal
  have start := (fst encCNF encProblem).prod (anchored_poly.comp proposal)
  exact fail.ite (const none) (finish_poly.comp start)

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.tryReduce_poly
