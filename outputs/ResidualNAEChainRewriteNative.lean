import ResidualNAEChainRewrite
import ResidualNAEChainExecutableNative
import ResidualNAEGridExecutableNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Native checking, bounded discovery, and one exact replacement on binary-encoded CNF. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Executable (fallback)

set_option maxHeartbeats 800000

abbrev encCandidate := encPair encUnary encUnary
abbrev encTrial := encPair encCNF encCandidate
private abbrev encBlock := encPair encCNF encUnary

private theorem pairs_poly : ComputableInPolyTime pairs encUnary encUnary :=
  unary_sub' (unary_mul' id' id') (const 2)

private theorem span_poly : ComputableInPolyTime span encUnary encUnary :=
  unary_mul' (const 2) pairs_poly

private theorem helpersCount_poly : ComputableInPolyTime helpersCount encUnary encUnary :=
  unary_sub' (unary_mul' id' id') (const 3)

private theorem length_poly : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF encUnary := by fun_prop

private theorem end_poly : ComputableInPolyTime (fun p : Trial => p.2.1 + span p.2.2) encTrial encUnary := by
  let positions := snd encCNF encCandidate
  exact unary_add' positions.fst' (span_poly.comp positions.snd')

private theorem fragment_poly : ComputableInPolyTime fragment encTrial encCNF := by
  let pos := snd encCNF encCandidate
  exact listTakeWithInput (listDropWithInput (fst encCNF encCandidate) pos.fst') (span_poly.comp pos.snd')

private theorem frame_poly : ComputableInPolyTime frame encTrial encCNF := by
  let form := fst encCNF encCandidate
  exact listAppend' (listTakeWithInput form (snd encCNF encCandidate).fst') (listDropWithInput form end_poly)

private theorem positiveRow_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => positiveRow p.1 p.2)
    encBlock BatchBinary.encRow :=
  listGetDWithInput (fst encCNF encUnary) (unary_mul' (const 2) (snd encCNF encUnary)) ([] : Clause Nat)

private theorem recover_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => recover p.1 p.2) encBlock BatchBinary.encRow := by
  let f := fst encCNF encUnary
  let n := pairs_poly.comp (snd encCNF encUnary)
  let first := positiveRow_poly.comp (f.prod (const (0 : Nat)))
  let last := positiveRow_poly.comp (f.prod (unary_sub' n (const 1)))
  let row := positiveRow_poly.comp (((fst encBlock encUnary).fst').prod (snd encBlock encUnary))
  have head := listGetDWithInput first (const 0) fallback
  have middle := mapWithInput
    (f := fun (p : CNF Nat × Nat) i => (positiveRow p.1 i).getD 1 fallback)
    (unary_range' n) (listGetDWithInput row (const 1) fallback)
  have tail := listGetDWithInput last (const 2) fallback
  exact cons' head (listAppend' middle (cons' tail (const [])))

private theorem boundary_poly : ComputableInPolyTime boundary encTrial BatchBinary.encRow := by
  have packed : ComputableInPolyTime (fun p : Trial => (fragment p,p.2.2)) encTrial encBlock :=
    fragment_poly.prod (snd encCNF encCandidate).snd'
  exact (recover_poly.comp packed).of_enc_eq (fun _ => rfl)

private theorem oldBase_poly : ComputableInPolyTime oldBase encTrial encNat :=
  (listGetDWithInput (positiveRow_poly.comp (fragment_poly.prod (const 0))) (const 2) fallback).fst'

private theorem newBase_poly : ComputableInPolyTime newBase encCNF encNat :=
  binary_add' (binary_sum.comp (CNF.computableInPolyTime_vars encNat)) (const 1)

private theorem newBase_trial_poly : ComputableInPolyTime (fun p : Trial => newBase p.1) encTrial encNat :=
  newBase_poly.comp (fst encCNF encCandidate)

private theorem gridInput_poly : ComputableInPolyTime gridInput encTrial NAEGrid.Executable.encInput :=
  boundary_poly.prod (newBase_trial_poly.prod ((snd encCNF encCandidate).snd'))

private theorem below_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => below p.1 p.2)
    Executable.encInput encBool := by
  let p := fst Executable.encInput BatchBinary.encLit
  let l := snd Executable.encInput BatchBinary.encLit
  exact allWithInput (fst BatchBinary.encRow encNat) (binary_lt' l.fst' p.snd')

private theorem isolated_poly : ComputableInPolyTime isolated encTrial encBool := by
  let data := fst encTrial encNat
  let v := snd encTrial encNat
  let start := oldBase_poly.comp data
  let count := unary_to_binary.comp (helpersCount_poly.comp data.snd'.snd')
  exact allWithInput ((CNF.computableInPolyTime_vars encNat).comp frame_poly)
    (decide_or (binary_lt' v start) (binary_le' (binary_add' start count) v))

private theorem staysBelow_poly : ComputableInPolyTime staysBelow encTrial encBool := by
  let data := fst encTrial encNat
  let v := snd encTrial encNat
  exact allWithInput ((CNF.computableInPolyTime_vars encNat).comp frame_poly)
    (binary_lt' v (newBase_trial_poly.comp data))

theorem valid_poly : ComputableInPolyTime valid encTrial encBool := by
  let dim := (snd encCNF encCandidate).snd'
  let inputLen := length_poly.comp (fst encCNF encCandidate)
  have print := Executable.print_poly.comp (boundary_poly.prod oldBase_poly)
  have old := below_poly.comp (boundary_poly.prod oldBase_poly)
  have fresh := below_poly.comp (boundary_poly.prod newBase_trial_poly)
  have checks := bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (unary_le' (const 14) dim) (beq fragment_poly print)) old) fresh) isolated_poly) staysBelow_poly
  exact ite_decide (unary_le' end_poly inputLen) checks (const false)

theorem output_poly : ComputableInPolyTime output encTrial encCNF :=
  listAppend' frame_poly (NAEGrid.Executable.formula_poly.comp gridInput_poly)

private theorem candidates_poly : ComputableInPolyTime candidates encCNF (encList encCandidate) := by
  let enc := encPair encCNF encUnary
  have inner := unary_range' (unary_add' length_poly (const 1))
  have pair := ((fst enc encUnary).snd').prod (snd enc encUnary)
  exact flatMapWithInput (unary_range' length_poly) (mapWithInput (inner.comp (fst encCNF encUnary)) pair)

theorem locate_poly : ComputableInPolyTime locate encCNF (encOption encCandidate) :=
  findWithInput candidates_poly valid_poly

theorem rewrite_poly : ComputableInPolyTime rewrite encCNF encCNF :=
  optionElimWithInput (body := fun (f : CNF Nat) c => output (f,c)) locate_poly id' output_poly

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.valid_poly
#print axioms CanonicalResidual.NAEChain.Rewrite.rewrite_poly
