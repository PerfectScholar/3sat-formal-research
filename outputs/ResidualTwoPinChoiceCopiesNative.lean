import ResidualTwoPinChoiceCopiesSolve

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (recover_poly sameClauses_poly)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents (combine_poly)
open CanonicalResidual.AutarkyProfile (dedup_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev PairC := encPair C C
private abbrev S := encPair C PairC
private abbrev O := encOption B

theorem compile_poly : ComputableInPolyTime compile S C := by
  let x := (numberedCopy_poly 0).comp (fst C PairC)
  let y := (numberedCopy_poly 1).comp (snd C PairC).fst'
  let z := (numberedCopy_poly 2).comp (snd C PairC).snd'
  exact listAppend' (const (switches.relabel visit)) (listAppend' (listAppend' x y) z)

private theorem onAxis_poly (c : Axis) : ComputableInPolyTime (onAxis c) R B := by
  let name := (snd R L).fst'
  let test := beq (binary_mod' name (const 3)) (const c.val)
  exact allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.1 % 3 == c.val)
    (id' (encIn := R)) test

theorem axisView_poly (c : Axis) : ComputableInPolyTime (axisView c) C C := by
  have shift : ComputableInPolyTime (fun n : Nat => n - c.val) N N :=
    binary_sub' id' (const c.val)
  exact (CNF.computableInPolyTime_relabel shift).comp (filter (onAxis_poly c))

theorem recoverSources_poly : ComputableInPolyTime recoverSources C S := by
  let read (c : Axis) := recover_poly.comp (axisView_poly c)
  exact (read 0).prod ((read 1).prod (read 2))

theorem checks_poly : ComputableInPolyTime checks S B := by
  let x := EUThreeSAT.computableInPolyTime_syntaxCheck.comp (fst C PairC)
  let y := EUThreeSAT.computableInPolyTime_syntaxCheck.comp (snd C PairC).fst'
  let z := EUThreeSAT.computableInPolyTime_syntaxCheck.comp (snd C PairC).snd'
  exact bool_and' x (bool_and' y z)

theorem verifies_poly : ComputableInPolyTime verifies (encPair C S) B := by
  let body := snd C S
  let known := sameClauses_poly.comp ((fst C S).prod (compile_poly.comp body))
  exact bool_and' (checks_poly.comp body) known

theorem decompose_poly : ComputableInPolyTime decompose C (encOption S) :=
  (verifies_poly.ite ((optionSome S).comp (snd C S)) (const none)).comp
    ((id' (encIn := C)).prod recoverSources_poly)

theorem jobs_poly : ComputableInPolyTime jobs S (encList C) := by
  let tail := snd C PairC
  let list := cons' (fst C PairC) (cons' tail.fst' (cons' tail.snd' (const [])))
  exact (dedup_poly C).comp list

theorem decideSource_poly : ComputableInPolyTime decideSource C O := by
  let base := (const (encOut := XORSAT.encoding) ([] : XORSAT.System)).prod (id' (encIn := C))
  exact CanonicalResidual.OppositeBinaryBalance.Feedback.decide_poly.comp base

theorem solveSources_poly : ComputableInPolyTime solveSources S O :=
  combine_poly.comp ((map decideSource_poly).comp jobs_poly)

theorem solveCopies_poly : ComputableInPolyTime solveCopies C O := by
  let ask := solveSources_poly.comp (snd C S)
  let program := optionElimWithInput (body := fun (_ : CNF Nat) f => solveSources f)
    decompose_poly (const none) ask
  exact program.of_enc_eq (fun g => by unfold solveCopies; cases decompose g <;> rfl)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies
