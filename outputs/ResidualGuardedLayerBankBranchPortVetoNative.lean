import ResidualGuardedLayerBankBranchPortVetoBatch
import ResidualGuardedLayerBankBranchPortTernaryNative
import ResidualJointPhaseHullNative

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
  (pinOK pinOK_poly)

set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev O := encOracle
private abbrev S := encPair C C
private abbrev E := encPair R R
private abbrev ProbeEnc := encPair O E
private abbrev J := encPair E S
private abbrev T := encList J
private abbrev Result := encOption B

theorem possible_poly : ComputableInPolyTime (fun p : Probe × Clause Nat => possible p.1 p.2)
    (encPair ProbeEnc R) B := by
  let input := encPair ProbeEnc R
  let p1 := encPair input L
  let p2 := encPair p1 L
  let arg := (fst p1 L).fst'
  let l := (fst p1 L).snd'
  let r := snd p1 L
  let neg : ComputableInPolyTime opposite L L := (fst N B).prod (bool_not.comp (snd N B))
  let denied := (map neg).comp arg.snd'
  let ask := pinOK_poly.comp (arg.fst'.fst'.prod (cons' l (cons' r denied)))
  have inner := anyWithInput (test := fun (q : (Probe × Clause Nat) × Literal Nat) t =>
      pinOK (q.1.1.1,q.2 :: t :: q.1.2.map opposite))
    (fst input L).fst'.snd'.snd' ask
  exact anyWithInput (test := fun (q : Probe × Clause Nat) l =>
      q.1.2.2.any (fun r => pinOK (q.1.1,l :: r :: q.2.map opposite)))
    (fst ProbeEnc R).snd'.fst' inner

private theorem short_poly : ComputableInPolyTime short R C := by
  let singleton := cons' (id' (encIn := L)) (const ([] : Clause Nat) (encOut := R))
  let units := cons' (const ([] : Clause Nat) (encOut := R)) (map singleton)
  let input := encPair R L
  let mk := cons' (fst input L).snd' (cons' (snd input L) (const ([] : Clause Nat) (encOut := R)))
  let pair := mapWithInput (f := fun (q : Clause Nat × Literal Nat) r => [q.2,r]) (fst R L) mk
  let all := flatMapWithInput (f := fun (q : Clause Nat) l => q.map (fun r => [l,r])) id' pair
  exact listAppend' units all

theorem kept_poly : ComputableInPolyTime (fun p : Probe × Clause Nat => kept p.1 p.2)
    (encPair ProbeEnc R) C := by
  let input := encPair ProbeEnc R
  let find := short_poly.comp (snd ProbeEnc R)
  let expect := possible_poly.comp ((fst input R).fst'.prod (snd input R))
  exact filterWithInput (test := fun (p : Probe × Clause Nat) r => !possible p.1 r) find (bool_not.comp expect)

theorem inspect_poly : ComputableInPolyTime (fun p : Probe => inspect p.1 p.2) ProbeEnc J := by
  let pair := snd O E
  let query := id' (encIn := ProbeEnc)
  exact pair.prod ((kept_poly.comp (query.prod pair.fst')).prod (kept_poly.comp (query.prod pair.snd')))

theorem ripe_poly : ComputableInPolyTime ripe J B := by
  let rows := snd E S
  exact bool_and' (bool_not.comp ((listIsEmpty' R).comp rows.fst'))
    (bool_not.comp ((listIsEmpty' R).comp rows.snd'))

theorem pairs_poly : ComputableInPolyTime pairs C (encList E) := by
  let input := encPair C R
  let pair := (fst input R).snd'.prod (snd input R)
  let group := mapWithInput (f := fun (p : CNF Nat × Clause Nat) s => (p.2,s)) (fst C R) pair
  exact flatMapWithInput (f := fun (p : CNF Nat) r => p.map (fun s => (r,s))) id' group

theorem reports_poly : ComputableInPolyTime reports (encPair O C) T := by
  let input := encPair O C
  let source := (fst input E).fst'
  let one := inspect_poly.comp (source.prod (snd input E))
  let cases := pairs_poly.comp (snd O C)
  let all := mapWithInput (f := fun (q : Oracle × CNF Nat) p => inspect q.1 p) cases one
  exact (filter ripe_poly).comp all

private theorem covered_poly : ComputableInPolyTime (fun p : List Rule × Clause Nat => covered p.1 p.2)
    (encPair T R) B := by
  let arg := encPair T R
  let input := fst arg J
  let rule := (snd arg J).fst'
  let target := input.snd'
  exact anyWithInput (test := fun (q : List Rule × Clause Nat) v => v.1.1 == q.2 || v.1.2 == q.2)
    (fst T R) (bool_or' (beq rule.fst' target) (beq rule.snd' target))

theorem replace_poly : ComputableInPolyTime replace (encPair S T) S := by
  let input := encPair S T
  let state := fst S T
  let summary := listAppend' (snd E S).fst' (snd E S).snd'
  let learned := flatMapWithInput (f := fun (_ : State × List Rule) r => rows r) (snd S T)
    (summary.comp (snd input J))
  let coveredRow := covered_poly.comp ((fst input R).snd'.prod (snd input R))
  let remaining := filterWithInput (test := fun (p : State × List Rule) r => !covered p.2 r) state.snd'
    (bool_not.comp coveredRow)
  exact (listAppend' state.fst' learned).prod remaining

theorem batch_poly : ComputableInPolyTime batch S S := by
  let context := build_poly.comp (fst C C)
  let learned := reports_poly.comp (context.prod (snd C C))
  exact replace_poly.comp ((id' (encIn := S)).prod learned)

theorem finish_poly : ComputableInPolyTime finish S Result :=
  (TwoSAT.computableInPolyTime_solve.comp (fst C C)).ite
    (((listIsEmpty' R).comp (snd C C)).ite (const (some true)) (const none)) (const (some false))

theorem run_poly : ComputableInPolyTime run C Result :=
  (finish_poly.comp batch_poly).comp LocalBinary.start_poly

theorem combine_poly : ComputableInPolyTime combine (encPair C encTables) Result :=
  run_poly.comp (listAppend' (fst C encTables) (vetoRows_poly.comp (snd C encTables)))

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair
