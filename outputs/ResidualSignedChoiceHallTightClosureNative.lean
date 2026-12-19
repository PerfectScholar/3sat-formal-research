import ResidualSignedChoiceHallTightClosureScan
import ResidualSignedChoiceHallRequiredBarrier

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched_poly)

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev V := encList N
private abbrev M := encPair V V
private abbrev Ms := encList M
private abbrev Q := encSignQuery
private abbrev A := encPair Q V
private abbrev J := encPair M U
private abbrev Js := encList J
private abbrev O := encOption B

private theorem rows_poly : ComputableInPolyTime (fun q : SignQuery => q.2.2) Q Ms :=
  (snd V (encPair V Ms)).snd'

private theorem join_poly : ComputableInPolyTime join M V := listAppend' (fst V V) (snd V V)

theorem ordinary_poly : ComputableInPolyTime ordinary Q B :=
  matched_poly.comp (positiveRows_poly.comp ((map join_poly).comp rows_poly))

theorem avoid_poly : ComputableInPolyTime (fun p : SignQuery × Nat => avoid p.1 p.2) (encPair Q N) B :=
  ordinary_poly.comp OptionalSeparator.clear_poly

theorem reserved_poly : ComputableInPolyTime reserved Q V := by
  have candidates := (AutarkyProfile.dedup_poly N).comp OptionalSeparator.allSlots_poly
  exact filterWithInput (test := fun (q : SignQuery) k => !avoid q k) candidates (bool_not.comp avoid_poly)

theorem trim_poly : ComputableInPolyTime (fun p : List Nat × List Nat => trim p.1 p.2) (encPair V V) V := by
  let base := encPair V V
  let used := (fst base N).fst'
  exact filterWithInput (test := fun (p : List Nat × List Nat) k => !p.1.contains k)
    (snd V V) (bool_not.comp (contains used (snd base N)))

private theorem survivor_poly : ComputableInPolyTime (fun p : List Nat × MenuPair => survivor p.1 p.2)
    (encPair V M) B := by
  let input := encPair V M
  have full := allWithInput (test := fun (p : List Nat × MenuPair) k => p.1.contains k)
    (join_poly.comp (snd V M)) (contains (fst input N).fst' (snd input N))
  exact bool_not.comp full

theorem keepRows_poly : ComputableInPolyTime (fun p : SignQuery × List Nat => keepRows p.1 p.2) A Js := by
  let used := (fst A J).snd'
  let row := (snd A J).fst'
  have enumerated := (zipIdx M).comp (rows_poly.comp (fst Q V))
  exact filterWithInput (test := fun (p : SignQuery × List Nat) (row : MenuPair × Nat) => survivor p.2 row.1)
    enumerated (survivor_poly.comp (used.prod row))

theorem shrink_poly : ComputableInPolyTime (fun p : SignQuery × List Nat => shrink p.1 p.2) A Q := by
  let q := fst Q V
  let used := snd Q V
  let keys := (fst A J).snd'
  let row := (snd A J).fst'
  have changed : ComputableInPolyTime (fun p : (SignQuery × List Nat) × (MenuPair × Nat) =>
      (trim p.1.2 p.2.1.1,trim p.1.2 p.2.1.2)) (encPair A J) M :=
    (trim_poly.comp (keys.prod row.fst')).prod (trim_poly.comp (keys.prod row.snd'))
  have choices := mapWithInput (f := fun (p : SignQuery × List Nat) (row : MenuPair × Nat) =>
    (trim p.2 row.1.1,trim p.2 row.1.2))
    keepRows_poly changed
  exact (trim_poly.comp (used.prod q.fst')).prod ((trim_poly.comp (used.prod q.snd'.fst')).prod choices)

theorem run_poly : ComputableInPolyTime run Q O :=
  ordinary_poly.ite (OptionalSeparator.run_poly.comp (shrink_poly.comp (id'.prod reserved_poly))) (const (some false))

def lockedAccepts : SignQuery := RequiredLock.lock (OccurrenceBarrier.Connected.attach PairSaturation.oneDeficitAccepts) 3 4

def lockedRejects : SignQuery := RequiredLock.lock (OccurrenceBarrier.Connected.attach PairSaturation.oneDeficitRejects) 3 4

set_option maxRecDepth 4096 in
theorem locked_comparison :
    OptionalSeparator.run lockedAccepts = none ∧ OptionalSeparator.run lockedRejects = none ∧
    (reserved lockedAccepts).toFinset = {3,4} ∧ (reserved lockedRejects).toFinset = {0,3,4} ∧
    run lockedAccepts = some true ∧ run lockedRejects = some false := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure
