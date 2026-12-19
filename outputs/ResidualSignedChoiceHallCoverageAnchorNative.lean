import ResidualSignedChoiceHallCoverageAnchorScan
import ResidualSignedChoiceHallOccurrenceComponentNative

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairSaturation (menu)

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev M := encPair V V
private abbrev S := encPair N R
private abbrev T := encList S
private abbrev Q := encSignQuery
private abbrev A := encPair Q N
private abbrev J := encPair Q T
private abbrev O := encOption B

private theorem needed_poly : ComputableInPolyTime (fun q : SignQuery => q.2.1) Q V :=
  (snd V (encPair V (encList M))).fst'

private theorem choices_poly : ComputableInPolyTime (fun q : SignQuery => q.2.2) Q (encList M) :=
  (snd V (encPair V (encList M))).snd'

theorem offered_poly : ComputableInPolyTime (fun p : SignQuery × Nat => offered p.1 p.2) A R := by
  let slot := (fst A L).snd'
  let q := (fst A L).fst'
  have pinned := PairSaturation.menu_poly.comp (q.prod (snd A L))
  have filter := filterWithInput (test := fun (p : SignQuery × Nat) l => (menu p.1 l).contains p.2)
    (PairSaturation.alphabet_poly.comp (fst Q N)) (contains pinned slot)
  exact (AutarkyProfile.dedup_poly L).comp filter

theorem table_poly : ComputableInPolyTime table Q T :=
  mapWithInput (f := fun (q : SignQuery) k => (k,offered q k)) ((AutarkyProfile.dedup_poly N).comp needed_poly)
    ((snd Q N).prod offered_poly)

theorem binary_poly : ComputableInPolyTime binary T T :=
  filter (beq ((length_list L).comp (snd N R)) (const 2))

theorem keys_poly : ComputableInPolyTime keys T V := (map (fst N R)).comp binary_poly

theorem contact_poly : ComputableInPolyTime (fun p : List Nat × List Nat => contact p.1 p.2)
    (encPair V V) B := by
  let data := encPair V V
  have kept := filterWithInput (test := fun (p : List Nat × List Nat) k => p.1.contains k)
    (snd V V) (contains (fst data N).fst' (snd data N))
  exact beq ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp kept)) (const 1)

theorem gate_poly : ComputableInPolyTime (fun p : SignQuery × RecordTable => gate p.1 p.2) J B := by
  have owned := keys_poly.comp (snd Q T)
  have count := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp owned)
  have n := (length_list M).comp (choices_poly.comp (fst Q T))
  let shared := owned.comp (fst J M)
  let pair := snd J M
  have check := allWithInput (test := fun (p : SignQuery × RecordTable) (r : List Nat × List Nat) =>
      contact (keys p.2) r.1 && contact (keys p.2) r.2) (choices_poly.comp (fst Q T))
    (bool_and' (contact_poly.comp (shared.prod pair.fst')) (contact_poly.comp (shared.prod pair.snd')))
  exact bool_and' (beq count n) check

private theorem toEdge_poly : ComputableInPolyTime toEdge R ParityReach.encEdge := by
  let l := headD (encA := L) (encL := R) (0,false)
  have r : ComputableInPolyTime (fun row : Clause Nat => row.getD 1 (0,false)) R L := by
    exact listGetDWithInput id' (const 1) ((0,false) : Literal Nat)
  exact l.fst'.prod (r.fst'.prod (bool_not.comp (bool_xor.comp (l.snd'.prod r.snd'))))

theorem edges_poly : ComputableInPolyTime edges T ParityReach.encEdges :=
  (map (toEdge_poly.comp (snd N R))).comp binary_poly

private theorem formula_poly : ComputableInPolyTime formula T C := map (snd N R)

private theorem quotient_poly : ComputableInPolyTime (fun p : CNF Nat × List ParityReach.Edge =>
    HornPair.quotientWith p.1 p.2) (encPair C ParityReach.encEdges) C :=
  HornPair.quotientWith_poly.of_enc_eq (fun _ => rfl)

attribute [local irreducible] formula edges HornPair.quotientWith HornPair.clean

theorem prepared_poly : ComputableInPolyTime prepared T C := by
  have reduced := HornPair.clean_poly.comp (quotient_poly.comp (formula_poly.prod edges_poly))
  exact reduced.of_enc_eq (fun _ => rfl)

attribute [local irreducible] prepared

theorem decidePrepared_poly : ComputableInPolyTime decidePrepared C O := by
  have test := allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2)) id'
    (unary_le' ((length_list L).comp (snd C R)) (const 2))
  exact test.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have preparedBody := decidePrepared_poly.comp (prepared_poly.comp (snd Q T))
  exact (gate_poly.ite preparedBody (const none)).comp (id'.prod table_poly)

attribute [local irreducible] attempt

theorem run_poly : ComputableInPolyTime run Q O :=
  attempt_poly.optionIsSome.ite attempt_poly TightClosure.run_poly

def acceptedImage : SignQuery := OccurrenceComponentCount.image OccurrenceBarrier.Connected.twoPositiveRows

def rejectedImage : SignQuery := OccurrenceComponentCount.image OccurrenceBarrier.Connected.oppositeRows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem quotient_comparison :
    TightClosure.run acceptedImage = none ∧ TightClosure.run rejectedImage = none ∧
    attempt acceptedImage = some true ∧ attempt rejectedImage = some false := by
  refine ⟨OccurrenceComponentCount.image_fixed (by simp [OccurrenceBarrier.Connected.twoPositiveRows]),
    OccurrenceComponentCount.image_fixed (by simp [OccurrenceBarrier.Connected.oppositeRows]),?_⟩
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
