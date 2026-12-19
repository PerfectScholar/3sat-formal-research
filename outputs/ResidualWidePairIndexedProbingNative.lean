import ResidualWidePairIndexedProbing
import ResidualWidePairReificationUnitIndexNative
import ResidualWidePairConditionalFeedbackNative

namespace CanonicalResidual.WidePairSupport.IndexedProbing

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open Reification.Conditioning.UnitIndex (Cache cache cache_poly inspectWith inspectWith_poly)
open ConditionalCapacity

set_option maxHeartbeats 1700000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime inspectWith cache

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev K := encPair R GuardImplicationTable.encRows
private abbrev OB := encOption B
private abbrev RP := encPair R OB
private abbrev Rs := encList RP

theorem catalogue_poly : ComputableInPolyTime catalogue C C :=
  (map (cons' (id' : ComputableInPolyTime id L L) (const []))).comp GuardImplicationTable.vertices_poly

private theorem reportFromCache_poly : ComputableInPolyTime reportFromCache (encPair K C) Rs := by
  let ctx := encPair K C
  let input := fst ctx R
  let key := snd ctx R
  have step : ComputableInPolyTime (fun p : (Cache × CNF Nat) × Clause Nat =>
      (p.2,inspectWith p.1.1 (p.1.2,p.2))) (encPair ctx R) RP :=
    key.prod (inspectWith_poly.comp (input.fst'.prod (input.snd'.prod key)))
  unfold reportFromCache
  exact mapWithInput (encA := R) (encB := RP) (f := fun (p : Cache × CNF Nat) q => (q,inspectWith p.1 (p.2,q)))
    (catalogue_poly.comp (snd K C)) step

attribute [local irreducible] reportFromCache

theorem report_poly : ComputableInPolyTime report C Rs := by
  unfold report
  exact reportFromCache_poly.comp (cache_poly.prod id')

private theorem hasModel_poly : ComputableInPolyTime hasModel Rs B :=
  anyWithInput (test := fun (_ : Reports) (r : Report) => r.2 == some true) id'
    (beq (snd Rs RP).snd' (const (some true)))

theorem units_poly : ComputableInPolyTime units Rs C :=
  (map (fst R OB)).comp (filter (beq (snd R OB) (const (some false))))

private theorem empty_poly : ComputableInPolyTime (List.isEmpty : CNF Nat → Bool) C B := by
  refine (beq id' (const (encOut := C) [])).of_enc_eq ?_
  intro f
  cases f <;> rfl

theorem afterReport_poly : ComputableInPolyTime (fun p : CNF Nat × Reports => afterReport p.1 p.2) (encPair C Rs) OB := by
  let reports := snd C Rs
  let marks := units_poly.comp reports
  let repaired := Capacity.inspect_poly.comp (unitPrep_poly.comp (listAppend' (fst C Rs) marks))
  exact ite' (hasModel_poly.comp reports) (const (some true)) (ite' (empty_poly.comp marks) (const none) repaired)

theorem tryBatch_poly : ComputableInPolyTime tryBatch C OB := afterReport_poly.comp (id'.prod report_poly)

private theorem later_poly (k cap : Nat) : ComputableInPolyTime (later k cap) C OB := by
  let pass := (optionSome B).comp (snd C B)
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (Feedback.tryClosed_poly k cap) (Feedback.older_poly k cap) pass).of_enc_eq ?_
  intro f
  let x := Feedback.tryClosed k cap f
  let y := Feedback.older k cap f
  change OB (x.orElse fun _ => y) = OB (x.elim y some)
  cases x <;> rfl

attribute [local irreducible] tryBatch later Capacity.inspect

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  let pass := (optionSome B).comp (snd C B)
  let fallback := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    tryBatch_poly (later_poly k cap) pass
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Capacity.inspect_poly fallback pass).of_enc_eq ?_
  intro f
  let x := Capacity.inspect f
  let y := tryBatch f
  let z := later k cap f
  change OB (x.orElse fun _ => y.orElse fun _ => z) = OB (x.elim (y.elim z some) some)
  cases x <;> cases y <;> rfl

end CanonicalResidual.WidePairSupport.IndexedProbing
