import ResidualBorrowedFrameRecognitionCoverage
import ResidualBinaryBankTernaryTripleNative
import ResidualBorrowedFlexibleOmissionHardness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open PeerMatrix (positive)
open CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples (filterMapWith)

set_option maxRecDepth 17000
set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Pairs := encPair Es Es
private abbrev O := encOption E

abbrev Input := CNF Nat × (CNF Nat × List Key)
abbrev encoding := encPair encCNF (encPair encCNF encCNF)

private theorem literals_poly : ComputableInPolyTime literals R (encPair L L) := by
  have first : ComputableInPolyTime (fun r : Key => r.headD (positive 0)) R L :=
    headD (encL := R) (positive 0)
  exact first.prod (first.comp (listTail L))

private theorem two_poly : ComputableInPolyTime (fun r : Key => r.length == 2) R B :=
  beq (length_list L) (const (encOut := U) 2)

attribute [local irreducible] literals in
theorem entrance_poly : ComputableInPolyTime isEntrance R B := by
  let first := literals_poly.fst'.snd'
  let second := literals_poly.snd'.snd'
  exact bool_and' two_poly (bool_not.comp (beq first second))

attribute [local irreducible] literals in
theorem negative_poly : ComputableInPolyTime isNegative R B :=
  bool_and' (bool_and' two_poly (bool_not.comp literals_poly.fst'.snd'))
    (bool_not.comp literals_poly.snd'.snd')

attribute [local irreducible] literals in
theorem ingress_poly : ComputableInPolyTime ingress R E := by
  let first := literals_poly.fst'.fst'
  let last := literals_poly.snd'.fst'
  exact literals_poly.fst'.snd'.ite (last.prod first) (first.prod last)

attribute [local irreducible] literals in
theorem endpoints_poly : ComputableInPolyTime endpoints R E :=
  literals_poly.fst'.fst'.prod literals_poly.snd'.fst'

attribute [local irreducible] ingress isEntrance in
theorem entrances_poly : ComputableInPolyTime entrances F Es :=
  (map ingress_poly).comp (filter entrance_poly)

attribute [local irreducible] endpoints isNegative in
theorem negatives_poly : ComputableInPolyTime negativeEdges F Es :=
  (map endpoints_poly).comp (filter negative_poly)

theorem internal_poly : ComputableInPolyTime (fun p : List Arc × Nat => internal p.1 p.2)
    (encPair Es N) B :=
  contains ((map (snd N N)).comp (fst Es N)) (snd Es N)

private theorem parent_poly : ComputableInPolyTime (fun p : List Arc × Nat => parent p.1 p.2)
    (encPair Es N) (encOption N) := by
  let same : (List Arc × Nat) → Arc → Bool := fun p e => e.2 == p.2
  let input := fst (encPair Es N) E
  let edge := snd (encPair Es N) E
  let located := findWithInput (test := same) (fst Es N) (beq edge.snd' input.snd')
  exact optionMapWithInput (f := fun (_ : List Arc × Nat) (e : Arc) => e.1) located edge.fst'

attribute [local irreducible] isEntrance isNegative ingress endpoints parent internal in
private theorem row_allowed_poly : ComputableInPolyTime (fun p : List Arc × Key => rowAllowed p.1 p.2)
    (encPair Es R) B := by
  let es := fst Es R
  let row := snd Es R
  let entrance := ingress_poly.comp row
  let negative := endpoints_poly.comp row
  let acceptedEntrance := bool_and' (bool_not.comp (internal_poly.comp (es.prod entrance.fst')))
    (beq (parent_poly.comp (es.prod entrance.snd')) ((optionSome N).comp entrance.fst'))
  let acceptedNegative := bool_and' (negative_poly.comp row)
    (bool_not.comp (bool_and' (internal_poly.comp (es.prod negative.fst'))
      (internal_poly.comp (es.prod negative.snd'))))
  exact (entrance_poly.comp row).ite acceptedEntrance acceptedNegative

attribute [local irreducible] internal in
private theorem row_visible_poly :
    ComputableInPolyTime (fun p : List Arc × Key => p.2.all (fun l => !internal p.1 l.1))
      (encPair Es R) B := by
  let test : (List Arc × Key) → Lit → Bool := fun p l => !internal p.1 l.1
  let es := (fst (encPair Es R) L).fst'
  let name := (snd (encPair Es R) L).fst'
  exact allWithInput (test := test) (snd Es R) (bool_not.comp (internal_poly.comp (es.prod name)))

attribute [local irreducible] internal rowAllowed entrances in
theorem checked_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => checked p.1 p.2)
    (encPair F F) B := by
  let es := entrances_poly.comp (fst F F)
  let input := fst (encPair F F) R
  let row := snd (encPair F F) R
  let ctx := (es.comp input).prod row
  let checkVisible : (CNF Nat × CNF Nat) → Key → Bool :=
    fun p r => r.all (fun l => !internal (entrances p.1) l.1)
  let checkAllowed : (CNF Nat × CNF Nat) → Key → Bool := fun p r => rowAllowed (entrances p.1) r
  have visible : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Key => checkVisible p.1 p.2)
      (encPair (encPair F F) R) B := row_visible_poly.comp ctx
  have allowed : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Key => checkAllowed p.1 p.2)
      (encPair (encPair F F) R) B := row_allowed_poly.comp ctx
  let fixedPin := bool_not.comp (internal_poly.comp (es.prod (const 3)))
  exact bool_and' (bool_and' fixedPin (allWithInput (test := checkVisible) (snd F F) visible))
    (allWithInput (test := checkAllowed) (fst F F) allowed)

private theorem retained_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Key => retained p.2 p.1) (encPair F F) F := by
  let test : (CNF Nat × List Key) → Key → Bool := fun p r => !p.2.contains r
  let keys := (fst (encPair F F) R).snd'
  let row := snd (encPair F F) R
  exact filterWithInput (test := test) (fst F F) (bool_not.comp (contains keys row))

private abbrev ContractInput := (List Arc × List Arc) × Arc
private abbrev C := encPair Pairs E

attribute [local irreducible] parent internal in
private theorem contract_poly :
    ComputableInPolyTime (fun p : ContractInput => contract p.1.1 p.1.2 p.2) C O := by
  let all := (fst Pairs E).fst'
  let kept := (fst Pairs E).snd'
  let edge := snd Pairs E
  let parentLeft := parent_poly.comp (kept.prod edge.fst')
  let parentRight := parent_poly.comp (kept.prod edge.snd')
  let original := (fst C N).snd'
  let substitute := snd C N
  have left : ComputableInPolyTime (fun p : ContractInput => (parent p.1.2 p.2.1).map (fun a => (a,p.2.2))) C O :=
    optionMapWithInput (f := fun (p : ContractInput) a => (a,p.2.2)) parentLeft (substitute.prod original.snd')
  have right : ComputableInPolyTime (fun p : ContractInput => (parent p.1.2 p.2.2).map (fun a => (p.2.1,a))) C O :=
    optionMapWithInput (f := fun (p : ContractInput) a => (p.2.1,a)) parentRight (original.fst'.prod substitute)
  exact (internal_poly.comp (all.prod edge.fst')).ite left
    ((internal_poly.comp (all.prod edge.snd')).ite right ((optionSome E).comp edge))

theorem normalized_negative_poly : ComputableInPolyTime normalizedNegative E R := by
  let first := fst N N
  let last := snd N N
  let ordered := (binary_le' first last).ite id' (last.prod first)
  exact (BudgetHardness.negative_row_poly.comp ordered).of_enc_eq fun e => by
    change R (normalizedNegative e) =
      R (PeerMatrix.negativeRow (if decide (e.1 ≤ e.2) = true then e else (e.2,e.1)))
    by_cases order : e.1 ≤ e.2 <;> simp [normalizedNegative,order]

attribute [local irreducible] negativeEdges entrances retained contract in
private theorem compress_poly : ComputableInPolyTime
    (fun p : CNF Nat × List Key => compress p.1 p.2) (encPair F F) F := by
  let frame := retained_poly
  let negatives := negatives_poly.comp frame
  let all := entrances_poly.comp (fst F F)
  let kept := entrances_poly.comp frame
  let render : (CNF Nat × List Key) → Arc → Option Arc :=
    fun p e => contract (entrances p.1) (entrances (retained p.2 p.1)) e
  let input := fst (encPair F F) E
  let useEdge := snd (encPair F F) E
  have step : ComputableInPolyTime (fun p : (CNF Nat × List Key) × Arc => render p.1 p.2)
      (encPair (encPair F F) E) O := contract_poly.comp (((all.prod kept).comp input).prod useEdge)
  let result := filterMapWith (model := render) negatives step
  exact (AutarkyProfile.dedup_poly R).comp ((map normalized_negative_poly).comp result)

attribute [local irreducible] checked retained compress in
theorem reduce_poly : ComputableInPolyTime (fun p : Input => reduce p.1 p.2.1 p.2.2) encoding F := by
  let source := fst F (encPair F F)
  let mixed := (snd F (encPair F F)).fst'
  let keys := (snd F (encPair F F)).snd'
  let query := source.prod keys
  exact (checked_poly.comp (source.prod mixed)).ite (compress_poly.comp query) (retained_poly.comp query)

attribute [local irreducible] reduce retained in
theorem try_after_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (fun p : Input => tryAfter rankCap localCap p.1 p.2.1 p.2.2)
      encoding (encOption B) := by
  let rest := snd F (encPair F F)
  let frame := cons' (const (encOut := R) [positive 3]) reduce_poly
  exact (Reachable.tryCNF_poly rankCap localCap).comp (listAppend' frame (retained_poly.comp rest))


private theorem frame_candidate_poly : ComputableInPolyTime frameCandidate R B :=
  bool_or' entrance_poly negative_poly

attribute [local irreducible] frameCandidate reduce in
theorem preprocessing_poly : ComputableInPolyTime preprocess F F := by
  let frame := filter frame_candidate_poly
  let mixed := filter (bool_not.comp frame_candidate_poly)
  let input := frame.prod (mixed.prod (const (encOut := F) []))
  exact listAppend' (reduce_poly.comp input) mixed

attribute [local irreducible] preprocess in
theorem try_raw_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) :=
  (Reachable.tryCNF_poly rankCap localCap).comp preprocessing_poly

#print axioms checked_poly
#print axioms reduce_poly
#print axioms try_after_poly
#print axioms preprocessing_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized
