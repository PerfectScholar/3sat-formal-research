import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionPrunedRun

/-! The dominance scan has native cost polynomial in the finite input table. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem bitImplies_poly :
    ComputableInPolyTime (fun p : Bool × Bool => bitImplies p.1 p.2) encBitsPair encBool :=
  bool_or.comp ((bool_not.comp (fst encBool encBool)).prod (snd encBool encBool))

private theorem flagsBelow_poly :
    ComputableInPolyTime (fun p : PairBits × PairBits => flagsBelow p.1 p.2)
      (encPair encBitsPair encBitsPair) encBool := by
  let left := fst encBitsPair encBitsPair
  let right := snd encBitsPair encBitsPair
  exact bool_and.comp ((bitImplies_poly.comp (left.fst'.prod right.fst')).prod
    (bitImplies_poly.comp (left.snd'.prod right.snd')))

theorem recordDominates_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun q : MixedRecord I J × MixedRecord I J => recordDominates q.1 q.2)
      (encPair (encMixedRecord encI encJ) (encMixedRecord encI encJ)) encBool := by
  let record := encMixedRecord encI encJ
  let input := encPair record record
  let q := id' (encIn := input)
  have names := decide_eq' q.fst'.fst'.fst' q.snd'.fst'.fst'
  let factorValue := encPair encI encBitsPair
  let factors := fst input factorValue
  let factorKey := (snd input factorValue).fst'
  have earlier := readRecord_poly encI encBitsPair (false,false)
  have pairTest := flagsBelow_poly.comp ((earlier.comp (factors.fst'.fst'.snd'.prod factorKey)).prod
    (earlier.comp (factors.snd'.fst'.snd'.prod factorKey)))
  have pairs := allWithInput
    (test := fun (p : MixedRecord I J × MixedRecord I J) (row : I × PairBits) =>
      flagsBelow (readRecord row.1 (false,false) p.1.1.2) (readRecord row.1 (false,false) p.2.1.2))
    q.fst'.fst'.snd' pairTest
  let clauseValue := encPair encJ encBool
  let clauses := fst input clauseValue
  let clauseKey := (snd input clauseValue).fst'
  have truth := readRecord_poly encJ encBool false
  have rowTest := bitImplies_poly.comp ((truth.comp (clauses.snd'.snd'.prod clauseKey)).prod
    (truth.comp (clauses.fst'.snd'.prod clauseKey)))
  have rows := allWithInput
    (test := fun (p : MixedRecord I J × MixedRecord I J) (row : J × Bool) =>
      bitImplies (readRecord row.1 false p.2.2) (readRecord row.1 false p.1.2))
    q.snd'.snd' rowTest
  exact bool_and.comp ((bool_and.comp (names.prod pairs)).prod rows)

private theorem insertUndominated_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun q : RecordTable I J × MixedRecord I J => insertUndominated q.1 q.2)
      (encPair (encRecordTable encI encJ) (encMixedRecord encI encJ)) (encRecordTable encI encJ) := by
  let table := encRecordTable encI encJ
  let record := encMixedRecord encI encJ
  let input := encPair table record
  let ctx := fst input record
  let old := snd input record
  let new := snd table record
  have someBetter := anyWithInput (test := fun (q : RecordTable I J × MixedRecord I J) r => recordDominates r q.2)
    (fst table record) ((recordDominates_poly encI encJ).comp (old.prod ctx.snd'))
  have incomparable := filterWithInput (test := fun (q : RecordTable I J × MixedRecord I J) r =>
      !recordDominates q.2 r)
    (fst table record) (bool_not.comp ((recordDominates_poly encI encJ).comp (ctx.snd'.prod old)))
  exact (someBetter.ite (fst table record) (cons' new incomparable)).of_enc_eq (fun _ => rfl)

theorem pruneRecords_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (pruneRecords (I := I) (J := J)) (encRecordTable encI encJ)
      (encRecordTable encI encJ) := by
  let table := encRecordTable encI encJ
  let record := encMixedRecord encI encJ
  have reversed : ComputableInPolyTime List.reverse table table := by
    change ComputableInPolyTime List.reverse (encList record) (encList record)
    fun_prop
  have loop := foldl' (encA := record) (encL := table) (encB := table)
    (step := insertUndominated) reversed (const []) (insertUndominated_poly encI encJ)
    PolyBounded.self (by
      intro rows i _
      rw [List.foldl_eq_foldr_reverse]
      change (table (pruneRecords (rows.reverse.take i).reverse)).length ≤ (table rows).length
      have inside : List.Sublist (rows.reverse.take i).reverse rows := by
        simpa only [List.reverse_reverse] using (List.take_sublist i rows.reverse).reverse
      exact length_encList_sublist record ((pruneRecords_sublist _).trans inside))
  change ComputableInPolyTime (fun rows : RecordTable I J =>
    rows.foldr (fun r acc => insertUndominated acc r) []) table table
  simpa only [List.foldl_reverse] using loop

theorem extendPrunedTable_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun q : RecordTable I J × CutPlan I J => extendPrunedTable q.1 q.2)
      (encPair (encRecordTable encI encJ) (encCutPlan encI encJ)) (encRecordTable encI encJ) :=
  (pruneRecords_poly encI encJ).comp (extendPlanTable_poly encI encJ)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.extendPrunedTable_poly
