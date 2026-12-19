import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionListedPlans

/-! Generate the stage plans natively, charging their construction to the listed input. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)

private abbrev encNames := encList encNat
private abbrev encFactor := encList encScope
private abbrev encRow := BatchBinary.encRow

abbrev encListedProblem {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encPair encNames (encPair (encList (encPairJob encI)) (encList (encClauseJob encJ)))

private theorem listedComplete_poly :
    ComputableInPolyTime (fun q : List Nat × PairScope => listedComplete q.1 q.2)
      (encPair encNames encScope) encBool :=
  bool_and.comp ((contains (fst encNames encScope) (snd encNames encScope).fst').prod
    (contains (fst encNames encScope) (snd encNames encScope).snd'))

private theorem listedPending_poly :
    ComputableInPolyTime (fun q : List Nat × PairFactor => listedPending q.1 q.2)
      (encPair encNames encFactor) encFactor := by
  let input := encPair encNames encFactor
  let p := fst input encScope
  let pair := snd input encScope
  exact filterWithInput (test := fun (q : List Nat × PairFactor) s => !listedComplete q.1 s)
    (snd encNames encFactor) (bool_not.comp (listedComplete_poly.comp (p.fst'.prod pair)))

private theorem listedActivePair_poly :
    ComputableInPolyTime (fun q : List Nat × PairFactor => listedActivePair q.1 q.2)
      (encPair encNames encFactor) encBool := by
  let input := encPair encNames encFactor
  let p := fst input encScope
  let pair := snd input encScope
  have completed := filterWithInput (test := fun (q : List Nat × PairFactor) s => listedComplete q.1 s)
    (snd encNames encFactor) (listedComplete_poly.comp (p.fst'.prod pair))
  have notEmpty := bool_not.comp (listIsEmpty' encScope)
  exact bool_and.comp ((notEmpty.comp completed).prod (notEmpty.comp listedPending_poly))

private theorem listedBorn_poly :
    ComputableInPolyTime (fun q : List Nat × Nat × PairFactor => listedBorn q.1 q.2.1 q.2.2)
      (encPair encNames (encPair encNat encFactor)) encFactor := by
  let input := encPair encNames (encPair encNat encFactor)
  let value := id' (encIn := input)
  let p := fst input encScope
  let pair := snd input encScope
  exact filterWithInput (test := fun (q : List Nat × Nat × PairFactor) s => listedComplete (q.2.1 :: q.1) s)
    (listedPending_poly.comp (value.fst'.prod value.snd'.snd'))
    (listedComplete_poly.comp ((cons' p.snd'.fst' p.fst').prod pair))

private abbrev encLive {I : Type} (encI : I ↪ List Bool) :=
  encPair encNames (encPair (encList (encPairJob encI)) encNat)

private theorem listedLive_poly {I : Type} (encI : I ↪ List Bool) :
    ComputableInPolyTime (fun q : List Nat × List (PairJob I) × Nat => listedLive q.1 q.2.1 q.2.2)
      (encLive encI) encBool := by
  let input := encLive encI
  let factor := encPairJob encI
  let query := encPair input factor
  let p := fst query encScope
  let pair := snd query encScope
  let v := p.fst'.snd'.snd'
  have near : ComputableInPolyTime (fun t : ((List Nat × List (PairJob I) × Nat) × PairJob I) × PairScope =>
      decide (t.1.1.2.2 = t.2.1 ∨ t.1.1.2.2 = t.2.2)) (encPair query encScope) encBool :=
    (bool_or.comp ((decide_eq' v pair.fst').prod (decide_eq' v pair.snd'))).of_enc_eq
      (fun _ => by simp)
  have touches := anyWithInput
    (test := fun (q : (List Nat × List (PairJob I) × Nat) × PairJob I) s =>
      decide (q.1.2.2 = s.1 ∨ q.1.2.2 = s.2))
    (listedPending_poly.comp ((fst input factor).fst'.prod (snd input factor).snd')) near
  let q := id' (encIn := input)
  have any := anyWithInput
    (test := fun (a : List Nat × List (PairJob I) × Nat) (f : PairJob I) =>
      (listedPending a.1 f.2).any fun s => decide (a.2.2 = s.1 ∨ a.2.2 = s.2))
    q.snd'.fst' touches
  exact bool_and.comp ((contains q.fst' q.snd'.snd').prod any)

private theorem listedClauseDone_poly :
    ComputableInPolyTime (fun q : List Nat × Clause Nat => listedClauseDone q.1 q.2)
      (encPair encNames encRow) encBool := by
  let input := encPair encNames encRow
  let lit := BatchBinary.encLit
  exact allWithInput (test := fun (q : List Nat × Clause Nat) l => q.1.contains l.1)
    (snd encNames encRow) (contains (fst input lit).fst' (snd input lit).fst')

private theorem listedClauseActive_poly :
    ComputableInPolyTime (fun q : List Nat × Clause Nat => listedClauseActive q.1 q.2)
      (encPair encNames encRow) encBool := by
  let input := encPair encNames encRow
  let lit := BatchBinary.encLit
  have started := anyWithInput (test := fun (q : List Nat × Clause Nat) l => q.1.contains l.1)
    (snd encNames encRow) (contains (fst input lit).fst' (snd input lit).fst')
  exact bool_and.comp (started.prod (bool_not.comp listedClauseDone_poly))

private abbrev ListedStage (I J : Type) := ListedProblem I J × List Nat × Nat
private abbrev encListedStage {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encPair (encListedProblem encI encJ) (encPair encNames encNat)

theorem listedPlan_poly {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun p : ListedStage I J => listedPlan p.1 p.2.1 p.2.2)
      (encListedStage encI encJ) (encCutPlan encI encJ) := by
  let input := encListedStage encI encJ
  let pairJob := encPairJob encI
  let rowJob := encClauseJob encJ
  let p := id' (encIn := input)
  let done := p.snd'.fst'
  let name := p.snd'.snd'
  let after := cons' name done
  let pairs := p.fst'.snd'.fst'
  let clauses := p.fst'.snd'.snd'
  let pairQuery := fst input pairJob
  let pair := snd input pairJob
  let rowQuery := fst input rowJob
  let row := snd input rowJob
  have names := filterWithInput (test := fun (q : ListedStage I J) v => listedLive (q.2.2 :: q.2.1) q.1.2.1 v)
    p.fst'.fst' ((listedLive_poly encI).comp
      ((after.comp (fst input encNat)).prod ((pairs.comp (fst input encNat)).prod (snd input encNat))))
  have retainedPairs := filterWithInput
    (test := fun (q : ListedStage I J) (f : PairJob I) => listedActivePair (q.2.2 :: q.2.1) f.2)
    pairs (listedActivePair_poly.comp ((after.comp pairQuery).prod pair.snd'))
  have testingPairs := filterWithInput
    (test := fun (q : ListedStage I J) (f : PairJob I) => !(listedPending q.2.1 f.2).isEmpty)
    pairs (bool_not.comp ((listIsEmpty' encScope).comp (listedPending_poly.comp
      (pairQuery.snd'.fst'.prod pair.snd'))))
  have subjobs := pair.fst'.prod (listedBorn_poly.comp (pairQuery.snd'.fst'.prod
    (pairQuery.snd'.snd'.prod pair.snd')))
  have storedPairs := mapWithInput (f := fun (q : ListedStage I J) (f : PairJob I) => (f.1,listedBorn q.2.1 q.2.2 f.2))
    retainedPairs subjobs
  have checkedPairs := mapWithInput (f := fun (q : ListedStage I J) (f : PairJob I) => (f.1,listedBorn q.2.1 q.2.2 f.2))
    testingPairs subjobs
  have storedRows := filterWithInput
    (test := fun (q : ListedStage I J) (c : ClauseJob J) => listedClauseActive (q.2.2 :: q.2.1) c.2)
    clauses (listedClauseActive_poly.comp ((after.comp rowQuery).prod row.snd'))
  have finishedBefore := listedClauseDone_poly.comp (rowQuery.snd'.fst'.prod row.snd')
  have finishedAfter := listedClauseDone_poly.comp ((after.comp rowQuery).prod row.snd')
  have checkedRows := filterWithInput
    (test := fun (q : ListedStage I J) (c : ClauseJob J) =>
      !listedClauseDone q.2.1 c.2 && listedClauseDone (q.2.2 :: q.2.1) c.2)
    clauses (bool_and.comp ((bool_not.comp finishedBefore).prod finishedAfter))
  exact (name.prod (names.prod (storedPairs.prod (checkedPairs.prod (storedRows.prod checkedRows))))).of_enc_eq
    (fun _ => rfl)

set_option maxHeartbeats 1000000 in
theorem listedPlans_poly {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime listedPlans (encListedProblem encI encJ) (encList (encCutPlan encI encJ)) := by
  let input := encListedProblem encI encJ
  let indexed := encPair encNat encUnary
  let order := (id' (encIn := input)).fst'
  let problem := fst input indexed
  let nameIndex := snd input indexed
  have done := listTakeWithInput problem.fst' nameIndex.snd'
  have args : ComputableInPolyTime (fun p : ListedProblem I J × (Nat × Nat) =>
      (p.1,p.1.1.take p.2.2,p.2.1)) (encPair input indexed) (encListedStage encI encJ) :=
    problem.prod (done.prod nameIndex.fst')
  have enumerate : ComputableInPolyTime (fun p : ListedProblem I J => p.1.zipIdx)
      input (encList indexed) := (zipIdx encNat).comp order
  exact mapWithInput (encA := indexed) (encB := encCutPlan encI encJ)
    (f := fun q entry => listedPlan q (q.1.take entry.2) entry.1)
    enumerate ((listedPlan_poly encI encJ).comp args)

theorem listedSeed_poly {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime listedSeed (encListedProblem encI encJ) (encRecordTable encI encJ) := by
  let input := encListedProblem encI encJ
  let row := encClauseJob encJ
  have usable := allWithInput (test := fun (_ : ListedProblem I J) (c : ClauseJob J) => !c.2.isEmpty)
    (id' (encIn := input)).snd'.snd'
    (bool_not.comp ((listIsEmpty' BatchBinary.encLit).comp (snd input row).snd'))
  exact usable.ite (const [(([],[]),[])]) (const [])

abbrev encListedBudget {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encPair encUnary (encListedProblem encI encJ)

theorem decideListedCapped_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (decideListedCapped encI encJ) (encListedBudget encI encJ) (encOption encBool) := by
  let input := encListedBudget encI encJ
  let table := encRecordTable encI encJ
  let q := snd encUnary (encListedProblem encI encJ)
  have solved := (runCappedPlans_poly encI encJ).comp ((fst encUnary (encListedProblem encI encJ)).prod
    (((listedPlans_poly encI encJ).comp q).prod ((listedSeed_poly encI encJ).comp q)))
  have decision := (optionSome encBool).comp
    (bool_not.comp ((listIsEmpty' (encMixedRecord encI encJ)).comp (snd input table)))
  exact (optionElimWithInput (body := fun (_ : Nat × ListedProblem I J) (rows : RecordTable I J) =>
    some (!rows.isEmpty)) solved (const none) decision).of_enc_eq (fun p => by
      simp only [decideListedCapped,Function.comp_apply]
      cases runCappedPlans encI encJ (p.1,listedPlans p.2,listedSeed p.2) <;> rfl)

def listedPolyBudget {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool)
    (degree : Nat) (q : ListedProblem I J) : Nat :=
  ((encListedProblem encI encJ q).length+1)^degree

theorem listedPolyBudget_poly {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (degree : Nat) :
    ComputableInPolyTime (listedPolyBudget encI encJ degree) (encListedProblem encI encJ) encUnary := by
  change ComputableInPolyTime (fun q => ((encListedProblem encI encJ q).length+1)^degree)
    (encListedProblem encI encJ) encUnary
  have size := unary_add' (encoding_length (encListedProblem encI encJ)) (const 1)
  induction degree with
  | zero => exact const 1
  | succ degree ih => simpa only [pow_succ] using unary_mul' ih size

def decideListedPoly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (degree : Nat) (q : ListedProblem I J) : Option Bool :=
  decideListedCapped encI encJ (listedPolyBudget encI encJ degree q,q)

theorem decideListedPoly_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (degree : Nat) :
    ComputableInPolyTime (decideListedPoly encI encJ degree) (encListedProblem encI encJ) (encOption encBool) :=
  (decideListedCapped_poly encI encJ).comp ((listedPolyBudget_poly encI encJ degree).prod id')

theorem decideListedPoly_exact {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (degree : Nat) {result : Bool}
    (unique : p.names.Nodup) (cover : CoversClauseNames p.names p.rows)
    (ok : decideListedPoly encI encJ degree p.listed = some result) :
    result = true ↔ ∃ a : Assignment, NetworkAccepts p.net a ∧ ∀ j, (p.rows j).eval a = true := by
  apply p.decideCappedPlans_exact encI encJ unique cover
  rw [← decideListedCapped_eq]
  exact ok

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.listedPlans_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.decideListedCapped_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.decideListedPoly_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.decideListedPoly_exact
