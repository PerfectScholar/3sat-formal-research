import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionStagePlan
import ResidualGuardedParityDelayedSyndromeCNFFrontierNative

/-! Native time certificates for a flat, explicitly encoded cut plan and one record. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encAssociation {K V : Type} (key : K ↪ List Bool) (value : V ↪ List Bool) :=
  encList (encPair key value)

abbrev encBitsPair := encPair encBool encBool
abbrev encScope := encPair encNat encNat
abbrev encEndpointRecord := encAssociation encNat encBool
abbrev encPairRecord {I : Type} (encI : I ↪ List Bool) :=
  encPair encEndpointRecord (encAssociation encI encBitsPair)
abbrev encMixedRecord {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encPair (encPairRecord encI) (encAssociation encJ encBool)

abbrev encPairJob {I : Type} (encI : I ↪ List Bool) :=
  encPair encI (encList encScope)
abbrev encClauseJob {J : Type} (encJ : J ↪ List Bool) :=
  encPair encJ BatchBinary.encRow

private abbrev UpdateContext (T : Type) := T × Nat × Bool
private abbrev encUpdate {T : Type} (enc : T ↪ List Bool) := encPair enc (encPair encNat encBool)

private theorem readRecord_find {K V : Type} [DecidableEq K] (key : K) (fallback : V)
    (rows : List (K × V)) :
    readRecord key fallback rows =
      ((rows.find? fun row => decide (row.1 = key)).map Prod.snd).getD fallback := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨name,value⟩ := row
    by_cases same : name = key <;> simp [readRecord,same,ih]

theorem readRecord_poly {K V : Type} [DecidableEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool) (fallback : V) :
    ComputableInPolyTime (fun p : List (K × V) × K => readRecord p.2 fallback p.1)
      (encPair (encAssociation encK encV) encK) encV := by
  let input := encPair (encAssociation encK encV) encK
  let row := encPair encK encV
  let p := fst input row
  let item := snd input row
  have selected := findWithInput (test := fun (q : List (K × V) × K) r => decide (r.1 = q.2))
    (fst (encAssociation encK encV) encK) (decide_eq' item.fst' p.snd')
  have value := optionMapWithInput (f := fun (_ : List (K × V) × K) (r : K × V) => r.2)
    selected item.snd'
  exact (optionGetDWithInput value (const fallback)).of_enc_eq (fun q => congrArg encV (readRecord_find ..))

private theorem stepRead_poly :
    ComputableInPolyTime (fun p : UpdateContext (List (Nat × Bool)) × Nat =>
      stepRead p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encUpdate encEndpointRecord) encNat) encBool := by
  let p := fst (encUpdate encEndpointRecord) encNat
  let key := snd (encUpdate encEndpointRecord) encNat
  have matchName := decide_eq' key p.snd'.fst'
  have saved := (readRecord_poly encNat encBool false).comp (p.fst'.prod key)
  exact (matchName.ite p.snd'.snd' saved).of_enc_eq (fun q => by simp [stepRead])

private theorem stepScope_poly :
    ComputableInPolyTime (fun p : UpdateContext (List (Nat × Bool)) × PairScope =>
      readScope (stepRead p.1.1 p.1.2.1 p.1.2.2) p.2)
      (encPair (encUpdate encEndpointRecord) encScope) encBitsPair := by
  let p := fst (encUpdate encEndpointRecord) encScope
  let scope := snd (encUpdate encEndpointRecord) encScope
  exact (stepRead_poly.comp (p.prod scope.fst')).prod (stepRead_poly.comp (p.prod scope.snd'))

private theorem demands_poly : ComputableInPolyTime demands (encList encBitsPair) encBitsPair :=
  (contains id' (const (false,false))).prod (contains id' (const (true,true)))

private theorem mergeDemands_poly : ComputableInPolyTime (fun p : PairBits × PairBits => mergeDemands p.1 p.2)
    (encPair encBitsPair encBitsPair) encBitsPair := by
  let a := fst encBitsPair encBitsPair
  let b := snd encBitsPair encBitsPair
  exact (bool_or.comp (a.fst'.prod b.fst')).prod (bool_or.comp (a.snd'.prod b.snd'))

private abbrev PairQuery (I : Type) := UpdateContext (PairRecord I) × PairJob I
private abbrev encPairQuery {I : Type} (encI : I ↪ List Bool) := encPair (encUpdate (encPairRecord encI)) (encPairJob encI)

theorem stepPair_poly {I : Type} [DecidableEq I] (encI : I ↪ List Bool) :
    ComputableInPolyTime (fun p : PairQuery I => stepPair p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPairQuery encI) encBitsPair := by
  let p := fst (encPairQuery encI) encScope
  let scope := snd (encPairQuery encI) encScope
  have args := p.fst'.fst'.fst'.prod p.fst'.snd'
  have bits := mapWithInput
    (f := fun (q : PairQuery I) s => readScope (stepRead q.1.1.1 q.1.2.1 q.1.2.2) s)
    (snd (encUpdate (encPairRecord encI)) (encPairJob encI)).snd'
    (stepScope_poly.comp (args.prod scope))
  let ctx := fst (encUpdate (encPairRecord encI)) (encPairJob encI)
  let job := snd (encUpdate (encPairRecord encI)) (encPairJob encI)
  have saved := (readRecord_poly encI encBitsPair (false,false)).comp (ctx.fst'.snd'.prod job.fst')
  exact mergeDemands_poly.comp (saved.prod (demands_poly.comp bits))

private theorem pairAllows_poly {I : Type} [DecidableEq I] (encI : I ↪ List Bool) :
    ComputableInPolyTime (fun p : PairQuery I => pairAllows p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPairQuery encI) encBool := by
  have flags := stepPair_poly encI
  exact bool_not.comp (bool_and.comp (flags.fst'.prod flags.snd'))

private abbrev ClauseQuery (J : Type) := UpdateContext (List (J × Bool)) × ClauseJob J
private abbrev encClauseQuery {J : Type} (encJ : J ↪ List Bool) :=
  encPair (encUpdate (encAssociation encJ encBool)) (encClauseJob encJ)

theorem stepClause_poly {J : Type} [DecidableEq J] (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun p : ClauseQuery J => stepClause p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encClauseQuery encJ) encBool := by
  let ctx := fst (encUpdate (encAssociation encJ encBool)) (encClauseJob encJ)
  let job := snd (encUpdate (encAssociation encJ encBool)) (encClauseJob encJ)
  have saved := (readRecord_poly encJ encBool false).comp (ctx.fst'.prod job.fst')
  exact bool_or.comp (saved.prod (contains job.snd' ctx.snd'))

private abbrev PlanData (I J : Type) :=
  Nat × List Nat × List (PairJob I) × List (PairJob I) × List (ClauseJob J) × List (ClauseJob J)

private def planData {I J : Type} (p : CutPlan I J) : PlanData I J :=
  (p.name,p.liveNames,p.keepPairs,p.checkPairs,p.keepClauses,p.checkClauses)

private abbrev encPlanData {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encPair encNat (encPair (encList encNat)
    (encPair (encList (encPairJob encI)) (encPair (encList (encPairJob encI))
      (encPair (encList (encClauseJob encJ)) (encList (encClauseJob encJ))))))

def encCutPlan {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) : CutPlan I J ↪ List Bool :=
  (⟨planData,by
    rintro ⟨a,b,c,d,e,f⟩ ⟨a',b',c',d',e',f'⟩ eq
    simp only [planData,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl⟩ : CutPlan I J ↪ PlanData I J).trans (encPlanData encI encJ)

abbrev PlanInput (I J : Type) := CutPlan I J × MixedRecord I J × Bool

abbrev encPlanInput {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encPair (encCutPlan encI encJ) (encPair (encMixedRecord encI encJ) encBool)

theorem applyPlan_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun p : PlanInput I J => applyPlan p.1 p.2.1 p.2.2)
      (encPlanInput encI encJ) (encOption (encMixedRecord encI encJ)) := by
  let input := encPlanInput encI encJ
  let pairJob := encPairJob encI
  let rowJob := encClauseJob encJ
  let p := id' (encIn := input)
  have data := (p.fst').of_enc_eq (g := fun q : PlanInput I J => planData q.1)
    (encD := encPlanData encI encJ) (fun _ => rfl)
  let nameBit := data.fst'.prod p.snd'.snd'
  let pairCtx := p.snd'.fst'.fst'.prod nameBit
  let rowCtx := p.snd'.fst'.snd'.prod nameBit
  let endCtx := p.snd'.fst'.fst'.fst'.prod nameBit
  let pairArg := (pairCtx.comp (fst input pairJob)).prod (snd input pairJob)
  let rowArg := (rowCtx.comp (fst input rowJob)).prod (snd input rowJob)
  let endArg := (endCtx.comp (fst input encNat)).prod (snd input encNat)
  have pairsOK := allWithInput
    (test := fun (q : PlanInput I J) job => pairAllows q.2.1.1 q.1.name q.2.2 job)
    data.snd'.snd'.snd'.fst' ((pairAllows_poly encI).comp pairArg)
  have rowsOK := allWithInput
    (test := fun (q : PlanInput I J) job => stepClause q.2.1.2 q.1.name q.2.2 job)
    data.snd'.snd'.snd'.snd'.snd' ((stepClause_poly encJ).comp rowArg)
  have ends := mapWithInput (f := fun (q : PlanInput I J) v => (v,stepRead q.2.1.1.1 q.1.name q.2.2 v))
    data.snd'.fst' ((snd input encNat).prod (stepRead_poly.comp endArg))
  have pairs := mapWithInput (f := fun (q : PlanInput I J) job =>
      (job.1,stepPair q.2.1.1 q.1.name q.2.2 job))
    data.snd'.snd'.fst' ((snd input pairJob).fst'.prod ((stepPair_poly encI).comp pairArg))
  have rows := mapWithInput (f := fun (q : PlanInput I J) job =>
      (job.1,stepClause q.2.1.2 q.1.name q.2.2 job))
    data.snd'.snd'.snd'.snd'.fst' ((snd input rowJob).fst'.prod ((stepClause_poly encJ).comp rowArg))
  have result := ((ends.prod pairs).prod rows)
  have check := bool_and.comp (pairsOK.prod rowsOK)
  exact (check.ite ((optionSome (encMixedRecord encI encJ)).comp result) (const none)).of_enc_eq
    (fun _ => rfl)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.applyPlan_poly
