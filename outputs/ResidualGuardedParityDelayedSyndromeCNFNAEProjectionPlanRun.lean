import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionStageNative

/-! Compose and deduplicate complete tables, with a unary budget on the retained table encoding. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev RecordTable (I J : Type) := List (MixedRecord I J)

abbrev encRecordTable {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encList (encMixedRecord encI encJ)

def mixedRecordDecEq {I J : Type} [DecidableEq I] [DecidableEq J] : DecidableEq (MixedRecord I J) :=
  letI : DecidableEq (PairRecord I) := inferInstance
  letI : DecidableEq (List (J × Bool)) := inferInstance
  inferInstance

def planBranches {I J : Type} [DecidableEq I] [DecidableEq J] (plan : CutPlan I J)
    (record : MixedRecord I J) : RecordTable I J :=
  (applyPlan plan record false).toList ++ (applyPlan plan record true).toList

def extendPlanTable {I J : Type} [DecidableEq I] [DecidableEq J] (table : RecordTable I J)
    (plan : CutPlan I J) : RecordTable I J :=
  letI := mixedRecordDecEq (I := I) (J := J)
  (table.flatMap (planBranches plan)).dedup

def runPlans {I J : Type} [DecidableEq I] [DecidableEq J]
    (plans : List (CutPlan I J)) (seed : RecordTable I J) : RecordTable I J :=
  plans.foldl extendPlanTable seed

private theorem planBranches_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun p : CutPlan I J × MixedRecord I J => planBranches p.1 p.2)
      (encPair (encCutPlan encI encJ) (encMixedRecord encI encJ)) (encRecordTable encI encJ) := by
  let record := encMixedRecord encI encJ
  let input := encPair (encCutPlan encI encJ) record
  let p := id' (encIn := input)
  have branch (b : Bool) : ComputableInPolyTime (fun q : CutPlan I J × MixedRecord I J =>
      (applyPlan q.1 q.2 b).toList) input (encRecordTable encI encJ) := by
    have stepped := (applyPlan_poly encI encJ).comp (p.fst'.prod (p.snd'.prod (const b)))
    have singleton := cons' (snd input record) (const [])
    exact (optionElimWithInput (body := fun (_ : CutPlan I J × MixedRecord I J) r => [r])
      stepped (const []) singleton).of_enc_eq (fun q => by
        simp only [Function.comp_apply]
        cases applyPlan q.1 q.2 b <;> rfl)
  exact listAppend' (branch false) (branch true)

theorem extendPlanTable_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun p : RecordTable I J × CutPlan I J => extendPlanTable p.1 p.2)
      (encPair (encRecordTable encI encJ) (encCutPlan encI encJ)) (encRecordTable encI encJ) := by
  let table := encRecordTable encI encJ
  let plan := encCutPlan encI encJ
  let record := encMixedRecord encI encJ
  let p := fst (encPair table plan) record
  have candidates := flatMapWithInput
    (f := fun (q : RecordTable I J × CutPlan I J) r => planBranches q.2 r) (fst table plan)
    ((planBranches_poly encI encJ).comp (p.snd'.prod (snd (encPair table plan) record)))
  exact (@AutarkyProfile.dedup_poly _ (mixedRecordDecEq (I := I) (J := J)) record).comp candidates

private def fitTable {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (table : RecordTable I J) : Option (RecordTable I J) :=
  if (encRecordTable encI encJ table).length ≤ cap then some table else none

private theorem fitTable_some {I J : Type} {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {cap : Nat} {table output : RecordTable I J} (h : fitTable encI encJ cap table = some output) :
    table = output ∧ (encRecordTable encI encJ table).length ≤ cap := by
  unfold fitTable at h
  split at h
  · exact ⟨Option.some.inj h,by assumption⟩
  · cases h

private def capPlanStep {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (table : Option (RecordTable I J)) (plan : CutPlan I J) : Option (RecordTable I J) :=
  table.bind fun rows => fitTable encI encJ cap (extendPlanTable rows plan)

abbrev PlanBudgetInput (I J : Type) := Nat × List (CutPlan I J) × RecordTable I J

abbrev encPlanBudgetInput {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :=
  encPair encUnary (encPair (encList (encCutPlan encI encJ)) (encRecordTable encI encJ))

def runCappedPlans {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (q : PlanBudgetInput I J) : Option (RecordTable I J) :=
  q.2.1.foldl (capPlanStep encI encJ q.1) (fitTable encI encJ q.1 q.2.2)

private theorem fitTable_length {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool)
    (cap : Nat) (table : RecordTable I J) :
    (encOption (encRecordTable encI encJ) (fitTable encI encJ cap table)).length ≤ cap+1 := by
  unfold fitTable
  split
  · rename_i fit
    simp only [encOption_some,List.length_cons]
    omega
  · simp [encOption_none]

private theorem foldPlans_length {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat) (plans : List (CutPlan I J))
    (start : Option (RecordTable I J))
    (fits : (encOption (encRecordTable encI encJ) start).length ≤ cap+1) :
    (encOption (encRecordTable encI encJ) (plans.foldl (capPlanStep encI encJ cap) start)).length ≤ cap+1 := by
  induction plans generalizing start with
  | nil => exact fits
  | cons p rest ih =>
    apply ih
    cases start with
    | none => simp [capPlanStep,encOption_none]
    | some rows => exact fitTable_length encI encJ cap (extendPlanTable rows p)

private theorem fitTable_poly {I J : Type} (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun q : Nat × RecordTable I J => fitTable encI encJ q.1 q.2)
      (encPair encUnary (encRecordTable encI encJ)) (encOption (encRecordTable encI encJ)) := by
  let table := encRecordTable encI encJ
  let rows := snd encUnary table
  have fit := unary_le' ((encoding_length table).comp rows) (fst encUnary table)
  exact (fit.ite ((optionSome table).comp rows) (const none)).of_enc_eq
    (fun _ => by simp only [fitTable,Function.comp_apply,decide_eq_true_eq,table])

private theorem capPlanStep_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun q : (Nat × Option (RecordTable I J)) × CutPlan I J =>
      capPlanStep encI encJ q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encOption (encRecordTable encI encJ))) (encCutPlan encI encJ))
      (encOption (encRecordTable encI encJ)) := by
  let tab := encRecordTable encI encJ
  let plan := encCutPlan encI encJ
  let input := encPair (encPair encUnary (encOption tab)) plan
  let q := fst input tab
  have fresh := (extendPlanTable_poly encI encJ).comp ((snd input tab).prod q.snd')
  have branch := (fitTable_poly encI encJ).comp (q.fst'.fst'.prod fresh)
  refine (optionElimWithInput (body := fun (p : (Nat × Option (RecordTable I J)) × CutPlan I J) rows =>
      fitTable encI encJ p.1.1 (extendPlanTable rows p.2))
    (fst (encPair encUnary (encOption tab)) plan).snd' (const none) branch).of_enc_eq ?_
  intro p
  cases p.1.2 <;> rfl

theorem runCappedPlans_poly {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (runCappedPlans encI encJ) (encPlanBudgetInput encI encJ)
      (encOption (encRecordTable encI encJ)) := by
  let input := encPlanBudgetInput encI encJ
  let p := id' (encIn := input)
  let start := (fitTable_poly encI encJ).comp (p.fst'.prod p.snd'.snd')
  have bound : PolyBounded (fun q : PlanBudgetInput I J => (input q).length)
      (fun q => (input q).length+1) :=
    PolyBounded.self.add (PolyBounded.const 1)
  refine foldlWith p.fst' p.snd'.fst' start (capPlanStep_poly encI encJ) bound ?_
  intro q i _
  have cap : q.1 ≤ (input q).length := by
    simpa [input,encUnary_apply] using
      length_le_encPair_left encUnary (encPair (encList (encCutPlan encI encJ)) (encRecordTable encI encJ)) q
  exact (foldPlans_length encI encJ q.1 (q.2.1.take i) _
    (fitTable_length encI encJ q.1 q.2.2)).trans (Nat.add_le_add_right cap 1)

private theorem foldPlans_sound {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat) (plans : List (CutPlan I J))
    (start : Option (RecordTable I J)) (out : RecordTable I J)
    (ok : plans.foldl (capPlanStep encI encJ cap) start = some out) :
    ∃ seed, start = some seed ∧ runPlans plans seed = out := by
  induction plans generalizing start with
  | nil => exact ⟨out,ok,rfl⟩
  | cons plan rest ih =>
    obtain ⟨next,nextEq,finished⟩ := ih _ ok
    cases start with
    | none => cases nextEq
    | some seed =>
      have eq := (fitTable_some nextEq).1
      exact ⟨seed,rfl,by simpa only [runPlans,List.foldl_cons,eq] using finished⟩

theorem runCappedPlans_sound {I J : Type} [DecidableEq I] [DecidableEq J]
    {encI : I ↪ List Bool} {encJ : J ↪ List Bool} {q : PlanBudgetInput I J} {out : RecordTable I J}
    (ok : runCappedPlans encI encJ q = some out) : out = runPlans q.2.1 q.2.2 := by
  obtain ⟨seed,seedEq,result⟩ := foldPlans_sound encI encJ q.1 q.2.1 _ out ok
  rw [(fitTable_some seedEq).1]
  exact result.symm

private theorem foldPlans_none {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat) (plans : List (CutPlan I J)) :
    plans.foldl (capPlanStep encI encJ cap) none = none := by
  induction plans with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem runCappedPlans_some_iff {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat) (plans : List (CutPlan I J))
    (seed out : RecordTable I J) :
    runCappedPlans encI encJ (cap,plans,seed) = some out ↔
      out = runPlans plans seed ∧ ∀ firstPlans suffix, plans = firstPlans ++ suffix →
        (encRecordTable encI encJ (runPlans firstPlans seed)).length ≤ cap := by
  constructor
  · intro ok
    refine ⟨runCappedPlans_sound ok,?_⟩
    intro firstPlans suffix split
    cases early : runCappedPlans encI encJ (cap,firstPlans,seed) with
    | none =>
      have stopped : runCappedPlans encI encJ (cap,plans,seed) = none := by
        unfold runCappedPlans
        dsimp only
        rw [split,List.foldl_append,show firstPlans.foldl (capPlanStep encI encJ cap)
          (fitTable encI encJ cap seed) = none from early]
        exact foldPlans_none encI encJ cap suffix
      rw [stopped] at ok
      cases ok
    | some earlyTable =>
      have bound := foldPlans_length encI encJ cap firstPlans _ (fitTable_length encI encJ cap seed)
      change (encOption (encRecordTable encI encJ) (runCappedPlans encI encJ (cap,firstPlans,seed))).length ≤ cap+1 at bound
      rw [early,runCappedPlans_sound early] at bound
      simpa only [encOption_some,List.length_cons,Nat.add_le_add_iff_right] using bound
  · rintro ⟨rfl,fit⟩
    induction plans generalizing seed with
    | nil =>
      have start : (encRecordTable encI encJ seed).length ≤ cap := fit [] [] rfl
      simp [runCappedPlans,runPlans,fitTable,start]
    | cons plan rest ih =>
      have start : (encRecordTable encI encJ seed).length ≤ cap := fit [] (plan::rest) rfl
      have later : ∀ firstPlans suffix, rest = firstPlans ++ suffix →
          (encRecordTable encI encJ (runPlans firstPlans (extendPlanTable seed plan))).length ≤ cap := by
        intro firstPlans suffix split
        exact fit (plan::firstPlans) suffix (congrArg (List.cons plan) split)
      have done := ih (extendPlanTable seed plan) later
      change rest.foldl (capPlanStep encI encJ cap)
          (capPlanStep encI encJ cap (fitTable encI encJ cap seed) plan) = _
      rw [show fitTable encI encJ cap seed = some seed by simp [fitTable,start]]
      exact done

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.runCappedPlans_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.runCappedPlans_sound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.runCappedPlans_some_iff
