import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionDominanceNative
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionListedNative
import Mathlib.Data.List.Perm.Subperm

/-! Charge dominance pruning inside the capped machine on ordinary mixed input lists. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)

section

variable {I J : Type} [DecidableEq I] [DecidableEq J]

private def fitRecordTable (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (table : RecordTable I J) : Option (RecordTable I J) :=
  runCappedPlans encI encJ (cap,[],table)

private theorem fitRecordTable_some {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {cap : Nat} {table out : RecordTable I J} (ok : fitRecordTable encI encJ cap table = some out) :
    out = table ∧ (encRecordTable encI encJ table).length ≤ cap := by
  have exactTable := (runCappedPlans_some_iff encI encJ cap [] table out).mp ok
  exact ⟨exactTable.1,exactTable.2 [] [] rfl⟩

private theorem fitRecordTable_length (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (table : RecordTable I J) :
    (encOption (encRecordTable encI encJ) (fitRecordTable encI encJ cap table)).length ≤ cap+1 := by
  cases ok : fitRecordTable encI encJ cap table with
  | none => simp [encOption_none]
  | some out =>
    obtain ⟨rfl,bound⟩ := fitRecordTable_some ok
    exact Nat.add_le_add_right bound 1

private theorem fitRecordTable_poly (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun p : Nat × RecordTable I J => fitRecordTable encI encJ p.1 p.2)
      (encPair encUnary (encRecordTable encI encJ)) (encOption (encRecordTable encI encJ)) := by
  let table := encRecordTable encI encJ
  exact (runCappedPlans_poly encI encJ).comp ((fst encUnary table).prod
    ((const ([] : List (CutPlan I J)) (encOut := encList (encCutPlan encI encJ))).prod (snd encUnary table)))

private def capPrunedStep (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (table : Option (RecordTable I J)) (plan : CutPlan I J) : Option (RecordTable I J) :=
  table.bind fun rows => fitRecordTable encI encJ cap (extendPrunedTable rows plan)

def runCappedPruned (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (q : PlanBudgetInput I J) :
    Option (RecordTable I J) :=
  q.2.1.foldl (capPrunedStep encI encJ q.1) (fitRecordTable encI encJ q.1 (pruneRecords q.2.2))

private theorem capPrunedStep_poly (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (fun q : (Nat × Option (RecordTable I J)) × CutPlan I J =>
      capPrunedStep encI encJ q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encOption (encRecordTable encI encJ))) (encCutPlan encI encJ))
      (encOption (encRecordTable encI encJ)) := by
  let table := encRecordTable encI encJ
  let step := encPair (encPair encUnary (encOption table)) (encCutPlan encI encJ)
  let q := fst step table
  have advance := (extendPrunedTable_poly encI encJ).comp ((snd step table).prod q.snd')
  have guard := (fitRecordTable_poly encI encJ).comp (q.fst'.fst'.prod advance)
  refine (optionElimWithInput
    (body := fun (p : (Nat × Option (RecordTable I J)) × CutPlan I J) (rows : RecordTable I J) =>
      fitRecordTable encI encJ p.1.1 (extendPrunedTable rows p.2))
    (id' (encIn := step)).fst'.snd' (const none) guard).of_enc_eq ?_
  intro p
  cases p.1.2 <;> rfl

private theorem foldPruned_length (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (plans : List (CutPlan I J)) (start : Option (RecordTable I J))
    (fit : (encOption (encRecordTable encI encJ) start).length ≤ cap+1) :
    (encOption (encRecordTable encI encJ) (plans.foldl (capPrunedStep encI encJ cap) start)).length ≤ cap+1 := by
  induction plans generalizing start with
  | nil => exact fit
  | cons plan rest ih =>
    apply ih
    cases start with
    | none => simp [capPrunedStep,encOption_none]
    | some rows => exact fitRecordTable_length encI encJ cap (extendPrunedTable rows plan)

theorem runCappedPruned_poly (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (runCappedPruned encI encJ) (encPlanBudgetInput encI encJ)
      (encOption (encRecordTable encI encJ)) := by
  let input := encPlanBudgetInput encI encJ
  let p := id' (encIn := input)
  have init := (fitRecordTable_poly encI encJ).comp
    (p.fst'.prod ((pruneRecords_poly encI encJ).comp p.snd'.snd'))
  have size : PolyBounded (fun q : PlanBudgetInput I J => (input q).length)
      (fun q => (input q).length+1) := PolyBounded.self.add (PolyBounded.const 1)
  refine foldlWith p.fst' p.snd'.fst' init (capPrunedStep_poly encI encJ) size ?_
  intro q i _
  have cap : q.1 ≤ (input q).length := by
    simpa [input,encUnary_apply] using
      length_le_encPair_left encUnary (encPair (encList (encCutPlan encI encJ)) (encRecordTable encI encJ)) q
  exact (foldPruned_length encI encJ q.1 (q.2.1.take i) _
    (fitRecordTable_length encI encJ q.1 (pruneRecords q.2.2))).trans (Nat.add_le_add_right cap 1)

private theorem foldPruned_sound (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (plans : List (CutPlan I J)) (start : Option (RecordTable I J)) (out : RecordTable I J)
    (ok : plans.foldl (capPrunedStep encI encJ cap) start = some out) :
    ∃ rows, start = some rows ∧ plans.foldl extendPrunedTable rows = out := by
  induction plans generalizing start with
  | nil => exact ⟨out,ok,rfl⟩
  | cons plan rest ih =>
    obtain ⟨next,nextEq,stop⟩ := ih _ ok
    cases start with
    | none => cases nextEq
    | some rows =>
      have computed := (fitRecordTable_some nextEq).1
      exact ⟨rows,rfl, by simpa only [List.foldl_cons,← computed] using stop⟩

theorem runCappedPruned_sound {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {q : PlanBudgetInput I J} {out : RecordTable I J} (ok : runCappedPruned encI encJ q = some out) :
    out = runPrunedPlans q.2.1 q.2.2 := by
  obtain ⟨seed,seedEq,stop⟩ := foldPruned_sound encI encJ q.1 q.2.1 _ out ok
  rw [(fitRecordTable_some seedEq).1] at stop
  exact stop.symm

theorem pruned_encoding_le_full (encI : I ↪ List Bool) (encJ : J ↪ List Bool)
    (plans : List (CutPlan I J)) (seed : RecordTable I J) :
    (encRecordTable encI encJ (runPrunedPlans plans seed)).length ≤
      (encRecordTable encI encJ (runPlans plans seed)).length := by
  have distinct : (runPrunedPlans plans seed).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply (runPrunedPlans_antichain plans seed).imp
    intro a b incomparable same
    subst b
    exact incomparable.1 (RecordDominates.refl a)
  obtain ⟨arranged,perm,sub⟩ := List.subperm_iff.mp
    (distinct.subperm (runPrunedPlans_cover plans seed).subset)
  let enc := encMixedRecord encI encJ
  exact (length_encList_sublist enc sub).trans_eq
    (perm.flatMap_right (frame ∘ enc)).length_eq

private theorem fitRecordTable_of_le (encI : I ↪ List Bool) (encJ : J ↪ List Bool)
    (cap : Nat) (table : RecordTable I J) (fits : (encRecordTable encI encJ table).length ≤ cap) :
    fitRecordTable encI encJ cap table = some table := by
  apply (runCappedPlans_some_iff encI encJ cap [] table table).mpr
  refine ⟨rfl,?_⟩
  intro first suffix absent
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp absent.symm
  exact fits

private theorem foldPruned_complete (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (plans : List (CutPlan I J)) (start : RecordTable I J)
    (fits : ∀ first suffix, plans = first ++ suffix →
      (encRecordTable encI encJ (first.foldl extendPrunedTable start)).length ≤ cap) :
    plans.foldl (capPrunedStep encI encJ cap) (fitRecordTable encI encJ cap start) =
      some (plans.foldl extendPrunedTable start) := by
  induction plans generalizing start with
  | nil => exact fitRecordTable_of_le encI encJ cap start (fits [] [] rfl)
  | cons plan rest ih =>
    simp only [List.foldl_cons]
    rw [fitRecordTable_of_le encI encJ cap start (fits [] (plan :: rest) rfl)]
    apply ih
    intro first suffix split
    exact fits (plan :: first) suffix (congrArg (List.cons plan) split)

theorem runCappedPruned_some_iff (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat)
    (plans : List (CutPlan I J)) (seed out : RecordTable I J) :
    runCappedPruned encI encJ (cap,plans,seed) = some out ↔
      out = runPrunedPlans plans seed ∧ ∀ first suffix, plans = first ++ suffix →
        (encRecordTable encI encJ (runPrunedPlans first seed)).length ≤ cap := by
  constructor
  · intro ok
    refine ⟨runCappedPruned_sound ok,?_⟩
    intro first suffix split
    have before : ∃ t, runCappedPruned encI encJ (cap,first,seed) = some t := by
      cases ready : runCappedPruned encI encJ (cap,first,seed) with
      | none =>
        have stuck : suffix.foldl (capPrunedStep encI encJ cap) none = none := by
          clear split
          induction suffix with
          | nil => rfl
          | cons p ps ih => exact ih
        change first.foldl (capPrunedStep encI encJ cap)
          (fitRecordTable encI encJ cap (pruneRecords seed)) = none at ready
        unfold runCappedPruned at ok
        dsimp only at ok
        rw [split,List.foldl_append,ready,stuck] at ok
        cases ok
      | some t => exact ⟨t,rfl⟩
    obtain ⟨t,ready⟩ := before
    have size := foldPruned_length encI encJ cap first _
      (fitRecordTable_length encI encJ cap (pruneRecords seed))
    change (encOption (encRecordTable encI encJ) (runCappedPruned encI encJ (cap,first,seed))).length ≤ cap+1 at size
    rw [ready,runCappedPruned_sound ready] at size
    simpa only [encOption_some,List.length_cons,Nat.add_le_add_iff_right] using size
  · rintro ⟨rfl,fits⟩
    exact foldPruned_complete encI encJ cap plans (pruneRecords seed) fits

theorem runCappedPruned_of_full_success {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {q : PlanBudgetInput I J} {out : RecordTable I J} (ok : runCappedPlans encI encJ q = some out) :
    runCappedPruned encI encJ q = some (runPrunedPlans q.2.1 q.2.2) := by
  rcases q with ⟨cap,plans,seed⟩
  have fits := (runCappedPlans_some_iff encI encJ cap plans seed out).mp ok
  apply (runCappedPruned_some_iff encI encJ cap plans seed _).mpr
  exact ⟨rfl,fun first suffix split => (pruned_encoding_le_full encI encJ first seed).trans
    (fits.2 first suffix split)⟩

def decidePrunedListedCapped (encI : I ↪ List Bool) (encJ : J ↪ List Bool)
    (q : Nat × ListedProblem I J) : Option Bool :=
  (runCappedPruned encI encJ (q.1,listedPlans q.2,listedSeed q.2)).map (fun rows => !rows.isEmpty)

theorem decidePrunedListedCapped_poly (encI : I ↪ List Bool) (encJ : J ↪ List Bool) :
    ComputableInPolyTime (decidePrunedListedCapped encI encJ) (encListedBudget encI encJ) (encOption encBool) := by
  let input := encListedBudget encI encJ
  let table := encRecordTable encI encJ
  let p := id' (encIn := input)
  have run := (runCappedPruned_poly encI encJ).comp (p.fst'.prod
    (((listedPlans_poly encI encJ).comp p.snd').prod ((listedSeed_poly encI encJ).comp p.snd')))
  have decide := (optionSome encBool).comp
    (bool_not.comp ((listIsEmpty' (encMixedRecord encI encJ)).comp (snd input table)))
  refine (optionElimWithInput (body := fun (_ : Nat × ListedProblem I J) (rows : RecordTable I J) =>
      some (!rows.isEmpty)) run (const none) decide).of_enc_eq ?_
  intro p
  simp only [decidePrunedListedCapped,Function.comp_apply]
  cases runCappedPruned encI encJ (p.1,listedPlans p.2,listedSeed p.2) <;> rfl

theorem decidePrunedListedCapped_of_success {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {q : Nat × ListedProblem I J} {result : Bool}
    (ok : decideListedCapped encI encJ q = some result) :
    decidePrunedListedCapped encI encJ q = some result := by
  obtain ⟨table,run,equal⟩ := Option.map_eq_some_iff.mp ok
  unfold decidePrunedListedCapped
  rw [runCappedPruned_of_full_success run,Option.map_some,runPrunedPlans_isEmpty,
    ← runCappedPlans_sound run,equal]

def decidePrunedListedPoly (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (degree : Nat)
    (q : ListedProblem I J) : Option Bool :=
  decidePrunedListedCapped encI encJ (listedPolyBudget encI encJ degree q,q)

theorem decidePrunedListedPoly_poly (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (degree : Nat) :
    ComputableInPolyTime (decidePrunedListedPoly encI encJ degree) (encListedProblem encI encJ)
      (encOption encBool) :=
  (decidePrunedListedCapped_poly encI encJ).comp ((listedPolyBudget_poly encI encJ degree).prod id')

end

theorem decidePrunedListedCapped_exact {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) (encI : I ↪ List Bool) (encJ : J ↪ List Bool) {cap : Nat} {result : Bool}
    (unique : p.names.Nodup) (cover : CoversClauseNames p.names p.rows)
    (ok : decidePrunedListedCapped encI encJ (cap,p.listed) = some result) :
    result = true ↔ ∃ a : Assignment, NetworkAccepts p.net a ∧ ∀ j, (p.rows j).eval a = true := by
  obtain ⟨table,run,resultEq⟩ := Option.map_eq_some_iff.mp ok
  rw [← resultEq,runCappedPruned_sound run,runPrunedPlans_isEmpty,listedPlans_eq,listedSeed_eq,
    p.runPlans_eq p.seed_exact unique (fun _ _ h => by simp at h)]
  change solveRecorded p.indices p.allPairs p.names p.net p.pairNames p.rows p.clauses p.allClauses = true ↔ _
  rw [solveRecorded_eq_solveMixed _ _ _ _ _ _ _ _ unique]
  exact solveMixed_exact _ _ _ _ _ _ _ _ unique cover

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.decidePrunedListedPoly_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.decidePrunedListedCapped_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.decidePrunedListedCapped_of_success
