import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionRun

/-! Reuse the one-variable projection update to decide a finite network of pair factors. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

def CoversNames {I : Type} (names : List Nat) (net : PairNetwork I) : Prop :=
  ∀ i p, p ∈ net i → p.1 ∈ names ∧ p.2 ∈ names

def pairOrder {I : Type} (indices : List I) (net : PairNetwork I) : List Nat :=
  (indices.flatMap fun i => (net i).flatMap fun p => [p.1,p.2]).dedup

theorem pairOrder_covers {I : Type} (indices : List I) (net : PairNetwork I) (all : ∀ i, i ∈ indices) :
    CoversNames (pairOrder indices net) net := by
  intro i p used
  exact ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨i,all i,List.mem_flatMap.mpr ⟨p,used,by simp⟩⟩),
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨i,all i,List.mem_flatMap.mpr ⟨p,used,by simp⟩⟩)⟩

def cutKey {I : Type} [Fintype I] [DecidableEq I]
    (indices : List I) (names : List Nat) (done : Finset Nat) (net : PairNetwork I)
    (s : CutState done net) : List Bool × List PairBits :=
  ((names.filter fun v => decide (v ∈ liveNames done net)).map
      (fun v => if seen : v ∈ liveNames done net then s.1 ⟨v,seen⟩ else false),
    (indices.filter fun i => decide (i ∈ activeFactors done net)).map
      (fun i => if live : i ∈ activeFactors done net then s.2 ⟨i,live⟩ else (false,false)))

theorem cutKey_injective {I : Type} [Fintype I] [DecidableEq I]
    (indices : List I) (all : ∀ i, i ∈ indices) (names : List Nat)
    (done : Finset Nat) (net : PairNetwork I) (cover : CoversNames names net) :
    Function.Injective (cutKey indices names done net) := by
  intro s t same
  apply Prod.ext
  · funext v
    obtain ⟨_,i,p,hp,atName⟩ := mem_liveNames.mp v.property
    have known := cover i p (mem_todoPairs.mp hp).1
    have used : v.val ∈ names := by
      rcases atName with h | h
      · rw [h]; exact known.1
      · rw [h]; exact known.2
    have found : v.val ∈ names.filter (fun v => decide (v ∈ liveNames done net)) :=
      List.mem_filter.mpr ⟨used,decide_eq_true v.property⟩
    have read := List.map_eq_map_iff.mp (congrArg Prod.fst same) v.val found
    simpa only [dite_eq_left v.property] using read
  · funext i
    have found : i.val ∈ indices.filter (fun i => decide (i ∈ activeFactors done net)) :=
      List.mem_filter.mpr ⟨all i.val,decide_eq_true i.property⟩
    have read := List.map_eq_map_iff.mp (congrArg Prod.snd same) i.val found
    simpa only [dite_eq_left i.property] using read

private theorem hasConflict_true {pairs : List PairBits} :
    hasConflict pairs = true ↔ (false,false) ∈ pairs ∧ (true,true) ∈ pairs := by
  simp [hasConflict,demands,Bool.and_eq_true]

theorem historyOK_mono {I : Type} {done later : Finset Nat} {net : PairNetwork I} {a : Assignment}
    (sub : done ⊆ later) (after : HistoryOK later net a) : HistoryOK done net a := by
  intro i
  apply Bool.eq_false_of_not_eq_true
  intro conflict
  have seen : (donePairs done (net i)).map (readScope a) ⊆ (donePairs later (net i)).map (readScope a) := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨here,first,second⟩ := mem_donePairs.mp hp
    exact List.mem_map_of_mem (mem_donePairs.mpr ⟨here,sub first,sub second⟩)
  have ⟨low,high⟩ := hasConflict_true.mp conflict
  have clash := hasConflict_true.mpr ⟨seen low,seen high⟩
  rw [after i] at clash
  cases clash

def pairMachine {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (all : ∀ i, i ∈ indices)
    (names : List Nat) (net : PairNetwork I) (cover : CoversNames names net) : StageMachine where
  State := fun done => CutState done net
  state := fun done => cutState done net
  good := fun done => HistoryOK done net
  decideEqual := fun done => decideByKey _ (cutKey_injective indices all names done net cover)
  advance := fun done => advanceCut indices done net

theorem pairMachine_correct {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (all : ∀ i, i ∈ indices)
    (names : List Nat) (net : PairNetwork I) (cover : CoversNames names net) :
    StageCorrect (pairMachine indices all names net cover) := by
  refine ⟨?_,?_⟩
  · intro early late a sub ok
    exact historyOK_mono sub ok
  intro done a x bit out fresh good
  have exactStep := advanceCut_exact indices all done net a good x fresh bit
  constructor
  · intro step
    have result : cutState (insert x done) net (Function.update a x bit) = out := by
      change advanceCut indices done net (cutState done net a) x bit = some out at step
      unfold advanceCut at step
      split at step
      · exact (nextState_exact done net a x fresh bit).symm.trans (Option.some.inj step)
      · cases step
    exact ⟨exactStep.mp (step.trans (congrArg some result).symm),result⟩
  · rintro ⟨now,eq⟩
    exact (exactStep.mpr now).trans (congrArg some eq)

def runPairs {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (all : ∀ i, i ∈ indices)
    (order : List Nat) (net : PairNetwork I) (cover : CoversNames order net) :=
  runTable (pairMachine indices all order net cover) ∅ [cutState ∅ net (fun _ => false)] order

theorem pairSeed_exact {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (all : ∀ i, i ∈ indices)
    (names : List Nat) (net : PairNetwork I) (cover : CoversNames names net) :
    ReachableTable (pairMachine indices all names net cover) ∅ [cutState ∅ net (fun _ => false)] := by
  intro s
  constructor
  · intro hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨fun _ => false,historyOK_empty net _,rfl⟩
  · rintro ⟨a,_,rfl⟩
    exact List.mem_singleton.mpr (cutState_empty_eq net a _)

theorem runPairs_decides {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (all : ∀ i, i ∈ indices)
    (order : List Nat) (unique : order.Nodup) (net : PairNetwork I) (cover : CoversNames order net) :
    (!(runPairs indices all order net cover).isEmpty) = true ↔ ∃ a : Assignment, NetworkAccepts net a := by
  have exactRun := runTable_nonempty (pairMachine_correct indices all order net cover)
    (pairSeed_exact indices all order net cover) unique (fun _ _ h => by simp at h)
  refine exactRun.trans (exists_congr fun a => historyOK_at_end _ net a ?_)
  intro i p hp
  obtain ⟨first,second⟩ := cover i p hp
  exact ⟨mem_finish.mpr (.inr first),mem_finish.mpr (.inr second)⟩

theorem pairTable_bound {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    (table : List (CutState done net)) (unique : table.Nodup)
    (realized : ∀ s ∈ table, ∃ a : Assignment, HistoryOK done net a ∧ cutState done net a = s) :
    table.length ≤ 2^(liveNames done net).card * 3^(activeFactors done net).card := by
  classical
  have each (s : ↥table.toFinset) : ∃ a : Assignment, HistoryOK done net a ∧ cutState done net a = s.val :=
    realized s.val (List.mem_toFinset.mp s.property)
  choose a good reads using each
  let encode (s : ↥table.toFinset) := feasibleCutState done net (a s) (good s)
  have injective : Function.Injective encode := by
    intro s t same
    let erase (o : FeasibleCutState done net) : CutState done net := (o.1,fun i => (o.2 i).val)
    have equal : cutState done net (a s) = cutState done net (a t) := congrArg erase same
    exact Subtype.ext ((reads s).symm.trans (equal.trans (reads t)))
  have bound := Nat.card_le_card_of_injective encode injective
  rw [feasibleCutState_card] at bound
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup unique] using bound

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.runPairs_decides
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.pairTable_bound
