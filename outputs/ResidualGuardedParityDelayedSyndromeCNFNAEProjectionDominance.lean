import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionStagePlan

/-! A record with fewer demands and more satisfied clauses can simulate another record. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

def BitLE (a b : Bool) : Prop := a = true → b = true

def bitImplies (a b : Bool) : Bool := !a || b

theorem bitImplies_exact (a b : Bool) : bitImplies a b = true ↔ BitLE a b := by
  cases a <;> cases b <;> simp [bitImplies,BitLE]

def FlagsLE (a b : PairBits) : Prop := BitLE a.1 b.1 ∧ BitLE a.2 b.2

def flagsBelow (a b : PairBits) : Bool := bitImplies a.1 b.1 && bitImplies a.2 b.2

theorem flagsBelow_exact (a b : PairBits) : flagsBelow a b = true ↔ FlagsLE a b := by
  simp only [flagsBelow,Bool.and_eq_true,bitImplies_exact,FlagsLE]

def RecordDominates {I J : Type} [DecidableEq I] [DecidableEq J]
    (better worse : MixedRecord I J) : Prop :=
  better.1.1 = worse.1.1 ∧
    (∀ i, FlagsLE (readRecord i (false,false) better.1.2) (readRecord i (false,false) worse.1.2)) ∧
    (∀ j, BitLE (readRecord j false worse.2) (readRecord j false better.2))

theorem RecordDominates.refl {I J : Type} [DecidableEq I] [DecidableEq J] (s : MixedRecord I J) :
    RecordDominates s s :=
  ⟨rfl,fun _ => ⟨fun h => h,fun h => h⟩,fun _ h => h⟩

theorem RecordDominates.trans {I J : Type} [DecidableEq I] [DecidableEq J]
    {a b c : MixedRecord I J} (ab : RecordDominates a b) (bc : RecordDominates b c) :
    RecordDominates a c :=
  ⟨ab.1.trans bc.1,fun i => ⟨fun h => (bc.2.1 i).1 ((ab.2.1 i).1 h),
    fun h => (bc.2.1 i).2 ((ab.2.1 i).2 h)⟩,fun j h => ab.2.2 j (bc.2.2 j h)⟩

def recordDominates {I J : Type} [DecidableEq I] [DecidableEq J] (better worse : MixedRecord I J) : Bool :=
  decide (better.1.1 = worse.1.1) &&
    better.1.2.all (fun row => flagsBelow (readRecord row.1 (false,false) better.1.2)
      (readRecord row.1 (false,false) worse.1.2)) &&
    worse.2.all (fun row => bitImplies (readRecord row.1 false worse.2) (readRecord row.1 false better.2))

private theorem readRecord_absent {K V : Type} [DecidableEq K] {key : K} {rows : List (K × V)}
    (fallback : V) (off : ∀ r ∈ rows, r.1 ≠ key) : readRecord key fallback rows = fallback := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨tag,value⟩ := row
    exact (ite_eq_right (off (tag,value) List.mem_cons_self)).trans
      (ih (fun r hr => off r (List.mem_cons_of_mem _ hr)))

theorem recordDominates_exact {I J : Type} [DecidableEq I] [DecidableEq J] (better worse : MixedRecord I J) :
    recordDominates better worse = true ↔ RecordDominates better worse := by
  simp only [recordDominates,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    flagsBelow_exact,bitImplies_exact,RecordDominates]
  constructor
  · rintro ⟨⟨same,pairs⟩,clauses⟩
    refine ⟨same,?_,?_⟩
    · intro i
      by_cases used : ∃ row ∈ better.1.2, row.1 = i
      · obtain ⟨row,whereIn,rfl⟩ := used
        exact pairs row whereIn
      · have off := readRecord_absent (false,false) (fun row h eq => used ⟨row,h,eq⟩)
        change readRecord i (false,false) better.1.2 = (false,false) at off
        rw [off]
        exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (Bool.false_ne_true h).elim⟩
    · intro j
      by_cases used : ∃ row ∈ worse.2, row.1 = j
      · obtain ⟨row,whereIn,rfl⟩ := used
        exact clauses row whereIn
      · have off := readRecord_absent false (fun row h eq => used ⟨row,h,eq⟩)
        change readRecord j false worse.2 = false at off
        rw [off]
        exact fun h => (Bool.false_ne_true h).elim
  · rintro ⟨same,pairs,clauses⟩
    exact ⟨⟨same,fun row _ => pairs row.1⟩,fun row _ => clauses row.1⟩

private theorem bit_or_mono {a b c : Bool} (le : BitLE a b) : BitLE (a || c) (b || c) := by
  intro hit
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hit).imp le id)

private theorem merge_mono {a b : PairBits} (new : PairBits) (le : FlagsLE a b) :
    FlagsLE (mergeDemands a new) (mergeDemands b new) :=
  ⟨bit_or_mono le.1,bit_or_mono le.2⟩

private theorem noConflict_of_below {a b : PairBits} (le : FlagsLE a b) :
    !(b.1 && b.2) = true → !(a.1 && a.2) = true := by
  intro accepted
  have noConflict := Bool.eq_false_of_not_eq_true' accepted
  rw [Bool.not_eq_true']
  apply Bool.eq_false_of_not_eq_true
  intro rejected
  obtain ⟨a₀,a₁⟩ := Bool.and_eq_true_iff.mp rejected
  exact Bool.eq_false_iff.mp noConflict (Bool.and_eq_true_iff.mpr ⟨le.1 a₀,le.2 a₁⟩)

private theorem readRecord_map_related {K V A : Type} [DecidableEq K] (key : K)
    (tag : A → K) (f g : A → V) (fallback : V) (R : V → V → Prop)
    (base : R fallback fallback) (rel : ∀ a, R (f a) (g a)) (rows : List A) :
    R (readRecord key fallback (rows.map (fun a => (tag a,f a))))
      (readRecord key fallback (rows.map (fun a => (tag a,g a)))) := by
  induction rows with
  | nil => exact base
  | cons head tail ih =>
    by_cases same : tag head = key
    · simpa [readRecord,same] using rel head
    · simpa [readRecord,same] using ih

theorem applyPlan_simulates {I J : Type} [DecidableEq I] [DecidableEq J] (plan : CutPlan I J) (bit : Bool)
    {better worse next : MixedRecord I J} (dominates : RecordDominates better worse)
    (step : applyPlan plan worse bit = some next) :
    ∃ stronger, applyPlan plan better bit = some stronger ∧ RecordDominates stronger next := by
  have read : stepRead better.1.1 plan.name bit = stepRead worse.1.1 plan.name bit :=
    congrArg (fun r => stepRead r plan.name bit) dominates.1
  have pairs (job : PairJob I) : FlagsLE (stepPair better.1 plan.name bit job) (stepPair worse.1 plan.name bit job) := by
    unfold stepPair
    rw [read]
    exact merge_mono _ (dominates.2.1 _)
  have clauses (job : ClauseJob J) : BitLE (stepClause worse.2 plan.name bit job) (stepClause better.2 plan.name bit job) :=
    bit_or_mono (dominates.2.2 _)
  let check (r : MixedRecord I J) := plan.checkPairs.all (pairAllows r.1 plan.name bit) &&
    plan.checkClauses.all (stepClause r.2 plan.name bit)
  let store (r : MixedRecord I J) : MixedRecord I J :=
    ((plan.liveNames.map fun v => (v,stepRead r.1.1 plan.name bit v),
      plan.keepPairs.map fun job => (job.1,stepPair r.1 plan.name bit job)),
      plan.keepClauses.map fun job => (job.1,stepClause r.2 plan.name bit job))
  change (if check worse then some (store worse) else none) = some next at step
  have kept : check worse = true := by
    by_contra failed
    rw [ite_eq_right failed] at step
    cases step
  have good : check better = true := by
    obtain ⟨pairPass,rowPass⟩ := Bool.and_eq_true_iff.mp kept
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun p used =>
      noConflict_of_below (pairs p) (List.all_eq_true.mp pairPass p used)),
      List.all_eq_true.mpr (fun c used => clauses c (List.all_eq_true.mp rowPass c used))⟩
  rw [ite_eq_left kept] at step
  obtain rfl := (Option.some.inj step).symm
  refine ⟨store better,ite_eq_left good,?_⟩
  refine ⟨?_,fun i => ?_,fun j => ?_⟩
  · change (plan.liveNames.map fun v => (v,stepRead better.1.1 plan.name bit v)) =
      (plan.liveNames.map fun v => (v,stepRead worse.1.1 plan.name bit v))
    rw [read]
  · exact readRecord_map_related i Prod.fst (stepPair better.1 plan.name bit)
      (stepPair worse.1 plan.name bit) (false,false) FlagsLE ⟨id,id⟩ pairs _
  · exact readRecord_map_related j Prod.fst (stepClause worse.2 plan.name bit)
      (stepClause better.2 plan.name bit) false BitLE id clauses _

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.applyPlan_simulates
