import AutarkyUnitPreparation
import AutarkyDirectProjection

/-! Run the same saturated worklist with original-formula unit propagation. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset

def unitProjectionCheck (f : CNF Nat) (source target : Finset Nat) : Bool :=
  decide (unitPrepare f (source \ target) = ∅) &&
    (saturate f).all fun c => noRetainedTrigger target (unitPrepare f (source \ retainedHeads c target)) c

theorem unitProjectionCheck_eq (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    (source target : Finset Nat) (within : source ⊆ allMarks (saturate f)) :
    unitProjectionCheck f source target = preparedProjectionCheck (saturate f) source target := by
  have normalize {a : Finset Nat} (sub : a ⊆ source) : unitPrepare f a = prepare (saturate f) a :=
    unitPrepare_eq_prepare f rows a (sub.trans within)
  have first := congrArg (fun marks : Finset Nat => decide (marks = ∅))
    (normalize (Finset.sdiff_subset : source \ target ⊆ source))
  have row (c : Clause Nat) :
      noRetainedTrigger target (unitPrepare f (source \ retainedHeads c target)) c =
        preparedProjectionRow (saturate f) source target c :=
    congrArg (fun marks => noRetainedTrigger target marks c) (normalize Finset.sdiff_subset)
  have rest :
      (saturate f).all (fun c => noRetainedTrigger target (unitPrepare f (source \ retainedHeads c target)) c) =
        (saturate f).all (preparedProjectionRow (saturate f) source target) :=
    congrArg (fun test : Clause Nat → Bool => (saturate f).all test) (funext row)
  exact congrArg₂ (· && ·) first rest

private def unitBranch (f : CNF Nat) (marks : Finset Nat) : Action (Finset Nat) :=
  if marks.Nonempty then
    match pickConflict (saturate f) marks with
    | none => .answer true
    | some v =>
      .branch [unitPrepare f (marks.erase (original v)),
        unitPrepare f (marks.erase (complement v))]
  else .answer false

private theorem unitBranch_eq (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    (allowed : Finset Nat) (within : allowed ⊆ allMarks (saturate f)) :
    unitBranch f (unitPrepare f allowed) = componentStep (saturate f) allowed := by
  let g := saturate f
  let marks := prepare g allowed
  have sub : marks ⊆ allMarks g := (prepare_subset g allowed).trans within
  have normalize (p : Nat) : unitPrepare f (marks.erase p) = prepare g (marks.erase p) :=
    unitPrepare_eq_prepare f rows _ ((Finset.erase_subset _ _).trans sub)
  have stable := prepare_of_fixed g marks (prepare_fixed g allowed)
  have closed : close g marks = marks :=
    Finset.Subset.antisymm (close_subset g _)
      (by simpa only [stable] using prepare_subset_close g marks)
  have noSplit : ¬ 2 ≤ (componentList g marks).length := by
    by_cases live : marks.Nonempty
    · have one := saturated_one_component f (prepare_fixed g allowed) sub live
      rw [length_componentList, one, Finset.card_singleton]
      decide
    · have empty := Finset.not_nonempty_iff_eq_empty.mp live
      simp [empty, componentList]
  rw [unitPrepare_eq_prepare f rows allowed within]
  have component : componentStep g allowed = probeMemoStep g allowed := by
    unfold componentStep
    rw [ite_eq_right noSplit]
  change unitBranch f marks = componentStep g allowed
  rw [component, probeMemoStep_eq]
  unfold unitBranch
  change (if marks.Nonempty then
    (match pickConflict g marks with
      | none => Action.answer true
      | some v => .branch [unitPrepare f (marks.erase (original v)), unitPrepare f (marks.erase (complement v))])
    else .answer false) = (match memoStep g marks with
      | .answer answer => .answer answer
      | .branch children => .branch (children.map (prepare g)))
  by_cases live : marks.Nonempty
  · cases pick : pickConflict g marks <;>
      simp only [memoStep, closed, live, ite_true, pick, List.map_cons, List.map_nil,
        prepare_close, normalize]
  · simp only [memoStep, closed, live, ite_false]

private def unitChecker (f : CNF Nat) : ChargedProjection := fun a b =>
  (unitProjectionCheck f a b, ((saturate f).length + 1) * (f.map List.length).sum ^ 2)

def unitProjectionStep (f : CNF Nat) (allowed : Finset Nat) : Action (Finset Nat) :=
  match unitBranch f (unitPrepare f allowed) with
  | .answer answer => .answer answer
  | .branch children => .branch (projectionPruneWith (unitChecker f) children).1

theorem unitProjectionStep_eq (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    (allowed : Finset Nat) (within : allowed ⊆ allMarks (saturate f)) :
    unitProjectionStep f allowed = preparedProjectionStep (saturate f) allowed := by
  let g := saturate f
  have computes := unitBranch_eq f rows allowed within
  unfold unitProjectionStep
  change _ = projectionStepWith g (chargedPreparedProjection g) allowed
  rw [projectionStepWith_eq, computes]
  cases h : componentStep g allowed with
  | answer answer => rfl
  | branch children =>
    have sides (a : Finset Nat) (ha : a ∈ children) (b : Finset Nat) :
        (unitChecker f a b).1 = (chargedPreparedProjection g a b).1 := by
      change unitProjectionCheck f a b = _
      rw [chargedPreparedProjection_answer]
      exact unitProjectionCheck_eq f rows a b ((componentChild_subset h ha).trans within)
    cases children with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        cases tail with
        | nil =>
          change Action.branch (projectionPruneWith (unitChecker f) [a,b]).1 =
            Action.branch (projectionPruneWith (chargedPreparedProjection g) [a,b]).1
          rw [projectionPruneWith_pair, projectionPruneWith_pair,
            sides b (by simp) a, sides a (by simp) b]
        | cons c tail => rfl

theorem unitRun_eq (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    (fuel : Nat) (done pending : List (Finset Nat))
    (within : ∀ q ∈ done ++ pending, q ⊆ allMarks (saturate f)) :
    runLogged (unitProjectionStep f) fuel done pending =
      runLogged (preparedProjectionStep (saturate f)) fuel done pending := by
  induction fuel generalizing done pending with
  | zero => cases pending <;> rfl
  | succ fuel ih =>
    cases pending with
    | nil => rfl
    | cons root todo =>
      have current := within root (List.mem_append_right _ (List.mem_cons_self ..))
      have eq := unitProjectionStep_eq f rows root current
      have moved (q : Finset Nat) (used : q ∈ (root :: done) ++ todo) : q ⊆ allMarks (saturate f) :=
        within q (by simpa only [List.mem_cons, List.mem_append, or_left_comm, or_assoc] using used)
      cases action : preparedProjectionStep (saturate f) root with
      | answer answer =>
        cases answer
        · simp only [runLogged, eq, action, ih _ _ moved]
        · simp only [runLogged, eq, action]
      | branch children =>
        have kept (q : Finset Nat) (used : q ∈ (root :: done) ++ discover (root :: done) todo children) :
            q ⊆ allMarks (saturate f) :=
          ((memDiscover (root :: done) todo children q).mp used).elim (moved q)
            (fun child => (projectionChildWith_subset action child).trans current)
        simp only [runLogged, eq, action, ih _ _ kept]

def unitProjectionThreeSAT (f : CNF Nat) : Bool :=
  if nonemptyWidthThree f then
    let root := unitPrepare f (allMarks (saturate f))
    (explore (unitProjectionStep f) (2 ^ root.card) [] [root]).getD false
  else false

theorem unitProjectionThreeSAT_correct (f : CNF Nat) : unitProjectionThreeSAT f = true ↔ f ∈ ThreeSAT := by
  by_cases valid : nonemptyWidthThree f = true
  · let g := saturate f
    let root := prepare g (allMarks g)
    obtain ⟨rows, width⟩ := (nonemptyWidthThree_iff f).mp valid
    have within : root ⊆ allMarks g := prepare_subset g _
    have agree := congrArg Prod.fst (unitRun_eq f rows (2 ^ root.card) [] [root]
      (fun q used => (List.mem_singleton.mp used).symm ▸ within))
    have start : unitPrepare f (allMarks g) = root :=
      unitPrepare_eq_prepare f rows _ (Finset.Subset.refl _)
    let resultAt := fun k : Finset Nat => (explore (unitProjectionStep f) (2 ^ k.card) [] [k]).getD false
    have enters : unitProjectionThreeSAT f = resultAt (unitPrepare f (allMarks g)) := ite_eq_left valid
    rw [enters.trans (congrArg resultAt start)]
    change (explore (unitProjectionStep f) (2 ^ root.card) [] [root]).getD false = true ↔ f ∈ ThreeSAT
    rw [show explore (unitProjectionStep f) (2 ^ root.card) [] [root] =
      explore (preparedProjectionStep g) (2 ^ root.card) [] [root] from agree]
    obtain ⟨answer, ran, yes⟩ := preparedProjectionExplore_correct g root
    rw [ran]
    change answer = true ↔ f ∈ ThreeSAT
    rw [yes]
    change Feasible g (prepare g (allMarks g)) ↔ f ∈ ThreeSAT
    rw [prepare_sound, feasible_iff_autarky, saturate_exists_iff f rows]
    exact ⟨fun sat => ⟨width, sat⟩, fun member => member.2⟩
  · rw [← directProjectionThreeSAT_correct]
    simp [unitProjectionThreeSAT, directProjectionThreeSAT, valid]

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.unitProjectionCheck_eq
#print axioms AutarkyConflictSearch.unitProjectionStep_eq
#print axioms AutarkyConflictSearch.unitRun_eq
#print axioms AutarkyConflictSearch.unitProjectionThreeSAT_correct
