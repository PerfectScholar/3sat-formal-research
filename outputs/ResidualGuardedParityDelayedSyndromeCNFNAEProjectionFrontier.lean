import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionSeparated

/-! A cut retains endpoint bits of unfinished pairs and demand flags of partly processed factors. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

abbrev PairNetwork (I : Type) := I → PairFactor

def completePair (done : Finset Nat) (p : PairScope) : Bool :=
  decide (p.1 ∈ done ∧ p.2 ∈ done)

def donePairs (done : Finset Nat) (f : PairFactor) : PairFactor := f.filter (completePair done)

def todoPairs (done : Finset Nat) (f : PairFactor) : PairFactor := f.filter fun p => !completePair done p

theorem mem_donePairs {done : Finset Nat} {f : PairFactor} {p : PairScope} :
    p ∈ donePairs done f ↔ p ∈ f ∧ p.1 ∈ done ∧ p.2 ∈ done := by
  simp [donePairs,completePair]

theorem mem_todoPairs {done : Finset Nat} {f : PairFactor} {p : PairScope} :
    p ∈ todoPairs done f ↔ p ∈ f ∧ ¬ (p.1 ∈ done ∧ p.2 ∈ done) := by
  simp only [todoPairs,List.mem_filter,completePair,Bool.not_eq_true',decide_eq_false_iff_not]

def history (done : Finset Nat) (f : PairFactor) (a : Assignment) : PairBits :=
  demands ((donePairs done f).map (readScope a))

def HistoryOK {I : Type} (done : Finset Nat) (net : PairNetwork I) (a : Assignment) : Prop :=
  ∀ i, hasConflict ((donePairs done (net i)).map (readScope a)) = false

def liveNames {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) : Finset Nat :=
  Finset.univ.biUnion fun i =>
    done ∩ ((todoPairs done (net i)).flatMap fun p => [p.1,p.2]).toFinset

def activeFactors {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) : Finset I :=
  Finset.univ.filter fun i => donePairs done (net i) ≠ [] ∧ todoPairs done (net i) ≠ []

theorem mem_liveNames {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I} {v : Nat} :
    v ∈ liveNames done net ↔ v ∈ done ∧
      ∃ i : I, ∃ p ∈ todoPairs done (net i), v = p.1 ∨ v = p.2 := by
  simp only [liveNames,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_inter,
    List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,on,p,hp,eq⟩
    exact ⟨on,i,p,hp,eq⟩
  · rintro ⟨on,i,p,hp,eq⟩
    exact ⟨i,on,p,hp,eq⟩

theorem mem_activeFactors {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I} {i : I} :
    i ∈ activeFactors done net ↔ donePairs done (net i) ≠ [] ∧ todoPairs done (net i) ≠ [] := by
  simp [activeFactors]

abbrev CutState {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) :=
  (↥(liveNames done net) → Bool) × (↥(activeFactors done net) → PairBits)

def cutState {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) (a : Assignment) :
    CutState done net :=
  (fun v => a v.val,fun i => history done (net i.val) a)

theorem cutState_card {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) :
    Nat.card (CutState done net) = 2^(liveNames done net).card * 4^(activeFactors done net).card := by
  classical
  simp [Nat.card_eq_fintype_card,CutState,PairBits]

theorem agree_live {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    {a b : Assignment} (same : cutState done net a = cutState done net b)
    {v : Nat} (on : v ∈ liveNames done net) : a v = b v :=
  congrArg (fun s : CutState done net => s.1 ⟨v,on⟩) same

theorem agree_flags {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    {a b : Assignment} (same : cutState done net a = cutState done net b)
    {i : I} (live : i ∈ activeFactors done net) : history done (net i) a = history done (net i) b :=
  congrArg (fun s : CutState done net => s.2 ⟨i,live⟩) same

def stitch (done : Finset Nat) (before after : Assignment) : Assignment :=
  fun v => if v ∈ done then before v else after v

theorem demands_perm {a b : List PairBits} (order : a.Perm b) : demands a = demands b := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [demands,List.contains_iff_mem,order.mem_iff]

theorem split_demands (done : Finset Nat) (f : PairFactor) (a : Assignment) :
    demands (f.map (readScope a)) = mergeDemands (history done f a)
      (demands ((todoPairs done f).map (readScope a))) := by
  have part := demands_perm ((List.filter_append_perm (completePair done) f).map (readScope a))
  simpa only [List.map_append,demands_append,history,donePairs,todoPairs] using part.symm

theorem history_stitch (done : Finset Nat) (f : PairFactor) (a c : Assignment) :
    history done f (stitch done a c) = history done f a := by
  unfold history
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨_,one,two⟩ := mem_donePairs.mp hp
  simp [readScope,stitch,one,two]

theorem read_todo_stitch_eq {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    {a b : Assignment} (same : cutState done net a = cutState done net b) (z : Assignment)
    (i : I) {p : PairScope} (used : p ∈ todoPairs done (net i)) :
    readScope (stitch done a z) p = readScope (stitch done b z) p := by
  have fix (v : Nat) (here : v = p.1 ∨ v = p.2) : stitch done a z v = stitch done b z v := by
    by_cases on : v ∈ done
    · exact (ite_eq_left on).trans ((agree_live same (mem_liveNames.mpr ⟨on,i,p,used,here⟩)).trans
        (ite_eq_left on).symm)
    · simp [stitch,on]
  exact Prod.ext (fix _ (.inl rfl)) (fix _ (.inr rfl))

theorem history_agrees_of_unfinished {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    {a b : Assignment} (same : cutState done net a = cutState done net b)
    {i : I} (unfinished : todoPairs done (net i) ≠ []) : history done (net i) a = history done (net i) b := by
  by_cases empty : donePairs done (net i) = []
  · simp only [history,empty,List.map_nil]
  · exact agree_flags same (mem_activeFactors.mpr ⟨empty,unfinished⟩)

def NetworkAccepts {I : Type} (net : PairNetwork I) (a : Assignment) : Prop :=
  ∀ i, factorAccepts (net i) a = true

theorem cutState_same_extensions {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    {a b : Assignment} (okA : HistoryOK done net a) (okB : HistoryOK done net b)
    (same : cutState done net a = cutState done net b) (z : Assignment) :
    NetworkAccepts net (stitch done a z) ↔ NetworkAccepts net (stitch done b z) := by
  unfold NetworkAccepts
  apply forall_congr'
  intro i
  unfold factorAccepts hasConflict
  rw [split_demands done (net i) (stitch done a z),split_demands done (net i) (stitch done b z),
    history_stitch done (net i) a z,history_stitch done (net i) b z]
  by_cases finished : todoPairs done (net i) = []
  · have noA := okA i
    have noB := okB i
    change ((history done (net i) a).1 && (history done (net i) a).2) = false at noA
    change ((history done (net i) b).1 && (history done (net i) b).2) = false at noB
    have empty (d : PairBits) : mergeDemands d (demands []) = d := by
      obtain ⟨lo,hi⟩ := d
      cases lo <;> cases hi <;> decide
    simp only [finished,List.map_nil,empty,noA,noB]
  · have tail : (todoPairs done (net i)).map (readScope (stitch done a z)) =
        (todoPairs done (net i)).map (readScope (stitch done b z)) :=
      List.map_congr_left (fun _ used => read_todo_stitch_eq same z i used)
    rw [history_agrees_of_unfinished same finished,tail]

abbrev ConsistentFlags := {bits : PairBits // (bits.1 && bits.2) = false}

private theorem consistentFlags_card : Fintype.card ConsistentFlags = 3 := by decide +kernel

abbrev FeasibleCutState {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) :=
  (↥(liveNames done net) → Bool) × (↥(activeFactors done net) → ConsistentFlags)

def feasibleCutState {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) (a : Assignment)
    (ok : HistoryOK done net a) : FeasibleCutState done net :=
  (fun v => a v.val,fun i => ⟨history done (net i.val) a,ok i.val⟩)

theorem feasibleCutState_card {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I) :
    Nat.card (FeasibleCutState done net) = 2^(liveNames done net).card * 3^(activeFactors done net).card := by
  classical
  simp only [FeasibleCutState,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe,consistentFlags_card]

theorem feasibleCutState_same_extensions {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    {a b : Assignment} (okA : HistoryOK done net a) (okB : HistoryOK done net b)
    (same : feasibleCutState done net a okA = feasibleCutState done net b okB) (z : Assignment) :
    NetworkAccepts net (stitch done a z) ↔ NetworkAccepts net (stitch done b z) := by
  let erase (s : FeasibleCutState done net) : CutState done net := (s.1,fun i => (s.2 i).val)
  exact cutState_same_extensions okA okB (congrArg erase same) z

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.cutState_card
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.cutState_same_extensions
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.feasibleCutState_card
