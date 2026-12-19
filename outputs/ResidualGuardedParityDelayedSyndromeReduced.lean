import ResidualGuardedParityDelayedSyndromeComponents
import ResidualGuardedParityDelayedSyndromeRank
import ResidualGuardedParityDelayedSyndromePeriods
import ResidualGuardedParityDelayedSyndromeParallelCover
import ResidualGuardedParityDelayedSyndromeQuotientCover
import ResidualGuardedParityDelayedSyndromeImageBody
import ResidualGuardedParityDelayedSyndromeAffineTable
import ResidualGuardedParityDelayedSyndromeTarget

/-! Eliminate freely existential coordinates, solve independent blocks, and use a row basis in each block. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations)
open Cslib.Logic.PL Cslib.Complexity

def unclaimed (G : Equations) (fs : Body) : List Nat :=
  (XORSAT.labels G).filter (fun v => !(support fs).contains v)

def projectFree (G : Equations) (fs : Body) : Equations :=
  let hidden := unclaimed G fs
  if hidden.isEmpty then G else AffineRows.project G hidden

theorem projectFree_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ a, Holds fs a ∧ (projectFree G fs).Holds a) ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  by_cases empty : (unclaimed G fs).isEmpty = true
  · simp only [projectFree,empty,ite_true]
  · simp only [projectFree,empty]
    constructor
    · rintro ⟨a,body,visible⟩
      obtain ⟨x,agree,guard⟩ := (AffineRows.project_exact ..).mp visible
      refine ⟨x,?_,guard⟩
      intro f hf
      apply (local_congr (valid.1 f hf) ?_).mpr (body f hf)
      intro v hv
      apply agree
      intro thrown
      have kept : (support fs).contains v = true := List.contains_iff_mem.mpr (mem_support.mpr ⟨f,hf,hv⟩)
      have gone := (List.mem_filter.mp thrown).2
      simp only [kept,Bool.not_true,Bool.false_eq_true] at gone
    · rintro ⟨a,body,guard⟩
      exact ⟨a,body,(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,guard⟩⟩

theorem projectFree_scope (G : Equations) (fs : Body) :
    Affine.scope (support fs) (projectFree G fs) := by
  intro e he v hv
  by_contra missing
  have hide (seen : v ∈ XORSAT.labels G) : v ∈ unclaimed G fs :=
    List.mem_filter.mpr ⟨seen,by simp [missing]⟩
  by_cases empty : (unclaimed G fs).isEmpty = true
  · simp only [projectFree,empty,ite_true] at he
    have hidden := hide (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
    rw [List.isEmpty_iff.mp empty] at hidden
    exact List.not_mem_nil hidden
  · simp only [projectFree,empty] at he
    have prior := (AffineRows.project_board G (unclaimed G fs) e he).subset hv
    exact (AffineRows.project_omits G (unclaimed G fs) (hide prior) e he) hv

def prepare (G : Equations) (fs : Body) : Equations × Body :=
  let H := projectFree G fs
  (sharedRows H fs,localize H fs)

theorem prepare_valid (G : Equations) (fs : Body) (valid : Valid fs) :
    Valid (prepare G fs).2 :=
  localize_valid _ _ valid

theorem prepare_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ a, Holds (prepare G fs).2 a ∧ (prepare G fs).1.Holds a) ↔
      ∃ a, Holds fs a ∧ G.Holds a := by
  exact (exists_congr (localize_exact (projectFree G fs) fs)).trans (projectFree_exact G fs valid)

def checkRowsWithinAlternatives (G : Equations) (fs : Body) : Equations :=
  let prior := GuardBasis.compact G
  let next := GuardBasis.compact (Periods.saturate G fs)
  if next.length < prior.length then next else prior

theorem checkRowsWithinAlternatives_length (G : Equations) (fs : Body) :
    (checkRowsWithinAlternatives G fs).length ≤ (GuardBasis.compact G).length := by
  unfold checkRowsWithinAlternatives
  dsimp only
  split <;> omega

theorem checkRowsWithinAlternatives_saturated_length (G : Equations) (fs : Body) :
    (checkRowsWithinAlternatives G fs).length ≤ (GuardBasis.compact (Periods.saturate G fs)).length := by
  unfold checkRowsWithinAlternatives
  dsimp only
  split <;> omega

theorem checkRowsWithinAlternatives_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ a, Holds fs a ∧ (checkRowsWithinAlternatives G fs).Holds a) ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  unfold checkRowsWithinAlternatives
  dsimp only
  split
  · simp only [GuardBasis.compact_exact]
    exact Periods.saturate_exact G fs valid
  · simp only [GuardBasis.compact_exact]

def checkRows (G : Equations) (fs : Body) : Equations :=
  let prepared := Parallels.simplify fs
  let prior := checkRowsWithinAlternatives G prepared
  if prior.isEmpty then prior else
    let next := checkRowsWithinAlternatives G (Quotient.improveBody prepared)
    if next.length < prior.length then next else prior

theorem checkRows_prior_length (G : Equations) (fs : Body) :
    (checkRows G fs).length ≤ (checkRowsWithinAlternatives G (Parallels.simplify fs)).length := by
  unfold checkRows
  dsimp only
  split
  · exact le_rfl
  · split <;> omega

theorem checkRows_quotient_length (G : Equations) (fs : Body) :
    (checkRows G fs).length ≤
      (checkRowsWithinAlternatives G (Quotient.improveBody (Parallels.simplify fs))).length := by
  unfold checkRows
  dsimp only
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    exact Nat.zero_le _
  · split <;> omega

theorem checkRows_length (G : Equations) (fs : Body) :
    (checkRows G fs).length ≤ (GuardBasis.compact G).length :=
  (checkRows_prior_length ..).trans (checkRowsWithinAlternatives_length G _)

theorem checkRows_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ a, Holds fs a ∧ (checkRows G fs).Holds a) ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  have earlier := checkRowsWithinAlternatives_exact G _ (Parallels.simplify_valid fs valid)
  have later := checkRowsWithinAlternatives_exact G _
    (Quotient.improveBody_valid _ (Parallels.simplify_valid fs valid))
  simp only [Parallels.simplify_exact] at earlier
  simp only [Quotient.improveBody_exact _ (Parallels.simplify_valid fs valid),Parallels.simplify_exact] at later
  unfold checkRows
  dsimp only
  split
  · exact earlier
  · split
    · exact later
    · exact earlier

def imageBlock (G : Equations) (fs : Body) : Equations × Body :=
  let p := SignatureImage.compile G fs
  (checkRows p.1 p.2,p.2)

def selectBlock (G : Equations) (fs : Body) : Equations × Body :=
  let before := checkRows G fs
  if before.isEmpty then (before,fs) else
    let after := imageBlock G fs
    if after.1.length < before.length then after else (before,fs)

theorem selectBlock_length (G : Equations) (fs : Body) :
    (selectBlock G fs).1.length ≤ (checkRows G fs).length := by
  unfold selectBlock
  dsimp only
  split
  · exact le_rfl
  · split
    · rename_i h
      exact Nat.le_of_lt h
    · exact le_rfl

theorem selectBlock_image_length (G : Equations) (fs : Body) :
    (selectBlock G fs).1.length ≤ (imageBlock G fs).1.length := by
  unfold selectBlock
  dsimp only
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    exact Nat.zero_le _
  · split
    · exact le_rfl
    · rename_i h
      exact Nat.le_of_not_gt h

theorem selectBlock_valid (G : Equations) (fs : Body) (valid : Valid fs) : Valid (selectBlock G fs).2 := by
  unfold selectBlock
  dsimp only
  split
  · exact valid
  · split
    · exact SignatureImage.compile_valid G fs
    · exact valid

theorem selectBlock_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ a, Holds (selectBlock G fs).2 a ∧ (selectBlock G fs).1.Holds a) ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  unfold selectBlock
  dsimp only
  split
  · exact checkRows_exact G fs valid
  · split
    · exact (checkRows_exact _ _ (SignatureImage.compile_valid G fs)).trans (SignatureImage.compile_exact G fs valid)
    · exact checkRows_exact G fs valid

abbrev BlockPacket := Equations × Body

def settle (p : BlockPacket) : BlockPacket :=
  let next := selectBlock p.1 p.2
  if _h : next.1.length < p.1.length then settle next else p
termination_by p.1.length

inductive Descent : BlockPacket → Nat → BlockPacket → Prop where
  | fixed (p : BlockPacket) (stop : p.1.length ≤ (selectBlock p.1 p.2).1.length) : Descent p 0 p
  | step (p : BlockPacket) (shorter : (selectBlock p.1 p.2).1.length < p.1.length)
      {k : Nat} {q : BlockPacket} (tail : Descent (selectBlock p.1 p.2) k q) : Descent p (k+1) q

theorem settle_descent (p : BlockPacket) : ∃ k, Descent p k (settle p) := by
  generalize hp : p.1.length = r
  induction r using Nat.strongRecOn generalizing p with
  | ind r ih =>
    rw [settle]
    split
    · rename_i shorter
      have below : (selectBlock p.1 p.2).1.length < r := hp ▸ shorter
      obtain ⟨k,run⟩ := ih _ below _ rfl
      exact ⟨k+1,.step p shorter run⟩
    · rename_i stopped
      exact ⟨0,.fixed p (Nat.le_of_not_gt stopped)⟩

theorem Descent.count {p q : BlockPacket} {k : Nat} (path : Descent p k q) :
    k+q.1.length ≤ p.1.length := by
  induction path with
  | fixed => simp
  | step _ shorter _ ih => omega

theorem Descent.fixedWidth {p q : BlockPacket} {k : Nat} (path : Descent p k q) :
    q.1.length ≤ (selectBlock q.1 q.2).1.length := by
  induction path with
  | fixed _ stop => exact stop
  | step _ _ _ ih => exact ih

theorem Descent.valid {p q : BlockPacket} {k : Nat} (path : Descent p k q) : Valid p.2 → Valid q.2 := by
  induction path with
  | fixed => exact id
  | step p _ _ ih => exact fun ok => ih (selectBlock_valid p.1 p.2 ok)

theorem Descent.exact {p q : BlockPacket} {k : Nat} (path : Descent p k q) (valid : Valid p.2) :
    (∃ a, Holds q.2 a ∧ q.1.Holds a) ↔ ∃ a, Holds p.2 a ∧ p.1.Holds a := by
  induction path with
  | fixed => rfl
  | step p _ _ ih => exact (ih (selectBlock_valid p.1 p.2 valid)).trans (selectBlock_exact p.1 p.2 valid)

theorem Descent.belowNext {p q : BlockPacket} {k : Nat} (path : Descent p k q) :
    q.1.length ≤ (selectBlock p.1 p.2).1.length := by
  cases path with
  | fixed _ stop => exact stop
  | step _ _ tail => exact Nat.le_trans (Nat.le_add_left _ _) tail.count

theorem settle_length (p : BlockPacket) : (settle p).1.length ≤ (selectBlock p.1 p.2).1.length := by
  obtain ⟨_,path⟩ := settle_descent p
  exact path.belowNext

theorem settle_valid (p : BlockPacket) (valid : Valid p.2) : Valid (settle p).2 := by
  obtain ⟨_,path⟩ := settle_descent p
  exact path.valid valid

theorem settle_exact (p : BlockPacket) (valid : Valid p.2) :
    (∃ a, Holds (settle p).2 a ∧ (settle p).1.Holds a) ↔ ∃ a, Holds p.2 a ∧ p.1.Holds a := by
  obtain ⟨_,path⟩ := settle_descent p
  exact path.exact valid

private def checkTables (G : Equations) (fs : Body) : Bool :=
  match Symbolic.trySolve G fs with
  | some b => b
  | none => acceptsRows G fs

private theorem checkTables_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    checkTables G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  unfold checkTables
  cases found : Symbolic.trySolve G fs with
  | some b => exact Symbolic.trySolve_exact G fs valid found
  | none => exact acceptsRows_exact G fs valid

def checkWithTarget (G : Equations) (fs : Body) : Bool :=
  let q := Target.close G fs
  match Target.probe G q with
  | some b => b
  | none => if Target.choices q < Target.choices fs then checkTables G q else acceptsRows G q

theorem checkWithTarget_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    checkWithTarget G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  let q := Target.close G fs
  obtain ⟨_,_,models,well⟩ := Target.close_properties G fs
  have post : (∃ a, Holds q a ∧ G.Holds a) ↔ ∃ a, Holds fs a ∧ G.Holds a :=
    exists_congr (fun a => and_comm.trans ((models a).trans and_comm))
  unfold checkWithTarget
  cases found : Target.probe G q with
  | some b =>
    change (match Target.probe G q with
      | some b => b | none => if Target.choices q < Target.choices fs then checkTables G q else acceptsRows G q) = true ↔ _
    rw [found]
    exact (Target.probe_exact G q found).trans ((exists_congr (fun _ => and_comm)).trans post)
  | none =>
    change (match Target.probe G q with
      | some b => b | none => if Target.choices q < Target.choices fs then checkTables G q else acceptsRows G q) = true ↔ _
    rw [found]
    change (if Target.choices q < Target.choices fs then checkTables G q else acceptsRows G q) = true ↔ _
    split
    · exact (checkTables_exact G q (well valid)).trans post
    · exact (acceptsRows_exact G q (well valid)).trans post

def checkBlock (G : Equations) (fs : Body) : Bool :=
  let p := settle (G,fs)
  match Symbolic.trySolve p.1 p.2 with
  | some b => b
  | none => checkWithTarget p.1 p.2

theorem checkBlock_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    checkBlock G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  let p := settle (G,fs)
  have well := settle_valid (G,fs) valid
  unfold checkBlock
  cases found : Symbolic.trySolve p.1 p.2 with
  | some b =>
    change (match Symbolic.trySolve p.1 p.2 with | some b => b | none => checkWithTarget p.1 p.2) = true ↔ _
    rw [found]
    exact (Symbolic.trySolve_exact _ _ well found).trans (settle_exact (G,fs) valid)
  | none =>
    change (match Symbolic.trySolve p.1 p.2 with | some b => b | none => checkWithTarget p.1 p.2) = true ↔ _
    rw [found]
    exact (checkWithTarget_exact _ _ well).trans (settle_exact (G,fs) valid)

def acceptsComponentRows (G : Equations) (fs : Body) : Bool :=
  let (H,product) := prepare G fs
  Blocks.solveWith checkBlock H product

theorem acceptsComponentRows_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    acceptsComponentRows G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  exact (Blocks.solveWith_exact _ checkBlock_exact _ _ (prepare_valid G fs valid)).trans
    (prepare_exact G fs valid)

/-- Length of the explicit table on the settled block before target pruning. -/
def tableSize (G : Equations) (fs : Body) : Nat :=
  let p := settle (G,fs)
  (table p.1 (p.2++[free p.1 p.2])).length

theorem tableSize_selected (G : Equations) (fs : Body) (valid : Valid fs) :
    tableSize G fs ≤ 2^(selectBlock G fs).1.length :=
  (acceptsRows_table_bound _ _ (settle_valid (G,fs) valid)).trans (Nat.pow_le_pow_right (by decide) (settle_length (G,fs)))

theorem tableSize_rows (G : Equations) (fs : Body) (valid : Valid fs) : tableSize G fs ≤ 2^(checkRows G fs).length :=
  (tableSize_selected G fs valid).trans (Nat.pow_le_pow_right (by decide) (selectBlock_length G fs))

theorem tableSize_rank (G : Equations) (fs : Body) (valid : Valid fs) :
    tableSize G fs ≤ 2^GuardBasis.augmentedRank G :=
  (tableSize_rows G fs valid).trans (Nat.pow_le_pow_right (by decide)
    ((checkRows_length G fs).trans (GuardBasis.compact_rank_bound G)))

def sumTableSizes (G : Equations) (fs : Body) : Nat :=
  let ready := prepare G fs
  ((Blocks.componentList ready.1 ready.2).map (fun S =>
    tableSize (Blocks.rowsAt ready.1 S) (Blocks.factorsAt ready.2 S))).sum

theorem sumTableSizes_bound (G : Equations) (fs : Body) (valid : Valid fs) :
    let ready := prepare G fs
    sumTableSizes G fs ≤ ((Blocks.componentList ready.1 ready.2).map
      (fun S => 2^GuardBasis.augmentedRank (Blocks.rowsAt ready.1 S))).sum := by
  let H := (prepare G fs).1
  let product := (prepare G fs).2
  have summed (ss : List (Finset Nat)) :
      (ss.map (fun S => tableSize (Blocks.rowsAt H S) (Blocks.factorsAt product S))).sum ≤
        (ss.map (fun S => 2^GuardBasis.augmentedRank (Blocks.rowsAt H S))).sum := by
    induction ss with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (tableSize_rank _ _ (Blocks.factorsAt_valid product S (prepare_valid G fs valid))) ih
  exact summed (Blocks.componentList H product)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.acceptsComponentRows_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.projectFree_scope
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.sumTableSizes_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.settle_descent
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.settle_exact
