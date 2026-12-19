import ResidualBorrowedSeparatedPairSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def hits (vs : List Nat) (r : Clause') : List Nat := vs.filter fun v => mentions v r

def disjointRows (f : Rows) (vs : List Nat) : Bool :=
  f.all fun r => decide ((hits vs r).length ≤ 1)

def outside (f : Rows) (vs : List Nat) : Rows :=
  f.filter fun r => (hits vs r).isEmpty

def localProjection (f : Rows) (v : Nat) : Rows := candidate (affected f v) v

def joinedRows (f : Rows) (vs : List Nat) : Rows :=
  outside f vs ++ vs.flatMap (localProjection f)

def blockCandidate (f : Rows) (vs : List Nat) : Rows := tidy (joinedRows f vs)

def eligibleBlock (f : Rows) (vs : List Nat) : Bool :=
  narrow f && !vs.isEmpty && vs.all (f.vars.contains ·) && disjointRows f vs

def attemptBlock (f : Rows) (vs : List Nat) : Option Rows :=
  if eligibleBlock f vs then
    let g := blockCandidate f vs
    if narrow g && decide (g.length ≤ f.length) then some g else none
  else none

theorem disjoint_rows_exact (f : Rows) (vs : List Nat) :
    disjointRows f vs = true ↔ ∀ r ∈ f, (hits vs r).length ≤ 1 := by
  simp [disjointRows,List.all_eq_true]

private theorem hit_mem {vs : List Nat} {r : Clause'} {v : Nat} :
    v ∈ hits vs r ↔ v ∈ vs ∧ mentions v r = true :=
  List.mem_filter

private theorem only_hit {f : Rows} {vs : List Nat} (apart : disjointRows f vs = true)
    {r : Clause'} (hr : r ∈ f) {x y : Nat} (hx : x ∈ hits vs r) (hy : y ∈ hits vs r) : x = y := by
  have len := (disjoint_rows_exact ..).mp apart r hr
  obtain ⟨u,one⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm len (List.length_pos_of_mem hx))
  rw [one] at hx hy
  exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm

private theorem outside_no_pivot {f : Rows} {vs : List Nat} {v : Nat} (hv : v ∈ vs) :
    v ∉ (outside f vs).vars := by
  intro hit
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp hit
  have none : (hits vs r).isEmpty = true := (List.mem_filter.mp hr).2
  have yes := hit_mem.mpr ⟨hv,(mentions_exact ..).mpr ⟨b,seen⟩⟩
  cases e : hits vs r <;> simp_all

private theorem affected_has_one {f : Rows} {vs : List Nat} (apart : disjointRows f vs = true)
    {v w : Nat} (hv : v ∈ vs) (hw : w ∈ vs) (inside : w ∈ (affected f v).vars) : w = v := by
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp inside
  obtain ⟨original,trigger⟩ := List.mem_filter.mp hr
  exact only_hit apart original (hit_mem.mpr ⟨hw,(mentions_exact ..).mpr ⟨b,seen⟩⟩)
    (hit_mem.mpr ⟨hv,trigger⟩)

private theorem partition (f : Rows) (vs : List Nat) (a : Nat → Bool) :
    f.eval a = true ↔ (outside f vs).eval a = true ∧ ∀ v ∈ vs, (affected f v).eval a = true := by
  constructor
  · intro model
    have holds := (CNF.eval_eq_true_iff ..).mp model
    exact ⟨(CNF.eval_eq_true_iff ..).mpr fun r hr => holds r (List.mem_filter.mp hr).1,
      fun v _ => (CNF.eval_eq_true_iff ..).mpr fun r hr => holds r (List.mem_filter.mp hr).1⟩
  · rintro ⟨base,slices⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases e : hits vs r with
    | nil =>
      exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,by simp [e]⟩)
    | cons v tail =>
      have inside : v ∈ hits vs r := by simp [e]
      obtain ⟨chosen,mentions⟩ := hit_mem.mp inside
      exact (CNF.eval_eq_true_iff ..).mp (slices v chosen) r (List.mem_filter.mpr ⟨hr,mentions⟩)

private theorem block_model_readout (f : Rows) (vs : List Nat) (a : Nat → Bool) :
    (blockCandidate f vs).eval a = true ↔
      (outside f vs).eval a = true ∧ ∀ v ∈ vs, ∃ b : Bool, (affected f v).eval (Function.update a v b) = true := by
  rw [blockCandidate,tidy_eval,joinedRows,CNF.eval_append,Bool.and_eq_true_iff]
  apply and_congr_right'
  constructor
  · intro yes v hv
    apply (candidate_exact ..).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (List.mem_flatMap.mpr ⟨v,hv,hr⟩)
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨v,hv,used⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp ((candidate_exact ..).mpr (yes v hv)) r used

/-- Independent local extensions agree on every variable outside the block. -/
theorem block_candidate_exact {f : Rows} {vs : List Nat} (apart : disjointRows f vs = true)
    (a : Nat → Bool) : (blockCandidate f vs).eval a = true ↔
      ∃ w : Nat → Bool, f.eval w = true ∧ ∀ v, v ∉ vs → w v = a v := by
  rw [block_model_readout]
  have common {w : Nat → Bool} (agree : ∀ v, v ∉ vs → w v = a v) :
      (outside f vs).eval w = (outside f vs).eval a := by
    apply CNF.eval_congr
    exact fun v hv => agree v (fun inside => outside_no_pivot inside hv)
  have localAgreement {w : Nat → Bool} (agree : ∀ v, v ∉ vs → w v = a v)
      {v : Nat} (hv : v ∈ vs) : (affected f v).eval w = (affected f v).eval (Function.update a v (w v)) := by
    apply CNF.eval_congr
    intro p used
    by_cases eq : p = v
    · simp [eq]
    · rw [Function.update_of_ne eq]
      exact agree p (fun hp => eq (affected_has_one apart hv hp used))
  constructor
  · rintro ⟨base,options⟩
    let w : Nat → Bool := fun v => if hv : v ∈ vs then Classical.choose (options v hv) else a v
    have agree (v : Nat) (hv : v ∉ vs) : w v = a v := by simp [w,hv]
    refine ⟨w,(partition f vs w).mpr ⟨(common agree).trans base,?_⟩,agree⟩
    intro v hv
    rw [localAgreement agree hv]
    simpa only [w,dite_eq_left hv] using Classical.choose_spec (options v hv)
  · rintro ⟨w,model,agree⟩
    obtain ⟨base,parts⟩ := (partition f vs w).mp model
    exact ⟨(common agree).symm.trans base,
      fun v hv => ⟨w v,(localAgreement agree hv).symm.trans (parts v hv)⟩⟩

theorem block_candidate_support {f : Rows} {vs : List Nat} (apart : disjointRows f vs = true) :
    (blockCandidate f vs).vars ⊆ f.vars ∧ ∀ v ∈ vs, v ∉ (blockCandidate f vs).vars := by
  have source {v : Nat} (used : v ∈ (blockCandidate f vs).vars) :
      v ∈ (outside f vs).vars ∨ ∃ x ∈ vs,v ∈ (localProjection f x).vars := by
    obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp used
    obtain ⟨s,hs,literal⟩ := tidy_literal hr seen
    rcases List.mem_append.mp hs with same | changed
    · exact Or.inl (CNF.mem_vars.mpr ⟨s,same,b,literal⟩)
    · obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp changed
      exact Or.inr ⟨x,hx,CNF.mem_vars.mpr ⟨s,inside,b,literal⟩⟩
  constructor
  · intro v hv
    rcases source hv with hr | ⟨x,_,inX⟩
    · exact from_filtered hr
    · exact from_filtered ((candidate_support (affected f x) x).1 inX)
  · intro v hv seen
    rcases source seen with inside | ⟨x,hx,inX⟩
    · exact outside_no_pivot hv inside
    · obtain ⟨sub,absent⟩ := candidate_support (affected f x) x
      have same := affected_has_one apart hx hv (sub inX)
      exact absent (same ▸ inX)

private def sliceCount (f : Rows) (vs : List Nat) : Nat :=
  (vs.map fun v => (affected f v).length).sum

private theorem sliceCount_cons (r : Clause') (f : Rows) (vs : List Nat) :
    sliceCount (r :: f) vs = (hits vs r).length + sliceCount f vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [sliceCount,List.map_cons,List.sum_cons] at ih ⊢
    cases test : mentions v r <;> simp [affected,hits,test] at ih ⊢ <;> omega

private theorem sliceCount_le {f : Rows} {vs : List Nat} (apart : disjointRows f vs = true) :
    sliceCount f vs ≤ f.length := by
  induction f with
  | nil =>
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [sliceCount,affected]
  | cons r f ih =>
    have cap := (disjoint_rows_exact ..).mp apart r List.mem_cons_self
    have tail : disjointRows f vs = true := (disjoint_rows_exact ..).mpr fun c hc =>
      (disjoint_rows_exact ..).mp apart c (List.mem_cons_of_mem _ hc)
    rw [sliceCount_cons,List.length_cons]
    exact (Nat.add_le_add cap (ih tail)).trans_eq (Nat.add_comm ..)

private theorem squares_le (counts : List Nat) :
    (counts.map fun k => k*k).sum ≤ counts.sum * counts.sum := by
  induction counts with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    nlinarith [Nat.zero_le (a * xs.sum)]

theorem block_join_budget {f : Rows} {vs : List Nat} (apart : disjointRows f vs = true) :
    (joinedRows f vs).length ≤ f.length + f.length * f.length := by
  have count (vs : List Nat) : (vs.flatMap (localProjection f)).length ≤
      (vs.map fun v => (affected f v).length * (affected f v).length).sum := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simpa only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,localProjection] using
        Nat.add_le_add (local_projection_size f v) ih
  have sums := squares_le (vs.map fun v => (affected f v).length)
  simp only [List.map_map,Function.comp_def] at sums
  have limit := sliceCount_le apart
  have left : (outside f vs).length ≤ f.length := List.length_filter_le ..
  have right := (count vs).trans (sums.trans (Nat.mul_le_mul limit limit))
  simpa only [joinedRows,List.length_append] using Nat.add_le_add left right

theorem attempt_block_details {f g : Rows} {vs : List Nat} (hit : attemptBlock f vs = some g) :
    narrow f = true ∧ vs ≠ [] ∧ vs ⊆ f.vars ∧ disjointRows f vs = true ∧
      narrow g = true ∧ g.length ≤ f.length ∧ g = blockCandidate f vs := by
  unfold attemptBlock at hit
  split at hit
  next early =>
    dsimp only at hit
    split at hit
    next finished =>
      have shape := (Option.some.inj hit).symm
      subst g
      simp only [eligibleBlock,Bool.and_eq_true_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff,
        List.all_eq_true,List.contains_iff_mem] at early
      obtain ⟨⟨⟨thin,ne⟩,subset⟩,apart⟩ := early
      exact ⟨thin,ne,subset,apart,(Bool.and_eq_true_iff.mp finished).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp finished).2,rfl⟩
    next => contradiction
  next => contradiction

theorem attempt_block_ThreeSAT {f g : Rows} {vs : List Nat} (hit : attemptBlock f vs = some g) :
    g ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  obtain ⟨before,_,_,apart,after,_,rfl⟩ := attempt_block_details hit
  change (∀ r ∈ blockCandidate f vs,r.length ≤ 3) ∧ (blockCandidate f vs).Satisfiable ↔
      (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  rw [and_iff_right ((narrow_exact _).mp after),and_iff_right ((narrow_exact _).mp before)]
  constructor
  · rintro ⟨a,sat⟩
    obtain ⟨w,model,_⟩ := (block_candidate_exact apart a).mp sat
    exact ⟨w,model⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(block_candidate_exact apart a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

#print axioms disjoint_rows_exact
#print axioms block_candidate_exact
#print axioms block_candidate_support
#print axioms block_join_budget
#print axioms attempt_block_details
#print axioms attempt_block_ThreeSAT

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks
