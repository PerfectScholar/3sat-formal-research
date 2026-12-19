import ResidualBorrowedIndependentBlock

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

/-- Read names in numerical order starting at the given cut, wrapping once. -/
def precedes (cut x y : Nat) : Bool :=
  if decide (cut ≤ x) == decide (cut ≤ y) then decide (x ≤ y) else decide (cut ≤ x)

def localMinimum (f : Rows) (cut x : Nat) : Bool :=
  f.all fun r => !mentions x r || r.all (fun l => precedes cut x l.1)

def chooseBlock (f : Rows) (cut : Nat) : List Nat :=
  (pivots f).filter (localMinimum f cut)

theorem precedence_antisymm {cut x y : Nat} (ahead : precedes cut x y = true)
    (behind : precedes cut y x = true) : x = y := by
  by_cases hx : cut ≤ x <;> by_cases hy : cut ≤ y <;> simp [precedes,hx,hy] at ahead behind <;> omega

theorem choose_block_disjoint (f : Rows) (cut : Nat) :
    disjointRows f (chooseBlock f cut) = true := by
  let pool := chooseBlock f cut
  apply (disjoint_rows_exact ..).mpr
  intro r hr
  have unique {x y : Nat} (hx : x ∈ hits pool r) (hy : y ∈ hits pool r) : x = y := by
    obtain ⟨xIn,xSeen⟩ := (List.mem_filter.mp hx : x ∈ pool ∧ mentions x r = true)
    obtain ⟨yIn,ySeen⟩ := (List.mem_filter.mp hy : y ∈ pool ∧ mentions y r = true)
    have left := List.all_eq_true.mp (List.mem_filter.mp xIn).2 r hr
    have right := List.all_eq_true.mp (List.mem_filter.mp yIn).2 r hr
    obtain ⟨xb,xLit⟩ := (mentions_exact ..).mp xSeen
    obtain ⟨yb,yLit⟩ := (mentions_exact ..).mp ySeen
    have left' : r.all (fun l => precedes cut x l.1) = true := by simpa [xSeen] using left
    have right' : r.all (fun l => precedes cut y l.1) = true := by simpa [ySeen] using right
    exact precedence_antisymm (List.all_eq_true.mp left' (y,yb) yLit)
      (List.all_eq_true.mp right' (x,xb) xLit)
  have noRepeat : (hits pool r).Nodup :=
    (List.nodup_dedup f.vars).filter _ |>.filter _
  change (hits pool r).length ≤ 1
  cases e : hits pool r with
  | nil => simp
  | cons x tail =>
    cases tail with
    | nil => simp
    | cons y rest =>
      have hxy : x = y := unique (by simp [e]) (by simp [e])
      rw [e] at noRepeat
      exact False.elim ((List.nodup_cons.mp noRepeat).1 (by simp [hxy]))

def attemptCut (f : Rows) (cut : Nat) : Option Rows :=
  let vs := chooseBlock f cut
  if 3 ≤ vs.length then attemptBlock f vs else none

def nextBatch (f : Rows) : Option Rows := (pivots f).findSome? (attemptCut f)

def nextBatchOrPrior (f : Rows) : Option Rows :=
  (BoundedElimination.next f).orElse fun _ => (nextBatch f).orElse fun _ => Separated.nextExpanded f

def batchStep (f : Rows) : Rows := (nextBatchOrPrior f).getD f

def batchClose (f : Rows) : Rows := batchStep^[ (pivots f).length ] f

theorem next_batch_none_exact (f : Rows) :
    nextBatch f = none ↔ ∀ cut ∈ f.vars, attemptCut f cut = none := by
  rw [nextBatch,List.findSome?_eq_none_iff]
  simp [pivots]

theorem next_batch_or_prior_none_exact (f : Rows) :
    nextBatchOrPrior f = none ↔ Separated.nextExpanded f = none ∧
      ∀ cut ∈ f.vars, attemptCut f cut = none := by
  rw [← next_batch_none_exact]
  cases h : BoundedElimination.next f <;> cases s : nextBatch f <;>
    simp [nextBatchOrPrior,Separated.nextExpanded,h,s]

private theorem pivot_count (f : Rows) : (pivots f).length = f.numVars := by
  unfold pivots CNF.numVars
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup f.vars)]
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by
    ext v
    simp
  rw [same]




private theorem next_batch_hit {f g : Rows} (hit : nextBatch f = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  obtain ⟨_,p,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  unfold attemptCut at found
  dsimp only at found
  split at found
  next enough => exact ⟨_,enough,found⟩
  next => contradiction

theorem batch_step_invariants (f : Rows) :
    (batchStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (batchStep f).length ≤ f.length ∧
      (batchStep f).vars ⊆ f.vars ∧ (batchStep f = f ∨ narrow (batchStep f) = true) := by
  cases prior : BoundedElimination.next f with
  | some g =>
    simpa [batchStep,nextBatchOrPrior,prior,Separated.expandedStep,Separated.nextExpanded] using
      Separated.expanded_step_invariants f
  | none =>
    cases found : nextBatch f with
    | none =>
      simpa [batchStep,nextBatchOrPrior,prior,found,Separated.expandedStep] using
        Separated.expanded_step_invariants f
    | some g =>
      obtain ⟨vs,_,hit⟩ := next_batch_hit found
      obtain ⟨_,_,_,apart,thin,count,rfl⟩ := attempt_block_details hit
      simpa [batchStep,nextBatchOrPrior,prior,found] using
        (show (blockCandidate f vs ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (blockCandidate f vs).length ≤ f.length ∧
          (blockCandidate f vs).vars ⊆ f.vars ∧
            (blockCandidate f vs = f ∨ narrow (blockCandidate f vs) = true) from
          ⟨attempt_block_ThreeSAT hit,count,(block_candidate_support apart).1,Or.inr thin⟩)

theorem batch_step_descends {f g : Rows} (hit : nextBatchOrPrior f = some g) :
    (batchStep f).numVars < f.numVars := by
  cases prior : BoundedElimination.next f with
  | some h =>
    have old : Separated.nextExpanded f = some h := by simp [Separated.nextExpanded,prior]
    simpa [batchStep,nextBatchOrPrior,prior,Separated.expandedStep,Separated.nextExpanded] using
      Separated.expanded_step_descends old
  | none =>
    cases found : nextBatch f with
    | none =>
      have old : Separated.nextExpanded f = some g := by simpa [nextBatchOrPrior,prior,found] using hit
      simpa [batchStep,nextBatchOrPrior,prior,found,Separated.expandedStep] using
        Separated.expanded_step_descends old
    | some h =>
      obtain ⟨vs,_,split⟩ := next_batch_hit found
      obtain ⟨_,nonempty,source,apart,_,_,rfl⟩ := attempt_block_details split
      obtain ⟨x,member⟩ := List.exists_mem_of_ne_nil vs nonempty
      obtain ⟨sub,removed⟩ := block_candidate_support apart
      have inclusion : (blockCandidate f vs).vars.toFinset ⊆ f.vars.toFinset := by
        intro v hv
        exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hv))
      have strict : (blockCandidate f vs).vars.toFinset ⊂ f.vars.toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inclusion,?_⟩
        intro same
        exact removed x member (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr (source member)))
      simpa only [batchStep,nextBatchOrPrior,prior,found,Option.orElse_none,Option.orElse_some,
        Option.getD_some,CNF.numVars] using Finset.card_lt_card strict

theorem iterate_invariants (k : Nat) (f : Rows) :
    (batchStep^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (batchStep^[k] f).length ≤ f.length ∧
      (batchStep^[k] f).vars ⊆ f.vars ∧ (batchStep^[k] f = f ∨ narrow (batchStep^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hsat,hsize,hvars,hwidth⟩ := ih (batchStep f)
    obtain ⟨one,size,vars,width⟩ := batch_step_invariants f
    refine ⟨hsat.trans one,hsize.trans size,fun _ h => vars (hvars h),?_⟩
    rcases hwidth with eq | yes
    · rw [eq]
      exact width
    · exact Or.inr yes

private theorem stable_iterate {f : Rows} (fixed : nextBatchOrPrior f = none) (k : Nat) : batchStep^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,batchStep,fixed,Option.getD_none] using ih

private theorem fixed_with_fuel (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    nextBatchOrPrior (batchStep^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : nextBatchOrPrior f with
    | none => exact hit
    | some g => have smaller := batch_step_descends hit; omega
  | succ k ih =>
    cases hit : nextBatchOrPrior f with
    | none => rw [stable_iterate hit,hit]
    | some g =>
      have smaller := batch_step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)




theorem batch_close_fixed (f : Rows) : Separated.nextExpanded (batchClose f) = none ∧
    ∀ cut ∈ (batchClose f).vars, attemptCut (batchClose f) cut = none :=
  (next_batch_or_prior_none_exact _).mp (fixed_with_fuel _ _ (by rw [pivot_count]))

theorem batch_close_exact (f : Rows) : batchClose f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (iterate_invariants _ _).1

def tryRaw (rankCap localCap : Nat) (f : Rows) : Option Bool :=
  let reduced := batchClose f
  if binaryReady reduced then some (TwoSAT.solve reduced)
  else Reachable.tryCNF rankCap localCap reduced

theorem try_raw_exact {rankCap localCap : Nat} {f : Rows} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryRaw at result
  dsimp only at result
  split at result
  next supported =>
    have thin := (binary_ready_exact _).mp supported
    have width : ∀ r ∈ batchClose f,r.length ≤ 3 := fun r h => (thin r h).trans (by decide)
    rw [← Option.some.inj result]
    exact (by
      rw [TwoSAT.solve_eq_true_iff]
      change (_ ∧ (batchClose f).Satisfiable) ↔ (_ ∧ (batchClose f).Satisfiable)
      rw [and_iff_right thin,and_iff_right width] : TwoSAT.solve (batchClose f) = true ↔ batchClose f ∈ ThreeSAT).trans
        (batch_close_exact f)
  next =>
    exact (Reachable.tryCNF_exact result).trans (batch_close_exact f)

theorem try_raw_decides_if_binary {f : Rows} {rankCap localCap : Nat}
    (support : ∀ r ∈ batchClose f,r.length ≤ 2) :
    tryRaw rankCap localCap f = some (TwoSAT.solve (batchClose f)) := by
  have good := (binary_ready_exact _).mpr support
  simp [tryRaw,good]




private def cycleRows (x cur next extra : Nat) : Rows :=
  [[(x,true),(next,true),(extra,true)],[(x,true),(cur,true)],[(x,false),(16,true),(17,true)]]

def cycleControl : Rows :=
  cycleRows 1 10 11 14 ++ cycleRows 2 11 12 15 ++ cycleRows 3 12 10 13

theorem cycle_single_and_pair_stall :
    (∀ x ∈ [1,2,3], narrow (candidate cycleControl x) = false) ∧
      (∀ x ∈ [1,2,3],∀ y ∈ [1,2,3], x ≠ y →
        narrow (pairCandidate cycleControl x y) = false ∧ narrow (splitCandidate cycleControl x y) = false) := by
  decide +kernel

theorem cycle_cut_closes :
    (chooseBlock cycleControl 1).toFinset = {1,2,3} ∧
    (attemptCut cycleControl 1).map List.length = some 3 ∧
    (nextBatch cycleControl).isSome = true := by decide +kernel

theorem cycle_raw_exact : tryRaw 0 0 cycleControl = some true := by decide +kernel

def interleavedCycle : Rows :=
  cycleRows 2 1 3 14 ++ cycleRows 4 3 5 15 ++ cycleRows 6 5 1 13

/-- A supported block may lie outside every priority cut offered by the raw scan. -/
theorem cut_selector_misses_admissible_block :
    (attemptBlock interleavedCycle [2,4,6]).map List.length = some 3 ∧
      ∀ cut ∈ pivots interleavedCycle,
        ((chooseBlock interleavedCycle cut).filter ([2,4,6].contains ·)).length ≤ 1 :=
  by decide +kernel

#print axioms cut_selector_misses_admissible_block
#print axioms precedence_antisymm
#print axioms choose_block_disjoint
#print axioms next_batch_none_exact
#print axioms next_batch_or_prior_none_exact
#print axioms batch_step_invariants
#print axioms batch_step_descends
#print axioms iterate_invariants
#print axioms batch_close_fixed
#print axioms batch_close_exact
#print axioms try_raw_exact
#print axioms try_raw_decides_if_binary
#print axioms cycle_single_and_pair_stall
#print axioms cycle_cut_closes
#print axioms cycle_raw_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks
