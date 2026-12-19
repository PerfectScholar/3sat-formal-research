import ResidualBorrowedCoverGraph

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

def nextLinkedOrPrior (f : Rows) : Option Rows :=
  (BoundedElimination.next f).orElse fun _ => (nextLinked f).orElse fun _ => Blocks.nextBatchOrPrior f

def linkedStep (f : Rows) : Rows := (nextLinkedOrPrior f).getD f

def linkedClose (f : Rows) : Rows := linkedStep^[ (pivots f).length ] f

theorem next_linked_or_prior_none_exact (f : Rows) :
    nextLinkedOrPrior f = none ↔ Blocks.nextBatchOrPrior f = none ∧
      ∀ seed ∈ f.vars, offer (prepare f) seed = none := by
  rw [← next_linked_none_exact]
  cases h : BoundedElimination.next f <;> cases s : nextLinked f <;>
    simp [nextLinkedOrPrior,Blocks.nextBatchOrPrior,h,s]

private theorem pivot_count (f : Rows) : (pivots f).length = f.numVars := by
  unfold pivots CNF.numVars
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup f.vars)]
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by
    ext v
    simp
  rw [same]





theorem linked_step_invariants (f : Rows) :
    (linkedStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (linkedStep f).length ≤ f.length ∧
      (linkedStep f).vars ⊆ f.vars ∧ (linkedStep f = f ∨ narrow (linkedStep f) = true) := by
  cases prior : BoundedElimination.next f with
  | some g =>
    simpa [linkedStep,nextLinkedOrPrior,prior,Blocks.batchStep,Blocks.nextBatchOrPrior] using
      Blocks.batch_step_invariants f
  | none =>
    cases found : nextLinked f with
    | none =>
      simpa [linkedStep,nextLinkedOrPrior,prior,found,Blocks.batchStep] using
        Blocks.batch_step_invariants f
    | some g =>
      obtain ⟨vs,_,hit⟩ := next_linked_hit found
      obtain ⟨_,_,_,apart,thin,count,rfl⟩ := attempt_block_details hit
      simpa [linkedStep,nextLinkedOrPrior,prior,found] using
        (show (blockCandidate f vs ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (blockCandidate f vs).length ≤ f.length ∧
          (blockCandidate f vs).vars ⊆ f.vars ∧
            (blockCandidate f vs = f ∨ narrow (blockCandidate f vs) = true) from
          ⟨attempt_block_ThreeSAT hit,count,(block_candidate_support apart).1,Or.inr thin⟩)

theorem linked_step_descends {f g : Rows} (hit : nextLinkedOrPrior f = some g) :
    (linkedStep f).numVars < f.numVars := by
  cases prior : BoundedElimination.next f with
  | some h =>
    have old : Blocks.nextBatchOrPrior f = some h := by simp [Blocks.nextBatchOrPrior,prior]
    simpa [linkedStep,nextLinkedOrPrior,prior,Blocks.batchStep,Blocks.nextBatchOrPrior] using
      Blocks.batch_step_descends old
  | none =>
    cases found : nextLinked f with
    | none =>
      have old : Blocks.nextBatchOrPrior f = some g := by simpa [nextLinkedOrPrior,prior,found] using hit
      simpa [linkedStep,nextLinkedOrPrior,prior,found,Blocks.batchStep] using
        Blocks.batch_step_descends old
    | some h =>
      obtain ⟨vs,_,split⟩ := next_linked_hit found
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
      simpa only [linkedStep,nextLinkedOrPrior,prior,found,Option.orElse_none,Option.orElse_some,
        Option.getD_some,CNF.numVars] using Finset.card_lt_card strict

theorem iterate_invariants (k : Nat) (f : Rows) :
    (linkedStep^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (linkedStep^[k] f).length ≤ f.length ∧
      (linkedStep^[k] f).vars ⊆ f.vars ∧ (linkedStep^[k] f = f ∨ narrow (linkedStep^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hsat,hsize,hvars,hwidth⟩ := ih (linkedStep f)
    obtain ⟨one,size,vars,width⟩ := linked_step_invariants f
    refine ⟨hsat.trans one,hsize.trans size,fun _ h => vars (hvars h),?_⟩
    rcases hwidth with eq | yes
    · rw [eq]
      exact width
    · exact Or.inr yes

private theorem stable_iterate {f : Rows} (fixed : nextLinkedOrPrior f = none) (k : Nat) : linkedStep^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,linkedStep,fixed,Option.getD_none] using ih

private theorem fixed_with_fuel (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    nextLinkedOrPrior (linkedStep^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : nextLinkedOrPrior f with
    | none => exact hit
    | some g => have smaller := linked_step_descends hit; omega
  | succ k ih =>
    cases hit : nextLinkedOrPrior f with
    | none => rw [stable_iterate hit,hit]
    | some g =>
      have smaller := linked_step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)




theorem linked_close_fixed (f : Rows) : Blocks.nextBatchOrPrior (linkedClose f) = none ∧
    ∀ seed ∈ (linkedClose f).vars, offer (prepare (linkedClose f)) seed = none :=
  (next_linked_or_prior_none_exact _).mp (fixed_with_fuel _ _ (by rw [pivot_count]))

theorem linked_close_exact (f : Rows) : linkedClose f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (iterate_invariants _ _).1

def tryRaw (rankCap localCap : Nat) (f : Rows) : Option Bool :=
  let reduced := linkedClose f
  if binaryReady reduced then some (TwoSAT.solve reduced)
  else Reachable.tryCNF rankCap localCap reduced

theorem try_raw_exact {rankCap localCap : Nat} {f : Rows} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryRaw at result
  dsimp only at result
  split at result
  next supported =>
    have thin := (binary_ready_exact _).mp supported
    have width : ∀ r ∈ linkedClose f,r.length ≤ 3 := fun r h => (thin r h).trans (by decide)
    rw [← Option.some.inj result]
    exact (by
      rw [TwoSAT.solve_eq_true_iff]
      change (_ ∧ (linkedClose f).Satisfiable) ↔ (_ ∧ (linkedClose f).Satisfiable)
      rw [and_iff_right thin,and_iff_right width] : TwoSAT.solve (linkedClose f) = true ↔ linkedClose f ∈ ThreeSAT).trans
        (linked_close_exact f)
  next =>
    exact (Reachable.tryCNF_exact result).trans (linked_close_exact f)

theorem try_raw_decides_if_binary {f : Rows} {rankCap localCap : Nat}
    (support : ∀ r ∈ linkedClose f,r.length ≤ 2) :
    tryRaw rankCap localCap f = some (TwoSAT.solve (linkedClose f)) := by
  have good := (binary_ready_exact _).mpr support
  simp [tryRaw,good]





#print axioms next_linked_or_prior_none_exact
#print axioms linked_step_invariants
#print axioms linked_step_descends
#print axioms iterate_invariants
#print axioms linked_close_fixed
#print axioms linked_close_exact
#print axioms try_raw_exact
#print axioms try_raw_decides_if_binary

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph
