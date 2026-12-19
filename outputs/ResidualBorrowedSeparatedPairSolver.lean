import ResidualBorrowedSeparatedPair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

def nextSplit (f : Rows) : Option Rows :=
  (pairs f).findSome? fun p => attemptSplit f p.1 p.2

def nextExpanded (f : Rows) : Option Rows :=
  (BoundedElimination.next f).orElse fun _ => (nextSplit f).orElse fun _ => nextPair f

def expandedStep (f : Rows) : Rows := (nextExpanded f).getD f

def expandedClose (f : Rows) : Rows := expandedStep^[ (pivots f).length ] f

theorem next_split_none_exact (f : Rows) :
    nextSplit f = none ↔ ∀ x ∈ f.vars, ∀ y ∈ f.vars, attemptSplit f x y = none := by
  rw [nextSplit,List.findSome?_eq_none_iff]
  constructor
  · intro h x hx y hy
    have member : (x,y) ∈ pairs f :=
      List.mem_flatMap.mpr ⟨x,by simpa [pivots] using hx,List.mem_map.mpr ⟨y,by simpa [pivots] using hy,rfl⟩⟩
    exact h (x,y) member
  · intro h ⟨x,y⟩ hp
    obtain ⟨u,hu,hit⟩ := List.mem_flatMap.mp hp
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    cases eq
    exact h x (by simpa [pivots] using hu) y (by simpa [pivots] using hv)

theorem next_expanded_none_exact (f : Rows) : nextExpanded f = none ↔
    nextBlock f = none ∧ ∀ x ∈ f.vars, ∀ y ∈ f.vars, attemptSplit f x y = none := by
  rw [← next_split_none_exact]
  cases h : BoundedElimination.next f <;> cases s : nextSplit f <;>
    simp [nextExpanded,nextBlock,h,s]

private theorem pivot_count (f : Rows) : (pivots f).length = f.numVars := by
  unfold pivots CNF.numVars
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup f.vars)]
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by
    ext v
    simp
  rw [same]



private theorem next_split_hit {f g : Rows} (hit : nextSplit f = some g) :
    ∃ x y, attemptSplit f x y = some g := by
  obtain ⟨_,p,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨p.1,p.2,found⟩

theorem expanded_step_invariants (f : Rows) :
    (expandedStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (expandedStep f).length ≤ f.length ∧
      (expandedStep f).vars ⊆ f.vars ∧ (expandedStep f = f ∨ narrow (expandedStep f) = true) := by
  cases prior : BoundedElimination.next f with
  | some g => simpa [expandedStep,nextExpanded,prior,blockStep,nextBlock] using block_step_invariants f
  | none =>
    cases found : nextSplit f with
    | none => simpa [expandedStep,nextExpanded,prior,found,blockStep,nextBlock] using block_step_invariants f
    | some g =>
      obtain ⟨x,y,hit⟩ := next_split_hit found
      obtain ⟨_,_,_,_,apart,thin,count,rfl⟩ := attempt_split_details hit
      simpa [expandedStep,nextExpanded,prior,found] using
        (show (splitCandidate f x y ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (splitCandidate f x y).length ≤ f.length ∧
          (splitCandidate f x y).vars ⊆ f.vars ∧
            (splitCandidate f x y = f ∨ narrow (splitCandidate f x y) = true) from
          ⟨attempt_split_ThreeSAT hit,count,(split_candidate_support apart).1,Or.inr thin⟩)

theorem expanded_step_descends {f g : Rows} (hit : nextExpanded f = some g) :
    (expandedStep f).numVars < f.numVars := by
  cases prior : BoundedElimination.next f with
  | some h =>
    have old : nextBlock f = some h := by simp [nextBlock,prior]
    simpa [expandedStep,nextExpanded,prior,blockStep,nextBlock] using block_step_descends old
  | none =>
    cases found : nextSplit f with
    | none =>
      have old : nextBlock f = some g := by
        simpa [nextExpanded,nextBlock,prior,found] using hit
      simpa [expandedStep,nextExpanded,prior,found,blockStep,nextBlock] using block_step_descends old
    | some h =>
      obtain ⟨x,y,hs⟩ := next_split_hit found
      obtain ⟨_,_,source,_,apart,_,_,rfl⟩ := attempt_split_details hs
      obtain ⟨sub,absent,_⟩ := split_candidate_support apart
      have inclusion : (splitCandidate f x y).vars.toFinset ⊆ f.vars.toFinset := by
        intro v hv
        exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hv))
      have strict : (splitCandidate f x y).vars.toFinset ⊂ f.vars.toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inclusion,?_⟩
        intro same
        exact absent (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr source))
      simpa only [expandedStep,nextExpanded,prior,found,Option.orElse_none,Option.orElse_some,
        Option.getD_some,CNF.numVars] using Finset.card_lt_card strict

theorem iterate_invariants (k : Nat) (f : Rows) :
    (expandedStep^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (expandedStep^[k] f).length ≤ f.length ∧
      (expandedStep^[k] f).vars ⊆ f.vars ∧ (expandedStep^[k] f = f ∨ narrow (expandedStep^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hsat,hsize,hvars,hwidth⟩ := ih (expandedStep f)
    obtain ⟨one,size,vars,width⟩ := expanded_step_invariants f
    refine ⟨hsat.trans one,hsize.trans size,fun _ h => vars (hvars h),?_⟩
    rcases hwidth with eq | yes
    · rw [eq]
      exact width
    · exact Or.inr yes

private theorem stable_iterate {f : Rows} (fixed : nextExpanded f = none) (k : Nat) : expandedStep^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,expandedStep,fixed,Option.getD_none] using ih

private theorem fixed_with_fuel (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    nextExpanded (expandedStep^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : nextExpanded f with
    | none => exact hit
    | some g => have smaller := expanded_step_descends hit; omega
  | succ k ih =>
    cases hit : nextExpanded f with
    | none => rw [stable_iterate hit,hit]
    | some g =>
      have smaller := expanded_step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)



theorem expanded_close_fixed (f : Rows) : nextBlock (expandedClose f) = none ∧
    ∀ x ∈ (expandedClose f).vars, ∀ y ∈ (expandedClose f).vars, attemptSplit (expandedClose f) x y = none :=
  (next_expanded_none_exact _).mp (fixed_with_fuel _ _ (by rw [pivot_count]))

theorem expanded_close_exact (f : Rows) : expandedClose f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (iterate_invariants _ _).1

def tryRaw (rankCap localCap : Nat) (f : Rows) : Option Bool :=
  let reduced := expandedClose f
  if binaryReady reduced then some (TwoSAT.solve reduced)
  else Reachable.tryCNF rankCap localCap reduced

theorem try_raw_exact {rankCap localCap : Nat} {f : Rows} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryRaw at result
  dsimp only at result
  split at result
  next supported =>
    have thin := (binary_ready_exact _).mp supported
    have width : ∀ r ∈ expandedClose f,r.length ≤ 3 := fun r h => (thin r h).trans (by decide)
    rw [← Option.some.inj result]
    exact (by
      rw [TwoSAT.solve_eq_true_iff]
      change (_ ∧ (expandedClose f).Satisfiable) ↔ (_ ∧ (expandedClose f).Satisfiable)
      rw [and_iff_right thin,and_iff_right width] : TwoSAT.solve (expandedClose f) = true ↔ expandedClose f ∈ ThreeSAT).trans
        (expanded_close_exact f)
  next =>
    exact (Reachable.tryCNF_exact result).trans (expanded_close_exact f)

theorem try_raw_decides_if_binary {f : Rows} {rankCap localCap : Nat}
    (support : ∀ r ∈ expandedClose f,r.length ≤ 2) :
    tryRaw rankCap localCap f = some (TwoSAT.solve (expandedClose f)) := by
  have good := (binary_ready_exact _).mpr support
  simp [tryRaw,good]



theorem budget_control_decided : tryRaw 0 0 budgetControl = some true := by decide +kernel

#print axioms next_split_none_exact
#print axioms next_expanded_none_exact
#print axioms expanded_step_invariants
#print axioms expanded_step_descends
#print axioms iterate_invariants
#print axioms expanded_close_fixed
#print axioms expanded_close_exact
#print axioms try_raw_exact
#print axioms try_raw_decides_if_binary
#print axioms budget_control_decided

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated
