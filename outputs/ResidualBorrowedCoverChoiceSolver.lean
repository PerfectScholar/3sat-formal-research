import ResidualBorrowedCoverChoice

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1950000

def query (f : Rows) (es : Catalog) (seed : Nat) : Rows := pin (board f es) seed

def offerFrom (f : Rows) (es : Catalog) (seed : Nat) : Option Rows :=
  let q := query f es seed
  (recover q (pivots q)).bind fun vs => attemptCached f (chosen es vs.contains)

def offerChoice (p : Context) (seed : Nat) : Option Rows :=
  offerFrom p.1 (selected p seed) seed

def scanChoices (p : Context) : Option Rows := (p.2.1.map Prod.fst).findSome? (offerChoice p)

def nextChoice (f : Rows) : Option Rows := scanChoices (prepare f)

def nextChoiceOrPrior (f : Rows) : Option Rows :=
  (BoundedElimination.next f).orElse fun _ => (nextChoice f).orElse fun _ => CoverGraph.nextLinkedOrPrior f

def choiceStep (f : Rows) : Rows := (nextChoiceOrPrior f).getD f

def choiceClose (f : Rows) : Rows := choiceStep^[ (pivots f).length ] f

theorem recovered_query_model {f : Rows} {es : Catalog} {seed : Nat} {vs : List Nat}
    (hit : recover (query f es seed) (pivots (query f es seed)) = some vs) :
    (query f es seed).eval vs.contains = true :=
  recover_sound (fun _ h => by simpa [pivots] using h) hit

theorem chosen_offer_uses_block {f g : Rows} {seed : Nat} (hit : offerChoice (prepare f) seed = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  let es := selected (prepare f) seed
  let q := query f es seed
  change (recover q (pivots q)).bind (fun vs => attemptCached f (chosen es vs.contains)) = some g at hit
  cases data : recover q (pivots q) with
  | none => simp [data] at hit
  | some vs =>
    have selected_sound : es ⊆ catalog f := by
      intro e h
      unfold es selected prepare at h
      exact (List.mem_filter.mp h).1
    have sound : chosen es vs.contains ⊆ catalog f :=
      fun _ h => selected_sound (List.mem_filter.mp h).1
    have tried : attemptCached f (chosen es vs.contains) = some g := by simpa [data] using hit
    rw [cached_attempt_exact sound] at tried
    split at tried
    next enough => exact ⟨_,by simpa only [List.length_map] using enough,tried⟩
    next => contradiction

theorem next_choice_hit {f g : Rows} (hit : nextChoice f = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  obtain ⟨_,seed,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact chosen_offer_uses_block found

theorem next_choice_none_exact (f : Rows) :
    nextChoice f = none ↔ ∀ seed ∈ f.vars, offerChoice (prepare f) seed = none := by
  simp [nextChoice,scanChoices,prepare,catalog,pivots,List.findSome?_eq_none_iff]

theorem next_choice_or_prior_none_exact (f : Rows) :
    nextChoiceOrPrior f = none ↔ CoverGraph.nextLinkedOrPrior f = none ∧
      ∀ seed ∈ f.vars, offerChoice (prepare f) seed = none := by
  rw [← next_choice_none_exact]
  cases h : BoundedElimination.next f <;> cases s : nextChoice f <;>
    simp [nextChoiceOrPrior,CoverGraph.nextLinkedOrPrior,h,s]

private theorem pivot_count (f : Rows) : (pivots f).length = f.numVars := by
  unfold pivots CNF.numVars
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup f.vars)]
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by
    ext v
    simp
  rw [same]






theorem choice_step_invariants (f : Rows) :
    (choiceStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (choiceStep f).length ≤ f.length ∧
      (choiceStep f).vars ⊆ f.vars ∧ (choiceStep f = f ∨ narrow (choiceStep f) = true) := by
  cases prior : BoundedElimination.next f with
  | some g =>
    simpa [choiceStep,nextChoiceOrPrior,prior,CoverGraph.linkedStep,CoverGraph.nextLinkedOrPrior] using
      CoverGraph.linked_step_invariants f
  | none =>
    cases found : nextChoice f with
    | none =>
      simpa [choiceStep,nextChoiceOrPrior,prior,found,CoverGraph.linkedStep] using
        CoverGraph.linked_step_invariants f
    | some g =>
      obtain ⟨vs,_,hit⟩ := next_choice_hit found
      obtain ⟨_,_,_,apart,thin,count,rfl⟩ := attempt_block_details hit
      simpa [choiceStep,nextChoiceOrPrior,prior,found] using
        (show (blockCandidate f vs ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (blockCandidate f vs).length ≤ f.length ∧
          (blockCandidate f vs).vars ⊆ f.vars ∧
            (blockCandidate f vs = f ∨ narrow (blockCandidate f vs) = true) from
          ⟨attempt_block_ThreeSAT hit,count,(block_candidate_support apart).1,Or.inr thin⟩)

theorem choice_step_descends {f g : Rows} (hit : nextChoiceOrPrior f = some g) :
    (choiceStep f).numVars < f.numVars := by
  cases prior : BoundedElimination.next f with
  | some h =>
    have old : CoverGraph.nextLinkedOrPrior f = some h := by simp [CoverGraph.nextLinkedOrPrior,prior]
    simpa [choiceStep,nextChoiceOrPrior,prior,CoverGraph.linkedStep,CoverGraph.nextLinkedOrPrior] using
      CoverGraph.linked_step_descends old
  | none =>
    cases found : nextChoice f with
    | none =>
      have old : CoverGraph.nextLinkedOrPrior f = some g := by simpa [nextChoiceOrPrior,prior,found] using hit
      simpa [choiceStep,nextChoiceOrPrior,prior,found,CoverGraph.linkedStep] using
        CoverGraph.linked_step_descends old
    | some h =>
      obtain ⟨vs,_,split⟩ := next_choice_hit found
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
      simpa only [choiceStep,nextChoiceOrPrior,prior,found,Option.orElse_none,Option.orElse_some,
        Option.getD_some,CNF.numVars] using Finset.card_lt_card strict

theorem iterate_invariants (k : Nat) (f : Rows) :
    (choiceStep^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (choiceStep^[k] f).length ≤ f.length ∧
      (choiceStep^[k] f).vars ⊆ f.vars ∧ (choiceStep^[k] f = f ∨ narrow (choiceStep^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hsat,hsize,hvars,hwidth⟩ := ih (choiceStep f)
    obtain ⟨one,size,vars,width⟩ := choice_step_invariants f
    refine ⟨hsat.trans one,hsize.trans size,fun _ h => vars (hvars h),?_⟩
    rcases hwidth with eq | yes
    · rw [eq]
      exact width
    · exact Or.inr yes

private theorem stable_iterate {f : Rows} (fixed : nextChoiceOrPrior f = none) (k : Nat) : choiceStep^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,choiceStep,fixed,Option.getD_none] using ih

private theorem fixed_with_fuel (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    nextChoiceOrPrior (choiceStep^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : nextChoiceOrPrior f with
    | none => exact hit
    | some g => have smaller := choice_step_descends hit; omega
  | succ k ih =>
    cases hit : nextChoiceOrPrior f with
    | none => rw [stable_iterate hit,hit]
    | some g =>
      have smaller := choice_step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)




theorem choice_close_fixed (f : Rows) : CoverGraph.nextLinkedOrPrior (choiceClose f) = none ∧
    ∀ seed ∈ (choiceClose f).vars, offerChoice (prepare (choiceClose f)) seed = none :=
  (next_choice_or_prior_none_exact _).mp (fixed_with_fuel _ _ (by rw [pivot_count]))

theorem choice_close_exact (f : Rows) : choiceClose f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (iterate_invariants _ _).1

def tryRaw (rankCap localCap : Nat) (f : Rows) : Option Bool :=
  let reduced := choiceClose f
  if binaryReady reduced then some (TwoSAT.solve reduced)
  else Reachable.tryCNF rankCap localCap reduced

theorem try_raw_exact {rankCap localCap : Nat} {f : Rows} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryRaw at result
  dsimp only at result
  split at result
  next supported =>
    have thin := (binary_ready_exact _).mp supported
    have width : ∀ r ∈ choiceClose f,r.length ≤ 3 := fun r h => (thin r h).trans (by decide)
    rw [← Option.some.inj result]
    exact (by
      rw [TwoSAT.solve_eq_true_iff]
      change (_ ∧ (choiceClose f).Satisfiable) ↔ (_ ∧ (choiceClose f).Satisfiable)
      rw [and_iff_right thin,and_iff_right width] : TwoSAT.solve (choiceClose f) = true ↔ choiceClose f ∈ ThreeSAT).trans
        (choice_close_exact f)
  next =>
    exact (Reachable.tryCNF_exact result).trans (choice_close_exact f)

theorem try_raw_decides_if_binary {f : Rows} {rankCap localCap : Nat}
    (support : ∀ r ∈ choiceClose f,r.length ≤ 2) :
    tryRaw rankCap localCap f = some (TwoSAT.solve (choiceClose f)) := by
  have good := (binary_ready_exact _).mpr support
  simp [tryRaw,good]






#print axioms recovered_query_model
#print axioms chosen_offer_uses_block
#print axioms next_choice_hit
#print axioms next_choice_none_exact
#print axioms next_choice_or_prior_none_exact
#print axioms choice_step_invariants
#print axioms choice_step_descends
#print axioms iterate_invariants
#print axioms choice_close_fixed
#print axioms choice_close_exact
#print axioms try_raw_exact
#print axioms try_raw_decides_if_binary

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice
