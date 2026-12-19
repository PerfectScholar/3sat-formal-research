import ResidualBorrowedCoverResources

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

set_option maxRecDepth 19000
set_option maxHeartbeats 2000000

attribute [local irreducible] matching ready domains

def fromResources (p : Clause' × Rows) (ns : List Nat) : Option (List Nat) :=
  let r := tidy p.2
  if binaryReady r then none else
    if ready r then
      let picked := matching r
      if picked.length = (domains r).length then
        some (ns.filter (Oriented.readTrail p.1 (picked.map Prod.fst).contains))
      else none
    else none

def recoverResources (q : Rows) (ns : List Nat) : Option (List Nat) :=
  fromResources (unitRun q) ns

theorem recover_resources_sound {q : Rows} {ns vs : List Nat} (scope : q.vars ⊆ ns)
    (hit : recoverResources q ns = some vs) : q.eval vs.contains = true := by
  simp only [recoverResources,fromResources] at hit
  split at hit
  next => contradiction
  next =>
    split at hit
    next good =>
      split at hit
      next count =>
        let a : Nat → Bool := ((matching (tidy (unitRun q).2)).map Prod.fst).contains
        have sat : (tidy (unitRun q).2).eval a = true := matching_model good count
        rw [unit_run_exact,tidy_eval] at sat
        have model := Oriented.read_trail_exact (q := q) (a := a) sat
        have eq : ns.filter (Oriented.readTrail (unitRun q).1 a) = vs := Option.some.inj hit
        rw [← eq]
        have same : q.eval (ns.filter (Oriented.readTrail (unitRun q).1 a)).contains =
            q.eval (Oriented.readTrail (unitRun q).1 a) := by
          apply CNF.eval_congr
          intro v hv
          simp [scope hv]
        exact same.trans model
      next => contradiction
    next => contradiction

theorem recover_resources_complete {q : Rows} (ns : List Nat)
    (wide : binaryReady (tidy q.unitPropagate) = false)
    (good : ready (tidy q.unitPropagate) = true) :
    (recoverResources q ns).isSome = true ↔ q.Satisfiable := by
  have exactness : (tidy q.unitPropagate).Satisfiable ↔ q.Satisfiable := by
    rw [← CNF.satisfiable_unitPropagate_iff q]
    exact exists_congr fun a => by rw [tidy_eval]
  rw [← exactness,← matchable_exact good]
  by_cases h : (matching (tidy q.unitPropagate)).length = (domains (tidy q.unitPropagate)).length <;>
    simp only [recoverResources,fromResources,unit_run_exact,wide,good,matchable,h,ite_true,ite_false,
      decide_true,decide_false,Bool.false_eq_true,Option.isSome_some,Option.isSome_none]

def offerFrom (f : Rows) (es : Catalog) (seed : Nat) : Option Rows :=
  let q := query f es seed
  (recoverResources q (pivots q)).bind fun vs => attemptCached f (chosen es vs.contains)

def offerResource (p : Context) (seed : Nat) : Option Rows := offerFrom p.1 (selected p seed) seed

def scanResource (p : Context) : Option Rows :=
  (p.2.1.map Prod.fst).findSome? (offerResource p)

def nextResource (f : Rows) : Option Rows := scanResource (prepare f)

def nextResourceOrPrior (f : Rows) : Option Rows :=
  (BoundedElimination.next f).orElse fun _ => (nextResource f).orElse fun _ => Oriented.nextHornOrPrior f

def resourceStep (f : Rows) : Rows := (nextResourceOrPrior f).getD f

def resourceClose (f : Rows) : Rows := resourceStep^[ (pivots f).length ] f

theorem resource_offer_uses_block {f g : Rows} {seed : Nat}
    (hit : offerResource (prepare f) seed = some g) : ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  let es := selected (prepare f) seed
  let q := query f es seed
  change (recoverResources q (pivots q)).bind (fun vs => attemptCached f (chosen es vs.contains)) = some g at hit
  cases data : recoverResources q (pivots q) with
  | none => simp [data] at hit
  | some vs =>
    have selected_sound : es ⊆ catalog f := by
      intro e h
      unfold es selected prepare at h
      exact (List.mem_filter.mp h).1
    have sound : chosen es vs.contains ⊆ catalog f := fun _ h => selected_sound (List.mem_filter.mp h).1
    have tried : attemptCached f (chosen es vs.contains) = some g := by simpa [data] using hit
    rw [cached_attempt_exact sound] at tried
    split at tried
    next enough => exact ⟨_,by simpa only [List.length_map] using enough,tried⟩
    next => contradiction

theorem next_resource_hit {f g : Rows} (hit : nextResource f = some g) :
    ∃ vs, 3 ≤ vs.length ∧ attemptBlock f vs = some g := by
  obtain ⟨_,seed,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact resource_offer_uses_block found

theorem next_resource_none_exact (f : Rows) :
    nextResource f = none ↔ ∀ seed ∈ f.vars, offerResource (prepare f) seed = none := by
  simp [nextResource,scanResource,prepare,catalog,pivots,List.findSome?_eq_none_iff]

theorem next_resource_or_prior_none_exact (f : Rows) :
    nextResourceOrPrior f = none ↔ Oriented.nextHornOrPrior f = none ∧
      ∀ seed ∈ f.vars, offerResource (prepare f) seed = none := by
  rw [← next_resource_none_exact]
  cases h : BoundedElimination.next f <;> cases s : nextResource f <;>
    simp [nextResourceOrPrior,Oriented.nextHornOrPrior,h,s]

private theorem pivot_count (f : Rows) : (pivots f).length = f.numVars := by
  unfold pivots CNF.numVars
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup f.vars)]
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by
    ext v
    simp
  rw [same]








theorem resource_step_invariants (f : Rows) :
    (resourceStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (resourceStep f).length ≤ f.length ∧
      (resourceStep f).vars ⊆ f.vars ∧ (resourceStep f = f ∨ narrow (resourceStep f) = true) := by
  cases prior : BoundedElimination.next f with
  | some g =>
    simpa [resourceStep,nextResourceOrPrior,prior,Oriented.hornStep,Oriented.nextHornOrPrior] using
      Oriented.horn_step_invariants f
  | none =>
    cases found : nextResource f with
    | none =>
      simpa [resourceStep,nextResourceOrPrior,prior,found,Oriented.hornStep] using
        Oriented.horn_step_invariants f
    | some g =>
      obtain ⟨vs,_,hit⟩ := next_resource_hit found
      obtain ⟨_,_,_,apart,thin,count,rfl⟩ := attempt_block_details hit
      simpa [resourceStep,nextResourceOrPrior,prior,found] using
        (show (blockCandidate f vs ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (blockCandidate f vs).length ≤ f.length ∧
          (blockCandidate f vs).vars ⊆ f.vars ∧
            (blockCandidate f vs = f ∨ narrow (blockCandidate f vs) = true) from
          ⟨attempt_block_ThreeSAT hit,count,(block_candidate_support apart).1,Or.inr thin⟩)

theorem resource_step_descends {f g : Rows} (hit : nextResourceOrPrior f = some g) :
    (resourceStep f).numVars < f.numVars := by
  cases prior : BoundedElimination.next f with
  | some h =>
    have old : Oriented.nextHornOrPrior f = some h := by simp [Oriented.nextHornOrPrior,prior]
    simpa [resourceStep,nextResourceOrPrior,prior,Oriented.hornStep,Oriented.nextHornOrPrior] using
      Oriented.horn_step_descends old
  | none =>
    cases found : nextResource f with
    | none =>
      have old : Oriented.nextHornOrPrior f = some g := by simpa [nextResourceOrPrior,prior,found] using hit
      simpa [resourceStep,nextResourceOrPrior,prior,found,Oriented.hornStep] using
        Oriented.horn_step_descends old
    | some h =>
      obtain ⟨vs,_,split⟩ := next_resource_hit found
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
      simpa only [resourceStep,nextResourceOrPrior,prior,found,Option.orElse_none,Option.orElse_some,
        Option.getD_some,CNF.numVars] using Finset.card_lt_card strict

theorem iterate_invariants (k : Nat) (f : Rows) :
    (resourceStep^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (resourceStep^[k] f).length ≤ f.length ∧
      (resourceStep^[k] f).vars ⊆ f.vars ∧ (resourceStep^[k] f = f ∨ narrow (resourceStep^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hsat,hsize,hvars,hwidth⟩ := ih (resourceStep f)
    obtain ⟨one,size,vars,width⟩ := resource_step_invariants f
    refine ⟨hsat.trans one,hsize.trans size,fun _ h => vars (hvars h),?_⟩
    rcases hwidth with eq | yes
    · rw [eq]
      exact width
    · exact Or.inr yes

private theorem stable_iterate {f : Rows} (fixed : nextResourceOrPrior f = none) (k : Nat) : resourceStep^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,resourceStep,fixed,Option.getD_none] using ih

private theorem fixed_with_fuel (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    nextResourceOrPrior (resourceStep^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases hit : nextResourceOrPrior f with
    | none => exact hit
    | some g => have smaller := resource_step_descends hit; omega
  | succ k ih =>
    cases hit : nextResourceOrPrior f with
    | none => rw [stable_iterate hit,hit]
    | some g =>
      have smaller := resource_step_descends hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)




theorem resource_close_fixed (f : Rows) : Oriented.nextHornOrPrior (resourceClose f) = none ∧
    ∀ seed ∈ (resourceClose f).vars, offerResource (prepare (resourceClose f)) seed = none :=
  (next_resource_or_prior_none_exact _).mp (fixed_with_fuel _ _ (by rw [pivot_count]))

theorem resource_close_exact (f : Rows) : resourceClose f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (iterate_invariants _ _).1

def tryRaw (rankCap localCap : Nat) (f : Rows) : Option Bool :=
  let reduced := resourceClose f
  if binaryReady reduced then some (TwoSAT.solve reduced)
  else Reachable.tryCNF rankCap localCap reduced

theorem try_raw_exact {rankCap localCap : Nat} {f : Rows} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryRaw at result
  dsimp only at result
  split at result
  next supported =>
    have thin := (binary_ready_exact _).mp supported
    have width : ∀ r ∈ resourceClose f,r.length ≤ 3 := fun r h => (thin r h).trans (by decide)
    rw [← Option.some.inj result]
    exact (by
      rw [TwoSAT.solve_eq_true_iff]
      change (_ ∧ (resourceClose f).Satisfiable) ↔ (_ ∧ (resourceClose f).Satisfiable)
      rw [and_iff_right thin,and_iff_right width] : TwoSAT.solve (resourceClose f) = true ↔ resourceClose f ∈ ThreeSAT).trans
        (resource_close_exact f)
  next =>
    exact (Reachable.tryCNF_exact result).trans (resource_close_exact f)

theorem try_raw_decides_if_binary {f : Rows} {rankCap localCap : Nat}
    (support : ∀ r ∈ resourceClose f,r.length ≤ 2) :
    tryRaw rankCap localCap f = some (TwoSAT.solve (resourceClose f)) := by
  have good := (binary_ready_exact _).mpr support
  simp [tryRaw,good]








#print axioms recover_resources_sound
#print axioms recover_resources_complete
#print axioms resource_offer_uses_block
#print axioms next_resource_hit
#print axioms next_resource_none_exact
#print axioms next_resource_or_prior_none_exact
#print axioms resource_step_invariants
#print axioms resource_step_descends
#print axioms iterate_invariants
#print axioms resource_close_fixed
#print axioms resource_close_exact
#print axioms try_raw_exact
#print axioms try_raw_decides_if_binary

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources
