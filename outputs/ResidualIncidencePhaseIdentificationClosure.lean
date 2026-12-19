import ResidualIncidencePhaseIdentification
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredPhaseNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (eligiblePair pairs)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact pivots)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def chooseFlip (d : Sheet) : Option Bool :=
  if canIdentify d false then some false else if canIdentify d true then some true else none

def offer (f : Rows) (x y : Nat) : Option Rows :=
  if eligiblePair f x y then
    (chooseFlip (prepare f x y)).map (identify f x y)
  else none

def next (f : Rows) : Option Rows := (pairs f).findSome? (fun p => offer f p.1 p.2)

def step (f : Rows) : Rows := (next f).getD f

def close (f : Rows) : Rows := step^[(pivots f).length] f

private theorem chosen_sound {d : Sheet} {b : Bool} (chosen : chooseFlip d = some b) :
    canIdentify d b = true := by
  unfold chooseFlip at chosen
  split at chosen
  next hit => obtain rfl := Option.some.inj chosen; exact hit
  next =>
    split at chosen
    next hit => obtain rfl := Option.some.inj chosen; exact hit
    next => cases chosen

private theorem identify_scope {f : Rows} {x y : Nat} (dx : x ≠ y) (lx : x ∈ f.vars) (b : Bool) :
    (identify f x y b).vars ⊆ f.vars ∧ y ∉ (identify f x y b).vars := by
  have found {v : Nat} (used : v ∈ (identify f x y b).vars) : v ∈ f.vars ∧ v ≠ y := by
    obtain ⟨r,hr,p,l⟩ := CNF.mem_vars.mp used
    obtain ⟨source,present,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    obtain ⟨old,oldHere,eq⟩ := List.mem_map.mp l
    have idx := congrArg Prod.fst eq
    by_cases yy : old.1 = y
    · have changed : x = v := by simpa [SignedPropagationSubstitution.rename,substitution,yy] using idx
      exact ⟨changed ▸ lx,changed ▸ dx⟩
    · have kept : old.1 = v := by simpa [SignedPropagationSubstitution.rename,substitution,yy] using idx
      have before : old.1 ∈ f.vars := CNF.mem_vars.mpr ⟨source,present,old.2,by simpa only [Prod.mk.eta] using oldHere⟩
      exact ⟨kept ▸ before,kept ▸ yy⟩
  exact ⟨fun _ used => (found used).1,fun used => (found used).2 rfl⟩

theorem offer_spec {f g : Rows} {x y : Nat} (hit : offer f x y = some g) :
    ∃ flip, g = identify f x y flip ∧ canIdentify (prepare f x y) flip = true ∧
      narrow g = true ∧ g.length ≤ f.length ∧ g.vars ⊆ f.vars ∧ y ∈ f.vars ∧ y ∉ g.vars ∧
      (g ∈ ThreeSAT ↔ f ∈ ThreeSAT) := by
  unfold offer at hit
  split at hit
  next eligible =>
    cases chose : chooseFlip (prepare f x y) with
    | none => simp [chose] at hit
    | some flip =>
      have eq : identify f x y flip = g := by simpa only [chose,Option.map_some,Option.some.injEq] using hit
      subst g
      have guard : ((narrow f = true ∧ x ≠ y) ∧ x ∈ f.vars) ∧ y ∈ f.vars := by
        simpa only [eligiblePair,Bool.and_eq_true_iff,List.contains_iff_mem,bne_iff_ne] using eligible
      obtain ⟨⟨⟨thin,apart⟩,lx⟩,ly⟩ := guard
      have width := (narrow_exact _).mp thin
      have checked := chosen_sound chose
      have after : narrow (identify f x y flip) = true :=
        (narrow_exact _).mpr (SignedPropagationSubstitution.rewrite_width _ _ _ width)
      have ⟨scope,removed⟩ := identify_scope apart lx flip
      refine ⟨flip,rfl,checked,after,SignedPropagationSubstitution.rewrite_length _ _,scope,ly,removed,?_⟩
      change ((∀ r ∈ identify f x y flip,r.length ≤ 3) ∧ (identify f x y flip).Satisfiable) ↔
        ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rw [and_iff_right ((narrow_exact _).mp after),and_iff_right width]
      constructor
      · rintro ⟨a,model⟩
        have same : (identify f x y flip).eval (Function.update a x (a x)) = true := by
          rwa [Function.update_eq_self]
        obtain ⟨p,q,original⟩ := (identify_projects width apart checked a).mp ⟨a x,same⟩
        exact ⟨_,original⟩
      · rintro ⟨a,model⟩
        have same : f.eval (Function.update (Function.update a y (a y)) x (a x)) = true := by
          rwa [Function.update_eq_self,Function.update_eq_self]
        obtain ⟨p,chosen⟩ := (identify_projects width apart checked a).mpr ⟨a x,a y,same⟩
        exact ⟨_,chosen⟩
  next => cases hit

private theorem next_offer {f g : Rows} (hit : next f = some g) : ∃ x y, offer f x y = some g := by
  obtain ⟨_,⟨x,y⟩,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨x,y,found⟩

theorem step_invariants (f : Rows) :
    (step f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (step f).length ≤ f.length ∧ (step f).vars ⊆ f.vars ∧
      (step f = f ∨ narrow (step f) = true) := by
  cases found : next f with
  | none => simp [step,found]
  | some g =>
    obtain ⟨x,y,used⟩ := next_offer found
    obtain ⟨_,_,_,thin,count,scope,_,_,preserved⟩ := offer_spec used
    simpa only [step,found,Option.getD_some] using
      (show (g ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ g.length ≤ f.length ∧ g.vars ⊆ f.vars ∧
        (g = f ∨ narrow g = true) from ⟨preserved,count,scope,Or.inr thin⟩)

private theorem step_descends {f g : Rows} (hit : next f = some g) :
    (step f).numVars < f.numVars := by
  obtain ⟨x,y,used⟩ := next_offer hit
  obtain ⟨_,_,_,_,_,sub,old,fresh,_⟩ := offer_spec used
  have proper : g.vars.toFinset ⊂ f.vars.toFinset := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h)),?_⟩
    intro same
    exact fresh (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr old))
  simpa only [step,hit,Option.getD_some,CNF.numVars] using Finset.card_lt_card proper

private theorem stable_iterate {f : Rows} (idle : next f = none) (k : Nat) : step^[k] f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply,step,idle,Option.getD_none] using ih

private theorem enough_steps (k : Nat) (f : Rows) (enough : f.numVars ≤ k) :
    next (step^[k] f) = none := by
  induction k generalizing f with
  | zero =>
    cases reply : next f with
    | none => exact reply
    | some g => have shrank := step_descends reply; omega
  | succ k ih =>
    cases reply : next f with
    | none => rw [stable_iterate reply,reply]
    | some g =>
      have shrank := step_descends reply
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (f : Rows) : next (close f) = none := by
  apply enough_steps
  change f.vars.toFinset.card ≤ f.vars.dedup.length
  have same : f.vars.dedup.toFinset = f.vars.toFinset := by ext n; simp
  rw [← same,List.toFinset_card_of_nodup (List.nodup_dedup _)]

theorem iterate_invariants (k : Nat) (f : Rows) :
    (step^[k] f ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ (step^[k] f).length ≤ f.length ∧
      (step^[k] f).vars ⊆ f.vars ∧ (step^[k] f = f ∨ narrow (step^[k] f) = true) := by
  induction k generalizing f with
  | zero => exact ⟨Iff.rfl,le_rfl,fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨later,small,near,form⟩ := ih (step f)
    obtain ⟨early,size,locate,initial⟩ := step_invariants f
    refine ⟨later.trans early,small.trans size,fun _ used => locate (near used),?_⟩
    rcases form with same | thin
    · rw [same]; exact initial
    · exact Or.inr thin

theorem close_exact (f : Rows) : close f ∈ ThreeSAT ↔ f ∈ ThreeSAT := (iterate_invariants _ _).1

abbrev cutLeaf : Rows → Option Bool := CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.leaf

def finish (f : Rows) : Option Bool :=
  (WidthDescent.solve f).orElse (fun _ => cutLeaf f)

def solve (f : Rows) : Option Bool :=
  match WidthDescent.solve f with
  | some b => some b
  | none => if narrow f then finish (close f) else none

theorem retains_prior {f : Rows} {b : Bool} (answer : WidthDescent.solve f = some b) : solve f = some b :=
  by simp [solve,answer]

private theorem finish_exact {f : Rows} {b : Bool} (thin : narrow f = true) (answer : finish f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases prior : WidthDescent.solve f with
  | none =>
    have leaf : cutLeaf f = some b := by simpa [finish,prior] using answer
    exact (CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.leaf_sound leaf).trans (and_iff_right ((narrow_exact _).mp thin)).symm
  | some b' => exact WidthDescent.solve_exact (by simpa [finish,prior] using answer)

theorem solve_exact {f : Rows} {b : Bool} (answer : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold solve at answer
  split at answer
  next v prior => exact WidthDescent.solve_exact (prior.trans answer)
  next =>
    split at answer
    next thin =>
      have conforms : close f = f ∨ narrow (close f) = true := (iterate_invariants (pivots f).length f).2.2.2
      have after : narrow (close f) = true := conforms.elim (fun eq => by rwa [eq]) id
      exact (finish_exact after answer).trans (close_exact _)
    next => cases answer

#print axioms offer_spec
#print axioms step_invariants
#print axioms close_fixed
#print axioms close_exact
#print axioms retains_prior
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification
