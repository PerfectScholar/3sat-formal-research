import ResidualSeedAutarkyCompactSeparatorViews

namespace CanonicalResidual.SeedAutarky.Compact.SeparatorProjection

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (Parts)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)
open TwoTerminal (Names localRows)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

/-- Three boundary models whose majority cannot extend rule out this exterior pivot. -/
theorem branch_none_of_majority {p : Parts} {ms : List GuardedRegions.Menu}
    (cached : GuardedRegions.cache p = some ms)
    (binary : ∀ r ∈ p.1,r.length ≤ 2) {s : Names} (hs : s ∈ sourceRegions p.2)
    (pin : Literal Nat) (a b c : Nat → Bool)
    (models : ∀ d ∈ [a,b,c],p.1.eval d = true ∧ pin.eval d = true)
    (localFits : ∀ d ∈ [a,b,c],Projects (localRows p.2 s) (boundary p.1.distinctVars s) d)
    (obstruction : ¬ Projects (localRows p.2 s) (boundary p.1.distinctVars s)
      (fun v => BoundaryStates.majority (a v) (b v) (c v))) :
    GuardedRegions.branch (p.1,GuardImplicationTable.build p.1) ms pin = none := by
  cases h : GuardedRegions.branch (p.1,GuardImplicationTable.build p.1) ms pin with
  | none => rfl
  | some out =>
    have aModel := models a (by simp)
    have bModel := models b (by simp)
    have cModel := models c (by simp)
    have noDead : ¬ GuardImplicationTable.precedes (GuardImplicationTable.build p.1) pin pin.negate = true :=
      fun dead => GuardedRegions.impossible_pin binary pin dead aModel.1 aModel.2
    let forced := GuardedRegions.consequences (p.1,GuardImplicationTable.build p.1) pin
    have packed : ((GuardedRegions.collectAll (ms.map (GuardedRegions.zone forced))).map
        fun zs => [(Paired.RegionalProjection.Release.assemble (p.1 ++ [[pin]]) zs,zs)]) = some out := by
      simpa only [GuardedRegions.branch,noDead,Bool.false_eq_true,ite_false] using h
    obtain ⟨zs,all,_⟩ := Option.map_eq_some_iff.mp packed
    obtain ⟨m,hm,slot⟩ := GuardedRegions.cache_covers cached hs
    have choice := (GuardedRegions.collected all).1 _
      (List.mem_map_of_mem hm)
    cases selected : GuardedRegions.zone forced m with
    | none => simp [selected] at choice
    | some z =>
      have properties := GuardedRegions.zone_facts slot selected
      let maj (v : Nat) := BoundaryStates.majority (a v) (b v) (c v)
      have aGuard := GuardedRegions.consequences_exact binary pin aModel.1 aModel.2
      have bGuard := GuardedRegions.consequences_exact binary pin bModel.1 bModel.2
      have cGuard := GuardedRegions.consequences_exact binary pin cModel.1 cModel.2
      have mid := BinaryCoreSummary.widthTwo_majority z.2.1 properties.2.1 a b c
        ((properties.2.2.2.2 a aGuard).mpr (localFits a (by simp)))
        ((properties.2.2.2.2 b bGuard).mpr (localFits b (by simp)))
        ((properties.2.2.2.2 c cGuard).mpr (localFits c (by simp)))
      have frame := BinaryCoreSummary.widthTwo_majority (p.1 ++ [[pin]])
        (fun r hr => by
          rcases List.mem_append.mp hr with old | unit
          · exact binary r old
          · obtain rfl := List.mem_singleton.mp unit
            change 1 ≤ 2
            decide) a b c
        (by simpa [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil] using aModel)
        (by simpa [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil] using bModel)
        (by simpa [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil] using cModel)
      have both : p.1.eval maj = true ∧ pin.eval maj = true := by
        simpa [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil] using frame
      exact (obstruction ((properties.2.2.2.2 maj
        (GuardedRegions.consequences_exact binary pin both.1 both.2)).mp mid)).elim

#print axioms branch_none_of_majority

end CanonicalResidual.SeedAutarky.Compact.SeparatorProjection
