import ResidualSeedAutarkyCompactFactoredViewsScan

namespace CanonicalResidual.SeedAutarky.Compact.FactoredViews.Controls

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

set_option maxRecDepth 59000
set_option maxHeartbeats 56000000

private def seed : CNF Nat := [[(0,false)],[(0,true),(1,true),(2,true)],[(1,false),(2,false)]]

def twins : CNF Nat := seed ++ seed.relabel (· + 3) ++ [[(0,false),(3,false)]]

def linked : CNF Nat := twins ++ [[(1,false),(4,true)]]

private def raw (f : CNF Nat) : CNF Nat := quotient (prepare f)
private def pruned (f : CNF Nat) : CNF Nat := FrozenRails.payload (raw f)

private def directSize (g : CNF Nat) : Option Nat :=
  (BitPivot.direct (partition g)).map List.length

theorem source_connected : (parts twins).length = 1 := by
  decide +kernel

theorem frozen_bridge_separates :
    (parts (raw twins)).length = 1 ∧ FrozenRails.frozen (raw twins) = [2] ∧
    ((parts (pruned twins)).map directSize) = [some 2,some 2] := by
  decide +kernel

theorem live_bridge_stays :
    (parts (raw linked)).length = 1 ∧ FrozenRails.frozen (raw linked) = [2] ∧
    ((parts (pruned linked)).map directSize) = [none] := by
  decide +kernel

private def localAssignment (v : Nat) : Bool := ([3,4] : List Nat).contains v

theorem live_bridge_changes_joint_answer :
    (∃ a : Nat → Bool,(raw twins).eval a = true ∧ a 4 = true ∧ a 10 = false) ∧
    ¬ ∃ a : Nat → Bool,(raw linked).eval a = true ∧ a 4 = true ∧ a 10 = false := by
  have localModel : (raw twins).eval localAssignment = true := by decide +kernel
  refine ⟨⟨localAssignment,localModel,rfl,rfl⟩,?_⟩
  rintro ⟨a,model,left,right⟩
  have link : [(4,false),(10,true)] ∈ raw linked := by decide +kernel
  have must := (CNF.eval_eq_true_iff ..).mp model _ link
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,left,right] at must

private theorem each_direct {g : CNF Nat} (hg : g ∈ parts (pruned twins)) :
    ∃ qs,BitPivot.direct (partition g) = some qs ∧ qs.length = 2 := by
  have directCount : directSize g = some 2 := by
    have has := List.mem_map_of_mem (f := directSize) hg
    rw [frozen_bridge_separates.2.2] at has
    simpa using has
  obtain ⟨qs,chosen,count⟩ := Option.map_eq_some_iff.mp directCount
  exact ⟨qs,chosen,count⟩

theorem four_independent_tables :
    ((panels (pruned twins)).map fun p => p.2.length) = [2,2] := by
  have lists : (panels (pruned twins)).map (fun p => p.2.length) =
      ((parts (pruned twins)).map directSize).map (Option.getD · 0) := by
    simp only [panels,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro g hg
    obtain ⟨qs,chosen,count⟩ := each_direct hg
    simp [panel,directSize,BitPivot.queryViews,chosen,count]
  rw [lists,frozen_bridge_separates.2.2]
  rfl

private theorem full_twins : Full (raw twins) := by
  intro g hg a
  obtain ⟨qs,chosen,_⟩ := each_direct hg
  obtain ⟨b,bs,one,plan,_⟩ := BitPivot.direct_iff.mp chosen
  have only {t : List Nat} (ht : t ∈ sourceRegions (partition g).2) : t = b := by
    rw [one] at ht
    exact List.mem_singleton.mp ht
  exact BitPivot.unrestricted_of_one_gap (fun t ht => ⟨bs,by simpa only [only ht] using plan⟩)
    (fun _ _ ht hu => (only ht.1).trans (only hu.1).symm) a

private def sourceModel (v : Nat) : Bool := ([1,4] : List Nat).contains v

theorem both_clear_before_fallback : quotientStep twins = [] ∧ step twins = [] := by
  have good : admits (prepare twins) = true := by decide +kernel
  have sat : twins.eval sourceModel = true := by decide +kernel
  have empty := (quotient_clears_iff good full_twins).mpr ⟨sourceModel,sat⟩
  exact ⟨empty,by unfold step; change (if (quotientStep twins).isEmpty then quotientStep twins else _) = _; rw [empty]; rfl⟩

#print axioms source_connected
#print axioms frozen_bridge_separates
#print axioms live_bridge_stays
#print axioms live_bridge_changes_joint_answer
#print axioms four_independent_tables
#print axioms both_clear_before_fallback

end CanonicalResidual.SeedAutarky.Compact.FactoredViews.Controls
