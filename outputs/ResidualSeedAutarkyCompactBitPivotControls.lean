import ResidualSeedAutarkyCompactBitPivotScan
import ResidualSeedAutarkyCompactSingleRailControls

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot.Controls

open Cslib.Logic.PL
open AutarkyWidth (rail)
open SingleRail.Controls (branching branching_cut_gap)
open ConditionalHornPairs.Regional (Parts partition partition_body partition_binary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open Paired.RegionalProjection (buildBank live)
open TwoTerminal (localRows)

set_option maxRecDepth 53000
set_option maxHeartbeats 42000000

private def g : CNF Nat := RailAlias.reduced (prepare branching).1 (prepare branching).2
private def parts : Parts := partition g
private def region : List Nat := [3,6,8,5,10]
private def body : CNF Nat := localRows parts.2 region

private theorem snapshot :
    sourceRegions parts.2 = [region] ∧ pick body = some 6 ∧
    localPlan parts region = some (split body 6) ∧ admits (prepare branching) = true := by
  decide +kernel

theorem single_bit_drives_two_binary_views :
    Paired.CoverSearch.plan 1 body = none ∧ pick body = some 6 ∧
    queryViews parts = [(parts.1 ++ slice body 6 false,[]),(parts.1 ++ slice body 6 true,[])] := by
  have directHit : direct parts = some (joinBase parts.1 (split body 6)) :=
    direct_iff.mpr ⟨region,split body 6,snapshot.1,snapshot.2.2.1,rfl⟩
  exact ⟨branching_cut_gap.2.1,snapshot.2.1,by simp [queryViews,directHit,joinBase,split]⟩

private theorem unpinned (a : Nat → Bool) : Permitted parts a := by
  have owner {b : List Nat} (hb : b ∈ sourceRegions parts.2) : b = region := by
    rw [snapshot.1] at hb
    exact List.mem_singleton.mp hb
  apply unrestricted_of_one_gap _ _ a
  · intro b hb
    rw [owner hb]
    exact ⟨_,snapshot.2.2.1⟩
  · intro b t hb ht
    exact (owner hb.1).trans (owner ht.1).symm

private def satModel (v : Nat) : Bool := ([2,4] : List Nat).contains v

theorem branching_clears_early : quotientStep branching = [] ∧ step branching = [] := by
  have yes : branching.eval satModel = true := by decide +kernel
  have empty := (quotient_clears_iff snapshot.2.2.2 unpinned).mpr ⟨satModel,yes⟩
  exact ⟨empty,by unfold step; change (if (quotientStep branching).isEmpty then quotientStep branching else _) = _; rw [empty]; rfl⟩

private def blocked : Parts :=
  (parts.1 ++ [[(6,false)],[(8,false)]],parts.2)

private theorem base_shape : ∀ r ∈ blocked.1,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with existing | added
  · exact partition_binary g r existing
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at added
    rcases added with rfl | rfl <;> decide

theorem exterior_pins_block_activation :
    ((queryViews blocked).map buildBank).any (fun bank => live bank 3) = false := by
  have zero : blocked.2.eval (fun _ => false) = true := by decide +kernel
  have nonempty : ∀ r ∈ blocked.2,r ≠ [] := fun r hr => (partition_body g r hr).1
  have demand : [(3,false),(6,true),(8,true)] ∈ blocked.2 := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro possible
  obtain ⟨a,whole,_,on⟩ := (queryViews_live_exact blocked zero nonempty base_shape 3).mp possible
  have model := (CNF.eval_eq_true_iff ..).mp whole
  have row6 : [(6,false)] ∈ blocked.1 ++ blocked.2 :=
    List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have row8 : [(8,false)] ∈ blocked.1 ++ blocked.2 :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h6 : a 6 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using model _ row6
  have h8 : a 8 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using model _ row8
  have bad := model _ (List.mem_append_right blocked.1 demand)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h6,h8,on] at bad

#print axioms single_bit_drives_two_binary_views
#print axioms branching_clears_early
#print axioms exterior_pins_block_activation

end CanonicalResidual.SeedAutarky.Compact.BitPivot.Controls
