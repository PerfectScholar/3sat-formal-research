import ResidualAffineCoverGuardRankFourDirectNative
import ResidualAffineCoverGuardTrailPathControls

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL
open AffineRows (Equations)
open DistinctSupports (support)
open Linear (Nonzero)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross)

private theorem footprint_member {xs : CNF Nat} {v : Nat} (seen : v ∈ footprint xs) :
    ∃ c ∈ xs,v ∈ support c := by
  induction xs with
  | nil => simp [footprint] at seen
  | cons c xs ih =>
    rcases Finset.mem_union.mp seen with here | tail
    · exact ⟨c,by simp,here⟩
    · obtain ⟨d,hd,used⟩ := ih tail
      exact ⟨d,by simp [hd],used⟩

private theorem separated_expands {f : CNF Nat} (linear : HornPair.LinearThree f)
    (apart : ∀ c ∈ f,∀ d ∈ f,c ≠ d → Disjoint (support c) (support d))
    (k : Nat) : ExpansionThrough f k := by
  have count (xs : CNF Nat) (sub : xs ⊆ f) (nd : xs.Nodup) :
      (footprint xs).card = 3*xs.length := by
    induction xs with
    | nil => simp [footprint]
    | cons c xs ih =>
      have typed : c ∈ f := sub (by simp)
      obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      have contains : xs ⊆ f := fun r hr => sub (by simp [hr])
      have separate : Disjoint (support c) (footprint xs) := Finset.disjoint_left.mpr (by
        intro v vc vx
        obtain ⟨d,hd,vd⟩ := footprint_member vx
        have diff : c ≠ d := fun eq => no (eq.symm ▸ hd)
        exact Finset.disjoint_left.mp (apart c typed d (contains hd) diff) vc vd)
      change (support c ∪ footprint xs).card = 3*(xs.length+1)
      rw [Finset.card_union_of_disjoint separate,(linear.1 c typed).2,ih contains tail]
      omega
  intro xs sub nd nonempty _
  rw [count xs sub nd]
  omega

/-- Detecting the existence of a fresh rank-four guard needs no
expansion promise. Only the classification of every such guard uses it. -/
theorem findFour_complete_linear {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} (known : FreshFour f h) : ∃ g,findFour f = some g := by
  cases hit : findFour f with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have apart (c : Clause Nat) (hc : c ∈ f) (d : Clause Nat) (hd : d ∈ f) (ne : c ≠ d) :
        Disjoint (support c) (support d) := by
      by_contra overlaps
      have nonempty : (support c ∩ support d).Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun empty => overlaps (Finset.disjoint_iff_inter_eq_empty.mpr empty))
      have positive := Finset.card_pos.mpr nonempty
      have thin := linear.2 c hc d hd ne
      have shared : (support c ∩ support d).card = 1 := by omega
      have shape := CoveredPivot.Linear.exact_three linear
      have cSize := (linear.1 c hc).2
      have dSize := (linear.1 d hd).2
      have sum := Finset.card_union_add_card_inter (support c) (support d)
      have union : (support c ∪ support d).card = 5 := by omega
      have count : (mentions (c,d)).length = 5 := by
        rw [← List.toFinset_card_of_nodup (show (mentions (c,d)).Nodup from List.nodup_eraseDups _),
          mentions_support (shape c hc) (shape d hd),union]
      obtain ⟨g,ready⟩ := pairFour_found (shape c hc) (shape d hd) cSize shared count
      have seen : (c,d) ∈ cross f := List.mem_flatMap.mpr ⟨c,hc,List.mem_map_of_mem hd⟩
      have none := List.findSome?_eq_none_iff.mp hit (c,d) seen
      rw [ready] at none
      contradiction
    obtain ⟨g,ok⟩ := findFour_complete linear nz (separated_expands linear apart 4) known
    rw [hit] at ok
    contradiction

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.RankFourControls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Linear (Nonzero query)

set_option maxRecDepth 11500
set_option maxHeartbeats 1800000

def oppositeLine : Equations := [⟨[1,5],false⟩,⟨[1,2],false⟩,⟨[1,3],true⟩,⟨[1,7],true⟩]

def sameLine : Equations := [⟨[1,5],false⟩,⟨[0,2],false⟩,⟨[1,3],true⟩,⟨[1,7],true⟩]

theorem direct_finds_both_shapes :
    findFour (Path.chain 0) = some oppositeLine ∧ findFour Path.changedPair = some sameLine := by
  decide +kernel

theorem each_direct_result_is_fresh :
    FreshFour (Path.chain 0) oppositeLine ∧ FreshFour Path.changedPair sameLine := by
  have good : Nonzero Path.changedPair := by
    unfold Nonzero
    decide +kernel
  exact ⟨findFour_sound Path.same_pair_supports.1.1 (Path.chain_nonzero 0) direct_finds_both_shapes.1,
    findFour_sound Path.same_pair_supports.2.1.1 good direct_finds_both_shapes.2⟩

theorem output_changes_when_shared_sign_changes :
    impossible (query Path.changedPair) oppositeLine = false ∧
      impossible (query Path.changedPair) sameLine = true := by
  exact ⟨by decide +kernel,each_direct_result_is_fresh.2.2.2.1⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.RankFourControls
