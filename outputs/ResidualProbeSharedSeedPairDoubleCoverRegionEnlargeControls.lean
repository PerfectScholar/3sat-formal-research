import ResidualProbeSharedSeedPairDoubleCoverRegionEnlargeEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop)

private def frame : Edges :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
    (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),
    (4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

private def base : Block := (0,[0,1],[2,3,4,5])
private def firstTail : Block := (6,[6],[7])
private def secondTail : Block := (7,[7],[6])

private theorem baseRegion : Region frame base 2 := by
  constructor <;> decide +kernel

private theorem marginTwo : SurplusAtLeast frame 2 :=
  (margin_check_exact frame 2).mp (by decide +kernel)

private theorem residualEdge : drop frame base.2.2 = [(6,7)] := by decide +kernel

private theorem tails : Region (drop frame base.2.2) firstTail 0 ∧
    Region (drop frame base.2.2) secondTail 0 := by
  rw [residualEdge]
  constructor
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel

theorem pending_head_edge_absorbs : drop frame base.2.2 = [(6,7)] ∧
    Region frame (absorb base firstTail) 2 ∧ drop frame (absorb base firstTail).2.2 = [] ∧
    ∀ k, headFits frame base k ↔ 5 ≤ k := by
  refine ⟨residualEdge,absorb_region baseRegion tails.1,by decide +kernel,fun k => ?_⟩
  have done : drop frame (absorb base firstTail).2.2 = [] := by decide +kernel
  have length : (absorb base firstTail).2.2.length = 5 := by decide +kernel
  change (base.2.2.length ≤ k ∧ Tie.FixedPoint.within (drop frame base.2.2,k-base.2.2.length)) ↔ 5 ≤ k
  rw [absorbed_head_equivalent baseRegion marginTwo tails.1,done,length]
  constructor
  · exact And.left
  · intro enough
    exact ⟨enough,∅,by simp [edgeCover],by simp⟩

theorem balance_can_enlarge_in_two_incompatible_ways :
    Region frame (absorb base firstTail) 2 ∧ Region frame (absorb base secondTail) 2 ∧
      Tie.pick (drop frame (absorb base firstTail).2.2) = none ∧
      Tie.pick (drop frame (absorb base secondTail).2.2) = none ∧
      ∀ c d, Region frame c d → ¬(6 ∈ c.2.1 ∧ 7 ∈ c.2.1) := by
  refine ⟨absorb_region baseRegion tails.1,absorb_region baseRegion tails.2,?_,?_,?_⟩
  · have empty : drop frame (absorb base firstTail).2.2 = [] := by decide +kernel
    rw [empty]
    decide +kernel
  · have empty : drop frame (absorb base secondTail).2.2 = [] := by decide +kernel
    rw [empty]
    decide +kernel
  · intro b d valid ⟨left,right⟩
    have edge : (6,7) ∈ frame := by decide +kernel
    exact Finset.disjoint_left.mp valid.apart (List.mem_toFinset.mpr right)
      (List.mem_toFinset.mpr ((valid.links (6,7) edge).1 left))

theorem automatic_zero_scan_consumes_the_head_edge :
    ∃ q, fillStep frame (some ((2,base),false)) = some ((2,q),false) ∧
      q.2.1.length = 3 ∧ q.2.2.length = 5 ∧ drop frame q.2.2 = [] := by
  have full : relaxation (drop frame base.2.2) = (vertices (drop frame base.2.2)).length :=
    (head_child_names baseRegion marginTwo).2
  obtain ⟨tail,found⟩ := Option.isSome_iff_exists.mp (zero_block_exists full tails.1)
  have shape := zero_block_correct found
  have regions : tail.2.1.toFinset ∪ tail.2.2.toFinset ⊆ (vertices (drop frame base.2.2)).toFinset :=
    Finset.union_subset (fun _ h => List.mem_toFinset.mpr (shape.sideLive (List.mem_toFinset.mp h)))
      (fun _ h => List.mem_toFinset.mpr (shape.headLive (List.mem_toFinset.mp h)))
  have count := Finset.card_le_card regions
  rw [Finset.card_union_of_disjoint shape.apart,List.toFinset_card_of_nodup shape.sideUnique,
    List.toFinset_card_of_nodup shape.headUnique,residualEdge] at count
  have two : (vertices ([(6,7)] : Edges)).toFinset.card = 2 := by decide +kernel
  rw [two] at count
  have sidePositive : 0 < tail.2.1.length := List.length_pos_iff.mpr (fun empty => by
    have inside := shape.anchor
    simp [empty] at inside)
  have hLen := shape.headLength
  have sideLen : tail.2.1.length = 1 := by omega
  have headLen : tail.2.2.length = 1 := by omega
  have headExists : tail.2.2 ≠ [] := by
    intro empty
    simp [empty] at headLen
  obtain ⟨v,live⟩ := List.exists_mem_of_ne_nil tail.2.2 headExists
  have inEdge := shape.headLive live
  rw [residualEdge] at inEdge
  have possible : v = 6 ∨ v = 7 := by simpa [vertices] using inEdge
  have kills : drop [(6,7)] tail.2.2 = [] := by
    rcases possible with rfl | rfl <;> simp [drop,live]
  refine ⟨absorb base tail,by simp [fillStep,found],?_,?_,?_⟩
  · simp [absorb,base,sideLen]
  · simp [absorb,base,headLen]
  · simp only [absorb,← drop_twice,residualEdge,kills]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
