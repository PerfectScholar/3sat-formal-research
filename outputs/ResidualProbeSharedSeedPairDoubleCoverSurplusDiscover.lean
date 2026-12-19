import ResidualProbeSharedSeedPairDoubleCoverSurplusFold

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop neighbors)

def marks (g : Edges) (v : Nat) : List Nat × List Nat :=
  let pins := neighbors g v
  (pins,MatchingCover.recover (lifted (drop g pins)))

def markedLeft (m : List Nat × List Nat) (x : Nat) : Bool :=
  m.1.contains x || m.2.contains (leftCopy x)

def markedRight (m : List Nat × List Nat) (x : Nat) : Bool :=
  m.1.contains x || m.2.contains (rightCopy x)

def recoveredBlock (g : Edges) (v : Nat) : Block :=
  let m := marks g v
  (v,(vertices g).filter (fun x => !(markedLeft m x || markedRight m x)),
    (vertices g).filter (fun x => markedLeft m x && markedRight m x))

theorem recovered_region {g : Edges} {v d : Nat} (live : v ∈ vertices g) (noLoop : (v,v) ∉ g)
    (priced : paidRelaxation g (neighbors g v) = (vertices g).length+d) : Region g (recoveredBlock g v) d := by
  let pins := neighbors g v
  let h := drop g pins
  let r := MatchingCover.recover (lifted h)
  let t := r.toFinset
  let s := packed pins.toFinset pins.toFinset ∪ t
  let V := (vertices g).toFinset
  let m := marks g v
  let b := recoveredBlock g v
  obtain ⟨distinct,legal,hits,best⟩ := MatchingCover.recover_size (lifted_bipartite h)
  have count : t.card = r.length := List.toFinset_card_of_nodup distinct
  have tLegal : t ⊆ (vertices (lifted h)).toFinset := fun _ hx =>
    List.mem_toFinset.mpr (legal (List.mem_toFinset.mp hx))
  have tCost : t.card = relaxation h := by
    have relax := relaxation_exact h
    obtain ⟨w,_,hit,price⟩ := relax.1
    exact Nat.le_antisymm (count.symm ▸ price ▸ best.2 _ hit) (relax.2 _ hits)
  obtain ⟨inside,covered,cost,_,zero⟩ :=
    extend_relaxation_from (Pivot.neighbors_nodup g v) (neighbors_active g v) tLegal hits tCost
  have leftMark {x : Nat} : markedLeft m x = true ↔ leftCopy x ∈ s := by
    simp [m,marks,markedLeft,s,t,r,h,pins,Finset.mem_union]
  have rightMark {x : Nat} : markedRight m x = true ↔ rightCopy x ∈ s := by
    simp [m,marks,markedRight,s,t,r,h,pins,Finset.mem_union]
  have sideMem {x : Nat} : x ∈ b.2.1 ↔ x ∈ vertices g ∧ x ∉ either g s := by
    change (x ∈ (vertices g).filter (fun x => !(markedLeft m x || markedRight m x))) ↔ _
    rw [List.mem_filter,Bool.not_eq_true',Bool.or_eq_false_iff]
    simp only [Bool.eq_false_iff,ne_eq,leftMark,rightMark,either,leftSet,rightSet,
      Finset.mem_union,Finset.mem_filter,List.mem_toFinset]
    tauto
  have headMem {x : Nat} : x ∈ b.2.2 ↔ x ∈ both g s := by
    change (x ∈ (vertices g).filter (fun x => markedLeft m x && markedRight m x)) ↔ _
    simp only [List.mem_filter,Bool.and_eq_true,leftMark,rightMark,both,leftSet,rightSet,
      Finset.mem_inter,Finset.mem_filter,List.mem_toFinset]
    tauto
  have sideSet : b.2.1.toFinset = V \ either g s := by
    ext x
    simp [V,sideMem]
  have headSet : b.2.2.toFinset = both g s := by
    ext x
    simp [headMem]
  have sideUnique : b.2.1.Nodup := (List.nodup_dedup _).filter _
  have headUnique : b.2.2.Nodup := (List.nodup_dedup _).filter _
  have unpinned : v ∉ pins := fun hw => (Pivot.neighbors_iff.mp hw).elim noLoop noLoop
  have absent : v ∉ either g s := zero v unpinned (absent_after_omission g v)
  have inUsed : either g s ⊆ V := Finset.union_subset
    (fun _ hx => (Finset.mem_filter.mp hx).1) (fun _ hx => (Finset.mem_filter.mp hx).1)
  have headUsed : both g s ⊆ either g s := fun _ hx => Finset.mem_union_left _ (Finset.mem_inter.mp hx).1
  refine ⟨sideMem.mpr ⟨live,absent⟩,sideUnique,headUnique,fun _ hx => (sideMem.mp hx).1,
    fun _ hx => (Tie.both_mem.mp (headMem.mp hx)).1,?_,?_,?_⟩
  · rw [sideSet,headSet]
    exact Finset.disjoint_left.mpr (fun _ hi hh => (Finset.mem_sdiff.mp hi).2 (headUsed hh))
  · intro e he
    obtain ⟨l,r⟩ := missing_forces inside covered he
    exact ⟨fun on => headMem.mpr (l (sideMem.mp on).2),fun on => headMem.mpr (r (sideMem.mp on).2)⟩
  · have breakdown := Finset.card_sdiff_add_card_inter V (either g s)
    rw [Finset.inter_eq_right.mpr inUsed,← sideSet,List.toFinset_card_of_nodup sideUnique] at breakdown
    have full : s.card = (either g s).card+(both g s).card := profile_card inside
    have names : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
    have headLength : (both g s).card = b.2.2.length := by
      rw [← headSet]
      exact List.toFinset_card_of_nodup headUnique
    have total : s.card = (vertices g).length+d := cost.trans priced
    have used : b.2.1.length+(either g s).card = (vertices g).length := breakdown.trans names
    have amounts : s.card = (either g s).card+b.2.2.length :=
      full.trans (congrArg ((either g s).card + ·) headLength)
    change b.2.2.length = b.2.1.length+d
    omega

theorem recovered_good {g : Edges} {v : Nat} (live : v ∈ vertices g) (noLoop : (v,v) ∉ g)
    (priced : paidRelaxation g (neighbors g v) = (vertices g).length+1) : Good g (recoveredBlock g v) := by
  have a := recovered_region live noLoop priced
  exact ⟨a.anchor,a.sideUnique,a.headUnique,a.sideLive,a.headLive,a.apart,a.links,a.headLength⟩

def eligible (g : Edges) (v : Nat) : Bool :=
  !g.contains (v,v) && (paidRelaxation g (neighbors g v) == (vertices g).length+1)

theorem eligible_exact {g : Edges} {v : Nat} : eligible g v = true ↔
    (v,v) ∉ g ∧ paidRelaxation g (neighbors g v) = (vertices g).length+1 := by
  simp [eligible,Bool.and_eq_true,Bool.eq_false_iff]

def anchor (g : Edges) : Option Nat := (vertices g).find? (eligible g)

def discover (g : Edges) : Option Block :=
  if (Tie.pick g).isSome then none else (anchor g).map (recoveredBlock g)

theorem discovered_good {g : Edges} {b : Block} (found : discover g = some b) : Good g b ∧ Tie.pick g = none := by
  cases pins : Tie.pick g with
  | some v => simp [discover,pins] at found
  | none =>
    have formed : (anchor g).map (recoveredBlock g) = some b := by simpa [discover,pins] using found
    obtain ⟨v,selected,rfl⟩ := Option.map_eq_some_iff.mp formed
    have live := List.mem_of_find?_eq_some selected
    obtain ⟨noLoop,priced⟩ := eligible_exact.mp (List.find?_some selected)
    exact ⟨recovered_good live noLoop priced,rfl⟩

theorem stops_at_margin_two {g : Edges} (fixed : Tie.pick g = none) :
    discover g = none ↔ SurplusAtLeast g 2 := by
  have step : discover g = none ↔ anchor g = none := by simp [discover,fixed]
  rw [step,anchor,List.find?_eq_none]
  constructor
  · intro rejected
    apply margin_from_omissions
    intro v live noLoop
    have bound := omission_has_margin (surplus_one_of_fixed fixed) live noLoop
    have different : paidRelaxation g (neighbors g v) ≠ (vertices g).length+1 := fun eq =>
      (rejected v live) (eligible_exact.mpr ⟨noLoop,eq⟩)
    omega
  · intro margin v live passed
    obtain ⟨noLoop,same⟩ := eligible_exact.mp passed
    have bound := omission_has_margin margin live noLoop
    omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
