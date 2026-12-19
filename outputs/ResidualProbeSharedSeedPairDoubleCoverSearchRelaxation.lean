import ResidualProbeSharedSeedPairDoubleCoverRegionEnlargeEntry
import ResidualProbeSharedSeedPairDoubleCoverSurplusClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop)
open Leaves.Closure.Joint
open Function

private def layer (b : Block) (own other : Finset Nat) : Finset Nat :=
  (own.erase b.1 ∪ (if b.1 ∈ own then b.2.2.toFinset else ∅)) ∪
    (if b.1 ∈ other then ∅ else b.2.1.toFinset)

private theorem put_side {b : Block} {own other : Finset Nat} {x : Nat}
    (inSide : x ∈ b.2.1) (free : b.1 ∉ other) : x ∈ layer b own other :=
  Finset.mem_union_right _ (by simpa only [ite_eq_right free] using List.mem_toFinset.mpr inSide)

private theorem put_head {b : Block} {own other : Finset Nat} {x : Nat}
    (inHead : x ∈ b.2.2) (paid : b.1 ∈ own) : x ∈ layer b own other :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa only [ite_eq_left paid] using List.mem_toFinset.mpr inHead))

private theorem old_layer {g : Edges} {b : Block} (ok : Good g b) {own other : Finset Nat} {x : Nat}
    (free : x ∉ b.2.1) (covered : rename b x ∈ own) : x ∈ layer b own other := by
  by_cases head : x ∈ b.2.2
  · exact put_head head (by simpa [rename,head] using covered)
  · have chosen : x ∈ own := by simpa [rename,head] using covered
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨fun eq => free (eq.symm ▸ ok.anchor),chosen⟩))

private theorem layer_bound (b : Block) (own other : Finset Nat) :
    (layer b own other).card ≤ (own.erase b.1).card +
      (if b.1 ∈ own then b.2.2.toFinset.card else 0) + (if b.1 ∈ other then 0 else b.2.1.toFinset.card) := by
  let H := if b.1 ∈ own then b.2.2.toFinset else ∅
  let I := if b.1 ∈ other then ∅ else b.2.1.toFinset
  have combined := Finset.card_union_le (own.erase b.1 ∪ H) I
  have first := Finset.card_union_le (own.erase b.1) H
  have hCount : H.card = (if b.1 ∈ own then b.2.2.toFinset.card else 0) := by
    by_cases chosen : b.1 ∈ own <;> simp [H,chosen]
  have iCount : I.card = (if b.1 ∈ other then 0 else b.2.1.toFinset.card) := by
    by_cases chosen : b.1 ∈ other <;> simp [I,chosen]
  change (own.erase b.1 ∪ H ∪ I).card ≤ _
  omega

theorem fold_lifts_relaxation {g : Edges} {b : Block} (ok : Good g b) :
    relaxation g ≤ 2*b.2.1.length+relaxation (fold g b) := by
  let r := fold g b
  obtain ⟨s,legal,covered,count⟩ := (relaxation_exact r).1
  let A := leftSet r s
  let B := rightSet r s
  let L := layer b A B
  let R := layer b B A
  have packedBack : packed A B = s := cover_pack legal
  have fit : edgeCover (lifted r) (packed A B) := packedBack.symm ▸ covered
  have rebuilt : edgeCover (lifted g) (packed L R) := by
    apply packed_cover.mpr
    intro e present
    have boundary := ok.links e present
    by_cases x : e.1 ∈ b.2.1
    · have edge := boundary.1 x
      exact ⟨if h : b.1 ∈ B then .inr (put_head edge h) else .inl (put_side x h),
        if h : b.1 ∈ A then .inl (put_head edge h) else .inr (put_side x h)⟩
    by_cases y : e.2 ∈ b.2.1
    · have edge := boundary.2 y
      exact ⟨if h : b.1 ∈ A then .inl (put_head edge h) else .inr (put_side y h),
        if h : b.1 ∈ B then .inr (put_head edge h) else .inl (put_side y h)⟩
    have liftedEdge : (rename b e.1,rename b e.2) ∈ r := List.mem_map.mpr
      ⟨e,Pivot.drop_iff.mpr ⟨present,x,y⟩,rfl⟩
    obtain ⟨u,v⟩ := packed_cover.mp fit _ liftedEdge
    exact ⟨u.imp (old_layer ok x) (old_layer ok y),v.imp (old_layer ok y) (old_layer ok x)⟩
  have actual := (relaxation_exact g).2 _ rebuilt
  rw [packed_card] at actual
  change relaxation g ≤ (layer b A B).card+(layer b B A).card at actual
  have sumAB : A.card+B.card = relaxation r := by
    rw [← packed_card A B,packedBack,count]
  have side : b.2.1.toFinset.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
  have head : b.2.2.toFinset.card = b.2.1.length+1 := (List.toFinset_card_of_nodup ok.headUnique).trans ok.oneExtra
  have x := layer_bound b A B
  have y := layer_bound b B A
  rw [side,head] at x y
  have fees (s : Finset Nat) : (s.erase b.1).card+(if b.1 ∈ s then 1 else 0) = s.card := by
    by_cases chosen : b.1 ∈ s
    · simpa only [ite_eq_left chosen] using Finset.card_erase_add_one chosen
    · simp [chosen]
  have fA := fees A
  have fB := fees B
  change relaxation g ≤ 2*b.2.1.length+relaxation r
  by_cases a : b.1 ∈ A <;> by_cases b' : b.1 ∈ B <;>
    simp only [a,b',ite_true,ite_false] at x y fA fB <;> omega

theorem fold_relaxation_exact {g : Edges} {b : Block} (ok : Good g b) (fixed : Tie.pick g = none) :
    relaxation g = 2*b.2.1.length+relaxation (fold g b) := by
  have lower := fold_lifts_relaxation ok
  have upper := relaxation_le_active (fold g b)
  have smaller := fold_shrinks_by_twice_side ok
  have fixedValue := relaxation_at_fixed fixed
  omega

theorem pin_relaxation_exact {g : Edges} {v : Nat} (chosen : Tie.pick g = some v) :
    relaxation g = 2+relaxation (drop g [v]) := by
  obtain ⟨t,best,selected⟩ := Tie.pick_some chosen
  have live := (Tie.both_mem.mp selected).1
  have count : t.card = relaxation g := by
    have target := relaxation_exact g
    obtain ⟨r,_,hit,price⟩ := target.1
    exact Nat.le_antisymm (price ▸ best.optimal r hit) (target.2 t best.hits)
  have paid : [v].toFinset ⊆ both g t := by simpa using selected
  have forward := paid_relaxation_lower (pins := [v]) (by simp) best.hits paid
  rw [count] at forward
  obtain ⟨s,_,hit,cost,_,_⟩ := extend_relaxation (g := g) (pins := [v]) (by simp) (by simpa using live)
  have backward := (relaxation_exact g).2 s hit
  rw [cost] at backward
  exact Nat.le_antisymm backward forward

theorem reduce_relaxation_exact {g : Edges} {p : Leaves.Closure.Packet} (found : reduce g = some p) :
    relaxation g = 2*p.2+relaxation p.1 := by
  cases pick : Tie.pick g with
  | some v =>
    have eq : (drop g [v],1) = p := by simpa [reduce,Tie.extra,pick] using found
    rw [← eq]
    exact pin_relaxation_exact pick
  | none =>
    have mapped : (discover g).map (fun b => (fold g b,b.2.1.length)) = some p := by
      simpa [reduce,Tie.extra,pick,foldStep] using found
    obtain ⟨b,yes,rfl⟩ := Option.map_eq_some_iff.mp mapped
    exact fold_relaxation_exact (discovered_good yes).1 pick

theorem close_relaxation_exact (g : Edges) : relaxation g = 2*(close g).2+relaxation (close g).1 := by
  let step := Neighborhood.step reduce
  let init : (Edges × Nat) × Bool := ((g,0),false)
  have invariant (i : Nat) :
      relaxation g = 2*((step^[i]) init).1.2+relaxation ((step^[i]) init).1.1 := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      rw [iterate_succ_apply']
      let old := (step^[i]) init
      change relaxation g = 2*(step old).1.2+relaxation (step old).1.1
      have before : relaxation g = 2*old.1.2+relaxation old.1.1 := ih
      cases finished : old.2
      · cases result : reduce old.1.1 with
        | none => simpa [step,Neighborhood.step,finished,result] using before
        | some p =>
          have charged := reduce_relaxation_exact result
          simp only [step,Neighborhood.step,finished,Bool.false_eq_true,ite_false,result]
          omega
      · simpa [step,Neighborhood.step,finished] using before
  exact invariant ((vertices g).length+1)

theorem close_slack_exact {q : Tie.FixedPoint.Query} (paid : (close q.1).2 ≤ q.2) :
    slack ((close q.1).1,q.2-(close q.1).2) = slack q := by
  have exactPrice := close_relaxation_exact q.1
  unfold slack
  dsimp only
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
