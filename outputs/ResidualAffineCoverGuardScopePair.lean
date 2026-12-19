import ResidualAffineCoverPairClosureSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open DistinctSupports (support)
open Linear (Pins Nonzero pattern patch patch_relative make_pins)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)

set_option maxRecDepth 12800
set_option maxHeartbeats 2100000

def ExactUnion (c d : Clause Nat) (g : Equations) : Prop :=
  ∀ a : Assignment,g.Holds a ↔ (make c).Holds a ∨ (make d).Holds a

def Separation (c d : Clause Nat) : Prop :=
  support c = support d ∧ ∃ v ∈ support c,pattern c v ≠ pattern d v

def pairTwo (p : ParentPair) : Option Equations :=
  if (mentions p).length == 3 then
    (pivot p).map fun v => interpolate (mentions p) v (fill p) (fill (p.2,p.1))
  else none

private theorem support_size {c : Clause Nat} (shape : c.IsExactThreeDistinct) : (support c).card = 3 := by
  rw [support,List.toFinset_card_of_nodup shape.2,List.length_map,shape.1]

private theorem scope_eq_of_subset {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (inside : support c ⊆ support d) : support c = support d :=
  Finset.eq_of_subset_of_card_le inside (by rw [support_size hd,support_size hc])

private theorem private_name {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (different : support c ≠ support d) :
    ∃ v ∈ support c,v ∉ support d := by
  by_contra none
  apply different
  exact scope_eq_of_subset hc hd (fun v hv => by by_contra no; exact none ⟨v,hv,no⟩)

private def flip (a : Assignment) (v : Nat) : Assignment :=
  fun z => if z = v then !a z else a z

private theorem flip_relative (a : Assignment) {v : Nat} (nz : v ≠ 0) (z : Nat) :
    relative (flip a v) z = if z = v then !relative a z else relative a z := by
  unfold relative
  have off : (0 : Nat) ≠ v := Ne.symm nz
  by_cases zIs : z = v
  · simp only [flip,zIs,off,ite_true,ite_false]
    cases a v <;> cases a 0 <;> rfl
  · simp [flip,zIs,off]

private theorem flip_mix (a b : Assignment) (v : Nat) :
    (fun z => a z + b z + flip b v z) = flip a v := by
  funext z
  by_cases eq : z = v
  · subst z
    simp only [flip,ite_true]
    have mixed : ∀ x y : Bool,x+y+(!y)=(!x) := by decide
    exact mixed (a v) (b v)
  · simp only [flip,eq,ite_false]
    have mixed : ∀ x y : Bool,x+y+y=x := by decide
    exact mixed (a z) (b z)

theorem affine_union_needs_equal_scope {c d : Clause Nat}
    (hc : c.IsExactThreeDistinct) (hd : d.IsExactThreeDistinct)
    (cnz : 0 ∉ support c) (dnz : 0 ∉ support d) {g : Equations}
    (law : ExactUnion c d g) : support c = support d := by
  by_contra different
  obtain ⟨v,vc,vd⟩ := private_name hc hd different
  obtain ⟨w,wd,wc⟩ := private_name hd hc (Ne.symm different)
  have vnz : v ≠ 0 := fun eq => cnz (eq ▸ vc)
  have wnz : w ≠ 0 := fun eq => dnz (eq ▸ wd)
  let seed : Assignment := fun z => if z = w then !(pattern d w) else false
  let a := patch (support c) (pattern c) seed
  let b := patch (support d) (pattern d) (fun _ => false)
  have aC : Pins (support c) (pattern c) a := fun z hz => by simp [a,patch_relative cnz,hz]
  have bD : Pins (support d) (pattern d) b := fun z hz => by simp [b,patch_relative dnz,hz]
  have flipBD : Pins (support d) (pattern d) (flip b v) := by
    intro z hz
    have no : z ≠ v := fun eq => vd (eq ▸ hz)
    rw [flip_relative _ vnz,ite_eq_right no]
    exact bD z hz
  have aW : relative a w = !(pattern d w) := by
    change relative (patch (support c) (pattern c) seed) w = _
    rw [patch_relative cnz,ite_eq_right wc]
    simp [seed,relative,Ne.symm wnz]
  have opposite : ∀ bit : Bool,(!bit) ≠ bit := by decide
  have wAway : w ≠ v := fun eq => vd (eq ▸ wd)
  have flipAC : ¬ (make c).Holds (flip a v) := by
    intro on
    have eq := (make_pins hc _).mp on v vc
    have bit := aC v vc
    rw [flip_relative _ vnz,ite_eq_left rfl,bit] at eq
    exact opposite _ eq
  have flipAD : ¬ (make d).Holds (flip a v) := by
    intro on
    have eq := (make_pins hd _).mp on w wd
    rw [flip_relative _ vnz,ite_eq_right wAway,aW] at eq
    exact opposite _ eq
  have onA := (law a).mpr (Or.inl ((make_pins hc _).mpr aC))
  have onB := (law b).mpr (Or.inr ((make_pins hd _).mpr bD))
  have onFlipB := (law (flip b v)).mpr (Or.inr ((make_pins hd _).mpr flipBD))
  have mix := AffineWidthTwo.mix3 onA onB onFlipB
  rw [flip_mix a b v] at mix
  exact ((law (flip a v)).mp mix).elim flipAC flipAD

private theorem scope_check {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) :
    (mentions (c,d)).length = 3 ↔ support c = support d := by
  have count := List.toFinset_card_of_nodup (List.nodup_eraseDups ((c.take 3 ++ d.take 3).map Prod.fst))
  change (mentions (c,d)).toFinset.card = (mentions (c,d)).length at count
  rw [mentions_support hc hd] at count
  rw [← count]
  constructor
  · intro three
    have eqC : support c = support c ∪ support d :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [three,support_size hc])
    have eqD : support d = support c ∪ support d :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [three,support_size hd])
    exact eqC.trans eqD.symm
  · intro same
    simpa [← same] using support_size hc

private theorem use_fill {c d : Clause Nat} {v : Nat} (hc : v ∈ support c) :
    fill (c,d) v = pattern c v := by
  simp only [fill,(touch_exact c v).mpr hc,ite_true]

private theorem line_on_scope {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (same : support c = support d) {v : Nat}
    (used : v ∈ mentions (c,d)) (diff : fill (c,d) v ≠ fill (d,c) v) :
    ExactUnion c d (interpolate (mentions (c,d)) v (fill (c,d)) (fill (d,c))) := by
  have scope : (mentions (c,d)).toFinset = support c := by
    rw [mentions_support hc hd,← same,Finset.union_self]
  intro a
  rw [interpolate_exact used diff,scope,make_pins hc,make_pins hd,← same]
  exact or_congr
    (forall₂_congr fun z hz => by rw [use_fill hz])
    (forall₂_congr fun z hz => by rw [use_fill (same ▸ hz)])

theorem pairTwo_sound {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (cnz : 0 ∉ support c) {g : Equations}
    (hit : pairTwo (c,d) = some g) :
    Separation c d ∧ rank [] g = 2 ∧ ExactUnion c d g := by
  unfold pairTwo at hit
  split at hit
  · rename_i gate
    have size : (mentions (c,d)).length = 3 := beq_iff_eq.mp gate
    have same := (scope_check hc hd).mp size
    obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
    change pivot (c,d) = some p at chosen
    have place := List.mem_of_find?_eq_some chosen
    have distinct : fill (c,d) p ≠ fill (d,c) p := bne_iff_ne.mp
      (List.find?_some (p := fun v => fill (c,d) v != fill (d,c) v) chosen)
    have scope : (mentions (c,d)).toFinset = support c := by
      rw [mentions_support hc hd,← same,Finset.union_self]
    have pivotIn : p ∈ support c := scope ▸ List.mem_toFinset.mpr place
    have noZero : 0 ∉ mentions (c,d) := fun h => cnz (scope ▸ List.mem_toFinset.mpr h)
    let s := support c
    let a := patch s (fill (c,d)) (fun _ => false)
    let b := patch s (fill (d,c)) (fun _ => false)
    have aOn (z : Nat) (used : z ∈ s) : relative a z = fill (c,d) z := by
      change relative (patch (support c) (fill (c,d)) (fun _ => false)) z = _
      rw [patch_relative cnz,ite_eq_left (show z ∈ support c from used)]
    have bOn (z : Nat) (used : z ∈ s) : relative b z = fill (d,c) z := by
      change relative (patch (support c) (fill (d,c)) (fun _ => false)) z = _
      rw [patch_relative cnz,ite_eq_left (show z ∈ support c from used)]
    have separation : relative a p ≠ relative b p := by simpa only [aOn p pivotIn,bOn p pivotIn] using distinct
    have interpRank := interpolate_rank place (List.nodup_eraseDups _) noZero separation
    have transport (x y : Assignment) (agreeX : ∀ z ∈ s,relative a z = x z)
        (agreeY : ∀ z ∈ s,relative b z = y z) :
        interpolate (mentions (c,d)) p (relative a) (relative b) = interpolate (mentions (c,d)) p x y := by
      unfold interpolate
      apply List.map_congr_left
      intro z hz
      have mem : z ∈ s := show z ∈ support c from scope ▸ List.mem_toFinset.mpr (List.mem_filter.mp hz).1
      rw [agreeX p pivotIn,agreeX z mem,agreeY z mem]
    rw [transport _ _ aOn bOn,size] at interpRank
    have two : rank [] (interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c))) = 2 := by omega
    exact ⟨⟨same,p,pivotIn,by simpa only [use_fill pivotIn,use_fill (same ▸ pivotIn)] using distinct⟩,
      two,line_on_scope hc hd same place distinct⟩
  · contradiction

theorem pairTwo_complete {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (sep : Separation c d) : ∃ g,pairTwo (c,d) = some g := by
  obtain ⟨same,v,hv,different⟩ := sep
  have size := (scope_check hc hd).mpr same
  have where_ : v ∈ mentions (c,d) := by
    apply List.mem_toFinset.mp
    rw [mentions_support hc hd]
    exact Finset.mem_union_left _ hv
  have diff : (fill (c,d) v != fill (d,c) v) = true := bne_iff_ne.mpr (by
    rwa [use_fill hv,use_fill (same ▸ hv)])
  cases picked : pivot (c,d) with
  | none => exact ((List.find?_eq_none.mp picked) v where_) diff |>.elim
  | some p =>
    exact ⟨interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c)),by simp [pairTwo,size,picked]⟩

theorem rank_two_union_iff {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (cnz : 0 ∉ support c) (dnz : 0 ∉ support d) :
    (∃ g,rank [] g = 2 ∧ ExactUnion c d g) ↔ Separation c d := by
  constructor
  · rintro ⟨g,two,law⟩
    have eq := affine_union_needs_equal_scope hc hd cnz dnz law
    refine ⟨eq,?_⟩
    by_contra no
    have same (v : Nat) (used : v ∈ support c) : pattern c v = pattern d v := by
      by_contra diff
      exact no ⟨v,used,diff⟩
    have pins (a : Assignment) : (make c).Holds a ↔ (make d).Holds a := by
      rw [make_pins hc,make_pins hd,← eq]
      exact forall₂_congr fun v hv => by rw [same v hv]
    let a := patch (support c) (pattern c) (fun _ => false)
    have on := (make_pins hc a).mpr (fun v hv => by simp [a,patch_relative cnz,hv])
    have live : XORSAT.Satisfiable g := ⟨a,(law a).mpr (Or.inl on)⟩
    have equal := rank_equivalent live (fun a => (law a).trans
      ⟨fun h => h.elim id (pins a).mpr,Or.inl⟩)
    rw [two,make_rank_three hc cnz] at equal
    contradiction
  · intro sep
    obtain ⟨g,hit⟩ := pairTwo_complete hc hd sep
    exact ⟨g,(pairTwo_sound hc hd cnz hit).2⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair

