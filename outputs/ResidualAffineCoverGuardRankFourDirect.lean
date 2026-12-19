import ResidualAffineCoverGuardRankFourLine
import ResidualAffineCoverGuardResynthesizeScan
import ResidualAffineCoverGuardTrailPath

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (holds_append select_minimal)
open DistinctSupports (support support_mem)
open Linear (Nonzero query Pins pattern patch patch_relative make_pins pin_row)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross)

set_option maxRecDepth 12500
set_option maxHeartbeats 3200000

def touch (c : Clause Nat) (v : Nat) : Bool := c.any fun l => l.1 == v

def fill (p : ParentPair) (v : Nat) : Bool :=
  if touch p.1 v then pattern p.1 v else !(pattern p.2 v)

def pivot (p : ParentPair) : Option Nat :=
  (mentions p).find? fun v => fill p v != fill (p.2,p.1) v

def pairFour (p : ParentPair) : Option Equations :=
  if (mentions p).length == 5 then
    (pivot p).map fun v => interpolate (mentions p) v (fill p) (fill (p.2,p.1))
  else none

def findFour (f : CNF Nat) : Option Equations := (cross f).findSome? pairFour

def addFour (f : CNF Nat) : Query :=
  let q := query f
  (findFour f).elim q fun h => (q.1,h :: q.2)

def FreshFour (f : CNF Nat) (h : Equations) : Prop :=
  rank [] h = 4 ∧ XORSAT.Satisfiable h ∧ impossible (query f) h = true ∧
    ∀ c ∈ f, ¬ Entails h (make c)

theorem touch_exact (c : Clause Nat) (v : Nat) : touch c v = true ↔ v ∈ support c := by
  simp only [touch,List.any_eq_true,beq_iff_eq,support_mem]

private theorem fill_fixed {c d : Clause Nat} {a : Assignment}
    (cShape : c.IsExactThreeDistinct) (on : Pins (support c ∪ support d) (fill (c,d)) a) :
    (make c).Holds a := by
  apply (make_pins cShape a).mpr
  intro v hv
  simpa only [fill,(touch_exact c v).mpr hv,ite_true] using on v (Finset.mem_union_left _ hv)

private theorem side_name {c d : Clause Nat} (width : (support c).card = 3)
    (meet : (support c ∩ support d).card = 1) : ∃ v ∈ support c,v ∉ support d := by
  have eq := Finset.card_sdiff_add_card_inter (support c) (support d)
  have nonempty : (support c \ support d).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := nonempty
  exact ⟨v,(Finset.mem_sdiff.mp hv).1,(Finset.mem_sdiff.mp hv).2⟩

private theorem fill_avoids {c d : Clause Nat} {a : Assignment}
    (dShape : d.IsExactThreeDistinct) (on : Pins (support c ∪ support d) (fill (c,d)) a)
    (outside : ∃ v ∈ support d,v ∉ support c) : ¬ (make d).Holds a := by
  obtain ⟨v,hd,hc⟩ := outside
  have off : touch c v = false := Bool.eq_false_of_not_eq_true (fun hit => hc ((touch_exact c v).mp hit))
  intro h
  have same := (make_pins dShape a).mp h v hd
  have wrong := on v (Finset.mem_union_right _ hd)
  simp only [fill,off,Bool.false_eq_true,ite_false,same] at wrong
  have clash : ∀ x : Bool,x ≠ !x := by decide
  exact clash _ wrong

theorem pairFour_found {c d : Clause Nat} (cShape : c.IsExactThreeDistinct)
    (dShape : d.IsExactThreeDistinct) (width : (support c).card = 3)
    (meet : (support c ∩ support d).card = 1) (span : (mentions (c,d)).length = 5) :
    ∃ g,pairFour (c,d) = some g := by
  obtain ⟨v,hc,hd⟩ := side_name width meet
  have vScope : v ∈ mentions (c,d) := by
    apply List.mem_toFinset.mp
    rw [mentions_support cShape dShape]
    exact Finset.mem_union_left _ hc
  have one := (touch_exact c v).mpr hc
  have zero : touch d v = false := Bool.eq_false_of_not_eq_true (fun used => hd ((touch_exact d v).mp used))
  have separates : (fill (c,d) v != fill (d,c) v) = true := by
    simp only [fill,one,zero,ite_true,ite_false,Bool.false_eq_true,bne_iff_ne]
    have different : ∀ x : Bool,x ≠ !x := by decide
    exact different _
  cases choice : pivot (c,d) with
  | none =>
    exact ((List.find?_eq_none.mp choice) v vScope separates).elim
  | some p =>
    refine ⟨interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c)),?_⟩
    simp [pairFour,span,choice]

theorem pairFour_shape {c d : Clause Nat} {g : Equations}
    (cShape : c.IsExactThreeDistinct) (dShape : d.IsExactThreeDistinct)
    (cWidth : (support c).card = 3) (dWidth : (support d).card = 3)
    (cnz : 0 ∉ support c) (dnz : 0 ∉ support d) (hit : pairFour (c,d) = some g) :
    rank [] g = 4 ∧ ∃ p : Nat, ∃ a b : Assignment,
      p ∈ support c ∪ support d ∧ relative a p ≠ relative b p ∧
      (make c).Holds a ∧ ¬ (make d).Holds a ∧ (make d).Holds b ∧ ¬ (make c).Holds b ∧
      ∀ t : Assignment,g.Holds t ↔
        Pins (support c ∪ support d) (relative a) t ∨ Pins (support c ∪ support d) (relative b) t := by
  unfold pairFour at hit
  split at hit
  · rename_i width
    have five : (mentions (c,d)).length = 5 := beq_iff_eq.mp width
    obtain ⟨p,pick,rfl⟩ := Option.map_eq_some_iff.mp hit
    change pivot (c,d) = some p at pick
    have used := List.mem_of_find?_eq_some pick
    have diff : fill (c,d) p ≠ fill (d,c) p := bne_iff_ne.mp (List.find?_some (p := fun v =>
      fill (c,d) v != fill (d,c) v) pick)
    let s := support c ∪ support d
    have mentionsEq := mentions_support cShape dShape
    have unique : (mentions (c,d)).Nodup := List.nodup_eraseDups _
    have sSize : s.card = 5 := by
      have eq := List.toFinset_card_of_nodup unique
      rw [mentionsEq,five] at eq
      exact eq
    have common : (support c ∩ support d).card = 1 := by
      have eq := Finset.card_union_add_card_inter (support c) (support d)
      change s.card + (support c ∩ support d).card = _ at eq
      omega
    have noZero : 0 ∉ s := fun has => (Finset.mem_union.mp has).elim cnz dnz
    have pivotIn : p ∈ s := by
      change p ∈ support c ∪ support d
      rw [← mentionsEq]
      exact List.mem_toFinset.mpr used
    let a := patch s (fill (c,d)) (fun _ => false)
    let b := patch s (fill (d,c)) (fun _ => false)
    have aPins : Pins s (fill (c,d)) a := fun v hv => by simp [a,patch_relative noZero,hv]
    have bPins : Pins s (fill (d,c)) b := fun v hv => by simp [b,patch_relative noZero,hv]
    have other : (support d ∩ support c).card = 1 := by rwa [Finset.inter_comm]
    have leftBad := fill_fixed cShape aPins
    have leftOff := fill_avoids dShape aPins (side_name dWidth other)
    have bFlip : Pins (support d ∪ support c) (fill (d,c)) b := by simpa [s,Finset.union_comm] using bPins
    have rightBad := fill_fixed dShape bFlip
    have rightOff := fill_avoids cShape bFlip (side_name cWidth common)
    have separated : relative a p ≠ relative b p := by
      simpa only [aPins p pivotIn,bPins p pivotIn] using diff
    have view (t : Assignment) : (interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c))).Holds t ↔
        Pins s (relative a) t ∨ Pins s (relative b) t := by
      rw [interpolate_exact used diff,mentionsEq]
      have agree (values : Assignment) {x : Assignment} (bits : Pins s values x) :
          Pins s values t ↔ Pins s (relative x) t := by
        unfold Pins
        exact forall₂_congr fun v hv => by rw [bits v hv]
      exact (agree _ aPins).or (agree _ bPins)
    have sameLine (t : Assignment) :
        (interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c))).Holds t ↔
          (interpolate (mentions (c,d)) p (relative a) (relative b)).Holds t := by
      rw [view,interpolate_exact used separated,mentionsEq]
    have live : XORSAT.Satisfiable (interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c))) :=
      ⟨a,(view a).mpr (Or.inl (fun _ _ => rfl))⟩
    have clean : 0 ∉ mentions (c,d) := by
      intro zero
      apply noZero
      change 0 ∈ support c ∪ support d
      rw [← mentionsEq]
      exact List.mem_toFinset.mpr zero
    have count := interpolate_rank used unique clean separated
    have rankEquals := rank_equivalent live sameLine
    change rank [] (interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c))) = 4 ∧ _ 
    have absolute : rank [] (interpolate (mentions (c,d)) p (fill (c,d)) (fill (d,c))) = 4 := by omega
    exact ⟨absolute,p,a,b,pivotIn,separated,leftBad,leftOff,rightBad,rightOff,view⟩
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
