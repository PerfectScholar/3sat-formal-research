import ResidualAffineCoverGuardActivation
import ResidualAffinePhaseMaskDenialSpan

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select_exact select_length)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (value_zero value_one value_mix)

set_option maxRecDepth 11000
set_option maxHeartbeats 520000

private theorem says_one {base rows : Equations} (one : rank base rows = 1) :
    ∃ p : Eqn,∀ a : Assignment,base.Holds a → (p.Holds a ↔ rows.Holds a) := by
  obtain ⟨p,he⟩ := List.length_eq_one_iff.mp one
  refine ⟨p,fun a on => ?_⟩
  have eq := select_exact base rows a on
  rw [he] at eq
  simpa [AffineSystem.Holds] using eq

private theorem no_overlap {base c d : Equations}
    (apart : ¬ XORSAT.Satisfiable ((c ++ d) ++ base)) {a : Assignment}
    (baseOn : base.Holds a) (other : d.Holds a) : ¬ c.Holds a := fun on =>
  apart ⟨a,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨on,other⟩,baseOn⟩⟩

theorem disjoint_halves_partition {base c d : Equations}
    (leftLive : XORSAT.Satisfiable (c ++ base)) (rightLive : XORSAT.Satisfiable (d ++ base))
    (leftRank : rank base c = 1) (rightRank : rank base d = 1)
    (apart : ¬ XORSAT.Satisfiable ((c ++ d) ++ base)) (a : Assignment) (on : base.Holds a) :
    c.Holds a ∨ d.Holds a := by
  obtain ⟨p,left⟩ := says_one leftRank
  obtain ⟨q,right⟩ := says_one rightRank
  obtain ⟨x,xHere⟩ := leftLive
  obtain ⟨y,yHere⟩ := rightLive
  obtain ⟨xC,xOn⟩ := (holds_append ..).mp xHere
  obtain ⟨yD,yOn⟩ := (holds_append ..).mp yHere
  by_contra absent
  have pX := (left x xOn).mpr xC
  have qY := (right y yOn).mpr yD
  have pY : ¬ p.Holds y := fun yes => no_overlap apart yOn yD ((left y yOn).mp yes)
  have qX : ¬ q.Holds x := fun yes => no_overlap apart xOn ((right x xOn).mp yes) xC
  have pA : ¬ p.Holds a := fun yes => absent (Or.inl ((left a on).mp yes))
  have qA : ¬ q.Holds a := fun yes => absent (Or.inr ((right a on).mp yes))
  let mid : Assignment := fun v => x v + y v + a v
  have midOn : base.Holds mid := AffineWidthTwo.mix3 xOn yOn on
  have withP : p.Holds mid := by
    apply (value_zero ..).mp
    rw [value_mix,(value_zero ..).mpr pX,(value_one ..).mpr pY,(value_one ..).mpr pA]
    rfl
  have withQ : q.Holds mid := by
    apply (value_zero ..).mp
    rw [value_mix,(value_one ..).mpr qX,(value_zero ..).mpr qY,(value_one ..).mpr qA]
    rfl
  exact no_overlap apart midOn ((right mid midOn).mp withQ) ((left mid midOn).mp withP)

private theorem halve_rank_two {base c : Equations} {e : Eqn}
    (live : XORSAT.Satisfiable (c ++ base)) (two : rank base c = 2) (rankE : rank base [e] = 1)
    (contains : ∀ a : Assignment,base.Holds a → c.Holds a → e.Holds a) :
    XORSAT.Satisfiable (c ++ ([e] ++ base)) ∧ rank ([e] ++ base) c = 1 := by
  have inner (a : Assignment) (bc : (c ++ base).Holds a) : AffineSystem.Holds [e] a := by
    obtain ⟨own,board⟩ := (holds_append ..).mp bc
    simpa [AffineSystem.Holds] using contains a board own
  obtain ⟨a,aOn⟩ := live
  obtain ⟨inC,inB⟩ := (holds_append ..).mp aOn
  have both : XORSAT.Satisfiable (c ++ ([e] ++ base)) :=
    ⟨a,(holds_append ..).mpr ⟨inC,(holds_append ..).mpr ⟨inner a aOn,inB⟩⟩⟩
  have other : XORSAT.Satisfiable ([e] ++ (c ++ base)) := ⟨a,(holds_append ..).mpr ⟨inner a aOn,aOn⟩⟩
  have full := chain both
  rw [(rank_zero_iff other).mpr inner,rankE,two] at full
  exact ⟨both,by omega⟩

theorem union_of_two_rank_two {base c d : Equations} {e : Eqn}
    (leftLive : XORSAT.Satisfiable (c ++ base)) (rightLive : XORSAT.Satisfiable (d ++ base))
    (leftRank : rank base c = 2) (rightRank : rank base d = 2)
    (apart : ¬ XORSAT.Satisfiable ((c ++ d) ++ base))
    (proper : ¬ ∀ a : Assignment,base.Holds a → e.Holds a)
    (left : ∀ a : Assignment,base.Holds a → c.Holds a → e.Holds a)
    (right : ∀ a : Assignment,base.Holds a → d.Holds a → e.Holds a) :
    UnionEquation base c d e := by
  have hasLeft := leftLive
  obtain ⟨x,xHere⟩ := hasLeft
  obtain ⟨xC,xBase⟩ := (holds_append ..).mp xHere
  have eLive : XORSAT.Satisfiable ([e] ++ base) :=
    ⟨x,(holds_append ..).mpr ⟨by simpa [AffineSystem.Holds] using left x xBase xC,xBase⟩⟩
  have nonzero : rank base [e] ≠ 0 := fun zero => proper (fun t on =>
    ((rank_zero_iff eLive).mp zero t on) e (by simp))
  have rankE : rank base [e] = 1 := by
    have le : rank base [e] ≤ 1 := select_length _ _
    omega
  obtain ⟨leftHalf,lc⟩ := halve_rank_two leftLive leftRank rankE left
  obtain ⟨rightHalf,rd⟩ := halve_rank_two rightLive rightRank rankE right
  have halfApart : ¬ XORSAT.Satisfiable ((c ++ d) ++ ([e] ++ base)) := by
    rintro ⟨a,both⟩
    obtain ⟨cd,half⟩ := (holds_append ..).mp both
    exact apart ⟨a,(holds_append ..).mpr ⟨cd,((holds_append ..).mp half).2⟩⟩
  intro a on
  constructor
  · intro eOn
    exact disjoint_halves_partition leftHalf rightHalf lc rd halfApart a
      ((holds_append ..).mpr ⟨by simpa [AffineSystem.Holds] using eOn,on⟩)
  · exact fun union => union.elim (left a on) (right a on)

/-- The two pieces of an affine union select opposite sides of some
equation from the first piece. -/
theorem stable_union_ranks {base c d : Equations} {e : Eqn}
    (liveC : XORSAT.Satisfiable (c ++ base)) (_liveD : XORSAT.Satisfiable (d ++ base))
    (largeC : 1 < rank base c) (largeD : 1 < rank base d)
    (exactUnion : UnionEquation base c d e) :
    rank base c = 2 ∧ rank base d = 2 ∧
      ¬ XORSAT.Satisfiable ((c ++ d) ++ base) ∧
      ¬ (∀ a : Assignment,base.Holds a → e.Holds a) := by
  classical
  let half : Equations := [e] ++ base
  have halfLive : XORSAT.Satisfiable ([e] ++ base) := by
    obtain ⟨a,on⟩ := liveC
    obtain ⟨denial,board⟩ := (holds_append ..).mp on
    have hit := (exactUnion a board).mpr (Or.inl denial)
    exact ⟨a,(holds_append ..).mpr ⟨by simpa [AffineSystem.Holds] using hit,board⟩⟩
  have thin : rank base [e] ≤ 1 := select_length _ _
  have union (a : Assignment) (on : half.Holds a) : c.Holds a ∨ d.Holds a := by
    obtain ⟨side,board⟩ := (holds_append ..).mp on
    exact (exactUnion a board).mp (side e (by simp))
  have missing {z : Equations} (high : 1 < rank base z) :
      ∃ a : Assignment,half.Holds a ∧ ¬ z.Holds a := by
    by_contra absent
    have forces : Entails half z := fun a on => by
      by_contra off
      exact absent ⟨a,on,off⟩
    have bound := (relative_entailment halfLive
      (fun a on unit => forces a ((holds_append ..).mpr ⟨unit,on⟩))).1
    omega
  obtain ⟨x,xOn,xOff⟩ := missing largeD
  obtain ⟨y,yOn,yOff⟩ := missing largeC
  have xC := (union x xOn).resolve_right xOff
  have yD := (union y yOn).resolve_left yOff
  simp only [AffineSystem.Holds,not_forall] at yOff
  obtain ⟨p,pMem,pY⟩ := yOff
  have pX := xC p pMem
  have first (a : Assignment) (on : half.Holds a) (pA : p.Holds a) : c.Holds a := by
    by_contra off
    have aD := (union a on).resolve_left off
    let mid : Assignment := fun v => x v + y v + a v
    have midOn := AffineWidthTwo.mix3 xOn yOn on
    have pMid : ¬ p.Holds mid := by
      apply (value_one ..).mp
      rw [value_mix,(value_zero ..).mpr pX,(value_one ..).mpr pY,(value_zero ..).mpr pA]
      rfl
    have midD := (union mid midOn).resolve_left (fun h => pMid (h p pMem))
    have recover : (fun v => y v + a v + mid v) = x := by
      funext v
      have cancel : ∀ x y z : Bool,y + z + (x+y+z) = x := by decide
      exact cancel (x v) (y v) (a v)
    have clash := AffineWidthTwo.mix3 yD aD midD
    exact xOff (recover ▸ clash)
  have second (a : Assignment) (on : half.Holds a) (pA : ¬ p.Holds a) : d.Holds a :=
    (union a on).resolve_left (fun h => pA (h p pMem))
  obtain ⟨one,twoC,twoD,_,_,_,apart⟩ :=
    split_guard_fuses (fun _ => largeC) (fun _ => largeD) halfLive thin
      (fun a b c p => first a ((holds_append ..).mpr ⟨c,b⟩) p)
      (fun a b c p => second a ((holds_append ..).mpr ⟨c,b⟩) p)
  refine ⟨twoC,twoD,apart,fun always => ?_⟩
  have entailed : Entails base [e] := fun a on => by simpa [AffineSystem.Holds] using always a on
  have zero := (rank_zero_iff halfLive).mpr entailed
  omega

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
