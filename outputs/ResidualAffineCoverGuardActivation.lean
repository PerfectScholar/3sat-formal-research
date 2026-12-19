import ResidualAffineCoverGuardRankFourDirectSound

/-! A two-pattern denial cannot fire on a stable board unless it is
exactly the union of two live rank-two denials on that board. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select_exact select_length)
open Linear (Nonzero query Pins make_pins pin_row)
open DistinctSupports (support)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)

set_option maxRecDepth 12200
set_option maxHeartbeats 450000

def UnionEquation (base c d : Equations) (e : Eqn) : Prop :=
  ∀ a : Assignment,base.Holds a → (e.Holds a ↔ c.Holds a ∨ d.Holds a)

theorem relative_append (base c d : Equations) :
    rank base (c ++ d) = rank base c + rank (base ++ c) d := by
  have eq := absolute_append base (c ++ d)
  rw [← List.append_assoc,absolute_append (base ++ c),absolute_append base c] at eq
  omega

theorem relative_entailment {base c d : Equations} (live : XORSAT.Satisfiable (c ++ base))
    (inside : ∀ a : Assignment,base.Holds a → c.Holds a → d.Holds a) :
    rank base d ≤ rank base c ∧
      (rank base c ≤ rank base d → ∀ a : Assignment,base.Holds a → d.Holds a → c.Holds a) := by
  obtain ⟨a,on⟩ := live
  have source : XORSAT.Satisfiable (base ++ c) := ⟨a,(holds_append ..).mpr ((holds_append ..).mp on).symm⟩
  have narrower : Entails (base ++ c) (base ++ d) := fun x both =>
    let e := (holds_append ..).mp both
    (holds_append ..).mpr ⟨e.1,inside x e.1 e.2⟩
  have bounds := rank_entailment source narrower
  rw [absolute_append,absolute_append] at bounds
  refine ⟨by omega,fun reverse x onBase h => ?_⟩
  have order : rank [] base + rank base c ≤ rank [] base + rank base d := by omega
  exact ((holds_append ..).mp (bounds.2 order x ((holds_append ..).mpr ⟨onBase,h⟩))).2

theorem split_guard_fuses {base c d g : Equations} {e : Eqn}
    (largeC : XORSAT.Satisfiable (c ++ base) → 1 < rank base c)
    (largeD : XORSAT.Satisfiable (d ++ base) → 1 < rank base d)
    (live : XORSAT.Satisfiable (g ++ base)) (thin : rank base g ≤ 1)
    (left : ∀ a : Assignment,base.Holds a → g.Holds a → e.Holds a → c.Holds a)
    (right : ∀ a : Assignment,base.Holds a → g.Holds a → ¬ e.Holds a → d.Holds a) :
    rank base g = 1 ∧ rank base c = 2 ∧ rank base d = 2 ∧
      XORSAT.Satisfiable (c ++ base) ∧ XORSAT.Satisfiable (d ++ base) ∧
      (∀ a : Assignment,base.Holds a → (g.Holds a ↔ c.Holds a ∨ d.Holds a)) ∧
      ¬ XORSAT.Satisfiable ((c ++ d) ++ base) := by
  let leftBoard := g ++ [e]
  let rightBoard := g ++ [AffineWidthTwo.negate e]
  have leftLaw (a : Assignment) : leftBoard.Holds a ↔ g.Holds a ∧ e.Holds a := by
    change (g ++ [e]).Holds a ↔ _
    rw [holds_append]
    simp only [AffineSystem.Holds,List.forall_mem_singleton]
  have rightLaw (a : Assignment) : rightBoard.Holds a ↔ g.Holds a ∧ ¬ e.Holds a := by
    change (g ++ [AffineWidthTwo.negate e]).Holds a ↔ _
    rw [holds_append]
    simp only [AffineSystem.Holds,List.forall_mem_singleton,AffineWidthTwo.negate_exact]
  have leftLive : XORSAT.Satisfiable (leftBoard ++ base) := by
    by_contra absent
    have toD (a : Assignment) (on : base.Holds a) (gOn : g.Holds a) : d.Holds a := by
      apply right a on gOn
      exact fun side => absent ⟨a,(holds_append ..).mpr ⟨(leftLaw a).mpr ⟨gOn,side⟩,on⟩⟩
    obtain ⟨a,aOn⟩ := live
    obtain ⟨onG,onBase⟩ := (holds_append ..).mp aOn
    have there : XORSAT.Satisfiable (d ++ base) := ⟨a,(holds_append ..).mpr ⟨toD a onBase onG,onBase⟩⟩
    have high := largeD there
    have small := (relative_entailment ⟨a,aOn⟩ toD).1
    omega
  have rightLive : XORSAT.Satisfiable (rightBoard ++ base) := by
    by_contra absent
    have toC (a : Assignment) (on : base.Holds a) (gOn : g.Holds a) : c.Holds a := by
      apply left a on gOn
      by_contra off
      exact absent ⟨a,(holds_append ..).mpr ⟨(rightLaw a).mpr ⟨gOn,off⟩,on⟩⟩
    obtain ⟨a,aOn⟩ := live
    obtain ⟨onG,onBase⟩ := (holds_append ..).mp aOn
    have there : XORSAT.Satisfiable (c ++ base) := ⟨a,(holds_append ..).mpr ⟨toC a onBase onG,onBase⟩⟩
    have high := largeC there
    have small := (relative_entailment ⟨a,aOn⟩ toC).1
    omega
  have cContains (a : Assignment) (on : base.Holds a) (leftOn : leftBoard.Holds a) : c.Holds a :=
    left a on ((leftLaw a).mp leftOn).1 ((leftLaw a).mp leftOn).2
  have dContains (a : Assignment) (on : base.Holds a) (rightOn : rightBoard.Holds a) : d.Holds a :=
    right a on ((rightLaw a).mp rightOn).1 ((rightLaw a).mp rightOn).2
  have cLive : XORSAT.Satisfiable (c ++ base) := by
    obtain ⟨a,on⟩ := leftLive
    obtain ⟨side,b⟩ := (holds_append ..).mp on
    exact ⟨a,(holds_append ..).mpr ⟨cContains a b side,b⟩⟩
  have dLive : XORSAT.Satisfiable (d ++ base) := by
    obtain ⟨a,on⟩ := rightLive
    obtain ⟨side,b⟩ := (holds_append ..).mp on
    exact ⟨a,(holds_append ..).mpr ⟨dContains a b side,b⟩⟩
  have cBig := largeC cLive
  have dBig := largeD dLive
  have leftRank : rank base leftBoard ≤ rank base g + 1 := by
    change rank base (g ++ [e]) ≤ rank base g + 1
    rw [relative_append]
    exact Nat.add_le_add_left (select_length (base ++ g) [e]) _
  have rightRank : rank base rightBoard ≤ rank base g + 1 := by
    change rank base (g ++ [AffineWidthTwo.negate e]) ≤ rank base g + 1
    rw [relative_append]
    exact Nat.add_le_add_left (select_length (base ++ g) [AffineWidthTwo.negate e]) _
  have cRank := relative_entailment leftLive cContains
  have dRank := relative_entailment rightLive dContains
  have cLaw (a : Assignment) (on : base.Holds a) :
      c.Holds a ↔ g.Holds a ∧ e.Holds a :=
    ⟨fun onC => (leftLaw a).mp (cRank.2 (by omega) a on onC),
      fun has => cContains a on ((leftLaw a).mpr has)⟩
  have dLaw (a : Assignment) (on : base.Holds a) :
      d.Holds a ↔ g.Holds a ∧ ¬ e.Holds a :=
    ⟨fun onD => (rightLaw a).mp (dRank.2 (by omega) a on onD),
      fun has => dContains a on ((rightLaw a).mpr has)⟩
  refine ⟨by omega,by omega,by omega,cLive,dLive,?_,?_⟩
  · intro a on
    rw [cLaw a on,dLaw a on]
    tauto
  · rintro ⟨a,on⟩
    obtain ⟨⟨badC,badD⟩,b⟩ := (holds_append ..).mp on |>.imp (holds_append ..).mp id
    exact ((dLaw a b).mp badD).2 ((cLaw a b).mp badC).2

private theorem pins_force_clause {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    {s : Finset Nat} {a b : Assignment} (inS : support c ⊆ s)
    (pins : Pins s (relative a) b) (bad : (make c).Holds a) : (make c).Holds b :=
  (make_pins shape b).mpr (fun v hv =>
    (pins v (inS hv)).trans ((make_pins shape a).mp bad v hv))

theorem pairFour_activation {c d : Clause Nat}
    (cShape : c.IsExactThreeDistinct) (dShape : d.IsExactThreeDistinct)
    (cWidth : (support c).card = 3) (dWidth : (support d).card = 3)
    (cnz : 0 ∉ support c) (dnz : 0 ∉ support d)
    {base g : Equations} (hit : pairFour (c,d) = some g)
    (largeC : XORSAT.Satisfiable (make c ++ base) → 1 < rank base (make c))
    (largeD : XORSAT.Satisfiable (make d ++ base) → 1 < rank base (make d))
    (live : XORSAT.Satisfiable (g ++ base)) (thin : rank base g ≤ 1) :
    rank base g = 1 ∧ rank base (make c) = 2 ∧ rank base (make d) = 2 ∧
      XORSAT.Satisfiable (make c ++ base) ∧ XORSAT.Satisfiable (make d ++ base) ∧
      (∃ e,UnionEquation base (make c) (make d) e ∧ ¬ (∀ a : Assignment,base.Holds a → e.Holds a)) ∧
      ¬ XORSAT.Satisfiable ((make c ++ make d) ++ base) := by
  obtain ⟨_,p,a,b,scope,sep,cOn,_,dOn,_,law⟩ :=
    pairFour_shape cShape dShape cWidth dWidth cnz dnz hit
  let e₀ : Eqn := ⟨[0,p],relative a p⟩
  have first (t : Assignment) (_ : base.Holds t) (on : g.Holds t) (side : e₀.Holds t) :
      (make c).Holds t := by
    have bit := (pin_row ..).mp side
    rcases (law t).mp on with cView | dView
    · exact pins_force_clause cShape Finset.subset_union_left cView cOn
    · exact (sep (bit.symm.trans (dView p scope))).elim
  have second (t : Assignment) (_ : base.Holds t) (on : g.Holds t) (side : ¬ e₀.Holds t) :
      (make d).Holds t := by
    rcases (law t).mp on with cView | dView
    · exact (side ((pin_row ..).mpr (cView p scope))).elim
    · exact pins_force_clause dShape Finset.subset_union_right dView dOn
  obtain ⟨one,rankC,rankD,cLive,dLive,law,apart⟩ := split_guard_fuses largeC largeD live thin first second
  obtain ⟨e,chosen⟩ := List.length_eq_one_iff.mp one
  have eLaw (t : Assignment) (board : base.Holds t) : e.Holds t ↔ g.Holds t := by
    have eq := AffineRelativeBasis.select_exact base g t board
    simpa [chosen,AffineSystem.Holds] using eq
  have proper : ¬ (∀ a : Assignment,base.Holds a → e.Holds a) := by
    intro every
    have zero := (rank_zero_iff live).mpr (fun a on => (eLaw a on).mp (every a on))
    omega
  exact ⟨one,rankC,rankD,cLive,dLive,⟨e,fun t board => (eLaw t board).trans (law t board),proper⟩,apart⟩

def PairStable (ds : List Equations) (b : Equations) : Prop :=
  AffineCoverClosure.Stable ds b ∧
    ∀ c ∈ ds, ∀ d ∈ ds,XORSAT.Satisfiable (c ++ b) → XORSAT.Satisfiable (d ++ b) →
      ¬ ∃ e,UnionEquation b c d e

theorem pairFour_stable_on_pair_fixed {f : CNF Nat}
    (linear : HornPair.LinearThree f) (nz : Nonzero f) {b g : Equations}
    (fixed : PairStable (query f).2 b) (hit : findFour f = some g) :
    AffineCoverClosure.Stable (g :: (query f).2) b := by
  intro rows used live
  rcases List.mem_cons.mp used with rfl | prior
  · obtain ⟨p,chose,result⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨c,hc,rest⟩ := List.mem_flatMap.mp chose
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp rest
    have cHere : make c ∈ (query f).2 := List.mem_map_of_mem hc
    have dHere : make d ∈ (query f).2 := List.mem_map_of_mem hd
    have shape := CoveredPivot.Linear.exact_three linear
    change 1 < rank b rows
    by_contra tooSmall
    obtain ⟨_,_,_,cLive,dLive,⟨e,eq,_⟩,_⟩ :=
      pairFour_activation (shape c hc) (shape d hd) (linear.1 c hc).2 (linear.1 d hd).2
        (nz c hc) (nz d hd) result (fixed.1 _ cHere) (fixed.1 _ dHere) live (by omega)
    exact fixed.2 _ cHere _ dHere cLive dLive ⟨e,eq⟩
  · exact fixed.1 rows prior live

theorem pair_fixed_board_kept {f : CNF Nat}
    (linear : HornPair.LinearThree f) (nz : Nonzero f) {b g : Equations}
    (fixed : PairStable (query f).2 b) (hit : findFour f = some g) (a : Assignment) :
    (AffineCoverClosure.close (b,g :: (query f).2)).1.Holds a ↔ b.Holds a := by
  let q : AffineCoverLeaf.Query := (b,g :: (query f).2)
  exact ⟨(AffineCoverClosure.round_invariants q q.2.length).1 a,
    AffineCoverClosure.close_greatest q (fun _ h => h) (pairFour_stable_on_pair_fixed linear nz fixed hit) a⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
