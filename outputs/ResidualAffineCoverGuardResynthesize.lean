import ResidualAffineCoverGuardSupportRank
import ResidualAffinePhaseMaskDenialSpan

/-! A live rank-three restriction refuted by rank-one closure is
determined by one source clause, or by a pair sharing a variable. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select select_exact select_minimal select_length)
open DistinctSupports (support)
open Linear (Nonzero query Pins make_pins)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (value_zero value_one value_mix sums sums_represent)

set_option maxRecDepth 12200
set_option maxHeartbeats 2400000

theorem active_of_not_stable {ds : List Equations} {h : Equations}
    (no : ¬ AffineCoverClosure.Stable ds h) :
    ∃ d ∈ ds,XORSAT.Satisfiable (d ++ h) ∧ rank h d ≤ 1 := by
  by_contra absent
  apply no
  intro d used live
  change 1 < rank h d
  by_contra tooLarge
  exact absent ⟨d,used,live,by omega⟩

theorem closed_alive {f : CNF Nat} {h board : Equations}
    (inside : Entails board h) (stable : AffineCoverClosure.Stable (query f).2 board)
    (live : XORSAT.Satisfiable board) : impossible (query f) h = false := by
  obtain ⟨a,on⟩ := live
  have preserved := AffineCoverClosure.close_greatest (h,(query f).2) inside stable a on
  have hits := (XORSAT.solve_eq_true_iff _).mpr ⟨a,preserved⟩
  unfold impossible
  change (!XORSAT.solve (AffineCoverClosure.close (h ++ [],(query f).2)).1) = false
  rw [List.append_nil,hits]
  rfl

theorem pinned_after_exit {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    {h : Equations} {e : Eqn}
    (presentation : AffineRelativeBasis.Presents h (make c) [e])
    {m : Assignment} (mOn : h.Holds m) (mBad : (make c).Holds m)
    {a b : Assignment} (aOn : (h ++ [AffineWidthTwo.negate e]).Holds a)
    (bOn : (h ++ [AffineWidthTwo.negate e]).Holds b) :
    Pins (support c) (relative a) b := by
  obtain ⟨ah,an⟩ := (holds_append ..).mp aOn
  obtain ⟨bh,bn⟩ := (holds_append ..).mp bOn
  have aFalse := (AffineWidthTwo.negate_exact e a).mp (an (AffineWidthTwo.negate e) (by simp))
  have bFalse := (AffineWidthTwo.negate_exact e b).mp (bn (AffineWidthTwo.negate e) (by simp))
  have mTrue := ((presentation m mOn).mpr mBad) e (by simp)
  let mix : Assignment := fun v => a v + b v + m v
  have vh : h.Holds mix := AffineWidthTwo.mix3 ah bh mOn
  have side : e.Holds mix := by
    apply (value_zero ..).mp
    rw [value_mix,(value_one ..).mpr aFalse,(value_one ..).mpr bFalse,(value_zero ..).mpr mTrue]
    rfl
  have mixBad : (make c).Holds mix := (presentation mix vh).mp (by simpa [AffineSystem.Holds] using side)
  intro v used
  have eq := ((make_pins shape mix).mp mixBad v used).trans ((make_pins shape m).mp mBad v used).symm
  have cancel : ∀ x x₀ y y₀ z z₀ : Bool,
      (((x + y + z) ^^ (x₀ + y₀ + z₀))) = (z ^^ z₀) →
      (y ^^ y₀) = (x ^^ x₀) := by decide
  exact cancel (a v) (a 0) (b v) (b 0) (m v) (m 0) eq

theorem exit_live {h rows : Equations} {e : Eqn}
    (live : XORSAT.Satisfiable (rows ++ h)) (one : rank h rows = 1)
    (presentation : AffineRelativeBasis.Presents h rows [e]) :
    XORSAT.Satisfiable (h ++ [AffineWidthTwo.negate e]) := by
  classical
  have need : ¬ Entails h rows := fun all => by
    have zero := (rank_zero_iff live).mpr all
    omega
  obtain ⟨a,miss⟩ := not_forall.mp need
  obtain ⟨inH,off⟩ := not_imp.mp miss
  have neg : (AffineWidthTwo.negate e).Holds a := (AffineWidthTwo.negate_exact ..).mpr (fun h =>
    off ((presentation a inH).mp (by simpa [AffineSystem.Holds] using h)))
  exact ⟨a,(holds_append ..).mpr ⟨inH,by simpa [AffineSystem.Holds] using neg⟩⟩

private theorem exit_avoids {h rows : Equations} {e : Eqn}
    (presentation : AffineRelativeBasis.Presents h rows [e])
    {a : Assignment} (on : (h ++ [AffineWidthTwo.negate e]).Holds a) : ¬ rows.Holds a := by
  obtain ⟨board,side⟩ := (holds_append ..).mp on
  have off := (AffineWidthTwo.negate_exact e a).mp (side (AffineWidthTwo.negate e) (by simp))
  exact fun hits => off (((presentation a board).mpr hits) e (by simp))

/-- Each possible guard is implied by one denial or by fixing the
five variables of a neighboring pair to compatible bits. -/
theorem reconstruction_with_exit {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} (size : rank [] h = 3) (live : XORSAT.Satisfiable h)
    (refuted : impossible (query f) h = true) :
    (∃ c ∈ f,∀ a : Assignment,h.Holds a ↔ (make c).Holds a) ∨
      ∃ c ∈ f,∃ d ∈ f,c ≠ d ∧ (support c ∩ support d).card = 1 ∧
        (∃ a : Assignment,h.Holds a ∧ (make d).Holds a ∧
          Entails (pinRows (support c ∪ support d) a) h) ∧
        (∃ b : Assignment, (¬ (make c).Holds b) ∧ (¬ (make d).Holds b) ∧
          Entails (pinRows (support c ∪ support d) b) h) := by
  have first : ¬ AffineCoverClosure.Stable (query f).2 h := by
    intro stable
    have stays := closed_alive (fun _ h => h) stable live
    rw [stays] at refuted
    contradiction
  obtain ⟨cRows,hcRows,cLive,cSmall⟩ := active_of_not_stable first
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hcRows
  have cShape := CoveredPivot.Linear.exact_three linear c hc
  have cRank := make_rank_three cShape (nz c hc)
  by_cases zero : rank h (make c) = 0
  · have within := (rank_zero_iff cLive).mp zero
    have back := (rank_entailment live within).2 (size.le.trans_eq cRank.symm)
    exact Or.inl ⟨c,hc,fun a => ⟨within a,back a⟩⟩
  · have one : (select h (make c)).length = 1 := by
      change rank h (make c) = 1
      omega
    obtain ⟨e,he⟩ := List.length_eq_one_iff.mp one
    have presentation : AffineRelativeBasis.Presents h (make c) [e] := by
      rw [← he]
      exact select_exact _ _
    let k := h ++ [AffineWidthTwo.negate e]
    have kInside : Entails k h := fun a hk => ((holds_append ..).mp hk).1
    have kLive : XORSAT.Satisfiable k := exit_live cLive one presentation
    have second : ¬ AffineCoverClosure.Stable (query f).2 k := by
      intro stable
      have stays := closed_alive kInside stable kLive
      rw [stays] at refuted
      contradiction
    obtain ⟨dRows,hdRows,dLive,dSmall⟩ := active_of_not_stable second
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hdRows
    obtain ⟨a,ha⟩ := dLive
    obtain ⟨dOn,kOn⟩ := (holds_append ..).mp ha
    obtain ⟨m,hm⟩ := cLive
    obtain ⟨mBad,mOn⟩ := (holds_append ..).mp hm
    have apart : c ≠ d := by
      intro eq
      subst d
      exact exit_avoids presentation kOn dOn
    let pins := pinRows (support c ∪ support d) a
    have toPins : Entails (make d ++ k) pins := by
      intro b bBoth
      obtain ⟨bD,bK⟩ := (holds_append ..).mp bBoth
      apply (pinRows_exact ..).mpr
      intro v used
      rcases Finset.mem_union.mp used with left | right
      · exact pinned_after_exit cShape presentation mOn mBad kOn bK v left
      · have shape := CoveredPivot.Linear.exact_three linear d hd
        exact ((make_pins shape b).mp bD v right).trans ((make_pins shape a).mp dOn v right).symm
    have pinnedRank : rank [] pins = (support c ∪ support d).card :=
      pinRows_rank _ _ (fun hit => (Finset.mem_union.mp hit).elim (nz c hc) (nz d hd))
    have kRank : rank [] k ≤ 4 := by
      have oneRow : rank h [AffineWidthTwo.negate e] ≤ 1 := select_length _ _
      change rank [] (h ++ [AffineWidthTwo.negate e]) ≤ 4
      rw [absolute_append,size]
      omega
    let both := make d ++ k
    have swap : ∀ a : Assignment,both.Holds a ↔ (k ++ make d).Holds a := fun a =>
      (holds_append ..).trans (and_comm.trans (holds_append ..).symm)
    have bothSize : rank [] both = rank [] k + rank k (make d) := by
      rw [rank_equivalent ⟨a,ha⟩ swap,absolute_append]
    have bothRank : rank [] both ≤ 5 := by omega
    have pinRankLe := (rank_entailment ⟨a,ha⟩ toPins).1
    change rank [] pins ≤ rank [] both at pinRankLe
    rw [pinnedRank] at pinRankLe
    have unionEq := Finset.card_union_add_card_inter (support c) (support d)
    have intersection := linear.2 c hc d hd apart
    have cWidth := (linear.1 c hc).2
    have dWidth := (linear.1 d hd).2
    have exactIntersection : (support c ∩ support d).card = 1 := by omega
    have reverseBound : rank [] both ≤ rank [] pins := by
      rw [pinnedRank]
      omega
    have fromPins : Entails pins both := (rank_entailment ⟨a,ha⟩ toPins).2 reverseBound
    have secondRank : rank k (make d) = 1 := by omega
    obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp secondRank
    have secondPresentation : AffineRelativeBasis.Presents k (make d) [r] := by
      rw [← hr]
      exact select_exact _ _
    let l := k ++ [AffineWidthTwo.negate r]
    obtain ⟨b,bOn⟩ := exit_live ⟨a,ha⟩ secondRank secondPresentation
    have bK := ((holds_append ..).mp bOn).1
    let after := pinRows (support c ∪ support d) b
    have toAfter : Entails l after := by
      intro t tOn
      have tK := ((holds_append ..).mp tOn).1
      apply (pinRows_exact ..).mpr
      intro v used
      rcases Finset.mem_union.mp used with cOnly | dOnly
      · exact pinned_after_exit cShape presentation mOn mBad bK tK v cOnly
      · exact pinned_after_exit (CoveredPivot.Linear.exact_three linear d hd)
          secondPresentation kOn dOn bOn tOn v dOnly
    have afterRank : rank [] after = (support c ∪ support d).card :=
      pinRows_rank _ _ (fun hit => (Finset.mem_union.mp hit).elim (nz c hc) (nz d hd))
    have lRank : rank [] l ≤ 5 := by
      have small : rank k [AffineWidthTwo.negate r] ≤ 1 := select_length _ _
      change rank [] (k ++ [AffineWidthTwo.negate r]) ≤ 5
      rw [absolute_append]
      omega
    have fromAfter : Entails after l :=
      (rank_entailment (a := l) (b := after) ⟨b,bOn⟩ toAfter).2 (by omega)
    exact Or.inr ⟨c,hc,d,hd,apart,exactIntersection,
      ⟨a,kInside a kOn,dOn,fun t on => kInside t ((holds_append ..).mp (fromPins t on)).2⟩,
      ⟨b,exit_avoids presentation bK,exit_avoids secondPresentation bOn,fun t on =>
        kInside t ((holds_append ..).mp (fromAfter t on)).1⟩⟩

theorem reconstruction_scope {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} (size : rank [] h = 3) (live : XORSAT.Satisfiable h)
    (refuted : impossible (query f) h = true) :
    (∃ c ∈ f,∀ a : Assignment,h.Holds a ↔ (make c).Holds a) ∨
      ∃ c ∈ f,∃ d ∈ f,c ≠ d ∧ (support c ∩ support d).card = 1 ∧
        ∃ a : Assignment,h.Holds a ∧ (make d).Holds a ∧
          Entails (pinRows (support c ∪ support d) a) h := by
  rcases reconstruction_with_exit linear nz size live refuted with first | second
  · exact Or.inl first
  · obtain ⟨c,hc,d,hd,apart,shared,before,_⟩ := second
    exact Or.inr ⟨c,hc,d,hd,apart,shared,before⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
