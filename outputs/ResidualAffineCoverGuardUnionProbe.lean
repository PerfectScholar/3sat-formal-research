import ResidualAffineCoverGuardRankTwoUnion

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query strip)
open AffineRelativeBasis (holds_append select select_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (sums sums_represent value_zero value_xor)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make)
open DistinctSupports (support)

set_option maxRecDepth 11800
set_option maxHeartbeats 900000

abbrev UnionInput := Equations × (Equations × Equations)

def Ready (p : UnionInput) : Prop :=
  XORSAT.Satisfiable (p.2.1 ++ p.1) ∧ XORSAT.Satisfiable (p.2.2 ++ p.1) ∧
    rank p.1 p.2.1 = 2 ∧ rank p.1 p.2.2 = 2 ∧
    ¬ XORSAT.Satisfiable ((p.2.1 ++ p.2.2) ++ p.1)

def readyUnion (p : UnionInput) : Bool :=
  XORSAT.solve (p.2.1 ++ p.1) && XORSAT.solve (p.2.2 ++ p.1) &&
    (rank p.1 p.2.1 == 2) && (rank p.1 p.2.2 == 2) &&
    !XORSAT.solve ((p.2.1 ++ p.2.2) ++ p.1)

def candidateRows (p : UnionInput) : Equations :=
  sums ((select p.1 p.2.1).take 2)

def acceptsRow (p : UnionInput) (e : Eqn) : Bool :=
  !AffineWidthTwo.implies (p.1,e) && AffineWidthTwo.implies (p.2.2 ++ p.1,e)

def findUnion (p : UnionInput) : Option Eqn :=
  if readyUnion p then (candidateRows p).find? (acceptsRow p) else none

def fusePair (q : Query) (p : Equations × Equations) : Query :=
  (findUnion (q.1,p)).elim q fun e =>
    (q.1 ++ [AffineWidthTwo.negate e],strip (strip q.2 p.1) p.2)

theorem readyUnion_exact (p : UnionInput) : readyUnion p = true ↔ Ready p := by
  simp only [readyUnion,Ready,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    and_assoc,beq_iff_eq,XORSAT.solve_eq_true_iff]

theorem acceptsRow_exact (p : UnionInput) (e : Eqn) :
    acceptsRow p e = true ↔
      (¬ ∀ a : Assignment,p.1.Holds a → e.Holds a) ∧
      (∀ a : Assignment,p.1.Holds a → p.2.2.Holds a → e.Holds a) := by
  simp only [acceptsRow,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    AffineWidthTwo.implies_exact,holds_append]
  tauto

private theorem sums_sound {rows : Equations} {a : Assignment} (on : rows.Holds a)
    {e : Eqn} (listed : e ∈ sums rows) : e.Holds a := by
  induction rows generalizing e with
  | nil =>
    have eq := List.mem_singleton.mp listed
    subst e
    simp [AffineEquation.Holds,Bool.zero_eq_false]
  | cons r rest ih =>
    have top := on r (by simp)
    have tail : AffineSystem.Holds rest a := fun x hx => on x (by simp [hx])
    rw [sums] at listed
    rcases List.mem_append.mp listed with old | combined
    · exact ih tail old
    · obtain ⟨x,seen,rfl⟩ := List.mem_map.mp combined
      have h := ih tail seen
      apply (value_zero ..).mp
      rw [value_xor,(value_zero ..).mpr top,(value_zero ..).mpr h]
      rfl

theorem findUnion_exact {p : UnionInput} {e : Eqn} (hit : findUnion p = some e) :
    Ready p ∧ UnionEquation p.1 p.2.1 p.2.2 e ∧ ¬ (∀ a : Assignment,p.1.Holds a → e.Holds a) := by
  unfold findUnion at hit
  split at hit
  · rename_i ready
    have facts := (readyUnion_exact p).mp ready
    obtain ⟨leftLive,rightLive,twoC,twoD,apart⟩ := facts
    have chosen := List.mem_of_find?_eq_some hit
    obtain ⟨proper,right⟩ := (acceptsRow_exact p e).mp (List.find?_some hit)
    have left (a : Assignment) (base : p.1.Holds a) (deny : p.2.1.Holds a) : e.Holds a := by
      have selected := (select_exact p.1 p.2.1 a base).mpr deny
      change e ∈ sums ((select p.1 p.2.1).take 2) at chosen
      rw [List.take_of_length_le (show (select p.1 p.2.1).length ≤ 2 from twoC.le)] at chosen
      exact sums_sound selected chosen
    exact ⟨⟨leftLive,rightLive,twoC,twoD,apart⟩,
      union_of_two_rank_two leftLive rightLive twoC twoD apart proper left right,proper⟩
  · contradiction

theorem findUnion_complete {p : UnionInput} (ready : Ready p) {e : Eqn}
    (law : UnionEquation p.1 p.2.1 p.2.2 e)
    (proper : ¬ ∀ a : Assignment,p.1.Holds a → e.Holds a) :
    ∃ r,findUnion p = some r := by
  have yes := (readyUnion_exact p).mpr ready
  let chosen := select p.1 p.2.1
  have known : XORSAT.Satisfiable (chosen ++ p.1) := by
    obtain ⟨a,on⟩ := ready.1
    obtain ⟨c,base⟩ := (holds_append ..).mp on
    exact ⟨a,(holds_append ..).mpr ⟨(select_exact p.1 p.2.1 a base).mpr c,base⟩⟩
  have implied (a : Assignment) (base : p.1.Holds a) (hit : chosen.Holds a) : e.Holds a :=
    (law a base).mpr (Or.inl ((select_exact p.1 p.2.1 a base).mp hit))
  obtain ⟨r,present,same⟩ := sums_represent known implied
  have agree (a : Assignment) (base : p.1.Holds a) : r.Holds a ↔ e.Holds a := by
    rw [← value_zero r a,← value_zero e a,same a base]
  have candidates : r ∈ candidateRows p := by
    unfold candidateRows
    rw [List.take_of_length_le (show (select p.1 p.2.1).length ≤ 2 from ready.2.2.1.le)]
    exact present
  have test : acceptsRow p r = true := (acceptsRow_exact p r).mpr
    ⟨fun all => proper (fun a on => (agree a on).mp (all a on)),
      fun a on dOn => (agree a on).mpr ((law a on).mpr (Or.inr dOn))⟩
  cases hit : findUnion p with
  | some k => exact ⟨k,rfl⟩
  | none =>
    have absent : (candidateRows p).find? (acceptsRow p) = none := by
      simpa [findUnion,yes] using hit
    exact ((List.find?_eq_none.mp absent r candidates) test).elim

theorem findUnion_none_of_stable {base c d : Equations}
    (cLive : XORSAT.Satisfiable (c ++ base)) (dLive : XORSAT.Satisfiable (d ++ base))
    (largeC : 1 < rank base c) (largeD : 1 < rank base d) :
    findUnion (base,(c,d)) = none ↔ ¬ ∃ e,UnionEquation base c d e := by
  constructor
  · intro no
    rintro ⟨e,law⟩
    obtain ⟨twoC,twoD,apart,proper⟩ := stable_union_ranks cLive dLive largeC largeD law
    obtain ⟨r,found⟩ := findUnion_complete (p := (base,(c,d))) ⟨cLive,dLive,twoC,twoD,apart⟩ law proper
    rw [no] at found
    contradiction
  · intro no
    cases hit : findUnion (base,(c,d)) with
    | none => rfl
    | some e => exact (no ⟨e,(findUnion_exact hit).2.1⟩).elim

theorem active_pairFour_is_found {c d : Clause Nat}
    (cShape : c.IsExactThreeDistinct) (dShape : d.IsExactThreeDistinct)
    (cWidth : (support c).card = 3) (dWidth : (support d).card = 3)
    (cnz : 0 ∉ support c) (dnz : 0 ∉ support d)
    {base g : Equations} (hit : pairFour (c,d) = some g)
    (largeC : XORSAT.Satisfiable (make c ++ base) → 1 < rank base (make c))
    (largeD : XORSAT.Satisfiable (make d ++ base) → 1 < rank base (make d))
    (live : XORSAT.Satisfiable (g ++ base)) (thin : rank base g ≤ 1) :
    ∃ e,findUnion (base,(make c,make d)) = some e := by
  obtain ⟨one,twoC,twoD,cLive,dLive,⟨e,law,proper⟩,apart⟩ :=
    pairFour_activation cShape dShape cWidth dWidth cnz dnz hit largeC largeD live thin
  exact findUnion_complete (p := (base,(make c,make d))) ⟨cLive,dLive,twoC,twoD,apart⟩ law proper

private theorem strip_membership (ds : List Equations) (member target : Equations) :
    member ∈ strip ds target ↔ member ∈ ds ∧ member ≠ target := by
  simp [strip]

theorem fusePair_exact {q : Query} {c d : Equations} (hc : c ∈ q.2) (hd : d ∈ q.2)
    (a : Assignment) : AffineCoverClosure.Holds (fusePair q (c,d)) a ↔ AffineCoverClosure.Holds q a := by
  cases found : findUnion (q.1,(c,d)) with
  | none => simp [fusePair,found]
  | some e =>
    have law := (findUnion_exact found).2.1
    simp only [fusePair,found,Option.elim_some,AffineCoverClosure.Holds,holds_append]
    constructor
    · rintro ⟨⟨base,added⟩,keeps⟩
      refine ⟨base,?_⟩
      have outside := (AffineWidthTwo.negate_exact e a).mp (added (AffineWidthTwo.negate e) (by simp))
      intro x used
      by_cases xc : x = c
      · exact fun hx => outside ((law a base).mpr (Or.inl (xc ▸ hx)))
      · by_cases xd : x = d
        · exact fun hx => outside ((law a base).mpr (Or.inr (xd ▸ hx)))
        · exact keeps x ((strip_membership ..).mpr ⟨(strip_membership ..).mpr ⟨used,xc⟩,xd⟩)
    · rintro ⟨base,old⟩
      have outside : ¬ e.Holds a := fun eOn =>
        ((law a base).mp eOn).elim (old c hc) (old d hd)
      have added : AffineSystem.Holds [AffineWidthTwo.negate e] a := by
        simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using outside
      exact ⟨⟨base,added⟩,fun x used => old x ((strip_membership ..).mp ((strip_membership ..).mp used).1).1⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
