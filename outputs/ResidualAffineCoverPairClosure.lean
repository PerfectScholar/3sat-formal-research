import ResidualAffineCoverGuardUnionProbe

namespace CanonicalResidual.PhaseJoin.AffineCoverPairClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials strip strip_sublist strip_short)
open AffineCoverClosure (Within)
open AffineCoverGuard.Restriction (findUnion fusePair UnionEquation PairStable)
open AffineRelativeBasis (holds_append select)

set_option maxRecDepth 13500
set_option maxHeartbeats 2200000

abbrev PairMove := Equations × (Equations × Eqn)

def offerRight (q : Query) (c d : Equations) : Option (Equations × Eqn) :=
  (findUnion (q.1,(c,d))).map (d,·)

def offerLeft (q : Query) (c : Equations) : Option PairMove :=
  (q.2.findSome? (offerRight q c)).map (c,·)

def pickPair (q : Query) : Option PairMove := q.2.findSome? (offerLeft q)

def applyPair (q : Query) (p : PairMove) : Query :=
  (q.1 ++ [AffineWidthTwo.negate p.2.2],strip (strip q.2 p.1) p.2.1)

def step (q : Query) : Query :=
  if (AffineCoverClosure.pick q).isSome then AffineCoverClosure.advance q
  else (pickPair q).elim q (applyPair q)

def close (q : Query) : Query := step^[q.2.length] q

def Stopped (q : Query) : Prop :=
  AffineCoverClosure.pick q = none ∧ pickPair q = none

theorem pickPair_spec {q : Query} {p : PairMove} (hit : pickPair q = some p) :
    p.1 ∈ q.2 ∧ p.2.1 ∈ q.2 ∧ findUnion (q.1,(p.1,p.2.1)) = some p.2.2 := by
  obtain ⟨c,used,answer⟩ := List.exists_of_findSome?_eq_some hit
  change offerLeft q c = some p at answer
  obtain ⟨right,hRight,rfl⟩ := Option.map_eq_some_iff.mp answer
  obtain ⟨d,hD,answer⟩ := List.exists_of_findSome?_eq_some hRight
  change offerRight q c d = some right at answer
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp answer
  exact ⟨used,hD,found⟩

theorem no_pair (q : Query) :
    pickPair q = none ↔ ∀ c ∈ q.2, ∀ d ∈ q.2,findUnion (q.1,(c,d)) = none := by
  simp only [pickPair,offerLeft,offerRight,List.findSome?_eq_none_iff,Option.map_eq_none_iff]

theorem step_exact (q : Query) (a : Assignment) : AffineCoverClosure.Holds (step q) a ↔ AffineCoverClosure.Holds q a := by
  cases first : AffineCoverClosure.pick q with
  | some p => simpa [step,first] using AffineCoverClosure.advance_exact q a
  | none =>
    cases second : pickPair q with
    | none => simp [step,first,second]
    | some p =>
      obtain ⟨hc,hd,hit⟩ := pickPair_spec second
      simpa [step,first,second,applyPair,fusePair,hit] using
        (AffineCoverGuard.Restriction.fusePair_exact hc hd a)

theorem step_board (q : Query) : Within (step q).1 q.1 := by
  intro a on
  cases first : AffineCoverClosure.pick q with
  | some p => exact AffineCoverClosure.advance_board q a (by simpa [step,first] using on)
  | none =>
    cases second : pickPair q with
    | none => simpa [step,first,second] using on
    | some p => exact ((holds_append ..).mp (by simpa [step,first,second,applyPair] using on)).1

theorem step_sublist (q : Query) : (step q).2.Sublist q.2 := by
  cases first : AffineCoverClosure.pick q with
  | some p => simpa [step,first] using AffineCoverClosure.advance_sublist q
  | none =>
    cases second : pickPair q with
    | none => simp [step,first,second]
    | some p =>
      simpa [step,first,second,applyPair] using
        (strip_sublist (strip q.2 p.1) p.2.1).trans (strip_sublist q.2 p.1)

theorem step_removed {q : Query} {d : Equations} (src : d ∈ q.2) (gone : d ∉ (step q).2)
    {a : Assignment} (on : (step q).1.Holds a) : ¬ d.Holds a := by
  cases first : AffineCoverClosure.pick q with
  | some p =>
    apply AffineCoverClosure.rounds_removed q 1 src
    · simpa [step,first] using gone
    · simpa [step,first] using on
  | none =>
    cases second : pickPair q with
    | none => exact (gone (by simpa [step,first,second] using src)).elim
    | some p =>
      have union := (AffineCoverGuard.Restriction.findUnion_exact (pickPair_spec second).2.2).2.1
      have ⟨base,block⟩ := (holds_append q.1 [AffineWidthTwo.negate p.2.2] a).mp
        (by simpa [step,first,second,applyPair] using on)
      have avoids : ¬ p.2.2.Holds a := (AffineWidthTwo.negate_exact ..).mp (block _ (by simp))
      intro bad
      apply avoids
      apply (union a base).mpr
      by_cases left : d = p.1
      · exact Or.inl (left ▸ bad)
      · by_cases right : d = p.2.1
        · exact Or.inr (right ▸ bad)
        · have h : d ∈ strip (strip q.2 p.1) p.2.1 := by simp [strip,src,left,right]
          exact (gone (by simpa [step,first,second,applyPair] using h)).elim

theorem stopped_iff_pairStable (q : Query) :
    Stopped q ↔ (∀ d ∈ q.2,XORSAT.Satisfiable (d ++ q.1)) ∧ PairStable q.2 q.1 := by
  constructor
  · rintro ⟨single,pair⟩
    have stable := (AffineCoverClosure.no_pick q).mp single
    refine ⟨fun d used => (stable d used).1,fun d used _ => (stable d used).2,?_⟩
    intro c hc d hd cLive dLive
    exact (AffineCoverGuard.Restriction.findUnion_none_of_stable cLive dLive
      (stable c hc).2 (stable d hd).2).mp ((no_pair q).mp pair c hc d hd)
  · rintro ⟨live,stable,pair⟩
    refine ⟨(AffineCoverClosure.no_pick q).mpr (fun d hd => ⟨live d hd,stable d hd (live d hd)⟩),
      (no_pair q).mpr ?_⟩
    intro c hc d hd
    exact (AffineCoverGuard.Restriction.findUnion_none_of_stable (live c hc) (live d hd)
      (stable c hc (live c hc)) (stable d hd (live d hd))).mpr (pair c hc d hd (live c hc) (live d hd))

private theorem step_fixed {q : Query} (stop : Stopped q) : step q = q := by
  simp [step,stop.1,stop.2]

theorem step_progress {q : Query} (moves : ¬ Stopped q) : (step q).2.length < q.2.length := by
  cases first : AffineCoverClosure.pick q with
  | some p =>
    simpa [step,first,AffineCoverClosure.advance] using strip_short (AffineCoverClosure.pick_spec first).1
  | none =>
    cases second : pickPair q with
    | none => exact (moves ⟨first,second⟩).elim
    | some p =>
      have bound := (strip_sublist (strip q.2 p.1) p.2.1).length_le
      have strict := strip_short (pickPair_spec second).1
      simpa [step,first,second,applyPair] using bound.trans_lt strict

theorem rounds_exact (q : Query) (n : Nat) (a : Assignment) :
    AffineCoverClosure.Holds (step^[n] q) a ↔ AffineCoverClosure.Holds q a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem rounds_geometry (q : Query) (n : Nat) :
    Within (step^[n] q).1 q.1 ∧ (step^[n] q).2.Sublist q.2 := by
  induction n with
  | zero => exact ⟨fun _ on => on,List.Sublist.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun a on => ih.1 a (step_board _ a on),(step_sublist _).trans ih.2⟩

theorem rounds_removed (q : Query) (n : Nat) {d : Equations} (src : d ∈ q.2)
    (gone : d ∉ (step^[n] q).2) {a : Assignment} (on : (step^[n] q).1.Holds a) :
    ¬ d.Holds a := by
  induction n with
  | zero => exact (gone src).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at gone on
    by_cases pending : d ∈ (step^[n] q).2
    · exact step_removed pending gone on
    · exact ih pending (step_board _ _ on)

theorem close_stops (q : Query) : Stopped (close q) := by
  have stop (n : Nat) (s : Query) (cap : s.2.length ≤ n) : Stopped (step^[n] s) := by
    induction n generalizing s with
    | zero =>
      change Stopped s
      by_contra move
      have := step_progress move
      omega
    | succ n ih =>
      by_cases done : Stopped s
      · rwa [Function.iterate_fixed (step_fixed done)]
      · have := step_progress done
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stop _ _ le_rfl

theorem close_exact (q : Query) (a : Assignment) : AffineCoverClosure.Holds (close q) a ↔ AffineCoverClosure.Holds q a :=
  rounds_exact q q.2.length a

end CanonicalResidual.PhaseJoin.AffineCoverPairClosure

