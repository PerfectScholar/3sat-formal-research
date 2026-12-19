import ResidualAffineCoverPairClosure

namespace CanonicalResidual.PhaseJoin.AffineCoverPairClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverClosure (Within Stable)
open AffineCoverGuard.Restriction (PairStable UnionEquation)
open AffineRelativeBasis (holds_append select select_cap_iff Presents)

set_option maxRecDepth 12500
set_option maxHeartbeats 2100000

private theorem avoids_union {base board c d : Equations} {e : Eqn}
    (inside : Within board base) (law : UnionEquation base c d e)
    (largeC : XORSAT.Satisfiable (c ++ board) → 1 < (select board c).length)
    (largeD : XORSAT.Satisfiable (d ++ board) → 1 < (select board d).length)
    (fixed : XORSAT.Satisfiable (c ++ board) → XORSAT.Satisfiable (d ++ board) →
      ¬ ∃ r,UnionEquation board c d r)
    (a : Assignment) (on : board.Holds a) : ¬ e.Holds a := by
  have union : UnionEquation board c d e := fun b h => law b (inside b h)
  have survive {x y : Equations} (asUnion : UnionEquation board x y e)
      (xLarge : XORSAT.Satisfiable (x ++ board) → 1 < (select board x).length)
      (xLive : XORSAT.Satisfiable (x ++ board)) : XORSAT.Satisfiable (y ++ board) := by
    by_contra dead
    have repr : Presents board x [e] := by
      intro b hb
      simp only [AffineSystem.Holds,List.forall_mem_singleton]
      exact ⟨fun he => ((asUnion b hb).mp he).resolve_right
          (fun hy => dead ⟨b,(holds_append ..).mpr ⟨hy,hb⟩⟩),
        fun hx => (asUnion b hb).mpr (Or.inl hx)⟩
    have thin := (select_cap_iff board x 1 xLive).mpr ⟨[e],by simp,repr⟩
    have thick := xLarge xLive
    omega
  intro he
  rcases (union a on).mp he with hc | hd
  · have cLive : XORSAT.Satisfiable (c ++ board) := ⟨a,(holds_append ..).mpr ⟨hc,on⟩⟩
    exact fixed cLive (survive union largeC cLive) ⟨e,union⟩
  · have dLive : XORSAT.Satisfiable (d ++ board) := ⟨a,(holds_append ..).mpr ⟨hd,on⟩⟩
    have reversed : UnionEquation board d c e := fun b h => (union b h).trans or_comm
    exact fixed (survive reversed largeD dLive) dLive ⟨e,union⟩

theorem step_keeps_stable {q : Query} {board : Equations}
    (inside : Within board q.1) (fixed : PairStable q.2 board) :
    Within board (step q).1 := by
  intro a on
  cases first : AffineCoverClosure.pick q with
  | some p =>
    have used := (AffineCoverClosure.pick_spec first).1
    have positive := List.length_pos_of_mem used
    have whole := AffineCoverClosure.close_greatest q inside fixed.1 a on
    change ((AffineCoverClosure.advance^[q.2.length]) q).1.Holds a at whole
    rw [show q.2.length = q.2.length - 1 + 1 by omega,Function.iterate_succ_apply] at whole
    have once := (AffineCoverClosure.round_invariants (AffineCoverClosure.advance q) (q.2.length-1)).1 a whole
    simpa [step,first] using once
  | none =>
    cases second : pickPair q with
    | none => simpa [step,first,second] using inside a on
    | some p =>
      obtain ⟨hc,hd,selected⟩ := pickPair_spec second
      have law := (AffineCoverGuard.Restriction.findUnion_exact selected).2.1
      have avoids := avoids_union inside law (fixed.1 _ hc) (fixed.1 _ hd) (fixed.2 _ hc _ hd) a on
      have blocked : AffineSystem.Holds [AffineWidthTwo.negate p.2.2] a := by
        simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using avoids
      have narrowed := (holds_append ..).mpr ⟨inside a on,blocked⟩
      simpa [step,first,second,applyPair] using narrowed

theorem close_stable_original (q : Query) : PairStable q.2 (close q).1 := by
  have inner := ((stopped_iff_pairStable _).mp (close_stops q)).2
  have remains (d : Equations) (used : d ∈ q.2)
      (live : XORSAT.Satisfiable (d ++ (close q).1)) : d ∈ (close q).2 := by
    by_contra gone
    obtain ⟨a,on⟩ := live
    obtain ⟨hit,board⟩ := (holds_append ..).mp on
    exact rounds_removed q q.2.length used gone board hit
  refine ⟨fun d used live => inner.1 d (remains d used live) live,?_⟩
  intro c hc d hd cLive dLive
  exact inner.2 c (remains c hc cLive) d (remains d hd dLive) cLive dLive

theorem close_greatest (q : Query) {board : Equations}
    (inside : Within board q.1) (fixed : PairStable q.2 board) : Within board (close q).1 := by
  have rounds (n : Nat) : Within board (step^[n] q).1 := by
    induction n with
    | zero => exact inside
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have pending := (rounds_geometry q n).2.subset
      exact step_keeps_stable ih
        ⟨fun d h => fixed.1 d (pending h),fun c hc d hd => fixed.2 c (pending hc) d (pending hd)⟩
  exact rounds q.2.length

theorem close_inside_single (q : Query) :
    Within (close q).1 (AffineCoverClosure.close q).1 :=
  AffineCoverClosure.close_greatest q (rounds_geometry q q.2.length).1 (close_stable_original q).1

theorem close_same_membership (base : Equations) {left right : Denials}
    (same : ∀ d : Equations,d ∈ left ↔ d ∈ right) (a : Assignment) :
    (close (base,left)).1.Holds a ↔ (close (base,right)).1.Holds a := by
  have forward (xs ys : Denials) (subset : ys ⊆ xs) :
      Within (close (base,xs)).1 (close (base,ys)).1 := by
    have old := close_stable_original (base,xs)
    exact close_greatest (base,ys) (rounds_geometry (base,xs) xs.length).1
      ⟨fun d h => old.1 d (subset h),fun c hc d hd => old.2 c (subset hc) d (subset hd)⟩
  exact ⟨forward left right (fun d h => (same d).mpr h) a,
    forward right left (fun d h => (same d).mp h) a⟩

end CanonicalResidual.PhaseJoin.AffineCoverPairClosure

