import ResidualAffineCoverGroupedSaturation

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverClosure (Within)
open AffineCoverGuard.Restriction (rank)
open AffineRelativeBasis (holds_append select select_exact select_cap_iff)

set_option maxRecDepth 14100
set_option maxHeartbeats 5300000

private theorem rank_restrict {small large d : Equations} (within : Within small large)
    (live : XORSAT.Satisfiable (d ++ small)) : rank small d ≤ rank large d :=
  (select_cap_iff small d _ live).mpr
    ⟨select large d,le_rfl,fun a on => select_exact large d a (within a on)⟩

theorem stable_of_subset {small large : Denials} {board : Equations}
    (subset : small ⊆ large) (fixed : Stable large board) : Stable small board := by
  refine ⟨⟨fun d used => fixed.1.1 d (subset used),fun c hc d hd => fixed.1.2 c (subset hc) d (subset hd)⟩,?_⟩
  intro e proper cover
  apply fixed.2 e proper
  intro a on eOn
  obtain ⟨d,used,rest⟩ := cover a on eOn
  exact ⟨d,subset used,rest⟩

/-- A side already covered by rank-two denials cannot meet a stable subboard. -/
theorem stable_avoids_group {q : Query} {board : Equations} {e : Eqn}
    (within : Within board q.1) (fixed : Stable q.2 board)
    (proper : ProperSide q.1 e) (cover : RawCover q e) (a : Assignment) (on : board.Holds a) :
    ¬ e.Holds a := by
  intro eOn
  by_cases entire : ∀ t : Assignment,board.Holds t → e.Holds t
  · obtain ⟨d,used,live,two,inside,hit⟩ := cover a (within a on) eOn
    have innerLive : XORSAT.Satisfiable (d ++ board) := ⟨a,(holds_append ..).mpr ⟨hit,on⟩⟩
    obtain ⟨_,one⟩ := rank_on_enclosed_side proper live two inside
    have sideWithin : Within board (side q.1 e) :=
      fun t ht => (side_exact ..).mpr ⟨entire t ht,within t ht⟩
    have small := rank_restrict sideWithin innerLive
    have large : 1 < rank board d := fixed.1.1 d used innerLive
    omega
  · have innerProper : ProperSide board e := ⟨⟨a,(side_exact ..).mpr ⟨eOn,on⟩⟩,entire⟩
    apply fixed.2 e innerProper
    intro t ht htE
    obtain ⟨d,used,_,two,inside,hit⟩ := cover t (within t ht) htE
    have live : XORSAT.Satisfiable (d ++ board) := ⟨t,(holds_append ..).mpr ⟨hit,ht⟩⟩
    have small := rank_restrict within live
    have large : 1 < rank board d := fixed.1.1 d used live
    have exactlyTwo : rank board d = 2 := by omega
    exact ⟨d,used,live,exactlyTwo,fun b hb bad => inside b (within b hb) bad,hit⟩

theorem step_keeps_stable {q : Query} {board : Equations}
    (within : Within board q.1) (fixed : Stable q.2 board) : Within board (step q).1 := by
  intro a on
  unfold step
  split
  · exact AffineCoverPairClosure.step_keeps_stable within fixed.1 a on
  · cases hit : offer q with
    | none => exact within a on
    | some e =>
      have ⟨proper,cover⟩ := offer_sound hit
      have banned := stable_avoids_group within fixed proper cover a on
      have single : AffineSystem.Holds [AffineWidthTwo.negate e] a := by
        simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using banned
      exact (holds_append ..).mpr ⟨within a on,single⟩

theorem close_stable_original (q : Query) : Stable q.2 (close q).1 := by
  have fixed := ((stopped_exact _).mp (close_stops q)).2
  have remains (d : Equations) (used : d ∈ q.2) (live : XORSAT.Satisfiable (d ++ (close q).1)) :
      d ∈ (close q).2 := by
    by_contra gone
    obtain ⟨a,yes⟩ := live
    obtain ⟨hit,on⟩ := (holds_append ..).mp yes
    exact rounds_removed q q.2.length used gone on hit
  refine ⟨⟨fun d hd live => fixed.1.1 d (remains d hd live) live,?_⟩,?_⟩
  · intro c hc d hd lc ld
    exact fixed.1.2 c (remains c hc lc) d (remains d hd ld) lc ld
  · intro e proper cover
    apply fixed.2 e proper
    intro a on eOn
    obtain ⟨d,used,live,rest⟩ := cover a on eOn
    exact ⟨d,remains d used live,live,rest⟩

theorem close_greatest (q : Query) {board : Equations} (within : Within board q.1)
    (fixed : Stable q.2 board) : Within board (close q).1 := by
  have passes (n : Nat) : Within board (step^[n] q).1 := by
    induction n with
    | zero => exact within
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_keeps_stable ih (stable_of_subset (rounds_geometry q n).2.subset fixed)
  exact passes q.2.length

theorem close_same_membership (base : Equations) {left right : Denials}
    (same : ∀ d : Equations,d ∈ left ↔ d ∈ right) (a : Assignment) :
    (close (base,left)).1.Holds a ↔ (close (base,right)).1.Holds a := by
  have keeps (p r : Denials) (sub : r ⊆ p) : Within (close (base,p)).1 (close (base,r)).1 :=
    close_greatest (base,r) (rounds_geometry (base,p) p.length).1
      (stable_of_subset sub (close_stable_original (base,p)))
  exact ⟨keeps left right (fun d hd => (same d).mpr hd) a,
    keeps right left (fun d hd => (same d).mp hd) a⟩

theorem close_inside_grouped_pass (q : Query) :
    Within (close q).1 (AffineCoverPairClosure.close (tighten (AffineCoverPairClosure.close q))).1 := by
  let initial := AffineCoverPairClosure.close q
  have narrower := (rounds_geometry q q.2.length).1
  have fixed := close_stable_original q
  have source : initial.2 ⊆ q.2 := (AffineCoverPairClosure.rounds_geometry q q.2.length).2.subset
  have localFixed := stable_of_subset source fixed
  have initialWithin : Within (close q).1 initial.1 :=
    AffineCoverPairClosure.close_greatest q narrower fixed.1
  apply AffineCoverPairClosure.close_greatest (tighten initial)
  · intro a on
    apply (holds_append ..).mpr
    refine ⟨initialWithin a on,?_⟩
    intro b used
    obtain ⟨e,mark,rfl⟩ := List.mem_map.mp used
    have test := (List.mem_filter.mp mark).2
    have ⟨proper,wide⟩ := (kills_exact (prepare_valid initial) e).mp test
    have cover := (prepare_cover_exact initial e).mp wide
    exact (AffineWidthTwo.negate_exact ..).mpr
      (stable_avoids_group initialWithin localFixed proper cover a on)
  · exact localFixed.1

end CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

