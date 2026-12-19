import ResidualAffineCoverClosure
import ResidualSameScopeAffineProjectionRealize

namespace CanonicalResidual.PhaseJoin.AffineCoverClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials)
open AffineRelativeBasis (holds_append Presents select select_exact select_cap_iff)

set_option maxRecDepth 11000
set_option maxHeartbeats 4800000

theorem close_residual (q : Query) {d : Equations} (used : d ∈ (close q).2) :
    XORSAT.Satisfiable (d ++ (close q).1) ∧ 1 < (select (close q).1 d).length :=
  (no_pick _).mp (close_stops q) d used

theorem close_stable (q : Query) : Stable q.2 (close q).1 := by
  intro d used live
  by_cases pending : d ∈ (close q).2
  · exact (close_residual q pending).2
  · obtain ⟨a,hit⟩ := live
    obtain ⟨duty,base⟩ := (holds_append ..).mp hit
    exact (rounds_removed q q.2.length used pending base duty).elim

private theorem keep_stable {q : Query} {board : Equations} {root : Denials}
    (contains : q.2 ⊆ root) (inside : Within board q.1) (fixed : Stable root board) :
    Within board (advance q).1 := by
  intro a ha
  have on := inside a ha
  cases hit : pick q with
  | none => simpa [advance,hit] using on
  | some p =>
    obtain ⟨used,found⟩ := pick_spec hit
    have avoids : ¬ p.1.Holds a := by
      intro cross
      have here : XORSAT.Satisfiable (p.1 ++ q.1) := ⟨a,(holds_append ..).mpr ⟨cross,on⟩⟩
      have thinner : (select q.1 p.1).length ≤ 1 := by
        by_contra no
        have misses := (inspect_none_exact ..).mpr ⟨here,by omega⟩
        rw [found] at misses
        contradiction
      obtain ⟨e,small,rep⟩ := (select_cap_iff q.1 p.1 1 here).mp thinner
      have there : XORSAT.Satisfiable (p.1 ++ board) := ⟨a,(holds_append ..).mpr ⟨cross,ha⟩⟩
      have impossible : (select board p.1).length ≤ 1 :=
        (select_cap_iff board p.1 1 there).mpr ⟨e,small,fun b model => rep b (inside b model)⟩
      have high := fixed p.1 (contains used) there
      omega
    have result := (holds_append ..).mpr ⟨on,(inspect_exact found a on).mpr avoids⟩
    simpa [advance,hit] using result

theorem close_greatest (q : Query) {board : Equations} (inside : Within board q.1)
    (fixed : Stable q.2 board) : Within board (close q).1 := by
  have passes (n : Nat) : Within board ((advance^[n]) q).1 := by
    induction n with
    | zero => exact inside
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact keep_stable (round_invariants q n).2.1.subset ih fixed
  exact passes q.2.length

def Related (base : Equations) (left right : Denials) : Prop :=
  ∀ d ∈ left,∃ e ∈ right,Presents base d e

private theorem transfer_stability {base board : Equations} {source target : Denials}
    (inside : Within board base) (map : Related base source target) (stable : Stable target board) :
    Stable source board := by
  intro d hd live
  obtain ⟨e,he,law⟩ := map d hd
  obtain ⟨a,hit⟩ := live
  obtain ⟨duty,on⟩ := (holds_append ..).mp hit
  have eLive : XORSAT.Satisfiable (e ++ board) := ⟨a,(holds_append ..).mpr ⟨(law a (inside a on)).mpr duty,on⟩⟩
  by_contra short
  have presented : Presents board e (select board d) := fun a on =>
    (select_exact board d a on).trans (law a (inside a on)).symm
  have small : (select board e).length ≤ 1 := (select_cap_iff board e 1 eLive).mpr ⟨_,by omega,presented⟩
  have high := stable e he eLive
  omega

theorem close_congr (base : Equations) {left right : Denials}
    (lr : Related base left right) (rl : Related base right left) (a : Assignment) :
    (close (base,left)).1.Holds a ↔ (close (base,right)).1.Holds a := by
  have bounded (ds : Denials) : Within (close (base,ds)).1 base := (round_invariants (base,ds) ds.length).1
  have h₁ := close_greatest (base,right) (bounded left)
    (transfer_stability (bounded left) rl (close_stable (base,left)))
  have h₂ := close_greatest (base,left) (bounded right)
    (transfer_stability (bounded right) lr (close_stable (base,right)))
  exact ⟨h₁ a,h₂ a⟩

theorem close_same_membership (base : Equations) {left right : Denials}
    (same : ∀ d : Equations,d ∈ left ↔ d ∈ right) (a : Assignment) :
    (close (base,left)).1.Holds a ↔ (close (base,right)).1.Holds a :=
  close_congr base (fun d used => ⟨d,(same d).mp used,fun _ _ => Iff.rfl⟩)
    (fun d used => ⟨d,(same d).mpr used,fun _ _ => Iff.rfl⟩) a

private abbrev FamilyEncode := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode
private abbrev FamilyCompile := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.compileFamily
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (compiled compiled_exact make shift shift_good)

theorem close_normalized_and_literal (base : Equations) {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (a : Assignment) :
    (close (base,FamilyEncode f)).1.Holds a ↔ (close (base,FamilyCompile f)).1.Holds a := by
  apply close_congr
  · intro d used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    refine ⟨(compiled c).2,List.mem_map_of_mem hc,fun a _ => ?_⟩
    have law := compiled_exact ((shift_good shape).1 c hc) a
    classical tauto
  · intro d used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    refine ⟨make c,List.mem_map_of_mem hc,fun a _ => ?_⟩
    have law := compiled_exact ((shift_good shape).1 c hc) a
    classical tauto

end CanonicalResidual.PhaseJoin.AffineCoverClosure

