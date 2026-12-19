import ResidualAffineCoverPairClosureGreatest
import ResidualAffineCoverPairClosureSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverPairClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverClosure (Within)
open AffineCoverGuard.Restriction (PairStable UnionEquation rank relative_entailment stable_union_ranks)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 13300
set_option maxHeartbeats 2900000

/-- Each source denial is contained in one target denial on the starting board. -/
def Subsumed (base : Equations) (source target : Denials) : Prop :=
  ∀ d ∈ source, ∃ e ∈ target, ∀ a : Assignment,base.Holds a → d.Holds a → e.Holds a

theorem stable_of_subsumed {base board : Equations} {source target : Denials}
    (inside : Within board base) (covers : Subsumed base source target)
    (stable : PairStable target board) : PairStable source board := by
  have transfer (d : Equations) (hd : d ∈ source) (live : XORSAT.Satisfiable (d ++ board)) :
      ∃ e ∈ target, XORSAT.Satisfiable (e ++ board) ∧
        1 < rank board d ∧ (rank board d = 2 → ∀ a : Assignment,board.Holds a → (e.Holds a ↔ d.Holds a)) := by
    obtain ⟨e,he,coversD⟩ := covers d hd
    have upward (a : Assignment) (on : board.Holds a) (bad : d.Holds a) : e.Holds a :=
      coversD a (inside a on) bad
    have ranks := relative_entailment live upward
    obtain ⟨a,model⟩ := live
    obtain ⟨hit,on⟩ := (holds_append ..).mp model
    have eLive : XORSAT.Satisfiable (e ++ board) := ⟨a,(holds_append ..).mpr ⟨upward a on hit,on⟩⟩
    have high : 1 < rank board e := stable.1 e he eLive
    exact ⟨e,he,eLive,by omega,fun two a on =>
      ⟨ranks.2 (by omega) a on,upward a on⟩⟩
  refine ⟨fun d hd live => ?_,?_⟩
  · obtain ⟨_,_,_,high,_⟩ := transfer d hd live
    exact high
  · intro c hc d hd cLive dLive
    rintro ⟨e,union⟩
    obtain ⟨x,hx,xLive,largeC,sameC⟩ := transfer c hc cLive
    obtain ⟨y,hy,yLive,largeD,sameD⟩ := transfer d hd dLive
    obtain ⟨twoC,twoD,_,_⟩ := stable_union_ranks cLive dLive largeC largeD union
    have exactUnion : UnionEquation board x y e := fun a on =>
      (union a on).trans (or_congr ((sameC twoC a on).symm) ((sameD twoD a on).symm))
    exact stable.2 x hx y hy xLive yLive ⟨e,exactUnion⟩

theorem close_of_subsumed {base : Equations} {source target : Denials}
    (covers : Subsumed base source target) : Within (close (base,target)).1 (close (base,source)).1 := by
  have inside : Within (close (base,target)).1 base :=
    (rounds_geometry (base,target) target.length).1
  exact close_greatest (base,source) inside
    (stable_of_subsumed inside covers (close_stable_original (base,target)))

theorem run_of_subsumed {base : Equations} {source target : Denials}
    (covers : Subsumed base source target)
    (noMore : ∀ d ∈ target, ∀ a : Assignment,base.Holds a → d.Holds a → ∃ e ∈ source,e.Holds a)
    {bit : Bool} (old : run (base,source) = some bit) :
    run (base,target) = some bit := by
  let prior := close (base,source)
  let next := close (base,target)
  have oldEmpty : prior.2 = [] := by
    change (if prior.2.isEmpty then some (XORSAT.solve prior.1) else none) = some bit at old
    split at old
    · rename_i empty
      exact List.isEmpty_iff.mp empty
    · contradiction
  have narrowed : Within next.1 prior.1 := close_of_subsumed covers
  have finalInside : Within next.1 base := (rounds_geometry (base,target) target.length).1
  have newEmpty : next.2 = [] := by
    by_contra left
    obtain ⟨d,used⟩ := List.exists_mem_of_ne_nil _ left
    have live := ((stopped_iff_pairStable (close (base,target))).mp (close_stops (base,target))).1 d used
    obtain ⟨a,model⟩ := live
    obtain ⟨hit,on⟩ := (holds_append ..).mp model
    obtain ⟨e,oldMem,oldHit⟩ := noMore d ((rounds_geometry (base,target) target.length).2.subset used)
      a (finalInside a on) hit
    have gone : e ∉ prior.2 := by simp [oldEmpty]
    exact rounds_removed (base,source) source.length oldMem gone (narrowed a on) oldHit
  have nextResult : run (base,target) = some (XORSAT.solve next.1) := by
    change (if next.2.isEmpty then some (XORSAT.solve next.1) else none) = _
    simp [newEmpty]
  have equivalent : AffineCoverLeaf.SAT (base,source) ↔ AffineCoverLeaf.SAT (base,target) := by
    constructor
    · rintro ⟨a,on,avoid⟩
      exact ⟨a,on,fun d used bad => by
        obtain ⟨e,he,hit⟩ := noMore d used a on bad
        exact avoid e he hit⟩
    · rintro ⟨a,on,avoid⟩
      exact ⟨a,on,fun d used bad => by
        obtain ⟨e,he,contains⟩ := covers d used
        exact avoid e he (contains a on bad)⟩
  have same := (run_exact nextResult).trans (equivalent.symm.trans (run_exact old).symm)
  have sameBit : XORSAT.solve next.1 = bit := by
    revert same
    generalize XORSAT.solve next.1 = left
    cases left <;> cases bit <;> simp
  rwa [sameBit] at nextResult

theorem run_same_membership (base : Equations) {source target : Denials}
    (same : ∀ d : Equations,d ∈ source ↔ d ∈ target) : run (base,source) = run (base,target) := by
  have forward : Subsumed base source target := fun d hd => ⟨d,(same d).mp hd,fun _ _ h => h⟩
  have back : Subsumed base target source := fun d hd => ⟨d,(same d).mpr hd,fun _ _ h => h⟩
  have keepLeft {bit : Bool} (old : run (base,source) = some bit) :
      run (base,target) = some bit := run_of_subsumed forward (fun d used _ _ hit => ⟨d,(same d).mpr used,hit⟩) old
  have keepRight {bit : Bool} (old : run (base,target) = some bit) :
      run (base,source) = some bit := run_of_subsumed back (fun d used _ _ hit => ⟨d,(same d).mp used,hit⟩) old
  cases left : run (base,source) with
  | none =>
    cases right : run (base,target) with
    | none => rfl
    | some bit =>
      have mismatch := keepRight right
      rw [left] at mismatch
      contradiction
  | some bit => exact (keepLeft left).symm

end CanonicalResidual.PhaseJoin.AffineCoverPairClosure

