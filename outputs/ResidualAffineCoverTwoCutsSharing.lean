import ResidualAffineCoverTwoCuts

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverClosure (Within Stable)
open AffineRelativeBasis (holds_append)
open AffineCoverGrouped (side_exact)

set_option maxRecDepth 13600
set_option maxHeartbeats 5000000

theorem pending_exact {q : Query} {d : Equations} :
    d ∈ (AffineCoverClosure.close q).2 ↔ d ∈ q.2 ∧ XORSAT.Satisfiable (d ++ (AffineCoverClosure.close q).1) := by
  constructor
  · intro used
    exact ⟨(AffineCoverClosure.round_invariants q q.2.length).2.1.subset used,
      (AffineCoverClosure.close_residual q used).1⟩
  · rintro ⟨used,a,on⟩
    by_contra gone
    obtain ⟨hit,board⟩ := (holds_append ..).mp on
    exact AffineCoverClosure.rounds_removed q q.2.length used gone board hit

theorem shared_board_exact (q : Query) (e : Eqn) (a : Assignment) :
    (AffineCoverClosure.close (cut (AffineCoverClosure.close q) e)).1.Holds a ↔
      (AffineCoverClosure.close (cut q e)).1.Holds a := by
  let mid := AffineCoverClosure.close q
  let left := AffineCoverClosure.close (cut q e)
  let right := AffineCoverClosure.close (cut mid e)
  have leftInside : Within left.1 (cut q e).1 :=
    (AffineCoverClosure.round_invariants (cut q e) q.2.length).1
  have rightInside : Within right.1 (cut mid e).1 :=
    (AffineCoverClosure.round_invariants (cut mid e) mid.2.length).1
  have initialInside : Within mid.1 q.1 := (AffineCoverClosure.round_invariants q q.2.length).1
  have leftIntoMid : Within left.1 mid.1 :=
    AffineCoverClosure.close_greatest q
      (fun b on => ((side_exact ..).mp (leftInside b on)).2)
      (AffineCoverClosure.close_stable (cut q e))
  have leftIntoSecond : Within left.1 (cut mid e).1 := fun b on =>
    (side_exact ..).mpr ⟨((side_exact ..).mp (leftInside b on)).1,leftIntoMid b on⟩
  have rightIntoFirst : Within right.1 (cut q e).1 := fun b on =>
    let h := (side_exact ..).mp (rightInside b on)
    (side_exact ..).mpr ⟨h.1,initialInside b h.2⟩
  have stableLeft : Stable mid.2 left.1 := fun d used =>
    AffineCoverClosure.close_stable (cut q e) d ((AffineCoverClosure.round_invariants q q.2.length).2.1.subset used)
  have stableRight : Stable q.2 right.1 := by
    intro d used live
    by_cases pending : d ∈ mid.2
    · exact AffineCoverClosure.close_stable (cut mid e) d pending live
    · obtain ⟨b,on⟩ := live
      obtain ⟨dOn,rOn⟩ := (holds_append ..).mp on
      exact (AffineCoverClosure.rounds_removed q q.2.length used pending
        ((side_exact ..).mp (rightInside b rOn)).2 dOn).elim
  exact ⟨AffineCoverClosure.close_greatest (cut q e) rightIntoFirst stableRight a,
    AffineCoverClosure.close_greatest (cut mid e) leftIntoSecond stableLeft a⟩

theorem ask_after_prefix (q : Query) (e : Eqn) :
    ask (cut (AffineCoverClosure.close q) e) = ask (cut q e) := by
  let mid := AffineCoverClosure.close q
  let left := AffineCoverClosure.close (cut q e)
  let right := AffineCoverClosure.close (cut mid e)
  have same := shared_board_exact q e
  have liveSame (d : Equations) : XORSAT.Satisfiable (d ++ right.1) ↔ XORSAT.Satisfiable (d ++ left.1) := by
    constructor <;> rintro ⟨a,on⟩ <;> obtain ⟨hit,base⟩ := (holds_append ..).mp on
    · exact ⟨a,(holds_append ..).mpr ⟨hit,(same a).mp base⟩⟩
    · exact ⟨a,(holds_append ..).mpr ⟨hit,(same a).mpr base⟩⟩
  have members (d : Equations) : d ∈ right.2 ↔ d ∈ left.2 := by
    constructor
    · intro used
      obtain ⟨prior,live⟩ := pending_exact.mp used
      exact pending_exact.mpr
        ⟨(AffineCoverClosure.round_invariants q q.2.length).2.1.subset prior,(liveSame d).mp live⟩
    · intro used
      obtain ⟨origin,haveLive⟩ := pending_exact.mp used
      have live := (liveSame d).mpr haveLive
      refine pending_exact.mpr ⟨?_,live⟩
      change d ∈ mid.2
      by_contra gone
      obtain ⟨a,on⟩ := live
      obtain ⟨hit,board⟩ := (holds_append ..).mp on
      have prefixBoard : (cut mid e).1.Holds a :=
        (AffineCoverClosure.round_invariants (cut mid e) mid.2.length).1 a board
      exact AffineCoverClosure.rounds_removed q q.2.length origin gone
        ((side_exact ..).mp prefixBoard).2 hit
  have empty : right.2.isEmpty = left.2.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,List.eq_nil_iff_forall_not_mem]
    exact forall_congr' fun d => not_congr (members d)
  have consistent : XORSAT.solve right.1 = XORSAT.solve left.1 := by
    apply Bool.eq_iff_iff.mpr
    rw [XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff]
    exact exists_congr same
  change AffineCoverPairClosure.finish right = AffineCoverPairClosure.finish left
  simp only [AffineCoverPairClosure.finish,empty,consistent]

def cell (q : Query) (e f : Eqn) : Query := cut (cut q e) f

def repeats (q : Query) (e f : Eqn) : Bool :=
  q.2.any fun d => d.all fun r => AffineWidthTwo.implies ((cell q e f).1,r)

theorem repeats_exact (q : Query) (e f : Eqn) :
    repeats q e f = true ↔
      ∃ d ∈ q.2, ∀ a : Assignment,(cell q e f).1.Holds a → d.Holds a := by
  simp only [repeats,List.any_eq_true,List.all_eq_true,AffineWidthTwo.implies_exact]
  constructor
  · rintro ⟨d,used,all⟩
    exact ⟨d,used,fun a on r hr => all r hr a on⟩
  · rintro ⟨d,used,all⟩
    exact ⟨d,used,fun r hr a on => all a on r hr⟩

theorem cell_refutation_exact {q : Query} {e f : Eqn} (hit : ask (cell q e f) = some false) :
    ∀ a : Assignment,AffineCoverClosure.Holds q a → e.Holds a → ¬ f.Holds a := by
  intro a model eOn fOn
  have left := (cut_exact q e a).mpr ⟨eOn,model⟩
  have right := (cut_exact (cut q e) f a).mpr ⟨fOn,left⟩
  exact (by decide : false ≠ true) ((ask_correct _ false hit).mpr ⟨a,right⟩)

theorem probe_unshared (q : Query) (e f : Eqn) (clear : independent (stage q e) f = true) :
    probe q e f =
      join (join (ask (cell q e f)) (ask (cell q e (AffineWidthTwo.negate f))))
        (join (ask (cell q (AffineWidthTwo.negate e) f))
          (ask (cell q (AffineWidthTwo.negate e) (AffineWidthTwo.negate f)))) := by
  rw [probe,after,ite_eq_left clear]
  simp [stage,twoSides,cell,ask_after_prefix]

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

