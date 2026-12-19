import ResidualTernaryAffineHomogeneousHullPair
import ResidualPhaseAffineProjectionNative

/-! Erase the homogeneous copies and reuse their exact projected summary on the original names. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull

open Cslib.Logic.PL Cslib.Complexity

def privateNames (board : Equations) : Names := (XORSAT.labels board).filter fun x => x % 2 != 0

def undouble (e : Eqn) : Eqn := ⟨e.vars.map (fun v => v/2),e.rhs⟩

def exportEven (board : Equations) : Equations :=
  (PhaseJoin.AffineRows.project board (privateNames board)).map undouble

theorem exportEven_exact (board : Equations) (a : Assignment) :
    (exportEven board).Holds a ↔
      ∃ b : Assignment, board.Holds b ∧ ∀ v, b (visible v) = a v := by
  have decode : (exportEven board).Holds a ↔
      (PhaseJoin.AffineRows.project board (privateNames board)).Holds (fun v => a (v/2)) := by
    simp only [exportEven,undouble,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,List.map_map,
      Function.comp_def]
  rw [decode,PhaseJoin.AffineRows.project_exact]
  constructor
  · rintro ⟨b,agree,holds⟩
    refine ⟨b,holds,fun v => ?_⟩
    have visibleName : visible v ∉ privateNames board := by simp [privateNames,visible]
    simpa [visible] using agree (visible v) visibleName
  · rintro ⟨b,model,reads⟩
    let d : Assignment := fun n => if n ∈ privateNames board then b n else a (n/2)
    have copy : ∀ n ∈ XORSAT.labels board, d n = b n := by
      intro n label
      by_cases kept : n ∈ privateNames board
      · simp [d,kept]
      · have even : n % 2 = 0 := by
          by_contra odd
          exact kept (List.mem_filter.mpr ⟨label,by simpa using odd⟩)
        have code : visible (n/2) = n := by unfold visible; omega
        simpa [d,kept,code] using (reads (n/2)).symm
    refine ⟨d,fun n absent => by simp [d,absent],fun e seen => ?_⟩
    have read : e.vars.map d = e.vars.map b := List.map_congr_left
      (fun n used => copy n (XORSAT.mem_labels.mpr ⟨e,seen,used⟩))
    change (e.vars.map d).sum = e.rhs
    rw [read]
    exact model e seen

theorem exportEven_length (board : Equations) : (exportEven board).length ≤ board.length := by
  simpa only [exportEven,List.length_map] using PhaseJoin.AffineRows.project_length board (privateNames board)

def pairSummary (ns : Names) (q : PairQuery) : Equations := exportEven (compilePair ns q)

theorem pairSummary_length (ns : Names) (q : PairQuery) :
    (pairSummary ns q).length ≤ 1 + ns.length + q.2.1.length*q.2.2.length*(q.1.length+2) :=
  (exportEven_length _).trans (pair_pack_length ns q)

theorem pairSummary_preserves (ns : Names) (q : PairQuery) {a : Assignment}
    (g : q.1.Holds a) (left : q.2.1.eval a = true) (right : q.2.2.eval a = true) :
    (pairSummary ns q).Holds a := by
  obtain ⟨s,used,ok⟩ := (literalSystems_exact q a).mpr ⟨g,left,right⟩
  have live : s ∈ liveSystems (literalSystems q) :=
    List.mem_filter.mpr ⟨used,(XORSAT.solve_eq_true_iff s).mpr ⟨a,ok⟩⟩
  exact (exportEven_exact ..).mpr (lift_model live ns ok)

theorem pairSummary_complete (ns : Names) (q : PairQuery) (e : Eqn) (scope : e.vars ⊆ ns) :
    (∀ a : Assignment, (pairSummary ns q).Holds a → e.Holds a) ↔
      ∀ a : Assignment, q.1.Holds a → q.2.1.eval a = true → q.2.2.eval a = true → e.Holds a := by
  constructor
  · intro law a g l r
    exact law a (pairSummary_preserves ns q g l r)
  · intro law a summary
    obtain ⟨b,model,observes⟩ := (exportEven_exact ..).mp summary
    have implied := (pair_pack_exact ns q e scope).mpr law
    have known := (PhaseJoin.AffineWidthTwo.implies_exact ..).mp implied b model
    have onOriginal := (liftRow_exact e b).mp known
    have eq : e.vars.map (b ∘ visible) = e.vars.map a :=
      List.map_congr_left (fun v _ => observes v)
    change (e.vars.map (b ∘ visible)).sum = e.rhs at onOriginal
    change (e.vars.map a).sum = e.rhs
    rwa [eq] at onOriginal

open Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn encSystem)

private theorem privateNames_poly : ComputableInPolyTime privateNames encSystem (encList encNat) :=
  filter (bool_not.comp (beq (binary_mod' id' (const 2)) (const 0))) |>.comp PhaseJoin.AffineRows.labels_poly

private theorem undouble_poly : ComputableInPolyTime undouble encEqn encEqn := by
  let ns := encAffineEquation_vars_polyTime encNat (id' (encIn := encEqn))
  let rhs := encAffineEquation_rhs_polyTime encNat (id' (encIn := encEqn))
  exact encAffineEquation_mk_polyTime encNat ((map (binary_div' id' (const 2))).comp ns) rhs

set_option maxHeartbeats 900000 in
theorem exportEven_poly : ComputableInPolyTime exportEven encSystem encSystem := by
  let select := (id' (encIn := encSystem)).prod privateNames_poly
  let eliminate := PhaseJoin.AffineRows.project_poly.comp' (encMid := encPair encSystem (encList encNat)) select
  exact ((map undouble_poly).comp' (encMid := encSystem) eliminate).of_enc_eq (fun _ => rfl)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
