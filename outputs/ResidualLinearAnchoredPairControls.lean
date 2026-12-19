import ResidualLinearAnchoredPairNative
import ResidualLinearSevenBinaryControls
import ResidualLinearSevenNoUnitControls

namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe.Controls

open Cslib.Logic.PL DistinctSupports
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (base)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (full wideRows)
open SevenDiagrams.Controls (cycle)

set_option maxRecDepth 23000
set_option maxHeartbeats 11000000

abbrev pins := twoPins 0 1 false false
abbrev anchor := ([(0,true),(1,true),(8,true)] : Row)
abbrev eight := SevenBinary.Controls.fixture
abbrev nine := SevenProbe.Controls.anchoredRing

theorem eight_sign_pair (flipped : Bool) :
    ([(0,true),(1,true)] : Row) ∈ learnAt (eight flipped,anchor) ↔ flipped = false := by
  cases flipped <;> decide +kernel

theorem nine_sign_pair (flipped : Bool) :
    ([(0,true),(1,true)] : Row) ∈ learnAt (nine flipped,anchor) ↔ flipped = false := by
  cases flipped <;> decide +kernel

theorem nine_learns :
    [(0,true),(1,true)] ∈ learned (nine false) :=
  List.mem_flatMap.mpr ⟨anchor,by decide +kernel,(nine_sign_pair false).mpr rfl⟩

def roots : List Nat := [4,8,12,16,20]

def tails (flipped : Bool) : CNF Nat :=
  [[(2,true),(4,false),(8,false)],[(3,true),(12,false),(16,false)],[(2,flipped),(3,false),(20,false)]]

def barrier (flipped : Bool) : CNF Nat :=
  [(0,true),(1,true),(24,true)] :: (roots.flatMap cycle ++ tails flipped)

theorem barrier_size (flipped : Bool) : (barrier flipped).length = 24 := rfl

theorem barrier_same_support :
    (barrier false).map (List.map Prod.fst) = (barrier true).map (List.map Prod.fst) := rfl

theorem barrier_linear (flipped : Bool) : HornPair.LinearThree (barrier flipped) := by
  let f := barrier flipped
  have widths : f.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by
    cases flipped <;> decide +kernel
  have covers : f.all (fun r => f.all (fun t => decide (r = t ∨ ((support r) ∩ support t).card ≤ 1))) = true := by
    cases flipped <;> decide +kernel
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp widths r hr),fun r hr t ht ne =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp covers r hr) t ht)).resolve_left ne⟩

theorem barrier_original_model : (barrier false).Satisfiable :=
  ⟨fun v => v == 0 || v == 1 || v == 2 || v == 3,by decide +kernel⟩

theorem barrier_flip_model : ((barrier true).restrictList pins).Satisfiable :=
  ⟨fun v => decide (2 ≤ v),by decide +kernel⟩

theorem barrier_has_unit (flipped : Bool) : [(24,true)] ∈ (barrier flipped).restrictList pins := by
  cases flipped <;> decide +kernel

def track (v : Nat) : CNF Nat :=
  [[(v,true),(v+1,true)],[(v+1,false),(v+2,true)],[(v+2,false),(v+3,true)],[(v+3,false),(v,true)]]

def binary : CNF Nat := roots.flatMap track

def remaining (flipped : Bool) : CNF Nat := ((barrier flipped).restrictList pins).restrict 24 true

theorem residual_parts (flipped : Bool) :
    remaining flipped = binary ++ tails flipped ∧ base (remaining flipped) = binary ∧
      wideRows (remaining flipped) = tails flipped := by
  cases flipped <;> decide +kernel

private theorem track_forces {v : Nat} {a : Nat → Bool} (yes : (track v).eval a = true) : a v = true := by
  cases q0 : a v <;> cases q1 : a (v+1) <;> cases q2 : a (v+2) <;> cases q3 : a (v+3) <;>
    simp_all [track,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem barrier_pins_impossible : ¬ ((barrier false).restrictList pins).Satisfiable := by
  rintro ⟨a,yes⟩
  have unit := (CNF.eval_eq_true_iff ..).mp yes [(24,true)] (barrier_has_unit false)
  have value : a 24 = true := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using unit
  have unchanged : Function.update a 24 true = a := by rw [← value,Function.update_eq_self]
  have step : (remaining false).eval a = true := by
    unfold remaining
    rwa [CNF.eval_restrict,unchanged]
  rw [(residual_parts false).1,CNF.eval_append] at step
  obtain ⟨frame,wide⟩ := Bool.and_eq_true_iff.mp step
  have root (v : Nat) (used : v ∈ roots) : a v = true :=
    track_forces ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp frame r (List.mem_flatMap.mpr ⟨v,used,hr⟩))
  have first := (CNF.eval_eq_true_iff ..).mp wide [(2,true),(4,false),(8,false)] (by decide)
  have second := (CNF.eval_eq_true_iff ..).mp wide [(3,true),(12,false),(16,false)] (by decide)
  have last := (CNF.eval_eq_true_iff ..).mp wide [(2,false),(3,false),(20,false)] (by decide)
  have x : a 2 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,root 4 (by decide),root 8 (by decide)] using first
  have y : a 3 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,root 12 (by decide),root 16 (by decide)] using second
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,root 20 (by decide)] at last

private def witnesses : List (Nat → Bool) :=
  [fun v => v == 2 || decide (4 ≤ v),fun v => v == 3 || decide (4 ≤ v),fun v => decide (2 ≤ v)]

theorem each_pair_open {r s : Row} (hr : r ∈ tails false) (hs : s ∈ tails false) :
    (full (binary,r,s)).Satisfiable := by
  have checked : (tails false).all (fun r => (tails false).all (fun s =>
      witnesses.any (fun a => (full (binary,r,s)).eval a))) = true := by decide +kernel
  obtain ⟨a,_,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) s hs)
  exact ⟨a,yes⟩

theorem pair_check_still_open : blocked (remaining false) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have no := (blocked_exact (remaining false)).mp hit
  rw [Conflicts,(residual_parts false).2.1,(residual_parts false).2.2] at no
  rcases no with baseBad | ⟨r,hr,s,hs,impossible⟩
  · exact baseBad ⟨fun v => decide (4 ≤ v),by decide +kernel⟩
  · exact impossible (each_pair_open hr hs)

theorem three_rows_needed :
    ¬ ∃ q ∈ learned (barrier false), q.Perm [(0,true),(1,true)] := by
  intro learnedQ
  obtain ⟨l,unit,hit⟩ := (learned_pair_iff (barrier_linear false) (by decide : (0 : Nat) ≠ 1)
    false false).mp learnedQ
  have same := unit_unique (barrier_linear false) unit (barrier_has_unit false)
  subst l
  exact Bool.false_ne_true (pair_check_still_open.symm.trans hit)

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe.Controls
