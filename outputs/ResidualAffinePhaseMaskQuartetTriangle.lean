import ResidualAffinePhaseMaskQuartetScan

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet.Triangle

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open Cofactor (Assignment)

set_option maxRecDepth 22000
set_option maxHeartbeats 22000000

def align (x y z w : Nat) : CNF Nat :=
  [[(x,true),(y,true),(z,true)],[(x,true),(y,true),(z,false)],
   [(x,false),(y,false),(w,true)],[(x,false),(y,false),(w,false)]]

def parity (x y : Nat) : Eqn := ⟨[x,y],true⟩

theorem parity_exact (x y : Nat) (a : Assignment) : (parity x y).Holds a ↔ a x ≠ a y := by
  cases hx : a x <;> cases hy : a y <;> simp [parity,AffineEquation.Holds,hx,hy,Bool.add_eq_xor]

theorem align_exact (x y z w : Nat) (a : Assignment) : (align x y z w).eval a = true ↔ a x ≠ a y := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;> cases hw : a w <;>
    simp [align,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz,hw]

def raw : CNF Nat := align 1 2 3 4 ++ align 2 7 5 6 ++ align 7 1 8 9

def input : Query := ([],raw)

theorem raw_input : MinimumClause.ofCNF raw = input := by decide +kernel

theorem prior_fixed : Feedback.Fixed input := (Feedback.step_fixed _).mp (by decide +kernel)

theorem prior_declines : Feedback.solveCNF raw = none := by
  have closed : Feedback.close input = input := Feedback.close_at_fixed _ 0 (by omega) prior_fixed
  have plane : PlaneWords.solve input = none := by decide +kernel
  have normalized : MinimumClause.normalize input = input := by decide +kernel
  have compressed : ImplicationAbsorption.solve input = none := by decide +kernel
  simp [Feedback.solveCNF,raw_input,Feedback.solve,closed,plane,MinimumClause.solve,normalized,compressed]

private theorem knows {x y z w : Nat} (different : x ≠ y) (present : align x y z w ⊆ raw)
    (eligibleRows : (align x y z w).all (fun c => eligible ([],c)) = true) :
    ∃ e ∈ learned input, ∀ a : Assignment, e.Holds a ↔ a x ≠ a y := by
  have ready (c : Row) (used : c ∈ align x y z w) :
      c ∈ input.2 ∧ eligible (input.1,c) = true :=
    ⟨present used,List.all_eq_true.mp eligibleRows c used⟩
  have on : XORSAT.Satisfiable (parity x y :: input.1) := by
    let a : Assignment := fun v => v == y
    have h : (parity x y).Holds a := (parity_exact x y a).mpr (by simp [a,different])
    exact ⟨a,(PairHalf.holds_cons ..).mpr ⟨h,by simp [input,AffineSystem.Holds]⟩⟩
  have off : XORSAT.Satisfiable (AffineWidthTwo.negate (parity x y) :: input.1) := by
    let a : Assignment := fun _ => false
    have h : ¬ (parity x y).Holds a := by simp [parity_exact,a]
    exact ⟨a,(PairHalf.holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr h,by simp [input,AffineSystem.Holds]⟩⟩
  have law : DenialRank.Entails input.1 (align x y z w) (parity x y) :=
    fun a _ yes => (parity_exact x y a).mpr ((align_exact x y z w a).mp yes)
  unfold align at ready law
  obtain ⟨e,seen,semantic⟩ := learned_complete ready on off law
  exact ⟨e,seen,fun a => (semantic a (by simp [input,AffineSystem.Holds])).trans (parity_exact x y a)⟩

theorem learned_inconsistent : ¬ XORSAT.Satisfiable (learned input) := by
  obtain ⟨e,he,first⟩ := knows (x := 1) (y := 2) (z := 3) (w := 4) (by decide)
    (fun _ hc => List.mem_append_left _ (List.mem_append_left _ hc)) (by decide +kernel)
  obtain ⟨g,hg,second⟩ := knows (x := 2) (y := 7) (z := 5) (w := 6) (by decide)
    (fun _ hc => List.mem_append_left _ (List.mem_append_right _ hc)) (by decide +kernel)
  obtain ⟨h,hh,third⟩ := knows (x := 7) (y := 1) (z := 8) (w := 9) (by decide)
    (fun _ hc => List.mem_append_right _ hc) (by decide +kernel)
  rintro ⟨a,model⟩
  have left := (first a).mp (model e he)
  have middle := (second a).mp (model g hg)
  have right := (third a).mp (model h hh)
  cases one : a 1 <;> cases two : a 2 <;> cases seven : a 7 <;>
    simp [one,two,seven] at left middle right

private theorem close_board (q : Query) (a : Assignment) :
    (Feedback.close q).1.Holds a → q.1.Holds a := by
  rw [Feedback.close,(Feedback.tick_rounds q _).1]
  generalize Feedback.mass q.2 = i
  induction i with
  | zero => exact id
  | succ i ih => rw [Function.iterate_succ_apply']; exact fun model => ih (Feedback.step_board model)

private theorem feedback_inconsistent {q : Query} (no : ¬ XORSAT.Satisfiable q.1) :
    Feedback.solve q = some false := by
  let closed := Feedback.close q
  have fail : ¬ (SignedAffineStamps.analyze (SeedBinary.extend closed)).1 := by
    intro yes
    obtain ⟨a,model⟩ := (SignedAffineStamps.analyze_live _).mp yes
    exact no ⟨a,close_board q a ((SeedBinary.extend_holds ..).mp model)⟩
  have result : PlaneWords.compile closed = some [[]] := by simp [PlaneWords.compile,fail]
  have invalid : TwoSAT.solve ([[]] : CNF Nat) = false := by decide +kernel
  simp [Feedback.solve,PlaneWords.solve,show Feedback.close q = closed from rfl,result,invalid]

theorem raw_decided : solveCNF raw = some false := by
  have closed : Feedback.close input = input := Feedback.close_at_fixed _ 0 (by omega) prior_fixed
  have no : ¬ XORSAT.Satisfiable (prepare input).1 := by
    rintro ⟨a,model⟩
    rw [prepare,closed] at model
    exact learned_inconsistent ⟨a,((AffineRelativeBasis.holds_append ..).mp model).1⟩
  simp [solveCNF,raw_input,solve,feedback_inconsistent no]

theorem raw_unsatisfiable : ¬ raw.Satisfiable :=
  fun sat => Bool.false_ne_true ((solveCNF_exact raw_decided).mpr sat)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet.Triangle
