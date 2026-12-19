import ResidualFourChoiceFeedbackRoundAffineWidth
import ResidualAffineEmptyThreePaddingPigeonhole
import ResidualQuarticUnitResolutionControls

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.Width.Tests

open Cslib.Logic.PL Cslib.Complexity AffineSharedElimination
open CanonicalResidual.AffineEmptyThreeEncoding.Padding
  (family family_normal_form family_unsat family_width_lower)
open CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution.Controls
  (fano_width_four fano_not_width_three)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls
  (fano_width_is_sharp)
open CanonicalResidual.NAE (fano fanoTriples)

set_option maxHeartbeats 850000
set_option maxRecDepth 24000

theorem padded_pigeonhole_declines {m n : Nat} (crowded : n < m) (wide : 4 < n) :
    (family m n).IsExactThreeDistinct ∧ ¬ (family m n).Satisfiable ∧ refutes (family m n) = false := by
  have form := family_normal_form m n
  refine ⟨form.1,family_unsat crowded,Bool.eq_false_of_not_eq_true ?_⟩
  intro good
  exact (Nat.not_le.mpr wide) (family_width_lower
    (refutes_width_four (fun r used => (form.1 r used).1.le) form.2.1 good))

theorem six_pigeons_five_holes : ¬ (family 6 5).Satisfiable ∧ refutes (family 6 5) = false :=
  (padded_pigeonhole_declines (m := 6) (n := 5) (by decide) (by decide)).2

theorem padded_pigeonhole_all_rounds {m n : Nat} (wide : 4 < n) (round : Nat) :
    Update.accepts (stage (basis (family m n))
      (denials ((step (basis (family m n),AffineCache.stock (family m n)))^[round] []))) [] = true := by
  have form := family_normal_form m n
  exact round_live_of_no_width_four (fun r used => (form.1 r used).1.le)
    (redundant_of_empty form.2.1) (fun proof => (Nat.not_le.mpr wide) (family_width_lower proof)) round

private def name (v : Fin 7) : Nat := v.val+1

private def localColor (i j : Fin 7) (x y : Bool) (v : Nat) : Bool :=
  if x == y then
    if v == name i || v == name j then x else !x
  else
    let away := (fanoTriples.find? fun line => !line.contains (name i) && !line.contains (name j)).getD []
    if away.contains v || v == name j then y else x

private theorem fano_checks : ∀ (i j : Fin 7) (x y : Bool), (i = j → x = y) →
    (localColor i j x y (name i) = x ∧ localColor i j x y (name j) = y) ∧
    (visible fano ((name i,x),(name j,y))).eval (localColor i j x y) = true := by
  decide +kernel

private theorem fano_name {l : Literal Nat} (seen : l ∈ fano.flatten) : ∃ i : Fin 7, name i = l.1 := by
  have bounds : fano.flatten.all (fun k => decide (0 < k.1 ∧ k.1 ≤ 7)) = true := by decide +kernel
  obtain ⟨positive,room⟩ := of_decide_eq_true (List.all_eq_true.mp bounds l seen)
  exact ⟨⟨l.1-1,by omega⟩,by change l.1-1+1 = l.1; omega⟩

private theorem fano_local (p : Key) (used : p ∈ keys fano) : LocalModel fano [] p := by
  obtain ⟨left,right,_⟩ := (keys_member fano p).mp used
  obtain ⟨i,ni⟩ := fano_name left
  obtain ⟨j,nj⟩ := fano_name right
  have signs (same : i = j) : p.1.2 = p.2.2 :=
    (literalCompatible_exact ..).mp (key_compatible used) (ni.symm.trans ((congrArg name same).trans nj))
  obtain ⟨pins,observed⟩ := fano_checks i j p.1.2 p.2.2 signs
  obtain ⟨⟨u,x⟩,⟨v,y⟩⟩ := p
  dsimp only at ni nj pins observed
  rw [ni,nj] at pins observed
  exact ⟨localColor i j x y,by simpa only [List.append_nil] using observed,pins⟩

theorem fano_fixed_empty : close (basis fano,AffineCache.stock fano) = [] ∧ refutes fano = false := by
  have width : ∀ r ∈ fano,r.length ≤ 3 := (widthCheck_exact _).mp (by decide +kernel)
  have noAffine : AffineCertificate.extract fano = [] := by decide +kernel
  have noShort : (basis fano).1 = [] := by decide +kernel
  exact local_models_prevent_rejection width (redundant_of_empty noAffine) (by rw [noShort]; exact ⟨fun _ => false,rfl⟩)
    fano_local

theorem fano_separates_width_four :
    fano.RefutableInWidth 4 ∧ ¬ fano.RefutableInWidth 3 ∧
      FourLiteralReturn.BinaryReturn.UnitSimulation.unitReject fano = true ∧ refutes fano = false :=
  ⟨fano_width_four,fano_not_width_three,fano_width_is_sharp.1,fano_fixed_empty.2⟩

def opposing : CNF Nat := [[(0,false)],[(0,true)]]

theorem opposing_has_no_affine : AffineCertificate.extract opposing = [] := by decide +kernel

theorem opposing_refuted : refutes opposing = true := by decide +kernel

def redundantGate : CNF Nat :=
  ProjectionWidth.K33Parity.rows (0,1,2,false) ++ [[(0,false)],[(1,false)],[(2,false)]]

theorem nonempty_but_redundant : AffineCertificate.extract redundantGate ≠ [] ∧ AffineRedundant redundantGate := by
  refine ⟨by decide +kernel,?_⟩
  intro a originalShort
  have units : ∀ v : Fin 3, [(v.val,false)] ∈ (basis redundantGate).1 := by decide +kernel
  have bit (v : Fin 3) : a v.val = false := by
    simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp originalShort [(v.val,false)] (units v)
  have names : redundantGate.vars.all (fun v => decide (v < 3)) = true := by decide +kernel
  apply AffineCache.core_holds
  have same : redundantGate.eval a = redundantGate.eval (fun _ => false) := by
    apply CNF.eval_congr
    intro v seen
    exact bit ⟨v,of_decide_eq_true (List.all_eq_true.mp names v seen)⟩
  exact same.trans (by decide +kernel)

#eval do
  let counts := ((family 6 5).length,fano.length,refutes opposing)
  IO.println s!"padded pigeonhole rows, Fano rows, opposing-unit verdict: {repr counts}"
  if !counts.2.2 then throw (IO.userError "The direct contradictory control was not refuted.")

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.Width.Tests
