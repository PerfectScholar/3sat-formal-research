import ResidualAffinePhaseMaskGramAlternationClosure
import ResidualAffinePhaseMaskRankOneClosureNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000

theorem decide_poly : ComputableInPolyTime decide encQuery (encOption encBool) :=
  decideQuery_poly.comp RankOneClosure.close_poly

def solve (q : Query) : Option Bool := (decide q).orElse fun _ => Alternation.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases h : decide q with
  | none => exact Alternation.solve_exact (by simpa [solve,h] using hit)
  | some ans =>
    have e : ans = b := by simpa [solve,h] using hit
    exact e ▸ decide_exact h

theorem solve_extends {q : Query} {b : Bool} (prior : Alternation.solve q = some b) :
    solve q = some b := by
  cases h : decide q with
  | none => simpa [solve,h] using prior
  | some ans =>
    have agree := (decide_exact h).trans (Alternation.solve_exact prior).symm
    have e : ans = b := Bool.eq_iff_iff.mpr agree
    simp [solve,h,e]

attribute [local irreducible] decide Alternation.solve in
theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) := by
  have prog := optionElimWithInput (body := fun (_ : Query) b => some b) decide_poly
    Alternation.solve_poly ((optionSome encBool).comp (snd encQuery encBool))
  exact prog.of_enc_eq (fun q => by unfold solve; cases decide q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF encCNF (encOption encBool) :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Closure
