import ResidualPinnedProjection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision

/-! The projection and its check apply to the actual binary-encoded query. -/
namespace CanonicalResidual.PinnedProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseRefinement (pinned next prepare localQuery)

private theorem sourceName_poly : ComputableInPolyTime sourceName encNat encNat :=
  binary_sub' (binary_div.comp (id'.prod (const 4))) (const 1)

private theorem cleanLiteral_poly : ComputableInPolyTime cleanLiteral BatchBinary.encLit BatchBinary.encLit :=
  (sourceName_poly.comp (fst encNat encBool)).prod (snd encNat encBool)

private theorem selectorLiteral_poly : ComputableInPolyTime selectorLiteral encNat BatchBinary.encLit :=
  sourceName_poly.prod (beq (binary_mod.comp (id'.prod (const 4))) (const 2))

private theorem readRow_poly : ComputableInPolyTime readRow BatchBinary.encRow encCNF := by
  let head := listHeadDWithInput (id' (encIn := BatchBinary.encRow)) (const ((0,true) : Literal Nat))
  let name := (fst encNat encBool).comp head
  let sign := (snd encNat encBool).comp head
  have trailing := (ComputableInPolyTime.map cleanLiteral_poly).comp (listTail BatchBinary.encLit)
  have decoded := cons' (selectorLiteral_poly.comp name) trailing
  have hasHead := bool_and' (binary_lt' (const 2) name) (bool_not.comp sign)
  have emptyClause := beq (id' (encIn := BatchBinary.encRow)) (const ([(2,true)] : Clause Nat))
  exact emptyClause.ite (const ([[]] : CNF Nat)) (hasHead.ite (cons' decoded (const [])) (const []))

theorem recover_poly : ComputableInPolyTime recover encCNF encCNF :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => readRow r) id'
    (readRow_poly.comp (snd encCNF BatchBinary.encRow))

theorem phaseZero_poly : ComputableInPolyTime phaseZero encCNF encCNF := by
  have input := TwoTerminalHardPhase.build_poly.prod
    (const (((0,1),(false,false)) : TwoTerminal.Ends × DemandedPhases.Phase) (encOut :=
      encPair (encPair encNat encNat) (encPair encBool encBool)))
  apply (DemandedPhases.fix_poly.comp input).of_enc_eq
  intro f
  exact congrArg encCNF (restrict_build f).symm

theorem project_poly : ComputableInPolyTime project encCNF encCNF :=
  (beq (phaseZero_poly.comp recover_poly) id').ite recover_poly id'

theorem P_eq_NP_of_answering_projected (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) → ∀ t,
      next (prepare (pinned f)) = .inr t →
      (ask (project (localQuery (pinned f) t)) = true ↔ f.Satisfiable)) :
    ∀ {Input : Type} (enc : Input ↪ List Bool), P enc = NP enc := by
  apply PhaseRefinement.P_eq_NP_of_answering_selected (ask ∘ project) (native.comp project_poly)
  intro f width t picked
  simpa only [Function.comp_apply] using
    (correct f width t picked).trans (PhaseRefinement.pinned_query_sat picked).symm

end CanonicalResidual.PinnedProjection

#print axioms CanonicalResidual.PinnedProjection.project_poly
#print axioms CanonicalResidual.PinnedProjection.P_eq_NP_of_answering_projected
