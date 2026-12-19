import ResidualGuardedParityCutSymbolic
import ResidualPhaseAffineViewsNative
import ResidualBoundedPivotNative

namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)
open Neighbourhood.AffineViews (otherNames choose)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encSigns := encPair (encPair encNat encNat) encBool
private abbrev encAnchored := encPair (encPair encCNF encNat) encEqn
abbrev encSummary := encPair encSystem encCNF
abbrev encStep := encPair (encPair encNames encSummary) encNat

private theorem rename_poly :
    ComputableInPolyTime (fun p : ((Nat × Nat) × Bool) × Literal Nat =>
      renameLiteral p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair encSigns encLit) encLit := by
  let signs := fst encSigns encLit
  let lit := snd encSigns encLit
  let test := decide_eq' lit.fst' signs.fst'.fst'
  have yes := signs.fst'.snd'.prod (bool_xor.comp (signs.snd'.prod lit.snd'))
  exact (ite_decide test yes lit).of_enc_eq (fun p => by simp [renameLiteral,Bool.add_eq_xor])

theorem replace_poly :
    ComputableInPolyTime (fun p : ((Nat × Nat) × Bool) × CNF Nat =>
      replace p.2 p.1.1.1 p.1.1.2 p.1.2) (encPair encSigns encCNF) encCNF := by
  let src := fst (encPair encSigns encRow) encLit
  have lit := rename_poly.comp (src.fst'.prod (snd (encPair encSigns encRow) encLit))
  have row := mapWithInput (f := fun (p : ((Nat × Nat) × Bool) × Clause Nat) l =>
    renameLiteral p.1.1.1 p.1.1.2 p.1.2 l) (snd encSigns encRow) lit
  let full := fst (encPair encSigns encCNF) encRow
  exact mapWithInput (snd encSigns encCNF) (row.comp (full.fst'.prod (snd (encPair encSigns encCNF) encRow)))

private theorem other_poly :
    ComputableInPolyTime otherNames (encPair encNat encEqn) encNames := by
  let ctx := fst (encPair encNat encEqn) encNat
  let n := snd (encPair encNat encEqn) encNat
  have drop : ComputableInPolyTime (fun p : (Nat × Eqn) × Nat => p.2 != p.1.1)
      (encPair (encPair encNat encEqn) encNat) encBool :=
    (bool_not.comp (decide_eq' n ctx.fst')).of_enc_eq (fun p => by
      apply congrArg (encBool : Bool → List Bool)
      apply Bool.eq_iff_iff.mpr
      simp)
  exact filterWithInput (encAffineEquation_vars_polyTime encNat (snd encNat encEqn)) drop

private theorem anchored_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × Eqn => anchored p.1.1 p.1.2 p.2)
      encAnchored (encOption encCNF) := by
  let left := fst (encPair encCNF encNat) encEqn
  let e := snd (encPair encCNF encNat) encEqn
  let rhs := encAffineEquation_rhs_polyTime encNat e
  let names := other_poly.comp (left.snd'.prod e)
  let len := (length_list encNat).comp names
  let name := (headD (encA := encNat) (encL := encNames) 0).comp names
  have fixed := (optionSome encCNF).comp (TwoTerminal.restrict_poly.comp (left.fst'.prod (left.snd'.prod rhs)))
  have sub := (optionSome encCNF).comp (replace_poly.comp (((left.snd'.prod name).prod rhs).prod left.fst'))
  have machine := (decide_eq' len (const 0)).ite fixed ((decide_eq' len (const 1)).ite sub (const none))
  exact machine.of_enc_eq (fun p => by
    unfold anchored
    cases h : otherNames (p.1.2,p.2) with
    | nil => simp [h]
    | cons w tail => cases tail <;> simp [h])

private theorem find_poly : ComputableInPolyTime (fun p : Equations × Nat => choose p.1 p.2)
    (encPair encSystem encNat) (encOption encEqn) := by
  let ctx := encPair encSystem encNat
  let row := encAffineEquation_vars_polyTime encNat (snd ctx encEqn)
  exact findWithInput (test := fun (p : Equations × Nat) e => e.vars.contains p.2)
    (fst encSystem encNat) (contains row (fst ctx encEqn).snd')

theorem step_poly :
    ComputableInPolyTime (fun p : (List Nat × Summary) × Nat => step p.1.1 p.1.2 p.2)
      encStep (encOption encSummary) := by
  let src := fst (encPair encNames encSummary) encNat
  let v := snd (encPair encNames encSummary) encNat
  let aff := src.snd'.fst'
  let cls := src.snd'.snd'
  have selected := find_poly.comp (aff.prod v)
  have changed := AffineRows.step_poly.comp ((src.fst'.prod aff).prod v)
  have free := (optionSome encSummary).comp (aff.prod (BoundedPivot.output_poly.comp (cls.prod v)))
  let ctx := fst encStep encEqn
  have rew := anchored_poly.comp (((cls.prod v).comp ctx).prod (snd encStep encEqn))
  have bound := optionMapWithInput (f := fun (p : ((List Nat × Summary) × Nat) × Eqn) f =>
    (AffineRows.step p.1.1.1 p.1.2 p.1.1.2.1,f))
    rew (((changed.comp ctx).comp (fst (encPair encStep encEqn) encCNF)).prod (snd (encPair encStep encEqn) encCNF))
  have machine := optionElimWithInput
    (body := fun (p : (List Nat × Summary) × Nat) e =>
      (anchored p.1.2.2 p.2 e).map fun f => (AffineRows.step p.1.1 p.2 p.1.2.1,f)) selected free bound
  exact machine.of_enc_eq (fun p => by
    simp only [step,Function.comp_apply]
    cases choose p.1.2.1 p.2 <;> rfl)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.step_poly
