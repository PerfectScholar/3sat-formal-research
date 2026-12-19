import ResidualHornOrientation
import ResidualHornBlockNative

namespace CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encIdx := encPair encLit encUnary

private theorem rowChecks_poly : ComputableInPolyTime rowChecks encRow encCNF := by
  let arg := encPair encRow encIdx
  let src := fst arg encLit
  have tail := listDropWithInput (fst encRow encIdx) (unary_add' (snd encRow encIdx).snd' (const 1))
  have one := cons' (src.snd'.fst') (cons' (snd arg encLit) (const ([] : Clause Nat)))
  have rows : ComputableInPolyTime
      (fun p : Clause Nat × (Literal Nat × Nat) => (p.1.drop (p.2.2+1)).map fun r => [p.2.1,r]) arg encCNF :=
    mapWithInput tail one
  exact flatMapWithInput (zipIdx encLit) rows

theorem checks_poly : ComputableInPolyTime checks encCNF encCNF :=
  flatMapWithInput id' (rowChecks_poly.comp (snd encCNF encRow))

private theorem rename_poly : ComputableInPolyTime
    (fun p : CNF Nat × Literal Nat => PolarityChange.lit (TwoSAT.assignment p.1) p.2)
      (encPair encCNF encLit) encLit := by
  let l := snd encCNF encLit
  let flip := TwoSAT.computableInPolyTime_assignment.comp ((fst encCNF encLit).prod l.fst')
  exact l.fst'.prod (flip.ite (bool_not.comp l.snd') l.snd')

theorem paint_poly : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => PolarityChange.formula (TwoSAT.assignment p.1) p.2)
      (encPair encCNF encCNF) encCNF := by
  let arg := encPair encCNF encCNF
  let pair := encPair arg encRow
  have row : ComputableInPolyTime
      (fun p : (CNF Nat × CNF Nat) × Clause Nat => PolarityChange.row (TwoSAT.assignment p.1.1) p.2)
        pair encRow :=
    mapWithInput (snd arg encRow)
      (rename_poly.comp ((fst pair encLit).fst'.fst'.prod (snd pair encLit)))
  exact mapWithInput (snd encCNF encCNF) row

attribute [local irreducible] TwoSAT.assignment TwoSAT.solve HornSAT.solve PolarityChange.formula checks

theorem oriented_poly : ComputableInPolyTime oriented encCNF encCNF := by
  have data : ComputableInPolyTime (fun f : CNF Nat => (checks f,f)) encCNF (encPair encCNF encCNF) :=
    checks_poly.prod (id' (encIn := encCNF))
  exact (paint_poly.comp data).of_enc_eq (fun _ => rfl)

theorem decideHorn_poly : ComputableInPolyTime decideHorn encCNF (encOption encBool) := by
  have possible := TwoSAT.computableInPolyTime_solve.comp checks_poly
  have solve := (optionSome encBool).comp (HornSAT.computableInPolyTime_solve.comp oriented_poly)
  exact (possible.ite solve (const none)).of_enc_eq (fun _ => rfl)

theorem rowChecks_count (c : Clause Nat) : (rowChecks c).length ≤ c.length ^ 2 := by
  induction c with
  | nil => simp [rowChecks]
  | cons l rest ih =>
    rw [rowChecks_cons,List.length_append,List.length_map,List.length_cons]
    nlinarith

end CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation.decideHorn_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation.rowChecks_count

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation.paint_poly
