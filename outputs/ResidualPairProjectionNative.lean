import ResidualPairProjection
import ResidualTwoTerminalNative

/-! Native time for building the exact factored projection. -/
namespace CanonicalResidual.PairProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encEnds := encPair encNat encNat
abbrev encInput := encPair encCNF encEnds

private theorem touches_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Clause Nat => touches p.1 p.2)
    (encPair encEnds BatchBinary.encRow) encBool := by
  let enc := encPair encEnds BatchBinary.encRow
  let ends := (fst enc BatchBinary.encLit).fst'
  let name := (snd enc BatchBinary.encLit).fst'
  exact anyWithInput (snd encEnds BatchBinary.encRow)
    (bool_or' (beq name ends.fst') (beq name ends.snd'))

private theorem touchedInput_poly : ComputableInPolyTime (fun p : Input × Clause Nat => touches p.1.2 p.2)
    (encPair encInput BatchBinary.encRow) encBool :=
  touches_poly.comp ((fst encInput BatchBinary.encRow).snd'.prod (snd encInput BatchBinary.encRow))

theorem localRows_poly : ComputableInPolyTime localRows encInput encCNF :=
  filterWithInput (fst encCNF encEnds) touchedInput_poly

theorem outsideRows_poly : ComputableInPolyTime outsideRows encInput encCNF :=
  filterWithInput (fst encCNF encEnds) (bool_not.comp touchedInput_poly)

theorem phase_poly (x y : Bool) :
    ComputableInPolyTime (fun p : Input => phase p x y) encInput encCNF := by
  let ends := snd encCNF encEnds
  have first := TwoTerminal.restrict_poly.comp (localRows_poly.prod (ends.fst'.prod (const x)))
  exact TwoTerminal.restrict_poly.comp (first.prod (ends.snd'.prod (const y)))

theorem project_poly : ComputableInPolyTime project encInput encCNF := by
  have left := CrossingProjection.resolve_poly.comp ((phase_poly false false).prod (phase_poly false true))
  have right := CrossingProjection.resolve_poly.comp ((phase_poly true false).prod (phase_poly true true))
  exact listAppend' outsideRows_poly (CrossingProjection.resolve_poly.comp (left.prod right))

end CanonicalResidual.PairProjection

#print axioms CanonicalResidual.PairProjection.project_poly
