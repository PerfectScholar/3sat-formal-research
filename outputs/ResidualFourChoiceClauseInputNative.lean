import ResidualFourChoiceClauseInput

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encL := BatchBinary.encLit
private abbrev encR := BatchBinary.encRow
private abbrev encLine := encList encBool
private abbrev encLocal := encList encLine
private abbrev encSlabs := encList encLocal
abbrev encTable : Table ↪ List Bool := encList encSlabs

private theorem compatible_poly : ComputableInPolyTime
    (fun p : Literal Nat × Literal Nat => literalCompatible p.1 p.2)
    (encPair encL encL) encBool := by
  let left := fst encL encL
  let right := snd encL encL
  exact bool_or' (bool_not.comp (beq left.fst' right.fst')) (beq left.snd' right.snd')

private theorem localTable_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat => localTable p.1 p.2)
    (encPair encR encR) encLocal := by
  let pair := encPair encR encR
  let one := encPair pair encL
  have line : ComputableInPolyTime
      (fun p : (Clause Nat × Clause Nat) × Literal Nat => p.1.2.map (literalCompatible p.2))
      one encLine :=
    mapWithInput (f := fun (p : (Clause Nat × Clause Nat) × Literal Nat) l =>
      literalCompatible p.2 l)
      (fst pair encL).snd'
      (compatible_poly.comp ((fst one encL).snd'.prod (snd one encL)))
  exact mapWithInput (f := fun (p : Clause Nat × Clause Nat) l => p.2.map (literalCompatible l))
    (fst encR encR) line

theorem compile_poly : ComputableInPolyTime compile encCNF encTable := by
  let context := encPair encCNF encR
  have slabs : ComputableInPolyTime
      (fun p : CNF Nat × Clause Nat => p.1.map (localTable p.2)) context encSlabs :=
    mapWithInput (f := fun (p : CNF Nat × Clause Nat) r => localTable p.2 r) (fst encCNF encR)
      (localTable_poly.comp ((fst context encR).snd'.prod (snd context encR)))
  exact mapWithInput (f := fun (f : CNF Nat) r => f.map (localTable r)) id' slabs

theorem widthCheck_poly : ComputableInPolyTime widthCheck encCNF encBool :=
  allWithInput id' ((unary_le' (length_list encL) (const 3)).comp (snd encCNF encR))

theorem reduce_poly : ComputableInPolyTime reduce encCNF encTable :=
  widthCheck_poly.ite compile_poly (const (compile [[]]))

theorem decision_hard : NPHard encTable Decision :=
  ThreeSAT_npHard.trans ⟨reduce,reduce_poly,reduce_exact⟩

theorem P_eq_NP_of_total_poly (runtime : ComputableInPolyTime solveTable encTable (encOption encBool))
    (total : ∀ f : CNF Nat, ∃ b, solveRaw f = some b)
    {A : Type} (encA : A ↪ List Bool) : P encA = NP encA := by
  have rawPoly : ComputableInPolyTime solveRaw encCNF (encOption encBool) := runtime.comp reduce_poly
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ encA
  refine ⟨fun f => (solveRaw f).elim false id,?_,?_⟩
  · exact optionElimWithInput (body := fun (_ : CNF Nat) b => b)
      rawPoly (const false) (snd encCNF encBool)
  · intro f
    obtain ⟨b,hit⟩ := total f
    simpa [hit] using (solveRaw_exact hit).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput
