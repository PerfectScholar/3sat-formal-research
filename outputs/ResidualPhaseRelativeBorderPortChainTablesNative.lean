import ResidualPhaseRelativeBorderPortChainTables
import CslibFrontier.Computability.PolyTime.CSP.Table
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NeutralCycle (Gate)

private abbrev V := encNat
private abbrev B := encList encBool
private abbrev S := encodeRegion
private abbrev G := encodeGate
private abbrev D := encList V
private abbrev R := encPair S B
private abbrev T := Cslib.Complexity.CSP.encTable
private abbrev C := encConstraint T V
abbrev encodeTables := encCSP Cslib.Complexity.CSP.encTable encNat

set_option maxHeartbeats 1000000

private theorem names_poly : ComputableInPolyTime portNames S D := by
  let p := (snd V (encPair V V)).snd'
  exact (map (binary_sub' p (const 2))).comp (filter (binary_le' (const 2) p))

private theorem formula_poly : ComputableInPolyTime nameFormula D encCNF :=
  map (cons' (id'.prod (const true)) (const []))

theorem scope_poly : ComputableInPolyTime scope S D := by
  have c := CNF.computableInPolyTime_distinctVars V
  exact c.comp (formula_poly.comp names_poly)

theorem choices_poly : ComputableInPolyTime choices encUnary (encList B) := by
  let equal (n : Nat) := decide_eq' (id' (encIn := encUnary)) (const n)
  have selection := (equal 0).ite (const (bitWords 0))
    ((equal 1).ite (const (bitWords 1))
      ((equal 2).ite (const (bitWords 2)) (const (encOut := encList B) (bitWords 3))))
  exact selection.of_enc_eq (fun n => by simp [choices])

private theorem readBits_poly :
    ComputableInPolyTime (fun p : (List Gate × List Bool) × Nat => read (withBits p.1.1 p.1.2) p.2)
      (encPair R V) encBool := by
  let query := fst R V
  let symbol := snd R V
  have src := (formula_poly.comp scope_poly).comp query.fst'
  have bits := listToBits.comp query.snd'
  have assigned := SAT.computableInPolyTime_assignment.comp
    ((src.prod bits).prod (binary_sub' symbol (const 2)))
  have code := (binary_le' symbol (const 1)).ite (beq symbol (const 1)) assigned
  apply code.of_enc_eq
  rintro ⟨⟨gs,bs⟩,i⟩
  change encBool (read (withBits gs bs) i) =
    encBool (if decide (i≤1)=true then i==1 else withBits gs bs (i-2))
  cases i with
  | zero => rfl
  | succ n => cases n <;> simp [read]

theorem testRow_poly :
    ComputableInPolyTime (fun p : List Gate × List Bool => testRow p.1 p.2) R encBool := by
  let input := fst R G
  let gate := snd R G
  have b := bool_not.comp (readBits_poly.comp (input.prod gate.snd'.snd'))
  have row := cons' (gate.fst'.prod b) (cons' (gate.snd'.fst'.prod b) (const []))
  have binary := mapWithInput
    (f := fun (p : List Gate × List Bool) g => binaryRow (withBits p.1 p.2) g)
    (fst S B) row
  exact TwoSAT.computableInPolyTime_solve.comp binary

attribute [local irreducible] scope choices testRow

theorem table_poly : ComputableInPolyTime table S C := by
  have length := (length_list V).comp scope_poly
  have rows := filterWithInput (test := testRow) (choices_poly.comp length) testRow_poly
  have fields := (unary_to_binary.comp length).prod rows
  have relation : ComputableInPolyTime (fun gs => (table gs).rel) S T :=
    fields.of_enc_eq (fun _ => rfl)
  exact (encConstraint_mk_polyTime relation scope_poly).of_enc_eq (fun _ => rfl)

theorem tables_poly : ComputableInPolyTime tables encodeNet encodeTables := map table_poly

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge
