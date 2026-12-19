import ResidualAffineParityBoardProjection
import ResidualAffineParityInterfaceNative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineRows (Equations labels_poly)
open TwoTerminal (localRows_poly)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair G C
private abbrev V := encList encNat
private abbrev J := encOption G

set_option maxHeartbeats 1300000

private theorem hidden_poly :
    ComputableInPolyTime (fun p : Equations × Support => hidden p.1 p.2) (encPair G V) V := by
  let arg := fst (encPair G V) encNat
  exact filterWithInput (test := fun (p : Equations × Support) v => !p.2.contains v)
    (labels_poly.comp (fst G V))
    (bool_not.comp (contains arg.snd' (snd (encPair G V) encNat)))

theorem projected_poly :
    ComputableInPolyTime (fun p : Equations × Support => projected p.1 p.2) (encPair G V) G :=
  (PhaseJoin.AffineRows.project_poly.comp ((fst G V).prod hidden_poly)).of_enc_eq (fun _ => rfl)

theorem interface_poly :
    ComputableInPolyTime (fun p : Equations × Support => interface p.1 p.2) (encPair G V) G := by
  have inputs : ComputableInPolyTime (fun p : Equations × Support => (p,projected p.1 p.2))
      (encPair G V) (encPair (encPair G V) G) := id'.prod projected_poly
  exact (interface_for_poly.comp inputs).of_enc_eq (fun _ => rfl)

theorem packet_poly : ComputableInPolyTime (fun p : State × Support => packet p.1 p.2)
    (encPair M V) J := by
  let X := encPair M V
  let src := fst M V
  let args := src.fst'.prod (snd M V)
  let prepare := (id' (encIn := X)).prod (projected_poly.comp args)
  let original := fst X G
  let background := snd X G
  let local_ := background.prod (localRows_poly.comp (original.fst'.snd'.prod original.snd'))
  let basis := interface_for_poly.comp ((args.comp original).prod background)
  exact (checks_poly.comp ((local_.prod basis).comp prepare)).of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile M J :=
  (compile_for_poly (offer := packet) packet_poly).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt M (encOption encBool) :=
  optionMapWithInput (f := fun (_ : State) g => XORSAT.solve g) (compile_poly.comp BatchRepair.expose_poly)
    (XORSAT.computableInPolyTime_solve.comp (snd M G))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
