import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathRecoverEdges

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Input := encPair F U

private theorem sampleEdge_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => sampleEdge p.1 p.2) Input E := by
  let j := unary_mul' (const 3) (snd F U)
  let row := listGetDWithInput (fst F U) j []
  let value (k : Nat) := (listGetDWithInput row (const k) (0,false)).fst'
  exact (binary_div' (value 0) (const 3)).prod (binary_div' (value 1) (const 3))

private theorem sampleOriginal_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => sampleOriginal p.1 p.2) Input E := by
  let j := unary_mul' (const 43) (snd F U)
  let left := sampleEdge_poly.comp ((fst F U).prod j)
  let right := sampleEdge_poly.comp ((fst F U).prod (unary_add' j (const 42)))
  exact left.fst'.prod right.snd'

theorem recoverEdges_poly : ComputableInPolyTime recoverEdges F Es := by
  have slim : ComputableInPolyTime OneMiddle.narrow R B :=
    (unary_le' (length_list L) (const (encOut := U) 2)).of_enc_eq (fun _ => by simp [OneMiddle.narrow])
  let count := (length_list R).comp (filter slim)
  let slots := unary_range' (unary_div' count (const stride))
  exact (mapWithInput (f := sampleOriginal) slots sampleOriginal_poly).of_enc_eq (fun _ => by
    simp [recoverEdges,OneMiddle.binaryPart])

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery
