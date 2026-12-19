import ResidualBinaryInterface
import ResidualTwoTerminalNative

/-! Native costs include the complete component scan and the failed candidates. -/
namespace CanonicalResidual.BinaryInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Ends Region bits)

private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encRegion := encPair encEnds encNames
private abbrev encInput := encPair encCNF encRegion
private abbrev encPhase := encPair encBool encBool

private theorem widthCheck_poly : ComputableInPolyTime widthCheck encCNF encBool := by
  unfold widthCheck
  fun_prop

set_option maxHeartbeats 800000 in
theorem binaryPhases_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => binaryPhases p.1 p.2) encInput encBool := by
  have check (a b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Region =>
      widthCheck (TwoTerminal.specification p.1 p.2.1 p.2.2 a b)) encInput encBool := by
    have pin : ComputableInPolyTime (fun p : CNF Nat × Region => (p,(a,b))) encInput
        (encPair encInput encPhase) := id'.prod (const (a,b))
    exact widthCheck_poly.comp' (TwoTerminal.specification_poly.comp' pin)
  have run := bool_and' (check false false) (bool_and' (check false true)
    (bool_and' (check true false) (check true true)))
  apply run.of_enc_eq
  intro p
  simp [binaryPhases,bits]

theorem summarize_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => summarize p.1 p.2) encInput encCNF :=
  TwoTerminal.summarizeWith_poly (bool_not.comp TwoSAT.computableInPolyTime_solve)

theorem replace_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => replace p.1 p.2) encInput encCNF := by
  let keep := (fst encCNF encRegion).prod (snd encCNF encRegion).snd'
  exact listAppend' (TwoTerminal.outsideRows_poly.comp keep) summarize_poly

theorem accepts_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => accepts p.1 p.2) encInput encBool := by
  let keep := (fst encCNF encRegion).prod (snd encCNF encRegion).snd'
  let length := length_list BatchBinary.encRow
  have want := length.comp summarize_poly
  have haveRows := length.comp (TwoTerminal.localRows_poly.comp keep)
  exact (bool_and' TwoTerminal.checkLayout_poly binaryPhases_poly).ite
    (unary_le' want haveRows) (const false)

theorem candidates_poly : ComputableInPolyTime candidates encCNF (encList encRegion) :=
  TwoTerminal.fullCandidates_poly

theorem locate_poly : ComputableInPolyTime locate encCNF (encOption encRegion) := by
  have scan := findWithInput (test := accepts) candidates_poly accepts_poly
  exact scan.of_enc_eq (fun f => congrArg (encOption encRegion) (locate_eq f))

theorem step_poly : ComputableInPolyTime step encCNF encCNF :=
  optionElimWithInput (body := replace) locate_poly id' replace_poly

end CanonicalResidual.BinaryInterface

#print axioms CanonicalResidual.BinaryInterface.summarize_poly
#print axioms CanonicalResidual.BinaryInterface.candidates_poly
#print axioms CanonicalResidual.BinaryInterface.locate_poly
#print axioms CanonicalResidual.BinaryInterface.step_poly
