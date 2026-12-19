import ResidualBinaryFrameRollingNative

namespace CanonicalResidual.BinaryFrameMonomials.Rolling

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary)

private abbrev G := XORSAT.encoding
private abbrev S := encPair G encCNF
private abbrev N := encNames
private abbrev P := encPolynomial
private abbrev I := encPair encUnary S
private abbrev O := encOption encBool
private abbrev CenteredInput := (Nat × State) × List Nat
private abbrev W := encPair I N

theorem names_poly : ComputableInPolyTime names S N :=
  listAppend' ((CNF.computableInPolyTime_vars encNat).comp (snd G encCNF))
    (PhaseJoin.AffineRows.labels_poly.comp (fst G encCNF))

private theorem centerValid_poly :
    ComputableInPolyTime (fun p : CenteredInput => p.1.2.2.eval p.2.contains) W encBool := by
  let frame := (fst I N).snd'.snd'.prod (snd I N)
  exact (frameEval_poly.comp (frame.prod (const (encOut := N) []))).of_enc_eq (fun p => by
      apply congrArg encBool
      apply CNF.eval_congr
      intro v _
      change p.2.contains v = p.2.contains v + false
      cases p.2.contains v <;> rfl)

private def gatherRun (p : CenteredInput) : Parameters × XORSAT.System :=
  ((ctx p.1.2.2 p.2 (names p.1.2),p.1.1),p.1.2.1)

private theorem gatherRun_poly : ComputableInPolyTime gatherRun W encRun := by
  let pair := fst I N
  let limit := pair.fst'
  let s := pair.snd'
  let f := s.snd'
  let base := snd I N
  let context := ((f.prod (PinSummary.ExteriorScope.GuardImplicationTable.build_poly.comp f)).prod base).prod
    (names_poly.comp s)
  exact (context.prod limit).prod s.fst'

private def savedRun (p : CenteredInput) : Option Polynomial :=
  run (gatherRun p).1 (gatherRun p).2

private theorem savedRun_poly : ComputableInPolyTime savedRun W (encOption P) :=
  ComputableInPolyTime.comp (encIn := W) (encMid := encRun) (encOut := encOption P)
    (f := fun p : Parameters × XORSAT.System => run p.1 p.2) (g := gatherRun) run_poly gatherRun_poly

private def hasKey (p : Polynomial) : Bool := !p.isEmpty

private theorem hasKey_poly : ComputableInPolyTime hasKey P encBool :=
  bool_not.comp (listIsEmpty (encA := N) (encL := P))

private theorem mapAnswer_poly :
    ComputableInPolyTime (fun p => (savedRun p).map hasKey) W O :=
  optionMapWithInput (encA := W) (encB := P) (encC := encBool)
    (value := savedRun) (f := fun _ p => hasKey p) savedRun_poly (hasKey_poly.comp (snd W P))

theorem solveWith_poly :
    ComputableInPolyTime (fun p : CenteredInput => solveWith p.1.1 p.1.2 p.2) W O := by
  change ComputableInPolyTime
    (fun p : CenteredInput => if p.1.2.2.eval p.2.contains then (savedRun p).map hasKey else some false) W O
  exact centerValid_poly.ite mapAnswer_poly (const (encOut := O) (some false))

set_option maxHeartbeats 1600000 in
theorem solve_poly : ComputableInPolyTime (fun p : Nat × State => solve p.1 p.2) I O := by
  let state := snd encUnary S
  let frame := state.snd'
  let R := BatchBinary.encRow
  have short : ComputableInPolyTime (fun p : (Nat × State) × Clause Nat => binary p.2)
      (encPair I R) encBool :=
    unary_le' ((length_list BatchBinary.encLit).comp (snd I R)) (const (encOut := encUnary) 2)
  have width : ComputableInPolyTime (fun p : Nat × State => p.2.2.all binary) I encBool :=
    allWithInput (test := fun (_ : Nat × State) r => binary r) frame short
  have supplied : ComputableInPolyTime (fun p : Nat × State => (p,center p.2.2)) I (encPair I N) :=
    id'.prod (center_poly.comp frame)
  have probe := ComputableInPolyTime.comp (encIn := I) (encMid := encPair I N) (encOut := O)
    solveWith_poly supplied
  exact (width.ite probe (const (encOut := O) none)).of_enc_eq (fun _ => rfl)

theorem decideCNF_poly (fallbackCap : Nat) :
    ComputableInPolyTime (decideCNF fallbackCap) encCNF O := by
  have reduce := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := N) []))
  have cap : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF encUnary :=
    length_list BatchBinary.encRow
  have rolling := solve_poly.comp (cap.prod reduce)
  have dispatched := optionElimWithInput (encC := O) (body := fun (_ : CNF Nat) b => some b)
    rolling (AffineRelativeBasis.decideCNF_poly fallbackCap) ((optionSome encBool).comp (snd encCNF encBool))
  exact dispatched.of_enc_eq
    (fun f => by cases answer : solve f.length (AffineAbsorption.reduce (f,[])) <;> simp [decideCNF,answer])

end CanonicalResidual.BinaryFrameMonomials.Rolling
