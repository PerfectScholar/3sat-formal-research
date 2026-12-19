import ResidualPhaseRelativeBorder

namespace CanonicalResidual.ProjectionWidth.RelativeBorder

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev N := encList encNat
private abbrev B := encPair encNat (encPair encNat encNat)
private abbrev S := encPair encBool (encPair encBool encBool)
private abbrev Q := encPair B N
private abbrev I := encPair C Q
private abbrev H := encPair B S
private abbrev E := encPair S (encOption encBool)
private abbrev T := encList E
private abbrev O := encOption C

set_option maxHeartbeats 1250000
attribute [local irreducible] HullSplit.solve

private theorem names_poly : ComputableInPolyTime names B N := by
  let border := id' (encIn := B)
  exact cons' border.fst' (cons' border.snd'.fst' (cons' border.snd'.snd' (const [])))

private theorem values_poly : ComputableInPolyTime (fun p : Border × Phase => values p.1 p.2) H R := by
  let border := fst B S
  let state := snd B S
  exact cons' (border.fst'.prod state.fst')
    (cons' (border.snd'.fst'.prod state.snd'.fst')
      (cons' (border.snd'.snd'.prod state.snd'.snd') (const [])))

theorem evalPhase_poly :
    ComputableInPolyTime (fun p : (Border × Phase) × Clause Nat => evalPhase p.1.1 p.1.2 p.2)
      (encPair H R) encBool := by
  let J := encPair H R
  exact anyWithInput (test := fun (p : (Border × Phase) × Clause Nat) l => (values p.1.1 p.1.2).contains l)
    (snd H R) (contains (values_poly.comp (fst J L).fst') (snd J L))

theorem evalTable_poly :
    ComputableInPolyTime (fun p : (Border × Phase) × CNF Nat => evalTable p.1.1 p.1.2 p.2)
      (encPair H C) encBool := by
  let J := encPair H C
  exact allWithInput (test := fun (p : (Border × Phase) × CNF Nat) r => evalPhase p.1.1 p.1.2 r)
    (snd H C) (evalPhase_poly.comp ((fst J R).fst'.prod (snd J R)))

private theorem alphabet_poly : ComputableInPolyTime alphabet B R := by
  have literal (b : Bool) : ComputableInPolyTime (fun p : List Nat × Nat => (p.2,b)) (encPair N encNat) L :=
    (snd N encNat).prod (const b)
  have signed := flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (cons' (literal false) (cons' (literal true) (const [])))
  exact signed.comp names_poly

theorem hull_poly :
    ComputableInPolyTime (fun p : Border × List Phase => hull p.1 p.2) (encPair B (encList S)) C := by
  let P := encPair B (encList S)
  let J := encPair P R
  let request := fst J S
  have keep := allWithInput
    (test := fun (p : (Border × List Phase) × Clause Nat) s => evalPhase p.1.1 s p.2)
    (fst P R).snd' (evalPhase_poly.comp ((request.fst'.fst'.prod (snd J S)).prod request.snd'))
  exact filterWithInput (test := fun (p : Border × List Phase) r => p.2.all (fun s => evalPhase p.1 s r))
    ((ConsequenceClosure.shortWords_poly L 2).comp (alphabet_poly.comp (fst B (encList S)))) keep

theorem selected_poly (b : Bool) :
    ComputableInPolyTime (fun ans : Answers => (ans.filter fun e => e.2 == some b).map Prod.fst) T (encList S) :=
  (ComputableInPolyTime.map (fst S (encOption encBool))).comp
    (filter (beq (snd S (encOption encBool)) (const (some b))))

theorem read_poly :
    ComputableInPolyTime (fun p : Border × Answers => read p.1 p.2) (encPair B T) O := by
  let A := encPair B T
  let J := encPair A C
  let request := fst A C
  have ready := allWithInput (test := fun (_ : Border × Answers) item => item.2.isSome) (snd B T)
    (optionIsSome (snd A E).snd')
  have form := hull_poly.comp ((fst B T).prod ((selected_poly true).comp (snd B T)))
  let parent := fst J S
  have excludes := allWithInput
    (test := fun (p : (Border × Answers) × CNF Nat) s => !evalTable p.1.1 s p.2)
    ((selected_poly false).comp request.snd')
    (bool_not.comp (evalTable_poly.comp ((parent.fst'.fst'.prod (snd J S)).prod parent.snd')))
  have finish := (excludes.ite ((optionSome C).comp (snd A C)) (const none)).comp (id'.prod form)
  exact ready.ite finish (const none)

theorem pin_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Border × Phase) => pin p.1 p.2.1 p.2.2) (encPair C H) C := by
  let f := fst C H
  let border := (snd C H).fst'
  let s := (snd C H).snd'
  have first := TwoTerminal.restrict_poly.comp (f.prod (border.fst'.prod s.fst'))
  have second := TwoTerminal.restrict_poly.comp (first.prod (border.snd'.fst'.prod s.snd'.fst'))
  exact TwoTerminal.restrict_poly.comp (second.prod (border.snd'.snd'.prod s.snd'.snd'))

private theorem core_poly : ComputableInPolyTime (fun p : CNF Nat × Region => core p.1 p.2) I C := by
  have binary : ComputableInPolyTime HornHull.isBinary R encBool := unary_le' (length_list L) (const 2)
  exact (filter binary).comp (TwoTerminal.outsideRows_poly.comp ((fst C Q).prod (snd C Q).snd'))

theorem phaseAnswers_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => phaseAnswers p.1 p.2) I T := by
  let request := fst I S
  let boundary := request.snd'.fst'.prod (snd I S)
  have pinCore := pin_poly.comp ((core_poly.comp request).prod boundary)
  have pinLocal := pin_poly.comp
    ((TwoTerminal.localRows_poly.comp (request.fst'.prod request.snd'.snd')).prod boundary)
  have candidates := filterWithInput (test := fun (p : CNF Nat × Region) s => live p.1 p.2 s)
    (const (encIn := I) (encOut := encList S) phases) (TwoSAT.computableInPolyTime_solve.comp pinCore)
  exact mapWithInput (f := fun (p : CNF Nat × Region) s =>
    (s,HullSplit.solve (pin (TwoTerminal.localRows p.1 p.2.2) p.2.1 s))) candidates
    ((snd I S).prod (HullSplit.solve_poly.comp pinLocal))

theorem summarize_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => summarize p.1 p.2) I O :=
  read_poly.comp ((snd C Q).fst'.prod phaseAnswers_poly)

end CanonicalResidual.ProjectionWidth.RelativeBorder
