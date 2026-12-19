import ResidualImplicationSyndromeHistoryScaffold

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PhaseJoin.AffineRows (labels_poly)

set_option maxHeartbeats 900000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev NsList := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev M := encPair B R
private abbrev O := encOption M
private abbrev Os := encList O
private abbrev OC := encOption C
private abbrev OB := encOption B
private abbrev E := encPair NsList C
private abbrev SE := encPair S E
private abbrev V := encPair S Ns
private abbrev J := encPair V Ns

theorem ports_poly :
    ComputableInPolyTime (fun p : Names × Names => ports p.1 p.2) (encPair Ns Ns) Ns := by
  let D := encPair Ns Ns
  exact filterWithInput (test := fun (p : Names × Names) v => p.1.contains v)
    (snd Ns Ns) (contains (fst D N).fst' (snd D N))

theorem reportAt_poly (k : Nat) :
    ComputableInPolyTime (fun p : (Query × Names) × Names =>
      reportAt k p.1.1 p.1.2 p.2) J O := by
  let input := fst V Ns
  let block := snd V Ns
  let localBoard := Sites.piece_poly.comp (input.fst'.prod block)
  let live := ports_poly.comp (input.snd'.prod block)
  let privateNames := labels_poly.comp localBoard.fst'
  exact (Components.factor_poly k).comp ((localBoard.prod live).prod privateNames)

theorem reports_poly (k : Nat) : ComputableInPolyTime
    (fun p : Query × Sites.Layout => reports k p.1 p.2) SE Os := by
  let out := snd S E
  let outside := (CNF.computableInPolyTime_distinctVars N).comp out.snd'
  let prepared := ((fst S E).prod outside).prod out.fst'
  let u := encPair V NsList
  let w := fst u Ns
  let each := (reportAt_poly k).comp (w.fst'.prod (snd u Ns))
  exact (mapWithInput (f := fun (p : (Query × Names) × List Names) b =>
    reportAt k p.1.1 p.1.2 b) (snd V NsList) each).comp prepared

theorem emit_poly : ComputableInPolyTime (fun p : CNF Nat × Message => emit p.1 p.2)
    (encPair C M) C := by
  let p := snd C M
  let pins := (map (cons' (id' (encIn := L)) (const (encOut := R) []))).comp p.snd'
  exact p.fst'.ite' (listAppend' pins (fst C M)) (const [[]])

private theorem width_poly : ComputableInPolyTime
    (fun q : Query => q.2.all AffineBinaryAbsorption.binary) S B := by
  have short : ComputableInPolyTime (fun p : Query × Clause Nat => AffineBinaryAbsorption.binary p.2)
      (encPair S R) B :=
    unary_le' ((length_list L).comp (snd S R)) (const (encOut := encUnary) 2)
  exact allWithInput (test := fun (_ : Query) r => AffineBinaryAbsorption.binary r) (snd G C) short

private theorem emitReports_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × Sites.Layout =>
      (Components.combine (reports k p.1 p.2)).map (emit p.2.2)) SE OC := by
  let summary := Components.combine_poly.comp (reports_poly k)
  let render := emit_poly.comp ((fst SE M).snd'.snd'.prod (snd SE M))
  exact optionMapWithInput (f := fun (p : Query × Sites.Layout) m => emit p.2.2 m)
    summary render

theorem compile_poly (k : Nat) : ComputableInPolyTime (compile k) S OC := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let prepare := (id' (encIn := S)).prod Sites.layout_poly
  let backend := (emitReports_poly k).comp prepare
  refine (width_poly.ite' (live.ite' backend (const (some [[]]))) (const none)).of_enc_eq ?_
  intro q
  unfold compile
  simp only [Function.comp_apply]
  rfl

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) S OB :=
  optionMapWithInput (f := fun (_ : Query) f => TwoSAT.solve f)
    (compile_poly k) (TwoSAT.computableInPolyTime_solve.comp (snd S C))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S OB := by
  refine (optionElimWithInput (body := fun (_ : Query) (b : Bool) => some b)
    (Partition.solve_poly k) (attempt_poly k) ((optionSome B).comp (snd S B))).of_enc_eq ?_
  intro q
  unfold solve
  cases Partition.solve k q <;> rfl

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) C OB := by
  let current := (solve_poly k).comp extract_poly
  refine (optionElimWithInput (body := fun (_ : CNF Nat) (b : Bool) => some b)
    current (Partition.decideCNF_poly k) ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  simp only [Function.comp_apply]
  cases solve k (extract f) <;> rfl

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
