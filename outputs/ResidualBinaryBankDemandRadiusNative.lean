import ResidualBinaryBankDemandRadiusFrame
import ResidualBinaryBankScopedExchangeNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open PairProjection (Input encInput)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1450000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev A := encAffineEquation N
private abbrev F := XORSAT.encoding
private abbrev J := encPair F C
private abbrev I := encPair C V
private abbrev T := encPair (encPair (encPair I N) N) N
private abbrev O := encOption B

theorem tripleTest_poly : ComputableInPolyTime
    (fun p : (((CNF Nat × Names) × Nat) × Nat) × Nat => tripleTest p.1.1.1.1 p.1.1.2 p.1.2 p.2) T B := by
  let pre := fst (encPair (encPair I N) N) N
  let x := pre.fst'.snd'
  let y := pre.snd'
  let z := snd (encPair (encPair I N) N) N
  let different := bool_and' (bool_and' (bool_not.comp (beq x y)) (bool_not.comp (beq x z))) (bool_not.comp (beq y z))
  let addX := x.prod (const (encOut := B) true)
  let addY := y.prod (const (encOut := B) true)
  let addZ := z.prod (const (encOut := B) true)
  have core := BinaryAffine.blocked_poly.comp (pre.fst'.fst'.fst'.prod (cons' addX (cons' addY (cons' addZ (const [])))))
  exact bool_or' (bool_not.comp different) core

theorem small_poly : ComputableInPolyTime (fun p : CNF Nat × Names => small p.1 p.2) I B := by
  let afterX := encPair I N
  let afterY := encPair afterX N
  have last : ComputableInPolyTime (fun p : ((CNF Nat × Names) × Nat) × Nat =>
      p.1.1.2.all (tripleTest p.1.1.1 p.1.2 p.2)) afterY B :=
    allWithInput (test := fun (p : ((CNF Nat × Names) × Nat) × Nat) z => tripleTest p.1.1.1 p.1.2 p.2 z)
      (fst afterX N).fst'.snd' tripleTest_poly
  have second : ComputableInPolyTime (fun p : (CNF Nat × Names) × Nat =>
      p.1.2.all fun y => p.1.2.all (tripleTest p.1.1 p.2 y)) afterX B :=
    allWithInput (test := fun (p : (CNF Nat × Names) × Nat) y => p.1.2.all (tripleTest p.1.1 p.2 y))
      (fst I N).snd' last
  exact allWithInput (test := fun (p : CNF Nat × Names) x => p.2.all fun y => p.2.all (tripleTest p.1 x y))
    (snd C V) second

theorem ready_poly : ComputableInPolyTime (fun p : CNF Nat × AffineEquation Nat => ready p.1 p.2) (encPair C A) B := by
  let ns := encAffineEquation_vars_polyTime N (snd C A)
  let count := (length_list N).comp ns
  let distinct := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp ns)
  exact bool_and' (beq distinct count) (small_poly.comp ((fst C A).prod ns))

theorem others_poly : ComputableInPolyTime (fun p : Names × Nat => others p.1 p.2) (encPair V N) V :=
  filterWithInput (test := fun (p : Names × Nat) v => v != p.2) (fst V N)
    (bool_not.comp (beq (snd (encPair V N) N) (fst (encPair V N) N).snd'))

theorem excludePair_poly : ComputableInPolyTime excludePair V C := by
  let inner := encPair V N
  let owner := (fst inner N).snd'
  let choice := snd inner N
  let row := cons' (owner.prod (const (encOut := B) false))
    (cons' (choice.prod (const (encOut := B) false)) (const []))
  have each : ComputableInPolyTime (fun p : Names × Nat => (others p.1 p.2).map fun w =>
      [(p.2,false),(w,false)]) inner C :=
    mapWithInput (f := fun (p : Names × Nat) w => [(p.2,false),(w,false)]) others_poly row
  exact flatMapWithInput (f := fun (vs : Names) v => (others vs v).map fun w => [(v,false),(w,false)]) id' each

private theorem positive_poly : ComputableInPolyTime (fun vs : Names => vs.map (·,true)) V R :=
  map ((id' (encIn := N)).prod (const (encOut := B) true))

theorem excludeSingle_poly : ComputableInPolyTime excludeSingle V C := by
  let each := cons' ((snd V N).prod (const (encOut := B) false)) (positive_poly.comp others_poly)
  exact mapWithInput (f := fun (vs : Names) v => (v,false) :: (others vs v).map (·,true)) id' each

theorem compileRow_poly : ComputableInPolyTime
    (fun p : CNF Nat × AffineEquation Nat => compileRow p.1 p.2) (encPair C A) C := by
  let question := snd C A
  let ns := encAffineEquation_vars_polyTime N question
  let sign := encAffineEquation_rhs_polyTime N question
  let heading := positive_poly.comp ns
  let full := sign.ite (cons' heading (excludePair_poly.comp ns)) (excludeSingle_poly.comp ns)
  let bare := sign.ite (cons' heading (const [])) (const [])
  exact ready_poly.ite full bare

theorem names_poly : ComputableInPolyTime names J R := by
  have signs : ComputableInPolyTime ConsequenceClosure.signedNames V R := by
    let v := snd V N
    exact flatMapWithInput (f := fun (_ : Names) v => [(v,false),(v,true)]) id'
      (cons' (v.prod (const (encOut := B) false)) (cons' (v.prod (const (encOut := B) true)) (const [])))
  exact signs.comp ((AutarkyProfile.dedup_poly N).comp
    (listAppend' ((CNF.computableInPolyTime_distinctVars N).comp (snd F C))
      (PhaseJoin.AffineRows.labels_poly.comp (fst F C))))

theorem rows_poly : ComputableInPolyTime (fun p : Job × CNF Nat => rows p.1 p.2) (encPair J C) C := by
  let K := encPair J C
  exact (AutarkyProfile.dedup_poly R).comp
    (flatMapWithInput (f := fun (p : Job × CNF Nat) e => compileRow p.2 e) (fst J C).fst'
      (compileRow_poly.comp ((fst K A).snd'.prod (snd K A))))

theorem noPair_poly : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat => noPair p.1.1 p.1.2 p.2)
    (encPair (encPair C R) R) B := by
  let K := encPair (encPair C R) R
  let pass := encPair K L
  let left := fst pass L
  let pins := cons' left.snd' (cons' (snd pass L) (const []))
  have check := BinaryAffine.blocked_poly.comp (left.fst'.fst'.fst'.prod pins)
  have inside : ComputableInPolyTime (fun p : ((CNF Nat × Clause Nat) × Clause Nat) × Literal Nat =>
      p.1.2.all fun k => BinaryAffine.blocked p.1.1.1 [p.2,k]) pass B :=
    allWithInput (test := fun (p : ((CNF Nat × Clause Nat) × Clause Nat) × Literal Nat) k =>
      BinaryAffine.blocked p.1.1.1 [p.2,k]) (fst K L).snd' check
  exact allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) l =>
    p.2.all fun k => BinaryAffine.blocked p.1.1 [l,k]) (fst (encPair C R) R).snd' inside

theorem pairStops_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => pairStops p.1 p.2) (encPair C C) B := by
  let K := encPair C C
  let after := encPair K R
  let item := fst after R
  let address := (item.fst'.fst'.prod item.snd').prod (snd after R)
  have inner : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => p.1.2.any (noPair p.1.1 p.2)) after B :=
    anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) s => noPair p.1.1 p.2 s)
      (fst K R).snd' (noPair_poly.comp address)
  exact anyWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.any (noPair p.1 r)) (snd C C) inner

theorem residualReply_poly : ComputableInPolyTime
    (fun p : Job × CNF Nat => residualReply p.1 p.2) (encPair J C) O := by
  let lhs := fst J C
  let K := encPair J C
  let light := fst J C
  let compiled := snd J C
  let binary := listAppend' light.snd' (BinaryAffine.binaryCore_poly.comp compiled)
  let packed := (BinaryAffine.summary_poly.comp (binary.prod (names_poly.comp light))).prod
    (ChoicePath.remaining_poly.comp compiled)
  have pass : ComputableInPolyTime (fun p : Job × CNF Nat => (p.1,rows p.1 p.2)) K K := lhs.prod rows_poly
  exact (pairStops_poly.ite (const (some true)) ChoiceLeaf.run_poly).comp (packed.comp pass)

theorem reply_poly : ComputableInPolyTime (fun p : Job × CNF Nat => reply p.1 p.2) (encPair J C) O := by
  let K := encPair J C
  have allReady := allWithInput (test := fun (p : Job × CNF Nat) e => ready p.2 e)
    (fst J C).fst' (ready_poly.comp ((fst K A).snd'.prod (snd K A)))
  let answer := (snd K B).ite (const (encOut := O) (some false))
    ((allReady.comp (fst K B)).ite (const (encOut := O) (some true)) (const none))
  let run := optionElimWithInput (body := fun (p : Job × CNF Nat) b =>
    if b then some false else if p.1.1.all (ready p.2) then some true else none)
    residualReply_poly (const (encOut := O) none) answer
  exact run.of_enc_eq (fun p => by cases h : residualReply p.1 p.2 with
    | none => simp [reply,h]
    | some b => cases b <;> simp [reply,h])

attribute [local irreducible] reply names BinaryAffine.summary in
theorem probe_poly : ComputableInPolyTime probe J O := by
  let b := snd F C
  have thin : ComputableInPolyTime (fun job : Job => job.2.all (fun r => decide (r.length ≤ 2))) J B :=
    (computableInPolyTime_all_length_le 2).comp b
  have data : ComputableInPolyTime (fun job : Job => (job,BinaryAffine.summary job.2 (names job))) J (encPair J C) :=
    id'.prod (BinaryAffine.summary_poly.comp (b.prod names_poly))
  have work : ComputableInPolyTime (fun job : Job => reply job (BinaryAffine.summary job.2 (names job))) J O :=
    reply_poly.comp data
  unfold probe
  exact thin.ite work (const (encOut := O) none)

private abbrev Q := encPair R C
private abbrev Slot := encPair Q B
private abbrev S := encList Slot
private abbrev E := encPair R (encList (encPair R R))
private abbrev Es := encList E
private abbrev SharedCode := encPair Es F
private abbrev P := encPair N N
private abbrev X := encInput
private abbrev D := encPair SharedCode X

theorem rejects_poly : ComputableInPolyTime rejects J B := beq probe_poly (const (encOut := O) (some false))

theorem extend_poly : ComputableInPolyTime
    (fun p : XORSAT.System × (CNF Nat × Feedback.State) => extend p.1 p.2.1 p.2.2) (encPair F (encPair C S)) C := by
  let K := encPair F (encPair C S)
  let input := fst K Slot
  let slot := snd K Slot
  let prior := input.snd'.fst'
  let dead := rejects_poly.comp (input.fst'.prod (listAppend' slot.fst'.snd' prior))
  let novel := bool_not.comp (contains prior slot.fst'.fst')
  let filtered := filterWithInput (test := fun (p : XORSAT.System × (CNF Nat × Feedback.State)) (e : Feedback.Query × Bool) =>
      !p.2.1.contains e.1.1 && rejects (p.1,e.1.2 ++ p.2.1)) (snd F (encPair C S)).snd' (bool_and' novel dead)
  let found := (map (fst Q B).fst').comp filtered
  exact listAppend' (snd F (encPair C S)).fst' found

theorem frame_poly : ComputableInPolyTime
    (fun p : Shared × (Nat × Nat) => frame p.1 p.2) (encPair SharedCode P) C := by
  let src := fst SharedCode P
  let ends := snd SharedCode P
  let sys := exteriorSystem_poly.comp (src.snd'.prod ends)
  let queries := Feedback.prepare_poly.comp (src.fst'.prod ends)
  exact extend_poly.comp (sys.prod (Exchange.frame_poly.prod queries))

theorem banks_poly : ComputableInPolyTime (fun p : Shared × Input => banks p.1 p.2) D (encList C) := by
  let input := snd SharedCode X
  let base := frame_poly.comp ((fst SharedCode X).prod input.snd')
  let K := encPair C (encList C)
  let append := mapWithInput (f := fun (p : CNF Nat × Banks) b => p.1 ++ b) (snd C (encList C))
    (listAppend' (fst K C).fst' (snd K C))
  exact append.comp (base.prod (JointPivot.pool_poly.comp input))

theorem projectWith_poly : ComputableInPolyTime
    (fun p : Shared × Input => projectWith p.1 p.2) D (encOption C) :=
  optionMapWithInput (f := fun (p : Shared × Input) g => finish p.2 g)
    (summary_poly.comp banks_poly) (finish_poly.comp ((fst D C).snd'.prod (snd D C)))

theorem decideWith_poly : ComputableInPolyTime
    (fun p : Shared × Input => decideWith p.1 p.2) D O := by
  let run := optionElimWithInput (body := fun (_ : Shared × Input) g => TwoTerminal.finishBinary g)
    projectWith_poly (const (encOut := O) none) (TwoTerminal.finishBinary_poly.comp (snd D C))
  exact run.of_enc_eq (fun p => by unfold decideWith; cases projectWith p.1 p.2 <;> rfl)

attribute [local irreducible] decideWith in
theorem scan_poly : ComputableInPolyTime (fun p : CNF Nat × Shared => scan p.1 p.2) (encPair C SharedCode) O := by
  let K := encPair C SharedCode
  let data := fst K P
  have args : ComputableInPolyTime (fun p : (CNF Nat × Shared) × (Nat × Nat) =>
      (p.1.2,(p.1.1,p.2))) (encPair K P) D := data.snd'.prod (data.fst'.prod (snd K P))
  have test : ComputableInPolyTime (fun p : (CNF Nat × Shared) × (Nat × Nat) =>
      decideWith p.1.2 (p.1.1,p.2)) (encPair K P) O := decideWith_poly.comp args
  exact findSome_poly (encA := P) (encO := B) (offer := fun p u => decideWith p.2 (p.1,u))
    (PairUniversalErase.pairs_poly.comp (fst C SharedCode)) test

attribute [local irreducible] scan cache in
theorem probeCNF_poly : ComputableInPolyTime probeCNF C O := by
  have prep : ComputableInPolyTime (fun f : CNF Nat => (f,book f)) C (encPair C SharedCode) :=
    id'.prod (cache_poly.prod AffineCertificate.extract_poly)
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (scan_poly.comp prep) (const none)

theorem solve_poly : ComputableInPolyTime solve C O := BinaryTorsoPath.Mixed.orElse_poly Exchange.solve_poly probeCNF_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius
