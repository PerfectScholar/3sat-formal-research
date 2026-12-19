import ResidualAffinePhaseMaskCrossingScan
import ResidualAffinePhaseMaskPentadNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineClauseVolume.BoundedOverlap (Pair)
open DenialRank (sums xorRow)

set_option maxHeartbeats 750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev P := encPair R R
private abbrev L := encList P
private abbrev A := encPair Q L
private abbrev O := encOption B

theorem overlapRows_poly : ComputableInPolyTime overlapRows P G :=
  listAppend' (AffineClauseVolume.deny_poly.comp (fst R R)) (AffineClauseVolume.deny_poly.comp (snd R R))

theorem overlaps_poly : ComputableInPolyTime overlaps Q L := by
  let query := fst Q P
  let pair := snd Q P
  have live := XORSAT.computableInPolyTime_solve.comp (listAppend' (overlapRows_poly.comp pair) query.fst')
  exact filterWithInput (test := fun (q : Query) p => AffineClauseVolume.compatibleDenials (q.1,p))
    (AffineClauseVolume.BoundedOverlap.pairs_poly.comp (snd G C)) live

theorem crosses_poly : ComputableInPolyTime crosses (encPair (encPair G E) R) B := by
  let context := fst (encPair G E) R
  let row := snd (encPair G E) R
  let board := listAppend' (AffineClauseVolume.deny_poly.comp row) context.fst'
  let eq := context.snd'
  have left := XORSAT.computableInPolyTime_solve.comp (cons' eq board)
  have right := XORSAT.computableInPolyTime_solve.comp (cons' (AffineWidthTwo.negate_poly.comp eq) board)
  exact bool_and' left right

theorem supports_poly : ComputableInPolyTime supports (encPair (encPair G E) P) B := by
  let q := fst (encPair G E) P
  let pair := snd (encPair G E) P
  exact AffineWidthTwo.implies_poly.comp ((listAppend' (overlapRows_poly.comp pair) q.fst').prod q.snd')

attribute [local irreducible] crosses supports in
theorem obeys_poly : ComputableInPolyTime obeys (encPair A E) B := by
  let input := encPair A E
  let board := fst A E
  let frame := board.fst'
  let clauseCase := fst input R
  let pairCase := fst input P
  have one := crosses_poly.comp ((clauseCase.fst'.fst'.fst'.prod clauseCase.snd').prod (snd input R))
  have two := supports_poly.comp ((pairCase.fst'.fst'.fst'.prod pairCase.snd').prod (snd input P))
  exact bool_and'
    (allWithInput (test := fun (p : (Query × List Pair) × Eqn) c => crosses ((p.1.1.1,p.2),c)) frame.snd' one)
    (allWithInput (test := fun (p : (Query × List Pair) × Eqn) r => supports ((p.1.1.1,p.2),r)) board.snd' two)

private theorem xorRow_poly : ComputableInPolyTime (fun p : Eqn × Eqn => xorRow p.1 p.2) (encPair E E) E := by
  have names : ComputableInPolyTime (fun r : Eqn => r.vars) E (encList N) := by fun_prop
  have rhs : ComputableInPolyTime (fun r : Eqn => r.rhs) E B := by fun_prop
  let l := fst E E
  let r := snd E E
  have sign := bool_xor.comp ((rhs.comp l).prod (rhs.comp r))
  exact (encAffineEquation_mk_polyTime N (listAppend' (names.comp l) (names.comp r)) sign).of_enc_eq
    (fun _ => by simp only [xorRow,Bool.add_eq_xor,Function.comp_apply])

private theorem sums_poly (cap : Nat) : ComputableInPolyTime (fun rows : Equations => sums (rows.take cap)) G G := by
  induction cap with
  | zero => exact const ([⟨[],false⟩] : Equations)
  | succ cap ih =>
    let args := encPair E G
    have extended : ComputableInPolyTime (fun p : (Eqn × Equations) × Eqn => xorRow p.1.1 p.2)
        (encPair args E) E :=
      xorRow_poly.comp ((fst args E).fst'.prod (snd args E))
    have mapped := mapWithInput (f := fun (p : Eqn × Equations) r => xorRow p.1 r) (snd E G) extended
    have doubled := listAppend' (snd E G) mapped
    have parts := (headD (encA := E) (encL := encList E) (⟨[],false⟩ : Eqn)).prod (ih.comp (listTail E))
    exact ((listIsEmpty' E).ite (const ([⟨[],false⟩] : Equations)) (doubled.comp parts)).of_enc_eq (fun rows => by
      cases rows <;> rfl)

theorem candidates_poly : ComputableInPolyTime candidates P G := (sums_poly 6).comp overlapRows_poly

attribute [local irreducible] candidates obeys in
theorem scan_poly : ComputableInPolyTime scan A G := by
  let ctx := encPair A P
  let head := (ComputableInPolyTime.head? (encL := L) P).comp (snd Q L)
  let generated := candidates_poly.comp (snd A P)
  have test := obeys_poly.comp ((fst ctx E).fst'.prod (snd ctx E))
  have batch := filterWithInput (test := fun (p : (Query × List Pair) × Pair) e => obeys (p.1,e)) generated test
  have program := optionElimWithInput (body := fun (p : Query × List Pair) r =>
    (candidates r).filter (fun e => obeys (p,e))) head (const ([] : Equations)) batch
  exact program.of_enc_eq (fun p => by cases h : p.2.head? <;> simp [scan,Function.comp_apply,h] <;> rfl)

attribute [local irreducible] overlaps scan in
theorem inspectReady_poly : ComputableInPolyTime inspectReady Q G := by
  let f := snd G C
  have size := beq ((length_list R).comp f) (const (encOut := encUnary) 8)
  exact size.ite (scan_poly.comp (id'.prod overlaps_poly)) (const [])

attribute [local irreducible] Quartet.eligible inspectReady in
theorem inspect_poly : ComputableInPolyTime inspect Q G := by
  have test := Quartet.eligible_poly.comp (((fst Q R).fst').prod (snd Q R))
  have all := allWithInput (test := fun (q : Query) c => Quartet.eligible (q.1,c)) (snd G C) test
  exact all.ite inspectReady_poly (const [])

theorem groups_poly : ComputableInPolyTime groups Q (encList C) := (Pentad.blocks_poly 8).comp Quartet.pending_poly

attribute [local irreducible] groups inspectReady in
theorem learned_poly : ComputableInPolyTime learned Q G :=
  flatMapWithInput (f := fun (q : Query) f => inspectReady (q.1,f)) groups_poly
    (inspectReady_poly.comp (((fst Q C).fst').prod (snd Q C)))

theorem strengthen_poly : ComputableInPolyTime strengthen Q Q :=
  (listAppend' learned_poly (fst G C)).prod (snd G C)

theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  strengthen_poly.comp (Feedback.close_poly.comp Pentad.prepare_poly)

attribute [local irreducible] prepare Feedback.solve Pentad.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have attempt : ComputableInPolyTime (fun q : Query => Feedback.solve (prepare q)) Q O :=
    Feedback.solve_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) attempt Pentad.solve_poly answer
  exact program.of_enc_eq (fun q => by cases h : Feedback.solve (prepare q) <;> simp [solve,h])

attribute [local irreducible] solve MinimumClause.ofCNF in
theorem solveCNF_poly : ComputableInPolyTime solveCNF C O := solve_poly.comp MinimumClause.ofCNF_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing
