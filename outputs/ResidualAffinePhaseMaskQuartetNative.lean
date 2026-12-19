import ResidualAffinePhaseMaskQuartetScan
import ResidualAffinePhaseMaskFeedbackNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open DenialRank (xorRow sums)

set_option maxHeartbeats 650000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev P := encPair R R
private abbrev M := encOption E
private abbrev O := encOption B

theorem eligible_poly : ComputableInPolyTime eligible (encPair G R) B := by
  let frame := fst G R
  let row := snd G R
  let denied := AffineClauseVolume.deny_poly.comp row
  have width := beq ((length_list L).comp row) (const (encOut := encUnary) 3)
  have live := XORSAT.computableInPolyTime_solve.comp (listAppend' denied frame)
  have reduced := AffineRelativeBasis.select_poly.comp (frame.prod denied)
  have rank := beq ((length_list E).comp reduced) (const (encOut := encUnary) 3)
  exact bool_and' (bool_and' width live) rank

private theorem xorRow_poly : ComputableInPolyTime (fun p : Eqn × Eqn => xorRow p.1 p.2) (encPair E E) E := by
  have names : ComputableInPolyTime (fun r : Eqn => r.vars) E (encList N) := by fun_prop
  have rhs : ComputableInPolyTime (fun r : Eqn => r.rhs) E B := by fun_prop
  let l := fst E E
  let r := snd E E
  have sign := bool_xor.comp ((rhs.comp l).prod (rhs.comp r))
  exact (encAffineEquation_mk_polyTime N (listAppend' (names.comp l) (names.comp r)) sign).of_enc_eq
    (fun _ => by simp only [xorRow,Bool.add_eq_xor,Function.comp_apply])

private theorem negate_poly : ComputableInPolyTime AffineWidthTwo.negate E E := by
  have names : ComputableInPolyTime (fun r : Eqn => r.vars) E (encList N) := by fun_prop
  have rhs : ComputableInPolyTime (fun r : Eqn => r.rhs) E B := by fun_prop
  exact encAffineEquation_mk_polyTime N names (bool_not.comp rhs)

theorem sums_poly (cap : Nat) : ComputableInPolyTime (fun rows : Equations => sums (rows.take cap)) G G := by
  induction cap with
  | zero => exact const ([⟨[],false⟩] : Equations)
  | succ cap ih =>
    let A := encPair E G
    have extended : ComputableInPolyTime (fun p : (Eqn × Equations) × Eqn => xorRow p.1.1 p.2)
        (encPair A E) E :=
      xorRow_poly.comp ((fst A E).fst'.prod (snd A E))
    have mapped := mapWithInput (f := fun (p : Eqn × Equations) r => xorRow p.1 r) (snd E G) extended
    have doubled := listAppend' (snd E G) mapped
    have parts := (headD (encA := E) (encL := encList E) (⟨[],false⟩ : Eqn)).prod (ih.comp (listTail E))
    exact ((listIsEmpty' E).ite (const ([⟨[],false⟩] : Equations)) (doubled.comp parts)).of_enc_eq (fun rows => by
      cases rows <;> rfl)

theorem candidates_poly : ComputableInPolyTime candidates R G :=
  (map negate_poly).comp ((sums_poly 3).comp AffineClauseVolume.deny_poly)

private theorem excludes_poly : ComputableInPolyTime excludes (encPair (encPair G E) R) B := by
  let ctx := fst (encPair G E) R
  let r := snd (encPair G E) R
  have test := listAppend' (AffineClauseVolume.deny_poly.comp r) ctx.fst'
  exact AffineWidthTwo.implies_poly.comp (test.prod (negate_poly.comp ctx.snd'))

attribute [local irreducible] excludes in
theorem candidate_poly : ComputableInPolyTime candidate (encPair Q E) B := by
  let q := fst Q E
  let e := snd Q E
  let ctx := fst (encPair Q E) R
  let row := snd (encPair Q E) R
  have live := XORSAT.computableInPolyTime_solve.comp (cons' e q.fst')
  have needs := excludes_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod row)
  exact bool_and' live (allWithInput (test := fun (p : Query × Eqn) c => excludes ((p.1.1,p.2),c)) q.snd' needs)

attribute [local irreducible] candidates candidate AffineClauseVolume.partitioned in
theorem inspectReady_poly : ComputableInPolyTime inspectReady Q M := by
  let f := snd G C
  let head := (headD (encA := R) (encL := encList R) ([] : Row)).comp f
  have size := beq ((length_list R).comp f) (const (encOut := encUnary) 4)
  have tests := findWithInput (test := fun (q : Query) e => candidate (q,e))
    (candidates_poly.comp head) candidate_poly
  exact (bool_and' size AffineClauseVolume.partitioned_poly).ite tests (const none)

attribute [local irreducible] eligible inspectReady in
theorem inspect_poly : ComputableInPolyTime inspect Q M := by
  let row := snd Q R
  have test := eligible_poly.comp (((fst Q R).fst').prod row)
  have all := allWithInput (test := fun (q : Query) c => eligible (q.1,c)) (snd G C) test
  exact all.ite inspectReady_poly (const none)

theorem cross_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (cross (α := α)) (encList enc) (encList (encPair enc enc)) := by
  let input := encList enc
  let pairs := encPair enc enc
  let ctx := encPair input enc
  let prior := fst ctx enc
  let fresh := snd ctx enc
  have withFirst := mapWithInput (f := fun (p : List α × α) b => (p.2,b))
    (fst input enc) (prior.snd'.prod fresh)
  have out := mapWithInput (f := fun (xs : List α) a => xs.map fun b => (a,b)) id' withFirst
  exact (flatten pairs).comp out

theorem pending_poly : ComputableInPolyTime pending Q C :=
  filterWithInput (test := fun (q : Query) c => eligible (q.1,c)) (snd G C)
    (eligible_poly.comp (((fst Q R).fst').prod (snd Q R)))

theorem apartPair_poly : ComputableInPolyTime apartPair (encPair G P) B := by
  let rs := snd G P
  have a := AffineClauseVolume.deny_poly.comp rs.fst'
  have b := AffineClauseVolume.deny_poly.comp rs.snd'
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (listAppend' (listAppend' a b) (fst G P)))

attribute [local irreducible] cross pending apartPair in
theorem paired_poly : ComputableInPolyTime paired Q (encList P) := by
  have candidates : ComputableInPolyTime (fun q : Query => cross (pending q)) Q (encList P) :=
    (cross_poly R).comp pending_poly
  have test : ComputableInPolyTime (fun p : Query × Pair => apartPair (p.1.1,p.2)) (encPair Q P) B :=
    apartPair_poly.comp (((fst Q P).fst').prod (snd Q P))
  exact filterWithInput (test := fun (q : Query) p => apartPair (q.1,p)) candidates test

theorem block_poly : ComputableInPolyTime block (encPair P P) C := by
  let head := fst P P
  let tail := snd P P
  exact cons' head.fst' (cons' head.snd' (cons' tail.fst' (cons' tail.snd' (const ([] : CNF Nat)))))

theorem groups_poly : ComputableInPolyTime groups Q (encList C) :=
  (map block_poly).comp ((cross_poly P).comp paired_poly)

attribute [local irreducible] groups inspectReady in
theorem learned_poly : ComputableInPolyTime learned Q G := by
  let input := encPair Q C
  have inspectGroup : ComputableInPolyTime (fun p : Query × CNF Nat => inspectReady (p.1.1,p.2)) input M :=
    inspectReady_poly.comp (((fst Q C).fst').prod (snd Q C))
  have one := cons' (snd input E) (const ([] : Equations))
  have lists := optionElimWithInput (body := fun (_ : Query × CNF Nat) e => [e])
    inspectGroup (const ([] : Equations)) one
  have emit : ComputableInPolyTime (fun p : Query × CNF Nat => (inspectReady (p.1.1,p.2)).toList) input G :=
    lists.of_enc_eq (fun p => by cases inspectReady (p.1.1,p.2) <;> rfl)
  exact (flatMapWithInput (f := fun (q : Query) f => (inspectReady (q.1,f)).toList) groups_poly emit).of_enc_eq
    (fun q => by rw [learned,List.filterMap_eq_flatMap_toList]; rfl)

theorem strengthen_poly : ComputableInPolyTime strengthen Q Q :=
  (listAppend' learned_poly (fst G C)).prod (snd G C)

theorem prepare_poly : ComputableInPolyTime prepare Q Q := strengthen_poly.comp Feedback.close_poly

attribute [local irreducible] prepare Feedback.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have attempt : ComputableInPolyTime (fun q : Query => Feedback.solve (prepare q)) Q O :=
    Feedback.solve_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) attempt Feedback.solve_poly answer
  exact program.of_enc_eq (fun q => by cases h : Feedback.solve (prepare q) <;> simp [solve,h])

theorem solveCNF_poly : ComputableInPolyTime solveCNF C O := solve_poly.comp MinimumClause.ofCNF_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := by
  have program : ComputableInPolyTime (fun p : Probe => solve (compileMixed p)) encProbe O :=
    solve_poly.comp compileMixed_poly
  exact program.of_enc_eq (fun _ => rfl)

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet
