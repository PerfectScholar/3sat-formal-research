import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredLocalRelations

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineScopedShortening (Scope)
open TernaryMixedRelation (Coordinate Point reads nameAt)
open SignedSharing (encForm)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1300000

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev R := BatchBinary.encRow
private abbrev V := TernaryMixedRelation.encCoordinate
private abbrev P := TernaryMixedRelation.encPoint
private abbrev T := TernaryMixedRelation.encTable
private abbrev S := encPair N (encPair N N)
private abbrev E := encPair V (encPair V B)
private abbrev L := encList E
private abbrev Q := encPair S E
private abbrev U := encPair S T

private theorem read_poly :
    ComputableInPolyTime (fun p : Point × Coordinate => reads p.1 p.2) (encPair P V) B := by
  let p := fst P V
  let i := snd P V
  have h := (decide_eq' i (const (encOut := V) 0)).ite p.fst'
    ((decide_eq' i (const (encOut := V) 1)).ite p.snd'.fst' p.snd'.snd')
  exact h.of_enc_eq (fun q => by by_cases z : q.2 = 0 <;> by_cases o : q.2 = 1 <;> simp [reads,z,o])

private theorem name_poly :
    ComputableInPolyTime (fun p : Scope × Coordinate => nameAt p.1 p.2) (encPair S V) N := by
  let p := fst S V
  let i := snd S V
  have h := (decide_eq' i (const (encOut := V) 0)).ite p.fst'
    ((decide_eq' i (const (encOut := V) 1)).ite p.snd'.fst' p.snd'.snd')
  exact h.of_enc_eq (fun q => by by_cases z : q.2 = 0 <;> by_cases o : q.2 = 1 <;> simp [nameAt,z,o])

private theorem fits_poly :
    ComputableInPolyTime (fun p : Point × Edge => fits p.1 p.2) (encPair P E) B := by
  let p := fst P E
  let e := snd P E
  have x := read_poly.comp (p.prod e.fst')
  have y := read_poly.comp (p.prod e.snd'.fst')
  have display := e.snd'.snd'.ite (bool_not.comp y) y
  exact (beq x display).of_enc_eq (fun q => by unfold fits signedValue; rfl)

theorem admitted_poly : ComputableInPolyTime admitted T L := by
  let input := encPair T E
  let rows := fst T E
  let pair := (snd input P).prod (fst input P).snd'
  have check : ComputableInPolyTime
      (fun p : TernaryMixedRelation.Table × Edge => p.1.all (fun a => fits a p.2)) input B :=
    allWithInput (test := fun (p : TernaryMixedRelation.Table × Edge) a => fits a p.2) rows (fits_poly.comp pair)
  exact filterWithInput (test := fun (t : TernaryMixedRelation.Table) e => t.all (fun a => fits a e))
    (const (encOut := L) tests) check

private theorem emit_poly :
    ComputableInPolyTime (fun p : Scope × Edge => emit p.1 p.2) Q C := by
  let s := fst S E
  let e := snd S E
  have x := name_poly.comp (s.prod e.fst')
  have y := name_poly.comp (s.prod e.snd'.fst')
  let b := e.snd'.snd'
  have first := cons' (x.prod (const false)) (cons' (y.prod (bool_not.comp b)) (const []))
  have second := cons' (x.prod (const true)) (cons' (y.prod b) (const []))
  exact cons' first (cons' second (const []))

theorem render_poly :
    ComputableInPolyTime (fun p : Scope × TernaryMixedRelation.Table => render p.1 p.2) U C := by
  have elems := admitted_poly.comp (snd S T)
  have row := emit_poly.comp ((fst U E).fst'.prod (snd U E))
  exact flatMapWithInput (f := fun (p : Scope × TernaryMixedRelation.Table) e => emit p.1 e) elems row

theorem learnedAt_poly :
    ComputableInPolyTime (fun p : CNF Nat × Scope => learnedAt p.1 p.2) (encPair C S) C :=
  render_poly.comp ((snd C S).prod TernaryMixedRelation.modelTable_poly)

theorem learned_poly : ComputableInPolyTime learned C C :=
  flatMapWithInput (f := learnedAt) TernaryMixedRelation.scopes_poly learnedAt_poly

theorem board_poly : ComputableInPolyTime board C C := by
  have small : ComputableInPolyTime (fun r : Row => Decidable.decide (r.length ≤ 2)) R B := by fun_prop
  exact listAppend' (filter small) learned_poly

private abbrev D := encPair C C

attribute [local irreducible] SignedQuotient.contract SignedQuotient.buildPlan in
theorem normalFor_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => normalFor p.1 p.2) D C := by
  have p := SignedQuotient.buildPlan_poly.comp ((snd C C).prod (const (encOut := encForm) []))
  exact (SignedQuotient.contract_poly.comp (p.prod (fst C C))).of_enc_eq (fun _ => by unfold normalFor; rfl)

theorem normal_poly : ComputableInPolyTime normal C C :=
  (normalFor_poly.comp (id'.prod board_poly)).of_enc_eq (fun _ => by unfold normal; rfl)

attribute [local irreducible] AutarkyEntry.attemptCNF normalFor TwoSAT.solve in
theorem useBoard_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => useBoard p.1 p.2) D O :=
  ((TwoSAT.computableInPolyTime_solve.comp (snd C C)).ite
    (AutarkyEntry.attemptCNF_poly.comp normalFor_poly) (const (some false))).of_enc_eq
    (fun _ => by unfold useBoard; rfl)

attribute [local irreducible] useBoard board in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O :=
  (useBoard_poly.comp (id'.prod board_poly)).of_enc_eq (fun _ => by unfold attemptCNF; rfl)

attribute [local irreducible] attemptCNF SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly : ComputableInPolyTime attempt encQuery O := by
  have old : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  exact (attemptCNF_poly.comp old).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt AutarkyEntry.solve in
theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) attempt_poly (AutarkyEntry.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations

