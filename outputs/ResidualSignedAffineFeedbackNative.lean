import ResidualSignedAffineFeedback

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineScopedShortening (Scope labels)
open TernaryMixedRelation (Point parity)

set_option maxHeartbeats 1350000

private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev T := TernaryMixedRelation.encTable
private abbrev P := TernaryMixedRelation.encPoint
private abbrev S := encPair N (encPair N N)
private abbrev Q := encPair S T
private abbrev E := encAffineEquation N
private abbrev X := XORSAT.encoding
private abbrev K := encPair C X
private abbrev R := BatchBinary.encRow
private abbrev D := encList (encPair N XORSAT.Dense.encRow)
private abbrev G := encPair B C

private theorem parity_poly : ComputableInPolyTime parity P B := by
  let l := fst B (encPair B B)
  let r := snd B (encPair B B)
  exact bool_xor.comp ((bool_xor.comp (l.prod r.fst')).prod r.snd')

private theorem isParity_poly :
    ComputableInPolyTime (fun p : TernaryMixedRelation.Table × Bool => TernaryMixedRelation.isParity p.1 p.2)
      (encPair T B) B := by
  let input := encPair T B
  have same := beq (parity_poly.comp (snd input P)) (fst input P).snd'
  exact allWithInput (test := fun (p : TernaryMixedRelation.Table × Bool) v => parity v == p.2)
    (fst T B) same

theorem parityRows_poly :
    ComputableInPolyTime (fun p : Scope × TernaryMixedRelation.Table => parityRows p.1 p.2) Q X := by
  let p := fst Q B
  let scope := p.fst'
  let bit := snd Q B
  have test := isParity_poly.comp (p.snd'.prod bit)
  have tags := filterWithInput (test := fun (p : Scope × TernaryMixedRelation.Table) b =>
    TernaryMixedRelation.isParity p.2 b) (const (encOut := encList B) [false,true]) test
  have names := cons' scope.fst' (cons' scope.snd'.fst' (cons' scope.snd'.snd' (const (encOut := encList N) [])))
  exact mapWithInput (f := fun (p : Scope × TernaryMixedRelation.Table) b => (⟨labels p.1,b⟩ : AffineEquation Nat))
    tags (encAffineEquation_mk_polyTime N names bit)

theorem byScope_poly :
    ComputableInPolyTime (fun p : CNF Nat × Scope => byScope p.1 p.2) (encPair C S) K :=
  (LocalRelations.render_poly.prod parityRows_poly).comp ((snd C S).prod TernaryMixedRelation.modelTable_poly)

private theorem binary_poly : ComputableInPolyTime LocalRelations.binaryRows C C := by
  have small : ComputableInPolyTime (fun r : Cslib.Logic.PL.Clause Nat =>
    Decidable.decide (r.length ≤ 2)) R B := by fun_prop
  exact filter small

theorem splitBoard_poly : ComputableInPolyTime splitBoard C K := by
  have parts := mapWithInput (f := byScope) TernaryMixedRelation.scopes_poly byScope_poly
  let L := encList K
  let data := snd C L
  have left := ((flatten R).comp (map (fst C X))).comp data
  have right := ((flatten E).comp (map (snd C X))).comp data
  have delivered := (listAppend' (binary_poly.comp (fst C L)) left).prod right
  exact (delivered.comp (id'.prod parts)).of_enc_eq (fun f => by
    simp only [splitBoard,Function.comp_apply,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    rfl)

theorem collect_poly : ComputableInPolyTime collect K G := by
  let A := encPair B D
  let first := fst C A
  let result := snd C A
  have board := listAppend' first (SignedAffineStamps.forest_poly.comp result.snd')
  exact ((result.fst'.prod board).comp ((fst C X).prod
    (SignedAffineStamps.analyze_poly.comp (snd C X)))).of_enc_eq (fun _ => rfl)

theorem board_poly : ComputableInPolyTime board C G := collect_poly.comp splitBoard_poly

attribute [local irreducible] LocalRelations.useBoard in
theorem use_poly : ComputableInPolyTime (fun p : CNF Nat × (Bool × CNF Nat) => use p.1 p.2)
    (encPair C G) O := by
  let v := snd C G
  let input := (fst C G).prod v.snd'
  exact (v.fst'.ite (LocalRelations.useBoard_poly.comp input) (const (some false))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] use board in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O :=
  (use_poly.comp (id'.prod board_poly)).of_enc_eq (fun _ => by unfold attemptCNF; rfl)

attribute [local irreducible] attemptCNF SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly : ComputableInPolyTime attempt encQuery O := by
  have source : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  exact (attemptCNF_poly.comp source).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt LocalRelations.solve in
theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) attempt_poly (LocalRelations.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback

