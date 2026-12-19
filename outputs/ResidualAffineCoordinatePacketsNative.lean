import ResidualAffineCoordinatePackets
import ResidualAffinePairPacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineCoordinatePackets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)
open TwoNameComponentQuotient (Names)
open AffineAbsorption (State)
open AffinePairPackets (Sheet Ends)
open PhaseJoin
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak (option_list_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1750000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Bits := encPair B B
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encList (encPair R R)
private abbrev E := encPair N N
private abbrev ES := encList E
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev D := encPair S K
private abbrev Coeff := encPair Bits B
private abbrev FormEnc := encPair (encOption N) Coeff
private abbrev Item := encPair N FormEnc
private abbrev Dict := encList Item
private abbrev Coords := encPair K Dict
private abbrev ScriptEnc := encPair Coords Bits
private abbrev BodyEnc := encPair (encPair C K) Dict
private abbrev Pc := encPair B (encOption L)
private abbrev Pcs := encList Pc
private abbrev Result := encOption S
private abbrev Verdict := encOption B
private abbrev Q := encPair C K
private abbrev Eqn := encAffineEquation N
private abbrev F := encPair (encPair C C) (encPair C C)

private theorem add_poly : ComputableInPolyTime (fun p : Bool × Bool => p.1+p.2) Bits B :=
  (bne (fst B B) (snd B B)).of_enc_eq (fun ⟨x,y⟩ => by cases x <;> cases y <;> rfl)

private theorem expr_poly : ComputableInPolyTime expressions K (encList FormEnc) := by
  let root := cons' (const (encOut := encOption N) none) (map (optionSome N))
  have forms : ComputableInPolyTime
      (fun p : List (Option Nat) × Option Nat => coefficients.map (p.2,·))
      (encPair (encList (encOption N)) (encOption N)) (encList FormEnc) := by
    exact mapWithInput (f := fun (p : List (Option Nat) × Option Nat) c => (p.2,c)) (const coefficients)
      ((fst (encPair (encList (encOption N)) (encOption N)) Coeff).snd'.prod
        (snd (encPair (encList (encOption N)) (encOption N)) Coeff))
  exact (flatMapWithInput (f := fun (_ : List (Option Nat)) p => coefficients.map (p,·)) id' forms).comp root

private abbrev EqInput := encPair (encPair E N) FormEnc

private theorem equation_poly :
    ComputableInPolyTime (fun p : (Ends × Nat) × Form => equation p.1.1 p.1.2 p.2) EqInput Eqn := by
  let p := (fst (encPair E N) FormEnc).fst'
  let x := (snd (encPair E N) FormEnc).snd'.fst'
  let base := option_list_poly ((snd (encPair E N) FormEnc).fst')
  let lhs := x.fst'.ite (cons' p.fst' (const [])) (const [])
  let rhs := x.snd'.ite (cons' p.snd' (const [])) (const [])
  let all := cons' (fst (encPair E N) FormEnc).snd' (listAppend' (listAppend' base lhs) rhs)
  exact encAffineEquation_mk_polyTime N all (snd (encPair E N) FormEnc).snd'.snd'

private abbrev Basis := encPair D E
private abbrev Ask := encPair Basis N

theorem pick_expression_poly :
    ComputableInPolyTime (fun p : (Data × Ends) × Nat => pickExpression p.1.1 p.1.2 p.2)
      Ask (encOption FormEnc) := by
  let ctx := fst Ask FormEnc
  let expressions := expr_poly.comp (fst Basis N).fst'.snd'
  let fields := ((ctx.fst'.snd'.prod ctx.snd').prod (snd Ask FormEnc))
  let query := ctx.fst'.fst'.fst'.fst'.prod (equation_poly.comp fields)
  exact findWithInput (test := fun (p : (Data × Ends) × Nat) e => test p.1.1 p.1.2 p.2 e)
    expressions (AffineWidthTwo.implies_poly.comp query)

private theorem frame_poly : ComputableInPolyTime ordinaryFrame C C :=
  filter (unary_le' (length_list L) (const 2))

theorem board_poly : ComputableInPolyTime board C G :=
  listAppend' Neighbourhood.MixedAffine.equations_poly (AffineFrameConsequences.hull_poly.comp frame_poly)

theorem private_names_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => privateNames p.1 p.2) (encPair C K) K := by
  let ctx := fst (encPair C K) N
  let v := snd (encPair C K) N
  exact filterWithInput (test := fun (p : CNF Nat × Names) v => !p.2.contains v)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C K))
    (bool_not.comp (contains ctx.snd' v))

private theorem hidden_poly :
    ComputableInPolyTime (fun d : Data => privateNames d.1.2 d.2) D K :=
  private_names_poly.comp ((fst S K).snd'.prod (snd S K))

theorem all_pairs_poly : ComputableInPolyTime allPairs D ES := by
  let c := fst (encPair K N) N
  let v := snd (encPair K N) N
  have each : ComputableInPolyTime (fun p : Names × Nat => p.1.map (p.2,·)) (encPair K N) ES :=
    mapWithInput (f := fun (p : Names × Nat) w => (p.2,w)) (fst K N) (c.snd'.prod v)
  exact (flatMapWithInput (f := fun (vs : Names) v => vs.map (v,·)) id' each).comp hidden_poly

theorem table_poly : ComputableInPolyTime (fun p : Data × Ends => table p.1 p.2) Basis Dict := by
  let names := hidden_poly.comp (fst D E)
  let next := optionMapWithInput (f := fun (p : (Data × Ends) × Nat) e => (p.2,e))
    pick_expression_poly ((fst Ask FormEnc).snd'.prod (snd Ask FormEnc))
  exact (flatMapWithInput (f := fun (p : Data × Ends) v => ((pickExpression p.1 p.2 v).map (v,·)).toList)
    names (option_list_poly next)).of_enc_eq (fun p => by rw [table,List.filterMap_eq_flatMap_toList]; rfl)

theorem lookup_poly :
    ComputableInPolyTime (fun p : Dictionary × Nat => lookup p.1 p.2) (encPair Dict N) (encOption FormEnc) := by
  let d := encPair Dict N
  let x := snd d Item
  let v := (fst d Item).snd'
  let find := findWithInput (test := fun (p : Dictionary × Nat) x => x.1 == p.2) (fst Dict N)
    (beq x.fst' v)
  exact optionMapWithInput (f := fun (_ : Dictionary × Nat) t => t.2) find (snd d Item).snd'

theorem ready_poly :
    ComputableInPolyTime (fun p : Data × Dictionary => ready p.1 p.2) (encPair D Dict) B := by
  let ctx := fst (encPair D Dict) N
  let v := snd (encPair D Dict) N
  exact allWithInput (test := fun (p : Data × Dictionary) v => (lookup p.2 v).isSome)
    (hidden_poly.comp (fst D Dict)) (optionIsSome (lookup_poly.comp (ctx.snd'.prod v)))

private theorem shift_poly :
    ComputableInPolyTime (fun p : Form × (Bool × Bool) => shift p.1 p.2.1 p.2.2) (encPair FormEnc Bits) B := by
  let bits := snd FormEnc Bits
  let c := (fst FormEnc Bits).snd'
  let x := c.fst'.fst'.ite bits.fst' (const false)
  let y := c.fst'.snd'.ite bits.snd' (const false)
  exact add_poly.comp (((add_poly.comp (x.prod y)).prod c.snd'))

private abbrev LitArg := encPair ScriptEnc L
private abbrev FormArg := encPair LitArg FormEnc

theorem piece_poly : ComputableInPolyTime (fun p : Script × Literal Nat => piece p.1 p.2)
    LitArg Pc := by
  let data := fst ScriptEnc L
  let literal := snd ScriptEnc L
  let keep := contains data.fst'.fst' literal.fst'
  let same := (const (encOut := B) false).prod ((optionSome L).comp literal)
  let chosen := lookup_poly.comp (data.fst'.snd'.prod literal.fst')
  let bad := (bool_not.comp literal.snd').prod (const (encOut := encOption L) none)
  let context := fst LitArg FormEnc
  let e := snd LitArg FormEnc
  let delta := shift_poly.comp (e.prod context.fst'.snd')
  let passed := (beq delta context.snd'.snd').prod (const (encOut := encOption L) none)
  let inside := fst FormArg N
  let mark := add_poly.comp (inside.fst'.snd'.snd'.prod (delta.comp inside))
  let changed := (const (encOut := B) false).prod ((optionSome L).comp ((snd FormArg N).prod mark))
  let found := optionElimWithInput
    (body := fun (p : (Script × Literal Nat) × Form) (v : Nat) =>
      (false,some (v,p.1.2.2+shift p.2 p.1.1.2.1 p.1.1.2.2)))
    e.fst' passed changed
  let replace := optionElimWithInput
    (body := fun p e =>
      e.1.elim ((shift e p.1.2.1 p.1.2.2 == p.2.2),none)
        (fun v => (false,some (v,p.2.2+shift e p.1.2.1 p.1.2.2))))
    chosen bad found
  apply (keep.ite same replace).of_enc_eq
  intro p
  cases s : p.1.1.1.contains p.2.1 with
  | true => simp only [piece,s,ite_true]; rfl
  | false =>
    cases k : lookup p.1.1.2 p.2.1 with
    | none => simp only [piece,s,k,ite_false,Bool.false_eq_true,Function.comp_apply,Option.elim_none]
    | some f => cases h : f.1 <;> simp only [piece,s,k,h,ite_false,Bool.false_eq_true,
        Function.comp_apply,Option.elim_some,Option.elim_none]

private theorem ground_row_poly :
    ComputableInPolyTime (fun p : Script × Clause Nat => groundRow p.1 p.2)
      (encPair ScriptEnc R) (encOption R) := by
  let input := encPair ScriptEnc R
  let items := mapWithInput (f := fun (p : Script × Clause Nat) l => piece p.1 l) (snd ScriptEnc R)
    (piece_poly.comp ((fst input L).fst'.prod (snd input L)))
  have yes : ComputableInPolyTime (fun ps : List Piece => ps.any Prod.fst) Pcs B :=
    anyWithInput (test := fun (_ : List Piece) p => p.1) id' (snd Pcs Pc).fst'
  let keep := flatMapWithInput (f := fun (_ : List Piece) p => p.2.toList) id'
    (option_list_poly (snd Pcs Pc).snd')
  apply ((yes.ite (const none) ((optionSome R).comp keep)).comp items).of_enc_eq
  intro p
  simp only [groundRow,Function.comp_apply,List.filterMap_eq_flatMap_toList]

private theorem ground_poly (x y : Bool) :
    ComputableInPolyTime (fun d => ground d x y) BodyEnc C := by
  let ctx := fst BodyEnc R
  let r := snd BodyEnc R
  let s := (ctx.fst'.snd'.prod ctx.snd').prod (const (encOut := Bits) (x,y))
  let take := ground_row_poly.comp (s.prod r)
  exact (flatMapWithInput (f := fun (d : Body) r => (groundRow ((d.1.2,d.2),(x,y)) r).toList)
    (fst (encPair C K) Dict).fst' (option_list_poly take)).of_enc_eq (fun d => by
      rw [ground,List.filterMap_eq_flatMap_toList]
      rfl)

theorem four_poly : ComputableInPolyTime four BodyEnc F :=
  ((ground_poly false false).prod (ground_poly false true)).prod
    ((ground_poly true false).prod (ground_poly true true))

theorem offer_poly :
    ComputableInPolyTime (fun p : Data × Ends => offer p.1 p.2) Basis Result := by
  let d := fst D E
  let dict := table_poly
  let ready := ready_poly.comp (d.prod dict)
  let body := (d.fst'.snd'.prod d.snd').prod dict
  let compile := AffinePairPackets.recognize_poly.comp ((four_poly.comp body).prod d.snd')
  exact ready.ite compile (const none)

theorem coordinated_poly : ComputableInPolyTime coordinated T Result := by
  let f := PrivatePivotBinaryInterface.raw_poly
  let d := ((board_poly.comp f).prod f).prod BinaryComponentInterface.inside_poly
  exact (findSome_poly all_pairs_poly offer_poly).comp d

theorem report_poly : ComputableInPolyTime report T Result := by
  have run := optionElimWithInput (body := fun (_ : Block) g => some g)
    coordinated_poly AffinePairPackets.report_poly ((optionSome S).comp (snd T S))
  exact run.of_enc_eq (fun p => by cases h : coordinated p <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Q Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Q Verdict := by
  have run := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Q S))
  exact run.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

private abbrev Task := encPair U C

attribute [local irreducible] locate AffinePairPackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  have run := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd U C)) AffinePairPackets.solve_with_poly ((optionSome B).comp (snd Task B))
  exact run.of_enc_eq (fun p => by cases h : locate p.2 <;> simp [solveWith,Function.comp_apply,h])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (CheckedBinaryInterface.budget f,f)
  have packed : ComputableInPolyTime pack C Task := CheckedBinaryInterface.budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.AffineCoordinatePackets
