import ResidualTwoNameComponentQuotient
import ResidualSemanticSupportPrivateWitnessFusionPeakNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

namespace CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query outsideNames splitRows splitComponents)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak
  (least_binary_poly option_list_poly)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev W := encPair R R
private abbrev T := encList W
private abbrev TS := encList T
private abbrev Q := encPair C K
private abbrev P := encPair K TS
private abbrev Task := encPair U C
private abbrev Verdict := encOption B

theorem exterior_poly : ComputableInPolyTime exterior T K := by
  let rowNames := (map (fst N B)).comp (snd R R)
  have outside : ComputableInPolyTime (fun b : Block => b.flatMap (fun r => r.2.map Prod.fst)) T K :=
    flatMapWithInput (f := fun (_ : Block) (r : SplitRow) => r.2.map Prod.fst)
      (id' (encIn := T)) (rowNames.comp (snd T W))
  exact (AutarkyProfile.dedup_poly N).comp outside

private theorem rename_literal_poly :
    ComputableInPolyTime (fun p : Names × Literal Nat => renameLiteral p.1 p.2) (encPair K L) L := by
  let l := snd K L
  let index := unary_to_binary.comp (idxOfWithInput (fst K L) l.fst')
  exact index.prod l.snd'

private theorem rename_row_poly :
    ComputableInPolyTime (fun p : Names × SplitRow => renameRow p.1 p.2) (encPair K W) W := by
  let ctx := fst (encPair K W) L
  let lit := snd (encPair K W) L
  let action := rename_literal_poly.comp (ctx.fst'.prod lit)
  let rows := mapWithInput (f := fun (p : Names × SplitRow) l => renameLiteral p.1 l)
    (snd K W).snd' action
  exact (snd K W).fst'.prod rows

theorem normalize_poly : ComputableInPolyTime normalize T T := by
  let ctx := fst (encPair K T) W
  let r := snd (encPair K T) W
  let mapRows := mapWithInput (f := fun (p : Names × Block) r => renameRow p.1 r) (snd K T)
    (rename_row_poly.comp (ctx.fst'.prod r))
  exact mapRows.comp (exterior_poly.prod id')

theorem blocks_poly : ComputableInPolyTime blocks Q TS :=
  (AutarkyProfile.dedup_poly T).comp ((map normalize_poly).comp
    (GuardComponents.splitComponents_poly.comp GuardComponents.splitRows_poly))

theorem work_poly : ComputableInPolyTime work TS N :=
  binary_sum.comp (map (binary_two_pow.comp ((length_list N).comp exterior_poly)))

private theorem clause_pass_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => p.2.eval p.1.contains) (encPair K R) B := by
  let ctx := fst (encPair K R) L
  let lit := snd (encPair K R) L
  let value := contains ctx.fst' lit.fst'
  exact anyWithInput (test := fun (p : Names × Clause Nat) (l : Literal Nat) => l.eval p.1.contains)
    (snd K R) (beq value lit.snd')

private theorem row_pass_poly :
    ComputableInPolyTime (fun p : (Names × Names) × SplitRow => rowPass p.1.1 p.1.2 p.2)
      (encPair (encPair K K) W) B := by
  let left := fst (encPair K K) W
  let row := snd (encPair K K) W
  let inner := clause_pass_poly.comp (left.fst'.prod row.fst')
  let outer := clause_pass_poly.comp (left.snd'.prod row.snd')
  exact bool_or' inner outer

private abbrev Local := encPair (encPair U K) T

theorem local_pass_poly :
    ComputableInPolyTime (fun p : (Nat × Names) × Block => localPass p.1.1 p.1.2 p.2) Local B := by
  let ctx := fst Local K
  let p := fst (encPair Local K) W
  let row := snd (encPair Local K) W
  let pins := p.fst'.fst'.snd'
  let value := row_pass_poly.comp ((pins.prod p.snd').prod row)
  have holds : ComputableInPolyTime (fun p : ((Nat × Names) × Block) × Names =>
      p.1.2.all (rowPass p.1.1.2 p.2)) (encPair Local K) B :=
    allWithInput (test := fun (p : ((Nat × Names) × Block) × Names) row =>
      rowPass p.1.1.2 p.2 row) ctx.snd' value
  let cap := (fst (encPair U K) T).fst'
  let choices := interior_poly.comp (cap.prod (exterior_poly.comp (snd (encPair U K) T)))
  exact anyWithInput (test := fun (p : (Nat × Names) × Block) assignment =>
    p.2.all (rowPass p.1.2 assignment)) choices holds

theorem replay_poly : ComputableInPolyTime (fun p : Nat × Plan => replay p.1 p.2) (encPair U P) B := by
  let S := encPair U P
  let ctx := fst S K
  let p := fst (encPair S K) T
  let block := snd (encPair S K) T
  let action := local_pass_poly.comp ((p.fst'.fst'.prod p.snd').prod block)
  have covered : ComputableInPolyTime (fun p : (Nat × Plan) × Names =>
      p.1.2.2.all (localPass p.1.1 p.2)) (encPair S K) B :=
    allWithInput (test := fun (p : (Nat × Plan) × Names) b => localPass p.1.1 p.2 b) ctx.snd'.snd' action
  let cut := (snd U P).fst'
  let options := interior_poly.comp ((const (encOut := U) 4).prod cut)
  exact anyWithInput (test := fun (p : Nat × Plan) pins => p.2.2.all (localPass p.1 pins))
    options covered

theorem candidates_poly : ComputableInPolyTime candidates C KS := by
  let singles := map (cons' (id' (encIn := N)) (const (encOut := K) []))
  let ctx := fst (encPair K N) N
  let v := ctx.snd'
  let w := snd (encPair K N) N
  have allPairs : ComputableInPolyTime (fun p : Names × Nat => p.1.map fun w => [p.2,w])
      (encPair K N) KS :=
    mapWithInput (f := fun (p : Names × Nat) w => [p.2,w]) (fst K N) (cons' v (cons' w (const [])))
  have pairs : ComputableInPolyTime (fun s : Names => s.flatMap (fun v => s.map fun w => [v,w])) K KS :=
    flatMapWithInput (f := fun (s : Names) v => s.map fun w => [v,w]) id' allPairs
  exact (cons' (const []) (listAppend' singles pairs)).comp (CNF.computableInPolyTime_distinctVars N)

private theorem admit_poly :
    ComputableInPolyTime (fun p : (Nat × CNF Nat) × Names => admit p.1.1 (p.1.2,p.2))
      (encPair Task K) (encOption P) := by
  let cap := (fst Task K).fst'
  let cut := snd Task K
  let query := (fst Task K).snd'.prod cut
  let plan := cut.prod (blocks_poly.comp query)
  let fit := binary_le' (work_poly.comp (snd U P).snd') (unary_to_binary.comp (fst U P))
  let small := unary_le' ((length_list N).comp (snd U P).fst') (const 2)
  let keep := (optionSome P).comp (snd U P)
  apply (((bool_and' small fit).ite keep (const none)).comp (cap.prod plan)).of_enc_eq
  intro p
  simp [admit,Function.comp_apply,Bool.and_eq_true]

private theorem offers_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => offers p.1 p.2) Task (encList P) :=
  flatMapWithInput (f := fun (p : Nat × CNF Nat) cut => (admit p.1 (p.2,cut)).toList)
    (candidates_poly.comp (snd U C)) (option_list_poly admit_poly)

theorem locate_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => locate p.1 p.2) Task (encOption P) :=
  (least_binary_poly (work_poly.comp (snd K TS))).comp offers_poly

theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict :=
  optionMapWithInput (f := fun (p : Nat × CNF Nat) plan => replay p.1 plan) locate_poly
    (replay_poly.comp ((fst Task P).fst'.prod (snd Task P)))

theorem budget_poly : ComputableInPolyTime budget C U :=
  (unary_pow 6).comp (unary_add' (length_list R) (const 1))

attribute [local irreducible] solveWith budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (budget f,f)
  have packed : ComputableInPolyTime pack C Task := budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  apply machine.of_enc_eq
  intro f
  rfl

theorem solve_exact {f : CNF Nat} {b : Bool} (got : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact got

end CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient
