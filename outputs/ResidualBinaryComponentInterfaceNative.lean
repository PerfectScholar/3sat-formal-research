import ResidualBinaryComponentInterface

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block)
open TwoNameComponentQuotient (Names Plan SplitRow blocks_poly work_poly localPass local_pass_poly budget budget_poly)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak
  (least_binary_poly option_list_poly)

set_option maxHeartbeats 750000
set_option maxRecDepth 11000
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
private abbrev P := encPair K TS
private abbrev Task := encPair U C
private abbrev O := encOption B

theorem inside_poly : ComputableInPolyTime inside T K := by
  let row := (map (fst N B)).comp (fst R R)
  have names : ComputableInPolyTime (fun b : Block => b.flatMap (fun r => r.1.map Prod.fst)) T K :=
    flatMapWithInput (f := fun (_ : Block) (r : SplitRow) => r.1.map Prod.fst)
      (id' (encIn := T)) (row.comp (snd T W))
  exact (AutarkyProfile.dedup_poly N).comp names

private theorem forbid_poly :
    ComputableInPolyTime (fun p : Names × Names => forbid p.1 p.2) (encPair K K) R := by
  let ctx := fst (encPair K K) N
  let name := snd (encPair K K) N
  let sign := bool_not.comp (contains ctx.snd' name)
  exact mapWithInput (f := fun (p : Names × Names) v => (v,!(p.2.contains v))) (fst K K) (name.prod sign)

theorem projection_poly :
    ComputableInPolyTime (fun p : Nat × Block => projection p.1 p.2) (encPair U T) C := by
  let ctx := fst (encPair U T) K
  let pins := snd (encPair U T) K
  let call := local_pass_poly.comp ((ctx.fst'.prod pins).prod ctx.snd')
  let options := interior_poly.comp ((const (encOut := U) 4).prod (inside_poly.comp (snd U T)))
  let rejected := filterWithInput (test := fun (p : Nat × Block) s => !(localPass p.1 s p.2))
    options (bool_not.comp call)
  exact mapWithInput (f := fun (p : Nat × Block) s => forbid (inside p.2) s) rejected
    (forbid_poly.comp (((inside_poly.comp ctx.snd')).prod pins))

theorem compatible_poly : ComputableInPolyTime compatible TS B := by
  let size := (length_list N).comp (inside_poly.comp (snd TS T))
  exact allWithInput (test := fun (_ : List Block) b => decide ((inside b).length ≤ 2))
    id' (unary_le' size (const 2))

theorem compiled_poly :
    ComputableInPolyTime (fun p : Nat × List Block => compiled p.1 p.2) (encPair U TS) C :=
  flatMapWithInput (f := fun (p : Nat × List Block) b => projection p.1 b) (snd U TS)
    (projection_poly.comp ((fst (encPair U TS) T).fst'.prod (snd (encPair U TS) T)))

theorem incidence_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => incidence p.1 p.2) (encPair C N) U := by
  let names := (map (fst N B)).comp (snd (encPair C N) R)
  let v := (fst (encPair C N) R).snd'
  have rows := filterWithInput (test := fun (p : CNF Nat × Nat) r => (r.map Prod.fst).contains p.2)
    (fst C N) (contains names v)
  exact ((length_list R).comp rows).of_enc_eq (fun p => by rw [incidence,List.countP_eq_length_filter]; rfl)

private abbrev Count := encPair N U
private abbrev Counts := encList Count

theorem occurrences_poly : ComputableInPolyTime occurrences C Counts := by
  let t := snd C N
  let count := incidence_poly
  exact mapWithInput (f := fun f v => (v,incidence f v))
    (CNF.computableInPolyTime_distinctVars N) (t.prod count)

private theorem at_level_poly :
    ComputableInPolyTime (fun p : List (Nat × Nat) × Nat => atLevel p.1 p.2) (encPair Counts U) K := by
  let cell := snd (encPair Counts U) Count
  let level := (fst (encPair Counts U) Count).snd'
  let marked := filterWithInput (test := fun (p : List (Nat × Nat) × Nat) r => decide (p.2 ≤ r.2))
    (fst Counts U) (unary_le' level cell.snd')
  exact (map (fst N U)).comp marked

theorem candidates_poly : ComputableInPolyTime candidates C KS := by
  let levels := range.comp (unary_add' (length_list R) (const 1))
  let scanned := mapWithInput (f := fun (f : CNF Nat) k => highNames f k) levels
    (at_level_poly.comp ((occurrences_poly.comp (fst C U)).prod (snd C U)))
  exact listAppend' TwoNameComponentQuotient.candidates_poly scanned

private theorem admit_poly :
    ComputableInPolyTime (fun p : (Nat × CNF Nat) × Names => admit p.1.1 (p.1.2,p.2))
      (encPair Task K) (encOption P) := by
  let cap := (fst Task K).fst'
  let cut := snd Task K
  let query := (fst Task K).snd'.prod cut
  let plan := cut.prod (blocks_poly.comp query)
  let bs := (snd U P).snd'
  let fits := binary_le' (work_poly.comp bs) (unary_to_binary.comp (fst U P))
  let width := compatible_poly.comp bs
  let keep := (optionSome P).comp (snd U P)
  apply (((bool_and' width fits).ite keep (const none)).comp (cap.prod plan)).of_enc_eq
  intro p
  simp [admit,Function.comp_apply,Bool.and_eq_true]

private theorem offers_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => offers p.1 p.2) Task (encList P) :=
  flatMapWithInput (f := fun (p : Nat × CNF Nat) cut => (admit p.1 (p.2,cut)).toList)
    (candidates_poly.comp (snd U C)) (option_list_poly admit_poly)

theorem locate_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => locate p.1 p.2) Task (encOption P) :=
  (least_binary_poly (work_poly.comp (snd K TS))).comp offers_poly

theorem replay_poly :
    ComputableInPolyTime (fun p : Nat × Plan => replay p.1 p.2) (encPair U P) B :=
  TwoSAT.computableInPolyTime_solve.comp (compiled_poly.comp ((fst U P).prod (snd U P).snd'))

attribute [local irreducible] replay locate in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task O := by
  have action : ComputableInPolyTime (fun p : (Nat × CNF Nat) × Plan => replay p.1.1 p.2)
      (encPair Task P) B :=
    replay_poly.comp ((fst Task P).fst'.prod (snd Task P))
  unfold solveWith
  exact optionMapWithInput (f := fun (p : Nat × CNF Nat) plan => replay p.1 plan) locate_poly action

attribute [local irreducible] solveWith budget in
theorem solve_poly : ComputableInPolyTime solve C O := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (budget f,f)
  have packed : ComputableInPolyTime pack C Task := budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C O :=
    ComputableInPolyTime.comp solve_with_poly packed
  apply machine.of_enc_eq
  intro f
  rfl

theorem solve_exact {f : CNF Nat} {b : Bool} (got : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact got

end CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface
