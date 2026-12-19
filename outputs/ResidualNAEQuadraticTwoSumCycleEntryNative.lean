import ResidualNAEQuadraticTwoSumCycleEntry
import ResidualNAEQuadraticTwoSumCycleProfilesNative
import ResidualNAEQuadraticTwoSumChainEntryNative
import ResidualNAEQuadraticTwoSumProfileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 930000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev E := encEnergy
private abbrev Ic := encIntBin
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encPair W L
private abbrev D := sourceCode
private abbrev Pair := encPair K K
private abbrev Ps := encList Ks
private abbrev Job := (List Coupling × Layout) × Plan
private abbrev J := encPair C Ps
private abbrev Q := encPair J Ic
private abbrev R := encOption B

private theorem compare_poly : ComputableInPolyTime (fun p : (List Coupling × Layout) × (Key × Key) =>
    bias p.1.1 p.2.1 p.2.2 == rate p.1.2 p.2.1 p.2.2) (encPair C Pair) B := by
  let context := fst C Pair
  let both := snd C Pair
  let actual := Match.bias_read_poly.comp (context.fst'.prod both)
  let expected := rate_poly.comp (context.snd'.prod both)
  exact beq actual expected

private theorem drop_last_poly : ComputableInPolyTime (List.dropLast (α := Key)) Ks Ks := by
  let len := length_list K
  have take := listTakeWithInput (id' (encIn := Ks)) (unary_sub' len (const (encOut := U) 1))
  exact take.of_enc_eq (fun p => congrArg Ks (List.dropLast_eq_take (l := p)))

private theorem component_check_poly : ComputableInPolyTime (fun p : Source =>
    componentCheck p.1.1 p.1.2 p.2) D B := by
  let src := snd C Ks
  let head := listHeadDWithInput src (const (encOut := K) (0,0))
  let rest := (listTail K).comp src
  let far := drop_last_poly.comp ((listTail K).comp rest)
  let remainder := Chain.path_fit_poly.comp ((fst C Ks).prod rest)
  let env := fst D K
  let q := snd D K
  let args := env.fst'.prod ((head.comp env).prod q)
  have first := allWithInput (test := fun (p : Source) (q : Key) =>
    bias p.1.1 (p.2.headD (0,0)) q == rate p.1.2 (p.2.headD (0,0)) q)
    far (compare_poly.comp args)
  refine (bool_and' remainder first).of_enc_eq ?_
  rintro ⟨⟨es,l⟩,ps⟩
  apply congrArg B
  cases ps with
  | nil => rfl
  | cons p ps => cases ps <;> rfl

private theorem apart_check_poly : ComputableInPolyTime (fun p : (List Coupling × Layout) × (List Key × List Key) =>
    apartCheck p.1.1 p.1.2 p.2.1 p.2.2) (encPair C (encPair Ks Ks)) B := by
  let T := encPair C (encPair Ks Ks)
  let U := encPair T K
  let v := fst U K
  let params := v.fst'.fst'.prod (v.snd'.prod (snd U K))
  let others := (fst T K).snd'.snd'
  have one := allWithInput (test := fun (p : ((List Coupling × Layout) × (List Key × List Key)) × Key) (y : Key) =>
    bias p.1.1.1 p.2 y == rate p.1.1.2 p.2 y) others (compare_poly.comp params)
  exact allWithInput (test := fun (p : (List Coupling × Layout) × (List Key × List Key)) (x : Key) =>
    p.2.2.all (fun y => bias p.1.1 x y == rate p.1.2 x y))
    (snd C (encPair Ks Ks)).fst' one

theorem check_poly : ComputableInPolyTime (fun p : Job => check p.1.1 p.1.2 p.2) J B := by
  let layout := fst C Ps
  let parts := snd C Ps
  have inside := allWithInput (test := fun (p : Job) (q : List Key) => componentCheck p.1.1 p.1.2 q)
    parts (component_check_poly.comp ((fst J Ks).fst'.prod (snd J Ks)))
  let env := (fst J (encPair Ks Ks)).fst'
  let boundaries := (pairs_poly Ks).comp parts
  let args := env.prod (snd J (encPair Ks Ks))
  have outside := allWithInput (test := fun (p : Job) (q : List Key × List Key) =>
    apartCheck p.1.1 p.1.2 q.1 q.2) boundaries (apart_check_poly.comp args)
  exact bool_and' inside outside

private theorem part_offers_poly : ComputableInPolyTime (fun p : Job × List Key =>
    offers p.1.1.1 p.1.1.2 p.2) (encPair J Ks) encMenu := by
  have input : ComputableInPolyTime (fun p : Job × List Key => (p.1.1,p.2))
      (encPair J Ks) sourceCode := (fst J Ks).fst'.prod (snd J Ks)
  have run := ComputableInPolyTime.comp (encMid := sourceCode) offers_poly input
  exact run.of_enc_eq (fun _ => rfl)

private theorem all_offers_poly : ComputableInPolyTime (fun p : Job => p.2.map (offers p.1.1 p.1.2))
    J encMenus :=
  mapWithInput (f := fun (p : Job) (q : List Key) => offers p.1.1 p.1.2 q)
    (snd C Ps) part_offers_poly

theorem compiled_poly : ComputableInPolyTime (fun p : Job => compiled p.1.1 p.1.2 p.2) J encProfile := by
  let components := snd C Ps
  let roster := (flatten K).comp components
  let count := (length_list K).comp roster
  let ks := grid_poly.comp count
  have req : ComputableInPolyTime (fun p : Job => (grid p.2.flatten.length,
      p.2.map (offers p.1.1 p.1.2))) J encBatch := ks.prod all_offers_poly
  refine (ComputableInPolyTime.comp (encMid := encBatch) table_poly req).of_enc_eq ?_
  intro p
  apply congrArg encProfile
  simp only [compiled,menus,List.map_map,Function.comp_def]

private theorem core_poly : ComputableInPolyTime (fun p : Layout × Coord => core p.1 p.2)
    (encPair L encCoord) Ic := by
  let r := (fst L encCoord).snd'
  let p := snd L encCoord
  let x := p.fst'
  let y := p.snd'
  let ax := intBin_mul' (intBin_mul' r.fst' x) x
  let by' := intBin_mul' (intBin_mul' r.snd'.fst' y) y
  let xy := intBin_add' (intBin_mul' x y) (intBin_mul' y x)
  exact intBin_add' (intBin_add' ax by') (intBin_mul' r.snd'.snd' xy)

private theorem reaches_poly : ComputableInPolyTime
    (fun p : Job × Int => reaches p.1.1.1 p.1.1.2 p.1.2 p.2) Q B := by
  let V := encPair Q encCell
  let env := fst V Ic
  let l := (fst Q encCell).fst'.fst'.snd'
  let coords := (snd Q encCell).fst'
  let base := core_poly.comp (l.prod coords)
  let sum := intBin_add' (base.comp env) (snd V Ic)
  let price := intBin_le' sum env.fst'.snd'
  let accept := optionElimWithInput (body := fun (p : (Job × Int) × (Coord × Option Int)) (cost : Int) =>
    decide (core p.1.1.1.2 p.2.1+cost ≤ p.1.2)) (snd Q encCell).snd' (const false) price
  exact anyWithInput (test := fun (p : Job × Int) (row : Coord × Option Int) =>
    row.2.elim false (fun cost => decide (core p.1.1.2 row.1+cost ≤ p.2)))
    (compiled_poly.comp (fst J Ic)) accept

theorem decide_plan_poly : ComputableInPolyTime
    (fun p : Job × Int => decidePlan p.1.1.1 p.1.1.2 p.1.2 p.2) Q R :=
  (check_poly.comp (fst J Ic)).ite ((optionSome B).comp reaches_poly) (const none)

private abbrev Order := (Layout × Plan) × Energy
private abbrev OrderCode := encPair (encPair L Ps) E

theorem recognize_plan_poly : ComputableInPolyTime (fun p : Order => recognizePlan p.1.1 p.1.2 p.2)
    OrderCode (encOption E) := by
  let cfg := fst (encPair L Ps) E
  let normalized := Recover.normalize_poly.comp (snd (encPair L Ps) E)
  let roster := (flatten K).comp cfg.snd'
  have allowed : ComputableInPolyTime (fun p : Order =>
    ((((Budget.normalize p.2).2,p.1.1),p.1.2),(-1 : Int))) OrderCode Q :=
    ((normalized.snd'.prod cfg.fst').prod cfg.snd').prod (const (-1))
  have result := ComputableInPolyTime.comp (encMid := Q) decide_plan_poly allowed
  let valid := beq result (const (encOut := R) (some false))
  have contract := validate_with_poly (check := fun _ _ => true)
    (const (encIn := encPair W Ks) (encOut := B) true)
  exact (valid.ite (contract.comp (normalized.prod roster)) (const none)).of_enc_eq (fun _ => rfl)

#print axioms check_poly
#print axioms compiled_poly
#print axioms decide_plan_poly
#print axioms recognize_plan_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle
