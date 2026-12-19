import ResidualScopeExteriorBranch
import ResidualScopeExteriorNative

/-! Uniform bit bounds for preparing masks, checking a node and extracting its branches. -/
namespace CanonicalResidual.PinSummary.ExteriorScope

open Cslib.Logic.PL Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev O := encOption K
private abbrev Q := encPair (encPair C K) K
private abbrev P := encPair Q K
private abbrev E := encPair U K
private abbrev G := encPair (encPair U C) KS
private abbrev S := encPair G K

theorem paint_poly : ComputableInPolyTime (fun p : List Nat × List Bool => paint p.1 p.2)
    (encPair K encBits) K := by
  have combine := (zip N B).comp ((fst K encBits).prod (bitsToList.comp (snd K encBits)))
  have selected := (filter (snd N B)).comp combine
  exact (map (fst N B)).comp selected

theorem exteriorMasks_poly : ComputableInPolyTime
    (fun p : Nat × CNF Nat => exteriorMasks p.1 p.2) (encPair U C) KS := by
  let words := encList encBits
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd U C)
  let width := (length_list N).comp names
  let sample := poweringMasks_polyTime.comp (width.prod (fst U C))
  have paintAll : ComputableInPolyTime (fun p : List Nat × List (List Bool) => p.2.map (paint p.1))
      (encPair K words) KS :=
    mapWithInput (f := fun (p : List Nat × List (List Bool)) row => paint p.1 row)
      (snd K words) (paint_poly.comp ((fst (encPair K words) encBits).fst'.prod (snd (encPair K words) encBits)))
  exact paintAll.comp (names.prod sample)

theorem interiorWidth_poly : ComputableInPolyTime
    (fun p : Nat × List Nat => interiorWidth p.1 p.2) E U := by
  let width := (length_list N).comp (snd U K)
  let allowed := binary_le' (binary_two_pow.comp width) (unary_to_binary.comp (fst U K))
  exact (allowed.ite width (const 0)).of_enc_eq (fun p => by simp [interiorWidth,Function.comp_apply])

theorem interior_poly :
    ComputableInPolyTime (fun p : Nat × List Nat => interior p.1 p.2) E KS := by
  have fits : PolyBounded (fun p : Nat × List Nat => (E p).length)
      (fun p => 2^interiorWidth p.1 p.2) := by
    apply PolyBounded.of_forall_le 1 1
    intro p
    have cap : p.1 ≤ (E p).length := by
      simp [E,encUnary_apply]
      omega
    unfold interiorWidth
    split
    · simp only [Nat.pow_one,Nat.one_mul]
      omega
    · simp
  have words := bitsEnumList_of_polyBounded interiorWidth_poly fits
  exact mapWithInput (f := fun (p : Nat × List Nat) row => paint p.2 row) words
    (paint_poly.comp ((fst E encBits).snd'.prod (snd E encBits)))

theorem firstBad_poly : ComputableInPolyTime
    (fun p : ((Nat × CNF Nat) × List (List Nat)) × List Nat => firstBad p.1.1.1 p.1.1.2 p.1.2 p.2)
    S O := by
  let table := encPair S KS
  let probe := encPair table K
  let ctx := fst probe K
  let stored := ctx.fst'.fst'
  let f := stored.fst'.fst'.snd'
  let s := stored.snd'
  let a := ctx.snd'
  let x := snd probe K
  have pack : ComputableInPolyTime
      (fun p : (((((Nat × CNF Nat) × List (List Nat)) × List Nat) × List (List Nat)) × List Nat) × List Nat =>
        (((p.1.1.1.1.1.2,p.1.1.1.2),p.1.2),p.2)) (encPair probe K) P :=
    ((f.prod s).prod a).prod x
  have each : ComputableInPolyTime
      (fun p : ((((Nat × CNF Nat) × List (List Nat)) × List Nat) × List (List Nat)) × List Nat =>
        p.1.2.any (passes p.1.1.1.1.2 p.1.1.2 p.2)) probe B :=
    anyWithInput (test := fun (p : ((((Nat × CNF Nat) × List (List Nat)) × List Nat) × List (List Nat)) × List Nat) x =>
      passes p.1.1.1.1.2 p.1.1.2 p.2 x) (fst table K).snd' (passes_poly.comp pack)
  have search := findWithInput (test := fun (p : (((Nat × CNF Nat) × List (List Nat)) × List Nat) × List (List Nat)) a =>
    !(p.2.any (passes p.1.1.1.2 p.1.2 a))) (fst S KS).fst'.snd' (bool_not.comp each)
  have choices := interior_poly.comp ((fst G K).fst'.fst'.prod (snd G K))
  exact search.comp ((id' (encIn := S)).prod choices)

private theorem badClause_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × List Nat) × List Nat) × List Nat => badClause p.1.1.1 p.1.1.2 p.1.2 p.2)
    P (encOption R) := by
  let arg := encPair P R
  let env := (fst arg N).fst'
  let v := snd arg N
  let select := contains env.fst'.fst'.snd' v
  let x := contains env.snd' v
  let a := contains env.fst'.snd' v
  have assign : ComputableInPolyTime
      (fun p : ((((CNF Nat × List Nat) × List Nat) × List Nat) × Clause Nat) × Nat =>
        blend p.1.1.1.1.2 p.1.1.2.contains p.1.1.1.2.contains p.2) (encPair arg N) B :=
    select.ite x a
  have check : ComputableInPolyTime
      (fun p : (((CNF Nat × List Nat) × List Nat) × List Nat) × Clause Nat =>
        p.2.eval (blend p.1.1.1.2 p.1.2.contains p.1.1.2.contains)) arg B :=
    Clause.computableInPolyTime_eval (encV := N)
    (σ := fun (p : (((CNF Nat × List Nat) × List Nat) × List Nat) × Clause Nat) =>
      blend p.1.1.1.2 p.1.2.contains p.1.1.2.contains) (snd P R) assign
  have fails : ComputableInPolyTime
      (fun p : (((CNF Nat × List Nat) × List Nat) × List Nat) × Clause Nat =>
        !(p.2.eval (blend p.1.1.1.2 p.1.2.contains p.1.1.2.contains))) arg B :=
    bool_not.comp check
  exact findWithInput (test := fun (p : ((CNF Nat × List Nat) × List Nat) × List Nat) r =>
    !(r.eval (blend p.1.1.2 p.2.contains p.1.2.contains))) (fst Q K).fst'.fst' fails

private theorem rowTrace_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × List Nat) × List Nat) × List Nat => rowTrace p.1.1.1 p.1.1.2 p.1.2 p.2)
    P K := by
  let clause := optionGetDWithInput badClause_poly (const (encOut := R) [])
  let L := BatchBinary.encLit
  let query := encPair K R
  let marked := contains (fst query L).fst' (snd query L).fst'
  have keep := filterWithInput (test := fun (p : List Nat × Clause Nat) l => !p.1.contains l.1)
    (snd K R) (bool_not.comp marked)
  exact ((map (fst N B)).comp keep).comp ((fst Q K).fst'.snd'.prod clause)

private abbrev J := encPair (encPair (encPair U C) K) K

theorem branchTrace_poly : ComputableInPolyTime
    (fun p : ((Nat × CNF Nat) × List Nat) × List Nat => branchTrace p.1.1.1 p.1.1.2 p.1.2 p.2)
    J K := by
  let arg := fst J K
  let f := arg.fst'.fst'.snd'
  let s := arg.fst'.snd'
  let a := arg.snd'
  let x := snd J K
  have pack : ComputableInPolyTime
      (fun p : (((Nat × CNF Nat) × List Nat) × List Nat) × List Nat =>
        (((p.1.1.1.2,p.1.1.2),p.1.2),p.2)) (encPair J K) P :=
    ((f.prod s).prod a).prod x
  have choices := interior_poly.comp ((fst (encPair U C) K).fst'.prod (snd (encPair U C) K))
  exact flatMapWithInput (f := fun (p : ((Nat × CNF Nat) × List Nat) × List Nat) x =>
    rowTrace p.1.1.2 p.1.2 p.2 x) (choices.comp (fst (encPair (encPair U C) K) K))
    (rowTrace_poly.comp pack)

private abbrev Key := (Nat × CNF Nat) × List (List Nat)
private abbrev State := Key × List Nat

theorem explore_poly (fuel : Nat) : ComputableInPolyTime
    (fun p : State => explore p.1.1.1 p.1.1.2 p.1.2 fuel p.2) S KS := by
  let accepted : ComputableInPolyTime (fun p : State => [p.2]) S KS :=
    cons' (snd G K) (const [])
  induction fuel with
  | zero =>
    have program := optionElimWithInput (body := fun (_ : State) (_ : List Nat) => ([] : List (List Nat)))
      firstBad_poly accepted (const (encOut := KS) [])
    exact program.of_enc_eq (fun p => by
      cases found : firstBad p.1.1.1 p.1.1.2 p.1.2 p.2 <;> simp [explore,found])
  | succ fuel ih =>
    let F := encPair S K
    let src := fst S K
    have trace : ComputableInPolyTime (fun p : State × List Nat =>
        branchTrace p.1.1.1.1 p.1.1.1.2 p.1.2 p.2) F K :=
      branchTrace_poly.comp ((src.fst'.fst'.prod src.snd').prod (snd S K))
    let state := (fst F N).fst'
    let v := snd F N
    have extend : ComputableInPolyTime (fun p : (State × List Nat) × Nat =>
        (p.1.1.1,p.2::p.1.1.2)) (encPair F N) S :=
      state.fst'.prod (cons' v state.snd')
    have recur := flatMapWithInput
      (f := fun (p : State × List Nat) v => explore p.1.1.1.1 p.1.1.1.2 p.1.1.2 fuel (v::p.1.2))
      trace (ih.comp extend)
    have program := optionElimWithInput
      (body := fun (p : State) a => (branchTrace p.1.1.1 p.1.1.2 p.2 a).flatMap
        (fun v => explore p.1.1.1 p.1.1.2 p.1.2 fuel (v::p.2)))
      firstBad_poly accepted recur
    exact program.of_enc_eq (fun p => by
      cases found : firstBad p.1.1.1 p.1.1.2 p.1.2 p.2 <;> simp [explore,found])

section

attribute [local irreducible] exteriorMasks precision footprint

set_option maxHeartbeats 650000 in
theorem suggested_poly (d : Nat) : ComputableInPolyTime (suggested d) C KS := by
  have cap : ComputableInPolyTime (fun _ : CNF Nat => 2^d) C U := const _
  have precisionMachine : ComputableInPolyTime (fun _ : CNF Nat => precision (footprint d)) C U :=
    const _
  have fmt : ComputableInPolyTime (id : CNF Nat → CNF Nat) C C := id'
  have masks : ComputableInPolyTime (fun f : CNF Nat => exteriorMasks (precision (footprint d)) f) C KS :=
    exteriorMasks_poly.comp (precisionMachine.prod fmt)
  have base : ComputableInPolyTime (fun f : CNF Nat => ((2^d,f),exteriorMasks (precision (footprint d)) f))
      C G := (cap.prod fmt).prod masks
  have start := base.prod (const (encOut := K) [])
  have tree : ComputableInPolyTime (fun f : CNF Nat =>
      explore (2^d) f (exteriorMasks (precision (footprint d)) f) d []) C KS :=
    (explore_poly d).comp start
  exact widthCheck_poly.ite tree (const [])

theorem solveBranch_poly (d : Nat) : ComputableInPolyTime (solveBranch d) C O := by
  let E' := encPair C K
  have cap : ComputableInPolyTime (fun _ : CNF Nat × List Nat => 2^d) E' U := const _
  have offers := interior_poly.comp (cap.prod (snd C K))
  have empty : ComputableInPolyTime (fun _ : CNF Nat × List Nat => ([] : List Nat)) E' K :=
    const []
  have test := passes_poly.comp (((fst E' K).prod (empty.comp (fst E' K))).prod (snd E' K))
  have finish := findWithInput
    (test := fun (p : CNF Nat × List Nat) x => passes p.1 p.2 [] x) offers test
  have head := (ComputableInPolyTime.head? K).comp (suggested_poly d)
  have program := optionElimWithInput
    (body := fun (f : CNF Nat) s => (interior (2^d) s).find? (passes f s []))
    head (const (encOut := O) none) finish
  exact program.of_enc_eq (fun f => by
    cases h : (suggested d f).head? <;> simp [solveBranch,h])

end

end CanonicalResidual.PinSummary.ExteriorScope
