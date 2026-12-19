import ModThreeResidueSelection
import ModThreeResidueLayoutNative
import ModThreePairMasksHornFastNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Peel (reads)
open Prime.Threshold (maskOf)

private abbrev U := encUnary
private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList U
private abbrev W := encWord
private abbrev Ws := encList W
private abbrev R := encRow
private abbrev S := encSystem
private abbrev L := encPair N B
private abbrev Ls := encList L
private abbrev C := encCNF
private abbrev Q := encPair U S
private abbrev I := encPair S Ns
private abbrev J := encPair S U
private abbrev K := encPair J U
private abbrev O := encOption B
private abbrev Rq := ResidueReadouts.encInput

set_option maxHeartbeats 2850000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private theorem choices_poly :
    ComputableInPolyTime (fun p : List Nat × Row => choices p.1 p.2) (encPair Ns R) Ns := by
  let name := snd (encPair Ns R) U
  let row := (fst (encPair Ns R) U).snd'
  exact filterWithInput (test := fun (p : List Nat × Row) j => reads p.2 j)
    (fst Ns R) (ResidueLayout.reads_poly.comp (row.prod name))

theorem coverClauses_poly : ComputableInPolyTime coverClauses Ns C := by
  let len := length_list U
  let first := unary_to_binary.comp (headD (encA := U) (encL := Ns) 0)
  let second := unary_to_binary.comp
    (listGetDWithInput (encA := U) (id' (encIn := Ns)) (const (encOut := U) 1) 0)
  let row (p : Bool) := cons' (first.prod (const (encOut := B) p))
    (cons' (second.prod (const (encOut := B) p)) (const (encOut := Ls) []))
  let unit := cons' (cons' (first.prod (const (encOut := B) true)) (const (encOut := Ls) []))
    (const (encOut := C) [])
  let binary := cons' (row true) (cons' (row false) (const (encOut := C) []))
  let run := (beq len (const 1)).ite unit ((beq len (const 2)).ite binary (const [[]]))
  refine run.of_enc_eq ?_
  intro xs
  apply congrArg (fun f : CNF Nat => C f)
  change coverClauses xs =
    if xs.length == 1 then [[(xs.headD 0,true)]]
    else if xs.length == 2 then
      [[(xs.headD 0,true),(xs.getD 1 0,true)],[(xs.headD 0,false),(xs.getD 1 0,false)]]
    else [[]]
  rcases xs with _ | ⟨j,_ | ⟨k,_ | ⟨l,rest⟩⟩⟩ <;> simp [coverClauses]

private theorem pairWords_poly :
    ComputableInPolyTime (fun p : System × Nat => pairWords p.1 p.2) J Ws := by
  let t := ResidueLayout.bothTails_poly
  exact cons' t.fst' (cons' t.snd' (const []))

private theorem compatibleLists_poly :
    ComputableInPolyTime (fun p : List Word × List Word =>
      p.1.all (fun u => p.2.all (fun v => u == v || separate u v))) (encPair Ws Ws) B := by
  let M := encPair Ws Ws
  let A := encPair M W
  let first := (fst A W).snd'
  let last := snd A W
  let test := bool_or' (beq first last) (ResidueLayout.separate_poly.comp (first.prod last))
  let inner := allWithInput (test := fun (p : (List Word × List Word) × Word) v =>
    p.2 == v || separate p.2 v) (fst M W).snd' test
  exact allWithInput (test := fun (p : List Word × List Word) u =>
    p.2.all (fun v => u == v || separate u v)) (fst Ws Ws) inner

theorem compatible_poly :
    ComputableInPolyTime (fun p : (System × Nat) × Nat => compatible p.1.1 p.1.2 p.2) K B := by
  let x := fst J U
  let l := pairWords_poly.comp x
  let r := pairWords_poly.comp (x.fst'.prod (snd J U))
  exact compatibleLists_poly.comp (l.prod r)

private theorem pairClauses_poly :
    ComputableInPolyTime (fun p : (System × Nat) × Nat => pairClauses p.1.1 p.1.2 p.2) K C := by
  let l := unary_to_binary.comp (fst J U).snd'
  let r := unary_to_binary.comp (snd J U)
  let clause := cons' (l.prod (const (encOut := B) false))
    (cons' (r.prod (const (encOut := B) false)) (const []))
  exact compatible_poly.ite (const []) (cons' clause (const []))

private theorem coverage_poly : ComputableInPolyTime (fun p : System × List Nat =>
    p.1.flatMap (fun r => coverClauses (choices p.2 r))) I C := by
  let choose := choices_poly.comp ((fst I R).snd'.prod (snd I R))
  exact flatMapWithInput (f := fun (p : System × List Nat) r => coverClauses (choices p.2 r))
    (fst S Ns) (coverClauses_poly.comp choose)

private theorem pairBlock_poly : ComputableInPolyTime (fun p : (System × List Nat) × Nat =>
    p.1.2.flatMap (pairClauses p.1.1 p.2)) (encPair I U) C := by
  let A := encPair I U
  have par : ComputableInPolyTime (fun p : (System × List Nat) × Nat => (p.1.1,p.2)) A J :=
    (fst I U).fst'.prod (snd I U)
  have names : ComputableInPolyTime (fun p : (System × List Nat) × Nat => p.1.2) A Ns :=
    (fst I U).snd'
  let run := flatMapWith (encIn := A) (encP := J) (encA := U) (encB := Ls)
    (f := fun p : (System × Nat) × Nat => pairClauses p.1.1 p.1.2 p.2)
    (par := fun p : (System × List Nat) × Nat => (p.1.1,p.2))
    (list := fun p : (System × List Nat) × Nat => p.1.2)
    pairClauses_poly par names
  exact run.of_enc_eq (fun _ => rfl)

theorem compile_poly :
    ComputableInPolyTime (fun p : Nat × System => compile p.1 p.2) Q C := by
  let d := (snd U S).prod ResidueLayout.pivots_poly
  have binary : ComputableInPolyTime (fun p : System × List Nat =>
      p.2.flatMap (fun j => p.2.flatMap (pairClauses p.1 j))) I C :=
    flatMapWithInput (f := fun (p : System × List Nat) j => p.2.flatMap (pairClauses p.1 j))
      (snd S Ns) pairBlock_poly
  exact (listAppend' coverage_poly binary).comp d

private theorem pick_poly :
    ComputableInPolyTime (fun p : (Nat × System) × Clause Nat => pick p.1.1 p.1.2 (maskOf p.2))
      (encPair Q Ls) Ns := by
  let A := encPair Q Ls
  let chosen := (fst A U).snd'
  let u := unary_to_binary.comp (snd A U)
  let query := u.prod (const (encOut := B) true)
  exact filterWithInput (test := fun (p : (Nat × System) × Clause Nat) u => maskOf p.2 u)
    (ResidueLayout.pivots_poly.comp (fst Q Ls)) (contains chosen query)

theorem select_poly : ComputableInPolyTime (fun p : Nat × System => select p.1 p.2) Q (encOption Ns) := by
  let chart := encPair Ls C
  let data := (id'.prod ((TwoSAT.computableInPolyTime_chosenLiterals.prod id').comp compile_poly))
  let check := Prime.Threshold.zeroCheck_poly.comp (Prime.Threshold.paint_poly.comp (snd Q chart))
  let selected := pick_poly.comp ((fst Q chart).prod (snd Q chart).fst')
  exact (check.ite ((optionSome Ns).comp selected) (const none)).comp data

private theorem extract_poly :
    ComputableInPolyTime (fun p : System × List Nat => extract p.1 p.2) I Rq :=
  ((snd I Ws).prod ResidueLayout.links_poly).comp (id'.prod ResidueLayout.blockList_poly)

theorem solve_poly : ComputableInPolyTime (fun p : Nat × System => solve p.1 p.2) Q O := by
  let A := encPair Q Ns
  have args : ComputableInPolyTime (fun p : (Nat × System) × List Nat => (p.1.2,p.2)) A I :=
    (fst Q Ns).snd'.prod (snd Q Ns)
  have res : ComputableInPolyTime (fun p : (Nat × System) × List Nat => extract p.1.2 p.2) A Rq :=
    ComputableInPolyTime.comp (encIn := A) (encMid := I) (encOut := Rq)
      (f := fun p : System × List Nat => extract p.1 p.2)
      (g := fun p : (Nat × System) × List Nat => (p.1.2,p.2)) extract_poly args
  have decideResult : ComputableInPolyTime
      (fun p : (Nat × System) × List Nat => ResidueReadouts.solve (extract p.1.2 p.2)) A O :=
    ComputableInPolyTime.comp (encIn := A) (encMid := Rq) (encOut := O) ResidueReadouts.solve_poly res
  let run := optionElimWithInput (body := fun (p : Nat × System) js => ResidueReadouts.solve (extract p.2 js))
    select_poly (const none) decideResult
  exact run.of_enc_eq (fun p => by cases h : select p.1 p.2 <;> simp [solve,h])

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection
