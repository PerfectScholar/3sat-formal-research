import ResidualTwoPinChoiceStructuralDiscovery

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (sameClauses_poly)
open CanonicalResidual.AutarkyProfile (dedup_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2650000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev P := encPair N N
private abbrev PP := encPair P P
private abbrev S := encPair P PP
private abbrev G := encPair V (encPair V V)
private abbrev I := encPair C S
private abbrev D := encPair I G
private abbrev Jobs := encPair C (encPair C C)
private abbrev O := encOption B

private theorem pairNames_poly : ComputableInPolyTime pairNames P V :=
  cons' (fst N N) (cons' (snd N N) (const []))

theorem switchesOf_poly : ComputableInPolyTime switchesOf S C := by
  let X := encPair S N
  let Y := encPair X N
  let x := (fst Y N).fst'.snd'
  let y := (fst Y N).snd'
  let z := snd Y N
  let yes := const (encIn := encPair Y N) (encOut := B) true
  let row := cons' (x.prod yes) (cons' (y.prod yes) (cons' (z.prod yes) (const [])))
  let zs := pairNames_poly.comp (fst X N).fst'.snd'.snd'
  let bottom := mapWithInput (f := fun (p : (Selectors × Nat) × Nat) z =>
    [(p.1.2,true),(p.2,true),(z,true)]) zs row
  let ys := pairNames_poly.comp (fst S N).snd'.fst'
  let middle := flatMapWithInput (f := fun (p : Selectors × Nat) y =>
    (pairNames p.1.2.2).map fun z => [(p.2,true),(y,true),(z,true)]) ys bottom
  let xs := pairNames_poly.comp (fst P PP)
  exact flatMapWithInput (f := fun (s : Selectors) x =>
    (pairNames s.2.1).flatMap fun y => (pairNames s.2.2).map fun z => [(x,true),(y,true),(z,true)]) xs middle

private theorem positive_poly : ComputableInPolyTime positive R B :=
  allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.2)
    (id' (encIn := R)) (snd R L).snd'

private theorem switchRows_poly : ComputableInPolyTime switchRows C C := filter positive_poly

private theorem payload_poly : ComputableInPolyTime payload C C := filter (bool_not.comp positive_poly)

private abbrev ScopeInput := encPair V R

private theorem inScope_poly : ComputableInPolyTime
    (fun p : List Nat × Clause Nat => inScope p.1 p.2) ScopeInput B :=
  allWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd V R) (contains (fst ScopeInput L).fst' (snd ScopeInput L).fst')

private theorem touching_poly : ComputableInPolyTime
    (fun p : List Nat × Clause Nat => touching p.1 p.2) ScopeInput B :=
  anyWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd V R) (contains (fst ScopeInput L).fst' (snd ScopeInput L).fst')

private theorem separated_poly : ComputableInPolyTime
    (fun p : List Nat × List Nat => separated p.1 p.2) (encPair V V) B := by
  let test := contains (fst (encPair V V) N).snd' (snd (encPair V V) N)
  exact bool_not.comp (anyWithInput (test := fun p n => p.2.contains n) (fst V V) test)

private theorem selectors_poly : ComputableInPolyTime
    (fun p : Pair × List Nat => hasSelectors p.1 p.2) (encPair P V) B := by
  let pick := fst P V
  let scope := snd P V
  exact bool_and' (contains scope pick.fst') (contains scope pick.snd')

private theorem covers_poly : ComputableInPolyTime covers D B := by
  let args := fst D R
  let row := snd D R
  let a := inScope_poly.comp (args.snd'.fst'.prod row)
  let b := inScope_poly.comp (args.snd'.snd'.fst'.prod row)
  let c := inScope_poly.comp (args.snd'.snd'.snd'.prod row)
  exact allWithInput (test := fun (d : Layout) r =>
    inScope d.2.1 r || (inScope d.2.2.1 r || inScope d.2.2.2 r))
    (fst I G).fst' (bool_or' a (bool_or' b c))

private theorem off_poly : ComputableInPolyTime (fun f : CNF Nat => f.eval (fun _ => false)) C B := by
  let row := anyWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => !l.2)
    (id' (encIn := R)) (bool_not.comp (snd R L).snd')
  apply (allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => r.any (fun l => !l.2))
    (id' (encIn := C)) (row.comp (snd C R))).of_enc_eq
  intro f
  apply congrArg B
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff,List.all_eq_true,List.any_eq_true,Bool.not_eq_true']
  constructor <;> intro all r member <;> obtain ⟨l,used,bit⟩ := all r member <;>
    exact ⟨l,used,bit.symm⟩

theorem goodLayout_poly : ComputableInPolyTime goodLayout D B := by
  let s := (fst I G).snd'
  let ns := snd I G
  let x := ns.fst'
  let y := ns.snd'.fst'
  let z := ns.snd'.snd'
  let a := selectors_poly.comp (s.fst'.prod x)
  let b := selectors_poly.comp (s.snd'.fst'.prod y)
  let c := selectors_poly.comp (s.snd'.snd'.prod z)
  let xy := separated_poly.comp (x.prod y)
  let xz := separated_poly.comp (x.prod z)
  let yz := separated_poly.comp (y.prod z)
  exact bool_and' covers_poly (bool_and' (off_poly.comp (fst I G).fst')
    (bool_and' (bool_and' a (bool_and' b c)) (bool_and' xy (bool_and' xz yz))))

private theorem column_poly (i : Nat) : ComputableInPolyTime (fun g => column g i) C V :=
  (dedup_poly N).comp (map ((fst N B).comp (EUThreeSAT.computableInPolyTime_literalAt i)))

private theorem two_poly : ComputableInPolyTime two V (encOption P) := by
  let size := decide_eq' (length_list N) (const 2)
  let n₁ := listGetDWithInput (id' (encIn := V)) (const 0) 0
  let n₂ := listGetDWithInput (id' (encIn := V)) (const 1) 0
  apply (size.ite ((optionSome P).comp (n₁.prod n₂)) (const none)).of_enc_eq
  rintro (_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩) <;> rfl

private theorem optionPair_poly {α β γ : Type} {enc : α ↪ List Bool} {ea : β ↪ List Bool}
    {eb : γ ↪ List Bool} {f : α → Option β} {g : α → Option γ}
    (fa : ComputableInPolyTime f enc (encOption ea)) (gb : ComputableInPolyTime g enc (encOption eb)) :
    ComputableInPolyTime (fun x => (f x).bind fun a => (g x).map fun b => (a,b))
      enc (encOption (encPair ea eb)) := by
  let pair := (fst (encPair enc ea) eb).snd'.prod (snd (encPair enc ea) eb)
  let second := optionMapWithInput (f := fun (p : α × β) b => (p.2,b))
    (gb.comp (fst enc ea)) pair
  apply (optionElimWithInput (body := fun (x : α) a => (g x).map fun b => (a,b))
    fa (const none) second).of_enc_eq
  intro x
  cases f x <;> rfl

private theorem readSelectors_poly : ComputableInPolyTime readSelectors C (encOption S) := by
  let prepare := optionPair_poly (two_poly.comp (column_poly 0))
    (optionPair_poly (two_poly.comp (column_poly 1)) (two_poly.comp (column_poly 2)))
  apply prepare.of_enc_eq
  intro g
  unfold readSelectors
  dsimp only [Function.comp_apply]
  cases two (column g 0) <;> cases two (column g 1) <;> cases two (column g 2) <;> rfl

theorem grow_poly : ComputableInPolyTime grow (encPair C V) V := by
  let input := encPair C V
  let test := touching_poly.comp ((fst input R).snd'.prod (snd input R))
  let rows := filterWithInput (test := fun (p : CNF Nat × List Nat) r => touching p.2 r) (fst C V) test
  exact (dedup_poly N).comp (listAppend' (snd C V) ((CNF.computableInPolyTime_vars N).comp rows))

private theorem reach_poly : ComputableInPolyTime (fun p : CNF Nat × Pair => reach p.1 p.2)
    (encPair C P) V := by
  let body := fst C P
  let first := grow_poly.comp (body.prod (pairNames_poly.comp (snd C P)))
  let second := grow_poly.comp (body.prod first)
  exact grow_poly.comp (body.prod second)

private theorem buildLayout_poly : ComputableInPolyTime buildLayout I D := by
  let body := fst C S
  let s := snd C S
  let a := reach_poly.comp (body.prod s.fst')
  let b := reach_poly.comp (body.prod s.snd'.fst')
  let c := reach_poly.comp (body.prod s.snd'.snd')
  exact (id' (encIn := I)).prod (a.prod (b.prod c))

private theorem rawLayout_poly : ComputableInPolyTime rawLayout C (encOption D) :=
  optionMapWithInput (f := fun (g : CNF Nat) s => buildLayout (payload g,s))
    (readSelectors_poly.comp switchRows_poly)
    (buildLayout_poly.comp ((payload_poly.comp (fst C S)).prod (snd C S)))

private theorem layoutTest_poly : ComputableInPolyTime layoutTest (encPair C D) B := by
  let g := fst C D
  let d := snd C D
  let check := sameClauses_poly.comp ((switchRows_poly.comp g).prod (switchesOf_poly.comp d.fst'.snd'))
  exact bool_and' check (goodLayout_poly.comp d)

theorem discover_poly : ComputableInPolyTime discover C (encOption D) := by
  let check := layoutTest_poly.ite ((optionSome D).comp (snd C D)) (const none)
  exact (optionElimWithInput (body := fun (g : CNF Nat) d =>
      if layoutTest (g,d) then some d else none) rawLayout_poly (const none) check).of_enc_eq
    (fun g => by unfold discover; cases rawLayout g <;> rfl)

private theorem restrictTo_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Pair) × List Nat => restrictTo p.1.1 p.1.2 p.2) (encPair (encPair C P) V) C := by
  let A := encPair (encPair C P) V
  let p := (fst (encPair C P) V).snd'
  let scope := (fst A R).snd'
  let test := inScope_poly.comp (scope.prod (snd A R))
  let region := filterWithInput (test := fun (x : (CNF Nat × Pair) × List Nat) r => inScope x.2 r)
    (fst (encPair C P) V).fst' test
  let yes := const (encIn := A) (encOut := B) true
  let first := cons' (p.fst'.prod yes) (const [])
  let second := cons' (p.snd'.prod yes) (const [])
  exact cons' first (cons' second region)

theorem subproblems_poly : ComputableInPolyTime subproblems D Jobs := by
  let body := (fst I G).fst'
  let s := (fst I G).snd'
  let ns := snd I G
  let a := restrictTo_poly.comp ((body.prod s.fst').prod ns.fst')
  let b := restrictTo_poly.comp ((body.prod s.snd'.fst').prod ns.snd'.fst')
  let c := restrictTo_poly.comp ((body.prod s.snd'.snd').prod ns.snd'.snd')
  exact a.prod (b.prod c)

theorem solve_poly : ComputableInPolyTime solve C O := by
  let branch := solveSources_poly.comp (subproblems_poly.comp (snd C D))
  exact (optionElimWithInput (body := fun (_ : CNF Nat) d => solveSources (subproblems d))
    discover_poly (const none) branch).of_enc_eq (fun g => by unfold solve; cases discover g <;> rfl)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural
