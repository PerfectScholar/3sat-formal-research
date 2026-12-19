import ResidualPairClauseCycleImage
import ResidualPairClauseSignSplitNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Lit := BatchBinary.encLit
private abbrev OL := encOption Lit
private abbrev R := BatchBinary.encRow
private abbrev KB := encClauseBlock
private abbrev G := encBlocks
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev X := encPair OL S
private abbrev XS := encList X
private abbrev J := encPair X U
private abbrev I := encPair KB U
private abbrev V := encList N
abbrev encMenus := encList (encPair S S)

private theorem atEdge_poly {A : Type} {encA : A ↪ List Bool} {reg : A → Nat}
    (cost : ComputableInPolyTime reg encA N) (left right : Nat) :
    ComputableInPolyTime (fun p => atEdge (reg p) left right) encA E := by
  have start := binary_mul' (const 8) cost
  exact (binary_add' start (const left)).prod (binary_add' start (const right))

private theorem slot_poly {A : Type} {encA : A ↪ List Bool} {reg : A → Nat} {l : A → Option L}
    (cost : ComputableInPolyTime reg encA N) (label : ComputableInPolyTime l encA OL)
    (left right : Nat) (sign : Bool) :
    ComputableInPolyTime (fun p => (l p,(atEdge (reg p) left right,sign))) encA X :=
  label.prod ((atEdge_poly cost left right).prod (const sign))

private theorem localSlots_poly : ComputableInPolyTime (fun p : ClauseBlock × Nat => localSlots p.1 p.2) I XS := by
  let p := fst KB U
  let clause := p.fst'
  let other := p.snd'
  let reg := binary_mul' (const 3) (unary_to_binary.comp (snd KB U))
  have first := ComputableInPolyTime.getElem? (encA := Lit) clause (const (encOut := U) 0)
  have second := ComputableInPolyTime.getElem? (encA := Lit) clause (const (encOut := U) 1)
  have third := ComputableInPolyTime.getElem? (encA := Lit) clause (const (encOut := U) 2)
  have one := cons' (slot_poly reg first 0 1 true)
    (cons' (slot_poly reg second 1 2 false) (cons' (slot_poly reg third 0 2 false) (const [])))
  let arg := fst I R
  let row := snd I R
  let reg₂ := reg.comp arg
  have x := first.comp arg
  have y := ComputableInPolyTime.getElem? (encA := Lit) row (const (encOut := U) 0)
  have h := second.comp arg
  have two := cons' (slot_poly reg₂ h 0 1 true) (cons' (slot_poly reg₂ x 0 2 false)
    (cons' (slot_poly reg₂ y 0 3 false) (cons' (slot_poly reg₂ (const none) 1 2 false)
      (cons' (slot_poly reg₂ (const none) 1 3 false) (const [])))))
  have oneBlock : ComputableInPolyTime (fun p : ClauseBlock × Nat => triangle (blockRegion p.2) p.1.1) I XS := one
  have twoBlock : ComputableInPolyTime (fun p : (ClauseBlock × Nat) × Clause Nat =>
      theta (blockRegion p.1.2) p.1.1.1[0]? p.2[0]? p.1.1.1[1]?) (encPair I R) XS := two
  let run := optionElimWithInput (body := fun (p : ClauseBlock × Nat) c =>
    theta (blockRegion p.2) p.1.1[0]? c[0]? p.1.1[1]?) other oneBlock twoBlock
  exact run.of_enc_eq (fun p => by unfold localSlots; cases p.1.2 <;> rfl)

private theorem slots_poly : ComputableInPolyTime slots G XS :=
  flatMapWithInput (f := fun (_ : List ClauseBlock) (p : ClauseBlock × Nat) => localSlots p.1 p.2)
    (zipIdx KB) (localSlots_poly.comp (snd G I))

private theorem labels_poly : ComputableInPolyTime labels XS R := by
  let opt := (snd XS X).fst'
  have get := optionElimWithInput (body := fun (_ : List Slot × Slot) l => [l]) opt
    (const (encOut := R) []) (cons' (snd (encPair XS X) Lit) (const []))
  have get' : ComputableInPolyTime (fun p : List Slot × Slot => p.2.1.toList) (encPair XS X) R :=
    get.of_enc_eq (fun p => by cases p.2.1 <;> rfl)
  exact (flatMapWithInput (f := fun (_ : List Slot) s => s.1.toList) id' get').of_enc_eq
    (fun xs => by rw [labels,List.filterMap_eq_flatMap_toList])

private theorem menuVars_poly : ComputableInPolyTime menuVars XS V :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp ((map (fst N B)).comp labels_poly)

private theorem labelKey_poly : ComputableInPolyTime labelKey Lit N := by
  have bit : ComputableInPolyTime (fun p : L => p.2.toNat) Lit N := by
    apply ((snd N B).ite (const (encOut := N) 1) (const (encOut := N) 0)).of_enc_eq
    intro l
    cases l.2 <;> rfl
  exact binary_add' (binary_mul' (const 2) (fst N B)) bit

private theorem loose_poly : ComputableInPolyTime loose Lit S :=
  (atEdge_poly (binary_add' (binary_mul' (const 3) labelKey_poly) (const 2)) 0 0).prod (const false)

private theorem impossible_poly : ComputableInPolyTime impossible U S :=
  (atEdge_poly (binary_add' (binary_mul' (const 3) unary_to_binary) (const 1)) 0 0).prod (const true)

private theorem alternative_poly : ComputableInPolyTime (fun p : List Slot × L => alternative p.1 p.2)
    (encPair XS Lit) S := by
  let A := encPair XS Lit
  let q := fst A X
  let s := snd A X
  have test := beq s.fst' ((optionSome Lit).comp q.snd')
  have find := findWithInput (test := fun (p : List Slot × L) s => s.1 == some p.2)
    (fst XS Lit) test
  let run := optionElimWithInput (body := fun (_ : List Slot × L) s => s.2) find
    (loose_poly.comp (snd XS Lit)) s.snd'
  exact run.of_enc_eq (fun p => by unfold alternative; cases p.1.find? (fun s => s.1 == some p.2) <;> rfl)

private theorem menus_poly : ComputableInPolyTime menus G encMenus := by
  let e := (encPair S S)
  let all := encList J
  let xs := fst XS N
  let v := snd XS N
  have alt (sign : Bool) := alternative_poly.comp (xs.prod (v.prod (const sign)))
  have vars := mapWithInput (f := fun (ss : List Slot) v => variableMenu ss v)
    menuVars_poly ((alt true).prod (alt false))
  let ix := snd all J
  have missing : ComputableInPolyTime (fun p : List (Slot × Nat) × (Slot × Nat) => p.2.1.1.isNone)
      (encPair all J) B := by
    apply (bool_not.comp (optionIsSome ix.fst'.fst')).of_enc_eq
    intro p
    change B p.2.1.1.isNone = B (!p.2.1.1.isSome)
    cases p.2.1.1 <;> rfl
  have keep := filterWithInput (test := fun (_ : List (Slot × Nat)) p => p.1.1.isNone)
    (id' (encIn := all)) missing
  have fixed := (map ((fst X U).snd'.prod (impossible_poly.comp (snd X U)))).comp (keep.comp (zipIdx X))
  exact (listAppend' (encA := e) vars fixed).comp slots_poly

theorem cycleImage_poly : ComputableInPolyTime cycleImage encCNF encMenus :=
  menus_poly.comp compile_poly

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
