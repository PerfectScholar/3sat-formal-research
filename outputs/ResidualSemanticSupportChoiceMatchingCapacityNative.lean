import ResidualSemanticSupportChoiceMatchingCapacityPrepare
import ResidualSemanticSupportChoiceMatchingNative

namespace CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep rep_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R U
private abbrev V := encPair U L
private abbrev Vs := encList V
private abbrev P := encPair V V
private abbrev O := encPair P B
private abbrev Os := encList O
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev T := encList (encPair V V)
private abbrev W := encList (encPair V P)
private abbrev TW := encPair T W
private abbrev ListsEnc := encList Vs

private theorem code_poly : ComputableInPolyTime code V N := by
  let tail := snd U L
  let value := unary_to_binary.comp (fst U L)
  let bit := tail.snd'.ite (const (encOut := N) 1) (const 0)
  exact (binary_pair' value (binary_pair' tail.fst' bit)).of_enc_eq (by
    rintro ⟨i,v,b⟩
    cases b <;> rfl)

theorem observe_poly {α : Type} {enc : α ↪ List Bool} {compat : α → Choice → Choice → Bool}
    (read : Readable enc compat) :
    ComputableInPolyTime (fun p : α × List Choice => observe (compat p.1) p.2) (encPair enc Vs) Os := by
  let In := encPair enc Vs
  let A := encPair In V
  let ctx := fst A V
  let a := ctx.snd'
  let b := snd A V
  let data := ctx.fst'.fst'
  let hit := (Relations.conflict_poly read).comp ((data.prod a).prod b)
  let row := mapWithInput (f := fun (p : (α × List Choice) × Choice) b =>
    ((p.2,b),conflict (compat p.1.1) p.2 b)) (fst In V).snd' ((a.prod b).prod hit)
  exact flatMapWithInput (f := fun (p : α × List Choice) a =>
    p.2.map fun b => ((a,b),conflict (compat p.1) a b)) (snd enc Vs) row

private theorem optionList_poly {α : Type} (X : α ↪ List Bool) :
    ComputableInPolyTime Option.toList (encOption X) (encList X) := by
  let elem := snd (encOption X) X
  exact (optionElimWithInput (body := fun (_ : Option α) a => [a]) id' (const [])
    (cons' elem (const []))).of_enc_eq (fun x => by cases x <;> rfl)

private theorem graph_poly : ComputableInPolyTime graph Os G := by
  let item := snd Os O
  let pair := (code_poly.comp item.fst'.fst').prod (code_poly.comp item.fst'.snd')
  let hit := item.snd'.ite ((optionSome E).comp pair) (const none)
  have out := flatMapWithInput (f := fun (_ : Observations) p =>
    (if p.2 then some (code p.1.1,code p.1.2) else none).toList)
    id' ((optionList_poly E).comp hit)
  exact out.of_enc_eq (fun _ => by rw [graph,List.filterMap_eq_flatMap_toList])

private theorem colors_poly : ComputableInPolyTime (fun p : List Choice × Graph => colors p.1 p.2)
    (encPair Vs G) T := by
  let K := encPair Vs G
  let input := fst K V
  let a := snd K V
  let codes := (ComputableInPolyTime.map code_poly).comp input.fst'
  let root := rep_poly.comp ((codes.prod input.snd').prod (code_poly.comp a))
  let color := (const (encOut := U) 0).prod (root.prod (const (encOut := B) false))
  exact mapWithInput (f := fun (p : List Choice × Graph) a =>
    (a,0,rep (p.1.map code) p.2 (code a),false)) (fst Vs G) (a.prod color)

private theorem lookup_poly {β : Type} (X : β ↪ List Bool) :
    ComputableInPolyTime (fun p : List (Choice × β) × Choice => lookup p.1 p.2)
      (encPair (encList (encPair V X)) V) (encOption X) := by
  let entry := encPair V X
  let es := encList entry
  let Y := encPair es V
  let wanted := (fst Y entry).snd'
  let read := (snd Y entry).fst'
  let found := findWithInput (test := fun (p : List (Choice × β) × Choice) x => x.1 == p.2)
    (fst es V) (beq read wanted)
  exact optionMapWithInput found (snd Y entry).snd'

private theorem colorOf_poly : ComputableInPolyTime (fun p : Colors × Choice => colorOf p.1 p.2)
    (encPair T V) V := optionGetDWithInput (lookup_poly V) (snd T V)

private theorem candidates_poly : ComputableInPolyTime (fun p : Colors × Observations => candidates p.1 p.2)
    (encPair T Os) W := by
  let Y := encPair T Os
  let book := (fst Y O).fst'
  let item := snd Y O
  let a := item.fst'.fst'
  let b := item.fst'.snd'
  let x := colorOf_poly.comp (book.prod a)
  let y := colorOf_poly.comp (book.prod b)
  let different := bool_not.comp (beq a.fst' b.fst')
  let no := bool_not.comp item.snd'
  let test := bool_and' (bool_and' no different) (beq x y)
  let candidate := (optionSome (encPair V P)).comp (x.prod item.fst')
  let bit := test.ite candidate (const none)
  have checked : ComputableInPolyTime (fun p : (Colors × Observations) × ((Choice × Choice) × Bool) =>
    if (!p.2.2 && p.2.1.1.1 != p.2.1.2.1) && colorOf p.1.1 p.2.1.1 == colorOf p.1.1 p.2.1.2 then
      some (colorOf p.1.1 p.2.1.1,p.2.1) else none) (encPair Y O) (encOption (encPair V P)) :=
    bit.of_enc_eq (fun _ => rfl)
  have picked := flatMapWithInput (f := fun (p : Colors × Observations) e =>
    (if (!e.2 && e.1.1.1 != e.1.2.1) && colorOf p.1 e.1.1 == colorOf p.1 e.1.2 then
      some (colorOf p.1 e.1.1,e.1) else none).toList)
    (snd T Os) ((optionList_poly (encPair V P)).comp checked)
  exact picked.of_enc_eq (fun _ => by rw [candidates,List.filterMap_eq_flatMap_toList])

private theorem lookupPair_poly :
    ComputableInPolyTime (fun p : (Colors × Pairs) × Choice => lookup p.1.2 (colorOf p.1.1 p.2))
      (encPair TW V) (encOption P) := by
  let t := fst TW V
  let q := snd TW V
  exact (lookup_poly P).comp (t.snd'.prod (colorOf_poly.comp (t.fst'.prod q)))

private theorem confined_poly :
    ComputableInPolyTime (fun p : (Colors × Pairs) × Choice => confined p.1.1 p.1.2 p.2)
      (encPair TW V) B := by
  let X := encPair TW V
  let a := (fst X P).snd'.fst'
  let p := snd X P
  let test := bool_or' (beq a p.fst'.fst') (beq a p.snd'.fst')
  exact (optionElimWithInput (body := fun (q : (Colors × Pairs) × Choice) p =>
    q.2.1 == p.1.1 || q.2.1 == p.2.1) lookupPair_poly (const true) test).of_enc_eq (fun q => by
      cases h : lookup q.1.2 (colorOf q.1.1 q.2) with
      | none => simp [confined,h]
      | some p => cases p; simp [confined,h])

private theorem slot_poly :
    ComputableInPolyTime (fun p : (Colors × Pairs) × Choice =>
      slot (colorOf p.1.1) (lookup p.1.2) p.2) (encPair TW V) V := by
  let X := encPair TW V
  let q := snd TW V
  let color := colorOf_poly.comp ((fst TW V).fst'.prod q)
  let alt := beq (fst X P).snd'.fst' (snd X P).fst'.fst'
  let bit := optionElimWithInput (body := fun (p : (Colors × Pairs) × Choice) pair => p.2.1 == pair.1.1)
    lookupPair_poly (const false) alt
  let small := bit.ite (const (encOut := U) 1) (const 0)
  let num := unary_add' (unary_mul' (const 2) color.fst') small
  exact (num.prod color.snd').of_enc_eq (fun p => by
    cases h : lookup p.1.2 (colorOf p.1.1 p.2) with
    | none => simp [slot,key,h]
    | some pair =>
      cases eq : (p.2.1 == pair.1.1) <;> simp [slot,key,h,eq])

private theorem capacityLists_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Colors × Pairs) => capacityLists p.1 (colorOf p.2.1) (lookup p.2.2))
      (encPair C TW) ListsEnc := by
  let X := encPair C TW
  let Domain := encPair X D
  let task := fst Domain L
  let ctx := task.fst'.snd'
  let a := task.snd'.snd'.prod (snd Domain L)
  let perRow := mapWithInput (f := fun (p : (CNF Nat × (Colors × Pairs)) × ChoicePair.Domain) l =>
    slot (colorOf p.1.2.1) (lookup p.1.2.2) (ChoicePair.offer p.2 l))
    (snd X D).fst' (slot_poly.comp (ctx.prod a))
  exact mapWithInput (f := fun (p : CNF Nat × (Colors × Pairs)) d =>
    d.1.map fun l => slot (colorOf p.2.1) (lookup p.2.2) (ChoicePair.offer d l))
    ((zipIdx R).comp (fst C TW)) perRow

theorem prepare_poly {α : Type} {enc : α ↪ List Bool} {compat : α → Choice → Choice → Bool}
    (read : Readable enc compat) :
    ComputableInPolyTime (fun p : α × CNF Nat => prepare (compat p.1) p.2)
      (encPair enc C) (encOption ListsEnc) := by
  let I := encPair enc C
  let rows := snd enc C
  let pool := ChoicePair.options_poly.comp ((zipIdx R).comp rows)
  let seen := (observe_poly read).comp ((fst enc C).prod pool)
  let colors := colors_poly.comp (pool.prod (graph_poly.comp seen))
  let candidates := candidates_poly.comp (colors.prod seen)
  let book := colors.prod candidates
  let admissible := allWithInput (test := fun (p : (Colors × Pairs) × List Choice) a => confined p.1.1 p.1.2 a)
    (snd TW Vs) (confined_poly.comp ((fst (encPair TW Vs) V).fst'.prod (snd (encPair TW Vs) V)))
  let ok := admissible.comp (book.prod pool)
  let lists := capacityLists_poly.comp (rows.prod book)
  exact (ok.ite ((optionSome ListsEnc).comp lists) (const none)).of_enc_eq (fun _ => rfl)

theorem run_poly {α : Type} {enc : α ↪ List Bool} {compat : α → Choice → Choice → Bool}
    (read : Readable enc compat) :
    ComputableInPolyTime (fun p : α × CNF Nat => run (compat p.1) p.2)
      (encPair enc C) (encOption B) :=
  (optionMapWithInput (prepare_poly read) (decideMatch_poly.comp (snd (encPair enc C) ListsEnc))).of_enc_eq
    (fun _ => rfl)

end CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity
