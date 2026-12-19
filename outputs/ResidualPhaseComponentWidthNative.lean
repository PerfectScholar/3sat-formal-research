import ResidualPhaseComponentDiscover
import ResidualPhaseMixedNative

namespace CanonicalResidual.ProjectionWidth.Component

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)

private abbrev F := Unate.encPhases
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList encNat
private abbrev S := encPair encBool encBool
private abbrev T := encList S
private abbrev J := encList T
private abbrev B := encList F

private theorem side_poly (b : Bool) : ComputableInPolyTime (side · b) F encCNF := by
  cases b
  · exact fst encCNF encCNF
  · exact snd encCNF encCNF

theorem union_poly : ComputableInPolyTime union F encCNF :=
  listAppend' (fst encCNF encCNF) (snd encCNF encCNF)

private theorem unitRows_poly : ComputableInPolyTime unitRows F encCNF :=
  (filter (beq (length_list L) (const 1))).comp union_poly

private theorem one_poly (b : Bool) : ComputableInPolyTime (one · b) F encBool :=
  bool_not.comp (JointPivot.implies_poly.comp ((listAppend' (side_poly b) unitRows_poly).prod (side_poly (!b))))

private theorem localAvailable_poly (k : Nat) (unknown : Bool) :
    ComputableInPolyTime (fun p : Phases × Flag => localAvailable k unknown p.1 p.2)
      (encPair F S) encBool := by
  let p := fst F S
  let flags := snd F S
  have cap := unary_le' ((length_list encNat).comp Mixed.impure_poly) (const k)
  have check := (cap.ite (Mixed.hasHole_poly k) (const unknown)).comp p
  have both := TwoSAT.computableInPolyTime_solve.comp (union_poly.comp p)
  have chooser := flags.fst'.ite (flags.snd'.ite check ((one_poly true).comp p))
    (flags.snd'.ite ((one_poly false).comp p) both)
  apply chooser.of_enc_eq
  rintro ⟨q,l,r⟩
  cases l <;> cases r <;> simp [localAvailable,Function.comp_apply,union]

theorem table_poly (k : Nat) (unknown : Bool) : ComputableInPolyTime (table k unknown) F T :=
  filterWithInput (const flags) (localAvailable_poly k unknown)

private theorem add_poly : ComputableInPolyTime (fun p : Flag × Flag => add p.1 p.2)
    (encPair S S) S := by
  let a := fst S S
  let b := snd S S
  exact (bool_or' a.fst' b.fst').prod (bool_or' a.snd' b.snd')

private theorem offers_poly : ComputableInPolyTime (fun p : (Table × Table) × Flag => offers p.1.1 p.1.2 p.2)
    (encPair (encPair T T) S) encBool := by
  let pair := encPair T T
  let req := encPair pair S
  let row := encPair req S
  let ctx := fst row S
  let a := ctx.snd'
  let b := snd row S
  let target := ctx.fst'.snd'
  have test := beq (add_poly.comp (a.prod b)) target
  have inner : ComputableInPolyTime (fun p : ((Table × Table) × Flag) × Flag =>
      p.1.1.2.any (fun y => add p.2 y == p.1.2)) row encBool :=
    anyWithInput (fst req S).fst'.snd' test
  exact anyWithInput (fst pair S).fst' inner

theorem merge_poly : ComputableInPolyTime (fun p : Table × Table => merge p.1 p.2) (encPair T T) T :=
  filterWithInput (const flags) offers_poly

theorem fold_poly : ComputableInPolyTime fold J T := by
  have step := merge_poly.comp ((snd T T).prod (fst T T))
  have init : List.Sublist [zero] flags := by decide
  exact (foldl_spec (encA := T) (encL := J) (step := fun tail head => merge head tail)
    (listReverse T) (const [zero]) step (fun _ _ out => List.Sublist out flags) (fun _ => init)
    (fun _ _ t h _ _ => show List.Sublist (merge h t) flags from List.filter_sublist)
    (.const (T flags).length) (fun _ _ _ _ inv => length_encList_sublist S inv)).1

private theorem reaches_poly (k : Nat) (unknown : Bool) :
    ComputableInPolyTime (reaches k unknown) B encBool :=
  contains (fold_poly.comp (map (table_poly k unknown))) (const full)

theorem decidePrepared_poly (k : Nat) : ComputableInPolyTime (decidePrepared k) B (encOption encBool) :=
  (reaches_poly k false).ite (const (some false))
    ((reaches_poly k true).ite (const none) (const (some true)))

private theorem slices_poly : ComputableInPolyTime (fun p : Phases × List Nat => slice p.1 p.2)
    (encPair F V) F := by
  let p := fst F V
  let names := snd F V
  exact (TwoTerminal.localRows_poly.comp (p.fst'.prod names)).prod (TwoTerminal.localRows_poly.comp (p.snd'.prod names))

private theorem equalityRows_poly : ComputableInPolyTime (fun p : Nat × Nat => equalityRows p.1 p.2)
    (encPair encNat encNat) encCNF := by
  let a := fst encNat encNat
  let b := snd encNat encNat
  have first := cons' (a.prod (const false (encOut := encBool))) (cons' (b.prod (const true)) (const ([] : Clause Nat)))
  have last := cons' (b.prod (const false (encOut := encBool))) (cons' (a.prod (const true)) (const ([] : Clause Nat)))
  exact cons' first (cons' last (const []))

set_option maxHeartbeats 750000 in
private theorem rowLinks_poly : ComputableInPolyTime rowLinks R encCNF := by
  let first := (headD (encA := L) (encL := R) ((0,false) : Literal Nat)).fst'
  have x : ComputableInPolyTime (fun p : Nat × Literal Nat => p.1) (encPair encNat L) encNat := fst encNat L
  have y : ComputableInPolyTime (fun p : Nat × Literal Nat => p.2.1) (encPair encNat L) encNat :=
    (fst encNat encBool).comp (snd encNat L)
  have link : ComputableInPolyTime (fun p : Nat × Literal Nat => equalityRows p.1 p.2.1)
      (encPair encNat L) encCNF :=
    (equalityRows_poly.comp (x.prod y)).of_enc_eq (fun _ => rfl)
  have compiled := flatMapWith (encIn := R) (encP := encNat) (encA := L) (encB := R)
    link first (tail (encA := L))
  exact compiled.of_enc_eq (fun _ => rfl)

theorem links_poly : ComputableInPolyTime links encCNF encCNF :=
  flatMapWithInput (f := fun (_ : CNF Nat) (r : Clause Nat) => rowLinks r) id'
    (rowLinks_poly.comp (snd encCNF R))

private theorem linked_poly : ComputableInPolyTime
    (fun p : CNF Nat × (Nat × Nat) => linked p.1 p.2.1 p.2.2) (encPair encCNF (encPair encNat encNat)) encBool :=
  JointPivot.implies_poly.comp ((fst encCNF (encPair encNat encNat)).prod
    (equalityRows_poly.comp (snd encCNF (encPair encNat encNat))))

private abbrev TwoCNF := encPair encCNF encCNF

private theorem zone_poly : ComputableInPolyTime (fun q : (CNF Nat × CNF Nat) × Nat => zone q.1.1 q.1.2 q.2)
    (encPair TwoCNF encNat) V := by
  let enc := encPair TwoCNF encNat
  let q := fst enc encNat
  let v := snd enc encNat
  have vars := (CNF.computableInPolyTime_distinctVars encNat).comp (fst TwoCNF encNat).fst'
  exact filterWithInput (test := fun (q : (CNF Nat × CNF Nat) × Nat) v => linked q.1.2 q.2 v)
    vars (linked_poly.comp (q.fst'.snd'.prod (q.snd'.prod v)))

theorem zones_poly : ComputableInPolyTime zones encCNF (encList V) := by
  have list := (CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encCNF)
  have assembled := mapWithInput (f := fun (p : CNF Nat × CNF Nat) (v : Nat) => zone p.1 p.2 v) list zone_poly
  exact (AutarkyProfile.dedup_poly V).comp (assembled.comp (id'.prod links_poly))

theorem discover_poly : ComputableInPolyTime discover F B :=
  mapWithInput (f := slice) (zones_poly.comp union_poly) slices_poly

private theorem both_poly : ComputableInPolyTime both F encBool :=
  bool_and' (TwoSAT.computableInPolyTime_solve.comp (fst encCNF encCNF))
    (TwoSAT.computableInPolyTime_solve.comp (snd encCNF encCNF))

theorem recognize_poly (k : Nat) : ComputableInPolyTime (recognize k) F (encOption encBool) := by
  let small := computableInPolyTime_all_length_le 2
  have binary : ComputableInPolyTime Mixed.binary F encBool :=
    bool_and' (small.comp (fst encCNF encCNF)) (small.comp (snd encCNF encCNF))
  have partition := (map Implicate.pair_poly).comp discover_poly
  exact binary.ite (both_poly.ite ((decidePrepared_poly k).comp partition) (const (some true))) (const none)

theorem summarize_poly (k : Nat) : ComputableInPolyTime (summarize k) F (encOption encCNF) :=
  (beq (recognize_poly k) (const (some true))).ite
    ((optionSome encCNF).comp (Unate.emit_poly.comp Implicate.pair_poly)) (const none)

end CanonicalResidual.ProjectionWidth.Component

#print axioms CanonicalResidual.ProjectionWidth.Component.discover_poly
#print axioms CanonicalResidual.ProjectionWidth.Component.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.Component.summarize_poly
