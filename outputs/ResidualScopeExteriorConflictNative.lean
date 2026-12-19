import ResidualScopeExteriorConflictDecision
import ResidualScopeExteriorPolarityNative
import ResidualUniqueAutarky

/-! Find possible contradictions and check each distinct subformula within the supplied cap. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev Q := encPair C K
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev QR := encPair Q R

private theorem inner_poly : ComputableInPolyTime (fun p : Query × Clause Nat => inner p.1.2 p.2) QR R := by
  let ctx := (fst QR L).fst'.snd'
  let name := (snd QR L).fst'
  exact filterWithInput (snd Q R) (contains ctx name)

theorem potential_poly : ComputableInPolyTime potential Q C :=
  mapWithInput (f := fun (q : Query) r => inner q.2 r) (fst C K) inner_poly

private theorem paired_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => paired p.1 p.2)
    (encPair R N) B := by
  let r := fst R N
  let n := snd R N
  let has := fun sign : Bool => PureSweep.contains_poly.comp (r.prod (n.prod (const (encOut := B) sign)))
  exact bool_and' (has false) (has true)

private theorem rowEmpty_poly : ComputableInPolyTime (fun r : Clause Nat => r.isEmpty) R B :=
  (decide_eq' (id' (encIn := R)) (const [])).of_enc_eq (fun r => by cases r <;> rfl)

private theorem emptyInner_poly : ComputableInPolyTime (fun p : Query × Clause Nat => (inner p.1.2 p.2).isEmpty) QR B :=
  rowEmpty_poly.comp inner_poly

private abbrev T := encPair Q R
private abbrev TRow := encPair T R

theorem region_poly : ComputableInPolyTime (fun p : Query × Clause Nat => region p.1 p.2) T C := by
  let inside := inner_poly.comp ((fst T R).fst'.prod (snd T R))
  let query := (fst TRow L).fst'.snd'
  let literal := (snd TRow L).fst'
  have compatible : ComputableInPolyTime
      (fun p : ((Query × Clause Nat) × Clause Nat) × Literal Nat => paired p.1.1.2 p.2.1)
      (encPair TRow L) B := paired_poly.comp (query.prod literal)
  have checkAll : ComputableInPolyTime
      (fun p : (Query × Clause Nat) × Clause Nat => (inner p.1.1.2 p.2).all
        (fun l => paired p.1.2 l.1)) TRow B :=
    allWithInput (test := fun (p : (Query × Clause Nat) × Clause Nat) (l : Literal Nat) => paired p.1.2 l.1)
      inside compatible
  have survives := bool_and' (bool_not.comp (rowEmpty_poly.comp inside)) checkAll
  exact filterWithInput (test := fun (p : Query × Clause Nat) (row : Clause Nat) =>
    !(inner p.1.2 row).isEmpty && (inner p.1.2 row).all (fun l => paired p.2 l.1))
    (fst Q R).fst' survives

private abbrev GraphQuery := Query × CNF Nat
private abbrev Mini := encPair Q C
private abbrev Seed := encPair Mini N
private abbrev Reached := encPair (encPair Q N) R

theorem blockAt_poly : ComputableInPolyTime (fun p : GraphQuery × Nat => blockAt p.1.1 p.1.2 p.2)
    Seed (encOption C) := by
  let v := snd Mini N
  let start := v.prod (const (encOut := B) true)
  let paths := TwoSAT.computableInPolyTime_reach (fst Mini N).snd' start
  let opposite := v.prod (const (encOut := B) false)
  let reverse := TwoSAT.computableInPolyTime_reach (fst Mini N).snd' opposite
  let reverseOK := PureSweep.contains_poly.comp (reverse.prod start)
  let stored := (((fst Mini N).fst'.prod v).prod paths).prod reverseOK
  let info := (fst Reached B).fst'
  let reach := (fst Reached B).snd'
  let bad := PureSweep.contains_poly.comp (reach.prod (info.snd'.prod (const (encOut := B) false)))
  let piece := region_poly.comp (info.fst'.prod reach)
  have checked : ComputableInPolyTime
      (fun p : ((Query × Nat) × Clause Nat) × Bool =>
        if p.1.2.contains (p.1.1.2,false) && p.2 then some (region p.1.1.1 p.1.2) else none)
      (encPair Reached B) (encOption C) := (bool_and' bad (snd Reached B)).ite
        ((optionSome C).comp piece) (const none)
  exact (checked.comp stored).of_enc_eq (fun _ => rfl)

private theorem emptyRows_poly : ComputableInPolyTime emptyRows Q Cs := by
  have empty := filterWithInput (test := fun (q : Query) (r : Clause Nat) => (inner q.2 r).isEmpty)
    (fst C K) emptyInner_poly
  have single : ComputableInPolyTime (fun r : Clause Nat => [r]) R C := cons' id' (const [])
  exact (map single).comp empty

private theorem optionRows_poly : ComputableInPolyTime (Option.toList (α := CNF Nat)) (encOption C) Cs := by
  have one : ComputableInPolyTime (fun p : Option (CNF Nat) × CNF Nat => [p.2])
      (encPair (encOption C) C) Cs := cons' (snd (encOption C) C) (const [])
  have machine := optionElimWithInput (body := fun (_ : Option (CNF Nat)) (g : CNF Nat) => [g])
    (id' (encIn := encOption C)) (const []) one
  exact machine.of_enc_eq (fun p => by cases p <;> rfl)

private theorem flatMap_options {α β : Type} (f : α → Option β) (xs : List α) :
    xs.flatMap (fun x => (f x).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h : f a <;> simp [h,ih]

set_option maxHeartbeats 650000 in
theorem parts_poly : ComputableInPolyTime parts Q Cs := by
  have seeds := (CNF.computableInPolyTime_distinctVars N).comp (snd Q C)
  have piece := optionRows_poly.comp blockAt_poly
  have getParts := flatMapWithInput (f := fun (p : GraphQuery) v => (blockAt p.1 p.2 v).toList) seeds piece
  have conditional := getParts.comp ((id' (encIn := Q)).prod potential_poly)
  have machine := (AutarkyProfile.dedup_poly C).comp (listAppend' emptyRows_poly conditional)
  exact machine.of_enc_eq (fun q => by simp only [parts,Function.comp_apply,flatMap_options])

private theorem merge_poly : ComputableInPolyTime merge Os O := by
  let bad := contains (id' (encIn := Os)) (const (encOut := O) (some false))
  let missing := contains (id' (encIn := Os)) (const (encOut := O) none)
  exact bad.ite (const (some false)) (missing.ite (const none) (const (some true)))

private abbrev UQ := encPair U Q

attribute [local irreducible] parts Polarity.check results merge

set_option maxHeartbeats 650000 in
theorem results_poly : ComputableInPolyTime (fun p : Nat × Query => results p.1 p.2) UQ Os := by
  let candidates := parts_poly.comp (snd U Q)
  let selected := fst UQ C
  let scope := selected.snd'.snd'
  have info : ComputableInPolyTime (fun p : (Nat × Query) × CNF Nat => (p.1.1,(p.2,p.1.2.2)))
      (encPair UQ C) UQ := selected.fst'.prod ((snd UQ C).prod scope)
  have test : ComputableInPolyTime (fun p : (Nat × Query) × CNF Nat => Polarity.check p.1.1 (p.2,p.1.2.2))
      (encPair UQ C) O := Polarity.check_poly.comp info
  have machine := mapWithInput (f := fun (p : Nat × Query) (g : CNF Nat) => Polarity.check p.1 (g,p.2.2)) candidates test
  exact machine.of_enc_eq (fun p => by simp only [results,Function.comp_apply])

theorem check_poly : ComputableInPolyTime (fun p : Nat × Query => check p.1 p.2) UQ O :=
  (Polarity.binaryInside_poly.comp (snd U Q)).ite (merge_poly.comp results_poly) (const none)

theorem check_fixed_poly (k : Nat) : ComputableInPolyTime (check (2^k)) Q O :=
  check_poly.comp ((const (encOut := U) (2^k)).prod id')

end CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents
