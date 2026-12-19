import ResidualColourOrientationFeedback

namespace CanonicalResidual.ColourApexFold.OrientationFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev Bs := encList B
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair Ns Es
private abbrev P := encPair E N
private abbrev O := encPair P B
private abbrev Os := encList O
private abbrev T := encPair N E
private abbrev Ts := encList T
private abbrev C := encCNF
private abbrev A := XORSAT.encoding
private abbrev M := encPair A C
private abbrev R := encPair B Bs
private abbrev Q := encOption B
private abbrev S := encOption H

set_option maxHeartbeats 1350000

private theorem label_poly : ComputableInPolyTime (fun p : Nat × Edge => SquareParity.label p.1 p.2.1 p.2.2)
    (encPair N E) N := by
  let n := fst N E
  let u := (snd N E).fst'
  let v := (snd N E).snd'
  exact ApexLift.label_poly.comp (n.prod ((binary_min' u v).prod (binary_max' u v)))

theorem pathRow_poly : ComputableInPolyTime (fun p : Nat × Offer => pathRow p.1 p.2.1 p.2.2)
    (encPair N O) (encAffineEquation N) := by
  let n := fst N O
  let p := snd N O
  let u := p.fst'.fst'.fst'
  let v := p.fst'.fst'.snd'
  let w := p.fst'.snd'
  let left := label_poly.comp (n.prod (u.prod w))
  let right := label_poly.comp (n.prod (w.prod v))
  let correction := bool_xor.comp ((binary_lt' w u).prod (binary_lt' v w))
  exact encAffineEquation_mk_polyTime N (cons' left (cons' right (const ([] : List Nat))))
    (bool_xor.comp (p.snd'.prod correction))

private theorem ahead_poly : ComputableInPolyTime (fun p : Graph × Nat × Nat => SquareParity.ahead p.1 p.2.1 p.2.2)
    (encPair H E) Ns := by
  let g := fst H E
  let src := (snd H E).fst'
  let ctx := fst (encPair H E) N
  let x := snd (encPair H E) N
  exact filterWithInput (test := fun (p : Graph × Nat × Nat) v => p.2.2 < v)
    (shadows_poly.comp (g.prod src)) (binary_lt' ctx.snd'.snd' x)

private theorem triangle_end_poly : ComputableInPolyTime (fun p : Graph × Edge =>
    ((SquareParity.ahead p.1 p.2.2 p.2.2).filter (adjacent p.1 p.2.1)).map
      fun c => (p.2.1,p.2.2,c)) (encPair H E) Ts := by
  let g := fst H E
  let b := (snd H E).snd'
  let ctx := fst (encPair H E) N
  let c := snd (encPair H E) N
  let tail := ahead_poly.comp (g.prod (b.prod b))
  let linked := adjacent_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod c))
  exact mapWithInput (f := fun (p : Graph × Edge) v => (p.2.1,p.2.2,v))
    (filterWithInput (test := fun (p : Graph × Edge) v => adjacent p.1 p.2.1 v) tail linked)
    (ctx.snd'.fst'.prod (ctx.snd'.snd'.prod c))

private theorem triangles_at_poly : ComputableInPolyTime (fun p : Graph × Nat =>
    (SquareParity.ahead p.1 p.2 p.2).flatMap fun b =>
      ((SquareParity.ahead p.1 b b).filter (adjacent p.1 p.2)).map fun c => (p.2,b,c))
    (encPair H N) Ts := by
  let g := fst H N
  let a := snd H N
  let ctx := fst (encPair H N) N
  let b := snd (encPair H N) N
  exact flatMapWithInput (ahead_poly.comp (g.prod (a.prod a)))
    (triangle_end_poly.comp (ctx.fst'.prod (ctx.snd'.prod b)))

theorem triangles_poly : ComputableInPolyTime triangles H Ts :=
  flatMapWithInput (fst Ns Es) triangles_at_poly

private theorem triangleRows_poly : ComputableInPolyTime (fun p : Nat × Triangle => triangleRows p.1 p.2)
    (encPair N T) A := by
  let n := fst N T
  let p := snd N T
  let a := p.fst'
  let b := p.snd'.fst'
  let c := p.snd'.snd'
  let f := const (encIn := encPair N T) (encOut := B) false
  let first := pathRow_poly.comp (n.prod (((a.prod c).prod b).prod f))
  let last := pathRow_poly.comp (n.prod (((a.prod b).prod c).prod f))
  exact cons' first (cons' last (const ([] : XORSAT.System)))

attribute [local irreducible] triangleRows triangles pathRow ApexLift.bound in
theorem board_poly : ComputableInPolyTime board H A := by
  let prep := ApexLift.bound_poly.prod triangles_poly
  let ctx := fst (encPair N Ts) T
  let t := snd (encPair N Ts) T
  have applyRow : ComputableInPolyTime (fun p : (Nat × List Triangle) × Triangle => triangleRows p.1.1 p.2)
      (encPair (encPair N Ts) T) A := triangleRows_poly.comp (ctx.fst'.prod t)
  have rows := flatMapWithInput (f := fun p t => triangleRows p.1 t) (snd N Ts) applyRow
  exact listAppend' SquareParity.system_poly (rows.comp prep)

private theorem middle_poly : ComputableInPolyTime (fun p : Graph × Edge => middle p.1 p.2)
    (encPair H E) (encOption N) := by
  let g := fst H E
  let e := snd H E
  let outer := fst (encPair H E) N
  let x := snd (encPair H E) N
  exact findWithInput (test := fun (p : Graph × Edge) v => adjacent p.1 p.2.2 v)
    (shadows_poly.comp (g.prod e.fst')) (adjacent_poly.comp (outer.fst'.prod (outer.snd'.snd'.prod x)))

private theorem pathChoice_poly : ComputableInPolyTime
    (fun p : Graph × Edge => ((middle p.1 p.2).map (p.2,·)).toList)
    (encPair H E) (encList P) := by
  let p := fst (encPair H E) N
  let v := snd (encPair H E) N
  let nil := const (encIn := encPair H E) (encOut := encList P) ([] : List Path)
  have choice := optionElimWithInput (body := fun (p : Graph × Edge) w => [(p.2,w)])
    middle_poly nil (cons' (p.snd'.prod v) (const ([] : List Path)))
  exact choice.of_enc_eq (fun p => by cases middle p.1 p.2 <;> rfl)

theorem paths_poly : ComputableInPolyTime paths H (encList P) := by
  change ComputableInPolyTime (fun g : Graph => (PairQuotient.candidates g).filterMap fun e => (middle g e).map (e,·))
    H (encList P)
  simp only [List.filterMap_eq_flatMap_toList]
  exact flatMapWithInput PairQuotient.candidates_poly pathChoice_poly

theorem offers_poly : ComputableInPolyTime offers H Os := by
  let p := snd H P
  have pair := cons' (p.prod (const (encOut := B) true))
    (cons' (p.prod (const (encOut := B) false)) (const ([] : List Offer)))
  exact flatMapWithInput (f := fun (_ : Graph) p => [(p,true),(p,false)]) paths_poly pair

attribute [local irreducible] pathRow offers ApexLift.bound in
theorem batch_poly : ComputableInPolyTime batch H (encPair A A) := by
  let prep := ApexLift.bound_poly.prod offers_poly
  let ctx := fst (encPair N Os) O
  let o := snd (encPair N Os) O
  have applyRow : ComputableInPolyTime (fun p : (Nat × List Offer) × Offer => pathRow p.1.1 p.2.1 p.2.2)
      (encPair (encPair N Os) O) (encAffineEquation N) := pathRow_poly.comp (ctx.fst'.prod o)
  have rows := mapWithInput (f := fun p o => pathRow p.1 o.1 o.2) (snd N Os) applyRow
  exact board_poly.prod (rows.comp prep)

theorem survey_poly : ComputableInPolyTime survey H R :=
  AffineSharedElimination.run_poly.comp batch_poly

private theorem select_poly : ComputableInPolyTime (fun p : Graph × List Bool => select p.1 p.2)
    (encPair H Bs) (encOption O) := by
  let hit := encPair O B
  let pack := (ComputableInPolyTime.zip O B).comp ((offers_poly.comp (fst H Bs)).prod (snd H Bs))
  have sent := findWithInput (test := fun (_ : Graph × List Bool) p => p.2) pack (snd (encPair H Bs) hit).snd'
  exact optionMapWithInput (f := fun (_ : Graph × List Bool) p => p.1) sent (snd (encPair H Bs) hit).fst'

private theorem replace_poly : ComputableInPolyTime (fun p : Graph × Offer => replace p.1 p.2) (encPair H O) H := by
  let g := fst H O
  let o := snd H O
  let payload := g.prod o.fst'.fst'
  let sides := o.snd'.ite (PairQuotient.identify_poly.comp payload) (PairQuotient.add_edge_poly.comp payload)
  exact (PairQuotient.normalize_poly.comp sides).of_enc_eq (fun p => by
    cases h : p.2.2 <;> simp [replace,h])

private theorem looped_poly : ComputableInPolyTime DiamondReduction.looped H B := by
  let g := fst H N
  let x := snd H N
  exact anyWithInput (test := fun (g : Graph) x => adjacent g x x) (fst Ns Es)
    (adjacent_poly.comp (g.prod (x.prod x)))

theorem step_poly : ComputableInPolyTime step H S := by
  let h := fst H R
  let result := snd H R
  let killed := bool_or' (looped_poly.comp h) (bool_not.comp result.fst')
  let release := select_poly.comp (h.prod result.snd')
  let box := encPair H R
  let fetched := optionMapWithInput (f := fun (p : Graph × Bool × List Bool) o => replace p.1 o)
    release (replace_poly.comp ((fst box O).fst'.prod (snd box O)))
  let move := (optionSome H).comp (optionGetDWithInput fetched h)
  exact ((killed.ite (const (encOut := S) none) move).comp (id'.prod survey_poly)).of_enc_eq (fun _ => rfl)

private theorem advance_poly : ComputableInPolyTime advance S S := by
  have res := optionMapWithInput (f := fun (_ : Option Graph) g => step g) (id' (encIn := S))
    (step_poly.comp (snd S H))
  exact (optionGetDWithInput res (const (encOut := S) none)).of_enc_eq
    (fun p => by cases p <;> rfl)

private theorem within_size {original : Graph} {s : Option Graph} (inside : PairQuotient.Within original s) :
    (S s).length ≤ (S (some (original.1,PairQuotient.pool original.1))).length := by
  cases s with
  | none => simp [encOption_none,encOption_some]
  | some g =>
    obtain ⟨names,edges⟩ := inside g rfl
    have a := length_encList_sublist N names
    have b := length_encList_sublist E edges
    change (Ns g.1).length ≤ (Ns original.1).length at a
    change (Es g.2).length ≤ (Es (PairQuotient.pool original.1)).length at b
    simp only [encOption_some,List.length_cons,length_encPair]
    omega

theorem run_poly : ComputableInPolyTime run H S := by
  let init := (optionSome H).comp PairQuotient.normalize_poly
  let cap := (optionSome H).comp ((fst Ns Es).prod (PairQuotient.pool_poly.comp (fst Ns Es)))
  have tick : ComputableInPolyTime (fun p : Graph × Option Graph => advance p.2) (encPair H S) S :=
    advance_poly.comp (snd H S)
  exact (iterateWith_spec (step := fun _ st => advance st) (id' (encIn := H)) PairQuotient.fuel_poly init tick
    (fun g _ s => PairQuotient.Within g s) PairQuotient.initial_within (fun _ _ _ _ h => advance_within h)
    (size := fun g => (S (some (g.1,PairQuotient.pool g.1))).length) cap.polyBounded_length
    (fun _ _ _ _ h => within_size h)).1

theorem rejects_poly : ComputableInPolyTime rejects H B :=
  bool_not.comp (optionIsSome run_poly)

theorem direct_poly : ComputableInPolyTime direct M Q := by
  have check := rejects_poly.comp (snd M H)
  have answer := check.ite (const (encOut := Q) (some false)) (const none)
  have wrap := optionMapWithInput (f := fun (_ : Mixed) g => if rejects g then some false else none)
    read_graph_poly answer
  exact (optionGetDWithInput wrap (const (encOut := Q) none)).of_enc_eq
    (fun s => by cases h : readGraph s <;> simp [direct,h])

theorem compile_poly : ComputableInPolyTime compile C H := by
  have compact : ComputableInPolyTime compactStandard encGraph H :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.prod SquareParityPadding.fromStandard_poly.snd'
  exact compact.comp SAT.computableInPolyTime_toThreeColoring

theorem translated_poly : ComputableInPolyTime translated C Q :=
  (rejects_poly.comp compile_poly).ite (const (encOut := Q) (some false)) (const none)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C Q :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (direct_poly.comp Raw.decode_poly)
    (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly translated_poly
      (DiamondReduction.solve_cnf_poly rank cap held width))

end CanonicalResidual.ColourApexFold.OrientationFeedback
