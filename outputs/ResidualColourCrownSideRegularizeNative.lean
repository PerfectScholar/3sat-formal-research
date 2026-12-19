import ResidualColourCrownSideRegularize

namespace CanonicalResidual.ColourApexFold.CrownSideRegularize

open Turing.MultiTapeTM ComputableInPolyTime
open TerminalPadding.PairBank.Choice

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev S := encPair N (encPair N (encPair N (encPair B N)))
private abbrev SS := encList S
private abbrev Q := encPair G V
private abbrev J := encPair G (encPair S S)
private abbrev P := encPair G N

set_option maxHeartbeats 1300000

private theorem name_poly : ComputableInPolyTime name S N := by
  let s := id' (encIn := S)
  let colour := (s.snd'.snd'.snd'.fst').ite (const (encOut := N) 1) (const (encOut := N) 0)
  let last := binary_pair' colour s.snd'.snd'.snd'.snd'
  exact binary_pair' s.fst' (binary_pair' s.snd'.fst' (binary_pair' s.snd'.snd'.fst' last))

private theorem source_poly : ComputableInPolyTime (fun p : Graph × (Site × Site) => sourceEdge p.1 p.2.1 p.2.2) J B := by
  let p := fst G (encPair S S)
  let a := (snd G (encPair S S)).fst'
  let b := (snd G (encPair S S)).snd'
  let old := bool_and' (binary_lt' a.fst' (const 2)) (binary_lt' b.fst' (const 2))
  let layer := bool_or' (bool_or' (beq a.fst' (const 1)) (beq b.fst' (const 1)))
    (beq a.snd'.snd'.snd'.fst' b.snd'.snd'.snd'.fst')
  let hit := adjacent_poly.comp (p.prod (a.snd'.fst'.prod b.snd'.fst'))
  exact bool_and' (bool_and' old layer) hit

private theorem chamber_port_poly : ComputableInPolyTime (fun p : Site × Site => chamberPort p.1 p.2) (encPair S S) B := by
  let a := fst S S
  let b := snd S S
  let ends := bool_and' (beq a.fst' (const 0)) (beq b.fst' (const 2))
  let same := beq a.snd'.fst' b.snd'.fst'
  let face := beq a.snd'.snd'.snd'.fst' b.snd'.snd'.snd'.fst'
  let port := beq b.snd'.snd'.snd'.snd' (const 0)
  exact bool_and' (bool_and' (bool_and' ends same) face) port

private theorem chamber_edge_poly : ComputableInPolyTime (fun p : Site × Site => chamberEdge p.1 p.2) (encPair S S) B := by
  let a := fst S S
  let b := snd S S
  let ends := bool_and' (beq a.fst' (const 2)) (beq b.fst' (const 2))
  let same := beq a.snd'.fst' b.snd'.fst'
  let chamber := beq a.snd'.snd'.fst' b.snd'.snd'.fst'
  let face := bne a.snd'.snd'.snd'.fst' b.snd'.snd'.snd'.fst'
  let okay := bool_or' (bne a.snd'.snd'.snd'.snd' (const 0)) (bne b.snd'.snd'.snd'.snd' (const 0))
  exact bool_and' (bool_and' (bool_and' (bool_and' ends same) chamber) face) okay

private theorem ballast_port_poly : ComputableInPolyTime (fun p : Site × Site => ballastPort p.1 p.2) (encPair S S) B := by
  let a := fst S S
  let b := snd S S
  let ends := bool_and' (beq a.fst' (const 1)) (beq b.fst' (const 3))
  let same := beq a.snd'.fst' b.snd'.fst'
  exact bool_and' (bool_and' ends same) (bool_not.comp b.snd'.snd'.snd'.fst')

private theorem ballast_edge_poly : ComputableInPolyTime (fun p : Site × Site => ballastEdge p.1 p.2) (encPair S S) B := by
  let a := fst S S
  let b := snd S S
  let ends := bool_and' (beq a.fst' (const 3)) (beq b.fst' (const 3))
  let same := beq a.snd'.fst' b.snd'.fst'
  exact bool_and' (bool_and' ends same) (bne a.snd'.snd'.snd'.fst' b.snd'.snd'.snd'.fst')

theorem joined_poly : ComputableInPolyTime (fun p : Graph × (Site × Site) => joined p.1 p.2.1 p.2.2) J B := by
  let ends := snd G (encPair S S)
  let flip := ends.snd'.prod ends.fst'
  let a := bool_or' source_poly (chamber_port_poly.comp ends)
  let b := bool_or' a (chamber_port_poly.comp flip)
  let c := bool_or' b (chamber_edge_poly.comp ends)
  let d := bool_or' c (ballast_port_poly.comp ends)
  let e := bool_or' d (ballast_port_poly.comp flip)
  exact bool_or' e (ballast_edge_poly.comp ends)

private theorem target_poly : ComputableInPolyTime target G U :=
  unary_add' ((length_list N).comp (fst V Es)) (const 2)

private theorem deficit_poly : ComputableInPolyTime (fun p : Graph × Nat => deficit p.1 p.2) P U :=
  unary_sub' (target_poly.comp (fst G N)) ((length_list N).comp CrownRecovery.neighbours_poly)

private theorem bands_poly {A : Type} {encA : A ↪ List Bool} {size : A → Nat} {f : A → Bool → Nat → Site}
    (sizePoly : ComputableInPolyTime size encA U)
    (left : ComputableInPolyTime (fun p : A × Nat => f p.1 false p.2) (encPair encA U) S)
    (right : ComputableInPolyTime (fun p : A × Nat => f p.1 true p.2) (encPair encA U) S) :
    ComputableInPolyTime (fun a => bands (size a) (f a)) encA SS := by
  exact flatMapWithInput (f := fun a j => [f a false j,f a true j]) (unary_range' sizePoly)
    (cons' left (cons' right (const [])))

private theorem root_poly (b : Bool) : ComputableInPolyTime (fun v : Nat => root v b) N S :=
  (const 0).prod (id'.prod ((const 0).prod ((const b).prod (const 0))))

private theorem outer_poly : ComputableInPolyTime outer N S :=
  (const 1).prod (id'.prod ((const 0).prod ((const false).prod (const 0))))

private theorem chamber_row_poly : ComputableInPolyTime
    (fun p : (Graph × Nat) × Nat => bands (target p.1.1) (chamber p.1.2 p.2)) (encPair P U) SS := by
  let T := encPair P U
  let p := fst T U
  let j := unary_to_binary.comp (snd T U)
  let v := p.fst'.snd'
  let k := unary_to_binary.comp p.snd'
  have atSide (b : Bool) : ComputableInPolyTime (fun q : ((Graph × Nat) × Nat) × Nat =>
      chamber q.1.1.2 q.1.2 b q.2) (encPair T U) S :=
    (const 2).prod (v.prod (k.prod ((const b).prod j)))
  exact bands_poly (target_poly.comp (fst P U).fst') (atSide false) (atSide true)

private theorem internal_row_poly : ComputableInPolyTime
    (fun p : Graph × Nat => root p.2 false :: root p.2 true ::
      (List.range (deficit p.1 p.2)).flatMap (fun k => bands (target p.1) (chamber p.2 k))) P SS := by
  let chambers := flatMapWithInput (f := fun (p : Graph × Nat) k => bands (target p.1) (chamber p.2 k))
    (unary_range' deficit_poly) chamber_row_poly
  exact cons' ((root_poly false).comp (snd G N)) (cons' ((root_poly true).comp (snd G N)) chambers)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem internal_sites_poly : ComputableInPolyTime (fun p : Graph × List Nat => internalSites p.1 p.2) Q SS := by
  have rows : ComputableInPolyTime (fun p : Graph × List Nat => p.2.dedup) Q V :=
    (AutarkyProfile.dedup_poly N).comp (snd G V)
  have row : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat => root p.2 false :: root p.2 true ::
      (List.range (deficit p.1.1 p.2)).flatMap fun k => bands (target p.1.1) (chamber p.2 k)) (encPair Q N) SS :=
    internal_row_poly.comp ((fst Q N).fst'.prod (snd Q N))
  exact flatMapWithInput (f := fun (p : Graph × List Nat) v => root v false :: root v true ::
    (List.range (deficit p.1 v)).flatMap (fun k => bands (target p.1) (chamber v k))) rows row

private theorem external_row_poly : ComputableInPolyTime (fun p : Graph × Nat => outer p.2 ::
    bands (target p.1+1) (ballast p.2)) P SS := by
  let v := (fst P U).snd'
  let j := unary_to_binary.comp (snd P U)
  have atSide (b : Bool) : ComputableInPolyTime (fun q : (Graph × Nat) × Nat => ballast q.1.2 b q.2) (encPair P U) S :=
    (const 3).prod (v.prod ((const 0).prod ((const b).prod j)))
  let width := unary_add' (target_poly.comp (fst G N)) (const 1)
  exact cons' (outer_poly.comp (snd G N)) (bands_poly width (atSide false) (atSide true))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem external_sites_poly : ComputableInPolyTime (fun p : Graph × List Nat => externalSites p.1 p.2) Q SS := by
  have kept : ComputableInPolyTime (fun p : Graph × List Nat => p.1.1.dedup.filter fun v => !p.2.contains v) Q V :=
    filterWithInput (test := fun (p : Graph × List Nat) v => !p.2.contains v)
    ((AutarkyProfile.dedup_poly N).comp (fst G V).fst')
    (bool_not.comp (contains (fst Q N).snd' (snd Q N)))
  have row : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat => outer p.2 :: bands (target p.1.1+1) (ballast p.2))
      (encPair Q N) SS := external_row_poly.comp ((fst Q N).fst'.prod (snd Q N))
  exact flatMapWithInput (f := fun (p : Graph × List Nat) v => outer v :: bands (target p.1+1) (ballast v))
    kept row

theorem region_poly : ComputableInPolyTime (fun p : Graph × List Nat => region p.1 p.2) Q V :=
  (map name_poly).comp internal_sites_poly

private theorem edges_poly : ComputableInPolyTime (fun p : Graph × List Site => edges p.1 p.2) (encPair G SS) Es := by
  let T := encPair G SS
  let F := encPair T S
  let a := snd T S
  let row := fst T S
  let kept := filterWithInput (test := fun (p : (Graph × List Site) × Site) b => joined p.1.1 p.2 b)
    row.snd' (joined_poly.comp (((fst F S).fst'.fst').prod ((fst F S).snd'.prod (snd F S))))
  let out := mapWithInput (f := fun (p : (Graph × List Site) × Site) b => (name p.2,name b))
    kept ((name_poly.comp (fst F S).snd').prod (name_poly.comp (snd F S)))
  exact flatMapWithInput (f := fun (p : Graph × List Site) a => (p.2.filter (joined p.1 a)).map fun b => (name a,name b))
    (snd G SS) out

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem build_poly : ComputableInPolyTime (fun p : Graph × List Nat => build p.1 p.2) Q G := by
  have names : ComputableInPolyTime (fun p : Graph × List Nat => sites p.1 p.2) Q SS :=
    listAppend' internal_sites_poly external_sites_poly
  exact ((map name_poly).comp names).prod (edges_poly.comp ((fst G V).prod names))

end CanonicalResidual.ColourApexFold.CrownSideRegularize
