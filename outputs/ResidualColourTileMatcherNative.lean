import ResidualColourTileMatcher
import ResidualColourTileKeysNative
import ResidualColourTwoPortBoundedNative

namespace CanonicalResidual.ColourApexFold.TileMatcher

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection (Proposal rewrite exterior)

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev H := TileKeys.encNetwork
private abbrev E := TileKeys.encPorts
private abbrev Q := encPair H (encPair E V)
private abbrev Es := encList E
private abbrev K := TileKeys.encKey
private abbrev Ks := TileKeys.encKeys
private abbrev Item := encPair N Ks

set_option maxHeartbeats 1200000

theorem meeting_poly : ComputableInPolyTime meeting Q B := by
  let r := (snd H (encPair E V)).snd'
  let unique := beq (length_list_binary' ((AutarkyProfile.dedup_poly N).comp r)) (length_list_binary' r)
  exact bool_and' TwoPortProjection.closedCheck_poly unique

private theorem mask_poly : ComputableInPolyTime (fun p : Graph × List Nat => TileMask.mask p.1 p.2)
    (encPair H V) H := by
  let q := fst (encPair H V) E
  let e := snd (encPair H V) E
  let hits := bool_or' (contains q.snd' e.fst') (contains q.snd' e.snd')
  let links := filterWithInput (test := fun (p : Graph × List Nat) e => p.2.contains e.1 || p.2.contains e.2)
    (fst H V).snd' hits
  exact (fst H V).fst'.prod links

theorem patch_poly : ComputableInPolyTime (fun p : Proposal => TileMask.patch p.1 p.2.1 p.2.2) Q H := by
  let p := id' (encIn := Q)
  let e := p.snd'.fst'
  let r := p.snd'.snd'
  exact induce_poly.comp ((mask_poly.comp (p.fst'.prod r)).prod (cons' e.fst' (cons' e.snd' r)))

private theorem blueprint_poly : ComputableInPolyTime TileBlueprint.graph N H := by
  let source := const (encIn := N) (encOut := V) ((List.range 21).map (·+1))
  let q := fst N N
  let x := snd N N
  let retained := filterWithInput (test := fun (hole : Nat) (x : Nat) => x != hole) source
    (bool_not.comp (beq x q))
  exact induce_poly.comp ((const (encOut := H) LargeGirthPadding.fragment).prod
    (cons' (const (encOut := N) 0) (cons' (const (encOut := N) 22) retained)))

private theorem nameAt_poly : ComputableInPolyTime (fun p : TileKeys.Keys × TileKeys.Key => nameAt p.1 p.2)
    (encPair Ks K) N := by
  let tag := encPair N K
  let q := fst (encPair Ks K) tag
  let r := snd (encPair Ks K) tag
  let matchKey := findWithInput (test := fun (p : TileKeys.Keys × TileKeys.Key) r => r.2 == p.2)
    (fst Ks K) (beq r.snd' q.snd')
  let otherwise := (const (encOut := N) 0).prod (snd Ks K)
  exact (optionGetDWithInput matchKey otherwise).fst'

attribute [local irreducible] nameAt in
private theorem correspondence_poly : ComputableInPolyTime
    (fun p : TileKeys.Keys × TileKeys.Keys => correspondence p.1 p.2) (encPair Ks Ks) Es := by
  let row := encPair N K
  let p := fst (encPair Ks Ks) row
  let r := snd (encPair Ks Ks) row
  let matchName := nameAt_poly.comp (p.snd'.prod r.snd')
  exact mapWithInput (f := fun (p : TileKeys.Keys × TileKeys.Keys) r => (r.1,nameAt p.2 r.2))
    (fst Ks Ks) (r.fst'.prod matchName)

private theorem decode_poly : ComputableInPolyTime (fun p : List Edge × Nat => decode p.1 p.2)
    (encPair Es N) N := TileKeys.lookup_poly N 0

private abbrev Verify := Graph × Graph × Edge × List Edge
private abbrev Ver := encPair H (encPair H (encPair E Es))

attribute [local irreducible] decode in
private theorem images_poly : ComputableInPolyTime (fun p : Verify => p.1.1.map (decode p.2.2.2)) Ver V := by
  let p := fst Ver N
  let x := snd Ver N
  exact mapWithInput (f := fun (p : Verify) x => decode p.2.2.2 x)
    (fst H (encPair H (encPair E Es))).fst' (decode_poly.comp (p.snd'.snd'.snd'.prod x))

attribute [local irreducible] decode adjacent in
private theorem equalBy_poly : ComputableInPolyTime
    (fun p : (Verify × Nat) × Nat => equalBy p.1.1.1 p.1.1.2.1 p.1.1.2.2.2 p.1.2 p.2)
    (encPair (encPair Ver N) N) B := by
  let q := fst (encPair Ver N) N
  let a := q.snd'
  let b := snd (encPair Ver N) N
  let v := q.fst'
  let m := v.snd'.snd'.snd'
  let a' := decode_poly.comp (m.prod a)
  let b' := decode_poly.comp (m.prod b)
  exact beq (adjacent_poly.comp (v.fst'.prod (a.prod b)))
    (adjacent_poly.comp (v.snd'.fst'.prod (a'.prod b')))

attribute [local irreducible] decode equalBy in
private theorem comparison_poly : ComputableInPolyTime
    (fun p : Verify => p.1.1.all fun a => p.1.1.all (equalBy p.1 p.2.1 p.2.2.2 a)) Ver B := by
  let p := fst Ver N
  let reference := fst H (encPair H (encPair E Es))
  let inner := allWithInput (test := fun (p : Verify × Nat) b => equalBy p.1.1 p.1.2.1 p.1.2.2.2 p.2 b)
    p.fst'.fst' equalBy_poly
  exact allWithInput (test := fun (p : Verify) a => p.1.1.all (equalBy p.1 p.2.1 p.2.2.2 a))
    reference.fst' inner

attribute [local irreducible] decode equalBy in
private theorem verify_poly : ComputableInPolyTime
    (fun p : Verify => verify p.1 p.2.1 p.2.2.1 p.2.2.2) Ver B := by
  let p := fst Ver V
  let images := snd Ver V
  let host := p.snd'.fst'.fst'
  let m := p.snd'.snd'.snd'
  let e := p.snd'.snd'.fst'
  let first := decode_poly.comp (m.prod (const (encOut := N) 0))
  let last := decode_poly.comp (m.prod (const (encOut := N) 22))
  let pins := bool_and' (beq first e.fst') (beq last e.snd')
  let unique := beq (length_list_binary' ((AutarkyProfile.dedup_poly N).comp images)) (length_list_binary' images)
  let q := fst (encPair Ver V) N
  let x := snd (encPair Ver V) N
  let into := allWithInput (test := fun (p : Verify × List Nat) x => p.1.2.1.1.contains x)
    images (contains q.fst'.snd'.fst'.fst' x)
  let onto := allWithInput (test := fun (p : Verify × List Nat) x => p.2.contains x)
    host (contains q.snd' x)
  let edges := comparison_poly.comp p
  exact (bool_and' (bool_and' pins (bool_and' (bool_and' unique into) onto)) edges).comp
    ((id' (encIn := Ver)).prod images_poly)

private abbrev Search := Graph × Edge × TileKeys.Keys
private abbrev SearchEnc := encPair H (encPair E Ks)

attribute [local irreducible] verify correspondence TileBlueprint.graph in
private theorem compatible_poly : ComputableInPolyTime
    (fun p : Search × (Nat × TileKeys.Keys) => compatible p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair SearchEnc Item) B := by
  let p := fst SearchEnc Item
  let item := snd SearchEnc Item
  let template := blueprint_poly.comp item.fst'
  let m := correspondence_poly.comp (item.snd'.prod p.snd'.snd')
  exact verify_poly.comp (template.prod (p.fst'.prod (p.snd'.fst'.prod m)))

attribute [local irreducible] compatible TileKeys.keys in
theorem identify_poly : ComputableInPolyTime identify Q (encOption N) := by
  let pool := const (encIn := SearchEnc) (encOut := encList Item) TileBlueprint.catalogue
  let matching := findWithInput (test := fun (p : Search) item => compatible p.1 p.2.1 p.2.2 item) pool compatible_poly
  let result := optionMapWithInput (f := fun (_ : Search) item => item.1) matching (snd SearchEnc Item).fst'
  let cut := snd H (encPair E V)
  let ports := (snd H E)
  let data := (fst H E).prod (ports.prod TileKeys.keys_poly)
  exact meeting_poly.ite (result.comp (data.comp (patch_poly.prod cut.fst')))
    (const (encOut := encOption N) none)

def simplify (p : Proposal) (hole : Nat) : Graph :=
  let outer := exterior p.1 p.2.2
  PairQuotient.normalize (if hole != 0 then outer else PairQuotient.addEdge outer p.2.1)

theorem simplify_exact {p : Proposal} {hole : Nat} (hit : identify p = some hole) :
    Colourable (simplify p hole) 3 ↔ Colourable p.1 3 := by
  have sound := identify_rewrite_exact hit
  cases h : (hole != 0) <;> simpa only [h,rewrite,PairQuotient.Feasible,simplify,Bool.false_eq_true,
    ite_false,ite_true,Option.elim_some] using sound

private theorem exterior_poly : ComputableInPolyTime (fun p : Proposal => exterior p.1 p.2.2) Q H := by
  let q := fst Q N
  let x := snd Q N
  let g := fst H (encPair E V)
  let kept := filterWithInput (test := fun (p : Proposal) x => !p.2.2.contains x)
    g.fst' (bool_not.comp (contains q.snd'.snd' x))
  exact induce_poly.comp (g.prod kept)

theorem simplify_poly : ComputableInPolyTime (fun p : Proposal × Nat => simplify p.1 p.2) (encPair Q N) H := by
  let p := fst Q N
  let outer := exterior_poly.comp p
  let same := bool_not.comp (beq (snd Q N) (const (encOut := N) 0))
  let fresh := PairQuotient.add_edge_poly.comp (outer.prod p.snd'.fst')
  exact PairQuotient.normalize_poly.comp (same.ite outer fresh)

theorem correspondence_polytime :
    ComputableInPolyTime (fun p : TileKeys.Keys × TileKeys.Keys => correspondence p.1 p.2) (encPair Ks Ks) Es :=
  correspondence_poly

theorem verify_polytime : ComputableInPolyTime
    (fun p : Graph × Graph × Edge × List Edge => verify p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair H (encPair H (encPair E Es))) B :=
  verify_poly

end CanonicalResidual.ColourApexFold.TileMatcher
