import ResidualColourTilePartialMatch
import ResidualColourAnchoredRefinementNative
import ResidualColourTileMatcherNative

namespace CanonicalResidual.ColourApexFold.TilePartialMatch

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection (Proposal)

private abbrev N := encNat
private abbrev H := TileKeys.encNetwork
private abbrev E := TileKeys.encPorts
private abbrev R := AnchoredRefinement.encRanks
private abbrev V := encList N
private abbrev Q := encPair H (encPair E V)
private abbrev K := TileKeys.encKey
private abbrev Ks := TileKeys.encKeys
private abbrev A := encPair E (encPair H Ks)
private abbrev Context := Graph × Edge × TileKeys.Keys
private abbrev C := encPair H (encPair E Ks)

set_option maxHeartbeats 900000

private theorem pack_poly : ComputableInPolyTime pack N K :=
  ((id' (encIn := N)).prod
    ((const (encOut := N) 0).prod (const (encOut := N) 0))).prod (const (encOut := N) 0)

attribute [local irreducible] pack in
private theorem asKeys_poly : ComputableInPolyTime asKeys R Ks := by
  let row := snd R (encPair N N)
  exact mapWithInput (f := fun (_ : AnchoredRefinement.Ranks) r => (r.1,pack r.2))
    (id' (encIn := R)) (row.fst'.prod (pack_poly.comp row.snd'))

attribute [local irreducible] TileMatcher.verify TileMatcher.correspondence in
private theorem compatible_poly : ComputableInPolyTime
    (fun p : Context × Entry => compatible p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair C A) encBool := by
  let p := fst C A
  let item := snd C A
  let mapping := TileMatcher.correspondence_polytime.comp (item.snd'.snd'.prod p.snd'.snd')
  exact TileMatcher.verify_polytime.comp (item.snd'.fst'.prod (p.fst'.prod (p.snd'.fst'.prod mapping)))

attribute [local irreducible] compatible AnchoredRefinement.refine asKeys in
theorem identify_poly : ComputableInPolyTime identify Q (encOption E) := by
  let pool := const (encIn := C) (encOut := encList A) catalogue
  let found := findWithInput (test := fun (p : Context) item => compatible p.1 p.2.1 p.2.2 item) pool compatible_poly
  let named := optionMapWithInput (f := fun (_ : Context) item => item.1) found (snd C A).fst'
  let ports := (snd H (encPair E V)).fst'
  let keys := asKeys_poly.comp (AnchoredRefinement.refine_fixed_poly TilePartialBlueprint.rounds)
  let host := (fst H E).prod ((snd H E).prod keys)
  exact TileMatcher.meeting_poly.ite (named.comp (host.comp (TileMatcher.patch_poly.prod ports)))
    (const (encOut := encOption E) none)

private theorem simplified_poly : ComputableInPolyTime simplified Q H := by
  have calculated := TileMatcher.simplify_poly.comp ((id' (encIn := Q)).prod (const (encOut := N) 1))
  exact calculated

attribute [local irreducible] simplified identify in
theorem project_poly : ComputableInPolyTime project Q (encOption H) :=
  optionMapWithInput (f := fun (p : Proposal) (_ : Edge) => simplified p) identify_poly
    (simplified_poly.comp (fst Q E))

end CanonicalResidual.ColourApexFold.TilePartialMatch
