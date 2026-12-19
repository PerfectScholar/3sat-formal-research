import ResidualChoiceFrontierMajorityValueSplitSignedCopyLayout
import ResidualChoiceFrontierMajorityValueSplitSignedSharingComplexity

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 800000

private abbrev G := encPair encBool (encPair encBool encBool)
private abbrev E := encPair encTriple G
private abbrev F := encList E
private abbrev L := encPair encTriple (encPair encTriple G)
private abbrev A := encList L
private abbrev N := encList encNat
private abbrev W := encList (encList (encOption encBool))
private abbrev T := encPair N W
private abbrev Net := encList T
private abbrev I := encPair E encUnary
private abbrev LinkIn := encPair encNat (encPair encNat encBool)

private theorem stamp_poly : ComputableInPolyTime stamp I L := by
  let payload := fst E encUnary
  let rowIndex := unary_to_binary.comp (snd E encUnary)
  let base := binary_mul' (const 3) rowIndex
  have pin (j : Nat) : ComputableInPolyTime (fun p : Tagged × Nat => slot p.2 j) I encNat :=
    binary_add' (binary_mul' (const 2) (binary_add' base (const j))) (const 1)
  exact payload.fst'.prod (((pin 0).prod ((pin 1).prod (pin 2))).prod payload.snd')

theorem separate_poly : ComputableInPolyTime separate F A :=
  (map stamp_poly).comp (zipIdx E)

private theorem table_poly : ComputableInPolyTime table L T := by
  let data := snd encTriple (encPair encTriple G)
  let pins := data.fst'
  have mask : ComputableInPolyTime rows G W := of_finite _
  have names := cons' pins.fst' (cons' pins.snd'.fst' (cons' pins.snd'.snd' (const ([] : List Nat))))
  exact names.prod (mask.comp data.snd')

private theorem link_poly : ComputableInPolyTime (fun p : Nat × Nat × Bool => link p.1 p.2.1 p.2.2)
    LinkIn T := by
  let u := fst encNat (encPair encNat encBool)
  let tail := snd encNat (encPair encNat encBool)
  have mask : ComputableInPolyTime (fun k => ([before,after,escape] : List Value).map
      (fun x => [x,switch k x])) encBool W := of_finite _
  exact (cons' u (cons' tail.fst' (const ([] : List Nat)))).prod (mask.comp tail.snd')

private theorem tableLinks_poly : ComputableInPolyTime (tableLinks origin) L Net := by
  let raw := fst encTriple (encPair encTriple G)
  let data := snd encTriple (encPair encTriple G)
  let pins := data.fst'
  let pref := data.snd'
  have makeOrigin : ComputableInPolyTime origin encNat encNat := binary_mul' (const 2) id'
  have first := link_poly.comp ((makeOrigin.comp raw.fst').prod (pins.fst'.prod pref.fst'))
  have mid := link_poly.comp ((makeOrigin.comp raw.snd'.fst').prod (pins.snd'.fst'.prod pref.snd'.fst'))
  have last := link_poly.comp ((makeOrigin.comp raw.snd'.snd').prod (pins.snd'.snd'.prod pref.snd'.snd'))
  exact cons' first (cons' mid (cons' last (const ([] : Network))))

private theorem addLinks_poly : ComputableInPolyTime (fun f : Layout => f.flatMap (tableLinks origin)) A Net :=
  flatMapWithInput (f := fun (_ : Layout) r => tableLinks origin r) id' (tableLinks_poly.comp (snd A L))

theorem compiled_poly : ComputableInPolyTime (fun f : Layout => compiled f origin) A Net :=
  listAppend' (map table_poly) addLinks_poly

theorem compileSeparate_poly : ComputableInPolyTime compileSeparate F Net := compiled_poly.comp separate_poly

theorem canExtend_coNPComplete : coNPComplete encForm {f | canExtend f} := by
  have same : {f | Faithful f} = {f | canExtend f} := Set.ext (fun f => (canExtend_iff f).symm)
  exact same ▸ faithful_coNPComplete

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies
