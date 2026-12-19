import ResidualFanoOverlapScopedBinary

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev K := encList N
private abbrev F := encPair C PS
private abbrev J := encPair C P
private abbrev H := encPair (encPair C encBlock) K
private abbrev U := encPair C SS

theorem scope_poly : ComputableInPolyTime scope P K :=
  cons' (snd S N) (Projection.inside_poly.comp (fst S N))

theorem branch_poly : ComputableInPolyTime branch (encPair P B) C := by
  let p := fst P B
  let b := snd P B
  let unit := cons' (p.snd'.prod b) (const (encOut := R) [])
  exact cons' unit (binaryBody_poly.comp (p.fst'.prod b))

theorem block_poly : ComputableInPolyTime block P encBlock :=
  (branch_poly.comp (id'.prod (const (encOut := B) false))).prod
    (branch_poly.comp (id'.prod (const (encOut := B) true)))

theorem query_poly : ComputableInPolyTime query J H :=
  ((fst C P).prod (block_poly.comp (snd C P))).prod (scope_poly.comp (snd C P))

attribute [local irreducible] query Boundary.Wide.inspect in
theorem inspect_poly : ComputableInPolyTime inspect J (encOption C) :=
  Boundary.Wide.inspect_poly.comp query_poly

attribute [local irreducible] inspect Projection.packet in
theorem fragment_poly : ComputableInPolyTime fragment J C := by
  let absent := Projection.packet_poly.comp (snd C P).fst'
  have choice := optionElimWithInput (body := fun (_ : CNF Nat × Located) g => g)
    inspect_poly absent (snd J C)
  exact choice.of_enc_eq (fun q => by cases h : inspect q <;> simp [fragment,h])

theorem fragments_poly : ComputableInPolyTime fragments F C :=
  flatMapWithInput (f := fun (q : CNF Nat × List Located) p => fragment (q.1,p))
    (snd C PS) (fragment_poly.comp ((fst F P).fst'.prod (snd F P)))

attribute [local irreducible] frame fragments in
theorem compile_poly : ComputableInPolyTime compile F C := by
  let f := fst C PS
  let compute := fragments_poly.comp ((ForcedBatch.binary_poly.comp f).prod (snd C PS))
  exact (listAppend' f compute).comp (frame_poly.prod (snd C PS))

attribute [local irreducible] catalog exterior locate compile in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have both : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C U :=
    (id' (encIn := C)).prod catalog_poly
  exact compile_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp both)

attribute [local irreducible] TwoSAT.solve OppositePair.Closure.solve in
theorem decidePrepared_poly : ComputableInPolyTime decidePrepared C (encOption B) := by
  have narrow : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  exact narrow.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve)
    OppositePair.Closure.solve_poly

attribute [local irreducible] prepare decidePrepared in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decidePrepared_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary
