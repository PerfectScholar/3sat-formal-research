import ResidualFanoOverlapOppositePair

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 1650000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev NN := encPair N N
private abbrev T := encPair N NN
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev D := encPair N T
private abbrev DS := encList D
private abbrev O := GuardImplicationTable.encOracle
private abbrev Q := encPair O P
private abbrev J := encPair O PS
private abbrev F := encPair C PS
private abbrev H := encPair C SS

theorem splits_poly : ComputableInPolyTime splits S DS := by
  let a := (fst T (encPair N T)).fst'
  let b := (fst T (encPair N T)).snd'.fst'
  let c := (fst T (encPair N T)).snd'.snd'
  let d := (snd T (encPair N T)).fst'
  exact cons' (a.prod (b.prod (c.prod d)))
    (cons' (a.prod (c.prod (b.prod d)))
      (cons' (a.prod (d.prod (b.prod c)))
        (cons' (b.prod (c.prod (a.prod d)))
          (cons' (b.prod (d.prod (a.prod c)))
            (cons' (c.prod (d.prod (a.prod b))) (const []))))))

theorem opposite_poly : ComputableInPolyTime opposite (encPair O NN) B := by
  let q := snd O NN
  let oracle := fst O NN
  let side (b : Bool) :=
    GuardImplicationTable.precedes_poly.comp
      (oracle.prod ((q.fst'.prod (const (encOut := B) b)).prod (q.snd'.prod (const (encOut := B) (!b)))))
  exact bool_and' (side false) (side true)

attribute [local irreducible] splits opposite in
theorem choose_poly : ComputableInPolyTime choose Q (encOption D) := by
  let query := fst Q D
  let split := snd Q D
  let read := (query.fst').prod (split.fst'.prod split.snd'.fst')
  exact findWithInput (test := fun (q : Query) (s : Split) => opposite (q.1,s.1,s.2.1))
    (splits_poly.comp (snd O P).fst') (opposite_poly.comp read)

theorem pairRows_poly : ComputableInPolyTime pairRows NN C := by
  let row (b : Bool) := cons' ((fst N N).prod (const (encOut := B) b))
    (cons' ((snd N N).prod (const (encOut := B) b)) (const []))
  exact cons' (row false) (cons' (row true) (const []))

theorem reduced_poly :
    ComputableInPolyTime (fun q : Nat × Split => reduced q.1 q.2) (encPair N D) C := by
  let phase := fst N D
  let sp := snd N D
  exact listAppend' (pairRows_poly.comp (phase.prod sp.snd'.snd'.fst'))
    (pairRows_poly.comp (phase.prod sp.snd'.snd'.snd'))

attribute [local irreducible] choose reduced Projection.packet in
theorem fragment_poly : ComputableInPolyTime fragment Q C := by
  let absent := Projection.packet_poly.comp (snd O P).fst'
  let emit := reduced_poly.comp (((fst Q D).snd'.snd').prod (snd Q D))
  have dispatch := optionElimWithInput (body := fun (q : Query) split => reduced q.2.2 split)
    choose_poly absent emit
  exact dispatch.of_enc_eq (fun q => by cases h : choose q <;> simp [fragment,h])

theorem fragments_poly : ComputableInPolyTime fragments J C :=
  flatMapWithInput (f := fun (q : GuardImplicationTable.Oracle × List Located) p => fragment (q.1,p))
    (snd O PS) (fragment_poly.comp (((fst J P).fst').prod (snd J P)))

attribute [local irreducible] frame fragments in
theorem compile_poly : ComputableInPolyTime compile F C := by
  let base := encPair C PS
  let oracle := GuardImplicationTable.build_poly.comp (ForcedBatch.binary_poly.comp (fst C PS))
  let body := fragments_poly.comp (oracle.prod (snd C PS))
  have emit : ComputableInPolyTime (fun q : CNF Nat × List Located =>
      q.1 ++ fragments (GuardImplicationTable.build (HornHull.binaryPart q.1),q.2)) base C :=
    listAppend' (fst C PS) body
  exact emit.comp (frame_poly.prod (snd C PS))

attribute [local irreducible] catalog exterior locate compile in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have withSites : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C H :=
    (id' (encIn := C)).prod catalog_poly
  exact compile_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp withSites)

attribute [local irreducible] TwoSAT.solve Feedback.Cofactor.Saturation.solve in
theorem decidePrepared_poly : ComputableInPolyTime decidePrepared C (encOption B) := by
  have narrow : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  exact narrow.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) Feedback.Cofactor.Saturation.solve_poly

attribute [local irreducible] decidePrepared prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decidePrepared_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair
