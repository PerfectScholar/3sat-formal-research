import ResidualFanoOverlapPhase

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open GuardImplicationTable (Oracle encOracle)
open Projection (packet)

set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev F := encPair C PS
private abbrev O := encOracle
private abbrev Q := encPair O P
private abbrev A := encPair O PS
private abbrev G := encPair S B
private abbrev H := encPair C SS

theorem unitForced_poly : ComputableInPolyTime unitForced (encPair O L) B := by
  let l := snd O L
  let opposite := l.fst'.prod (bool_not.comp l.snd')
  exact GuardImplicationTable.precedes_poly.comp ((fst O L).prod (opposite.prod l))

theorem fixed_poly : ComputableInPolyTime fixed (encPair O N) (encOption B) := by
  have query (b : Bool) : ComputableInPolyTime (fun p : Oracle × Nat => unitForced (p.1,(p.2,b)))
      (encPair O N) B :=
    unitForced_poly.comp ((fst O N).prod ((snd O N).prod (const b)))
  exact (query false).ite (const (some false)) ((query true).ite (const (some true)) (const none))

private theorem tie_poly : ComputableInPolyTime tie P C := by
  let localSite := fst S N
  let head := ((snd T (encPair N T)).snd'.fst').comp localSite
  exact listAppend' (link_poly.comp ((snd S N).prod head)) (Projection.equations_poly.comp localSite)

theorem frame_poly : ComputableInPolyTime frame F C :=
  listAppend' (fst C PS) ((NAE.listFlatMap_poly tie_poly).comp (snd C PS))

theorem binaryBody_poly : ComputableInPolyTime binaryBody G C := by
  let env := encPair G T
  let edge := (snd G T).snd'
  let sign := bool_not.comp (fst G T).snd'
  have row : ComputableInPolyTime (fun p : (Site × Bool) × Triple =>
      [(p.2.2.1,!p.1.2),(p.2.2.2,!p.1.2)]) env R :=
    cons' (edge.fst'.prod sign) (cons' (edge.snd'.prod sign) (const []))
  exact mapWithInput (f := fun (q : Site × Bool) (t : Triple) => [(t.2.1,!q.2),(t.2.2,!q.2)])
    (Projection.triangles_poly.comp (fst S B)) row

attribute [local irreducible] fixed binaryBody packet in
theorem body_poly : ComputableInPolyTime body Q C := by
  have phase : ComputableInPolyTime (fun q : Oracle × Located => fixed (q.1,q.2.2)) Q (encOption B) :=
    fixed_poly.comp ((fst O P).prod (snd O P).snd')
  have keep : ComputableInPolyTime (fun q : Oracle × Located => packet q.2.1) Q C :=
    Projection.packet_poly.comp (snd O P).fst'
  have ground : ComputableInPolyTime (fun p : (Oracle × Located) × Bool => binaryBody (p.1.2.1,p.2)) (encPair Q B) C :=
    binaryBody_poly.comp ((fst Q B).snd'.fst'.prod (snd Q B))
  have code := optionElimWithInput (body := fun (q : Oracle × Located) b => binaryBody (q.2.1,b)) phase keep ground
  exact code.of_enc_eq (fun q => by cases h : fixed (q.1,q.2.2) <;> simp [body,h])

theorem bodies_poly : ComputableInPolyTime bodies A C :=
  flatMapWithInput (encB := R) (f := fun (p : Oracle × List Located) site => body (p.1,site))
    (snd O PS) (body_poly.comp ((fst A P).fst'.prod (snd A P)))

attribute [local irreducible] bodies frame in
theorem substitute_poly : ComputableInPolyTime substitute F C := by
  have oracle := GuardImplicationTable.build_poly.comp ForcedBatch.binary_poly
  have edit : ComputableInPolyTime (fun q : CNF Nat × List Located =>
      q.1 ++ bodies (GuardImplicationTable.build (HornHull.binaryPart q.1),q.2)) F C :=
    listAppend' (fst C PS) (bodies_poly.comp ((oracle.comp (fst C PS)).prod (snd C PS)))
  exact edit.comp (frame_poly.prod (snd C PS))

attribute [local irreducible] catalog exterior locate substitute in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have layout : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C H := (id' (encIn := C)).prod catalog_poly
  exact substitute_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp layout)

def decideSubstituted (f : CNF Nat) : Option Bool :=
  if ClauseMinimum.narrow f then some (TwoSAT.solve f) else Capacity.solve f

attribute [local irreducible] TwoSAT.solve Capacity.solve in
theorem decideSubstituted_poly : ComputableInPolyTime decideSubstituted C (encOption B) := by
  have check : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  exact check.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) Capacity.solve_poly

def solve (f : CNF Nat) : Option Bool := decideSubstituted (prepare f)

theorem decideSubstituted_exact {f : CNF Nat} {b : Bool} (hit : decideSubstituted f = some b) : b = true ↔ f.Satisfiable := by
  by_cases narrow : ClauseMinimum.narrow f = true
  · have correct : SignedPacket.decideNarrow f = some b := by
      simpa [decideSubstituted,SignedPacket.decideNarrow,narrow] using hit
    exact SignedPacket.decideNarrow_exact correct
  · have correct : Capacity.solve f = some b := by simpa [decideSubstituted,narrow] using hit
    exact Capacity.solve_exact correct

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decideSubstituted_exact hit).trans (prepare_sat f)

theorem solve_binary {f : CNF Nat} (short : ∀ r ∈ prepare f,r.length ≤ 2) :
    solve f = some (TwoSAT.solve (prepare f)) := by
  have narrow := (ClauseMinimum.narrow_exact _).mpr short
  simp [solve,decideSubstituted,narrow]

attribute [local irreducible] decideSubstituted prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decideSubstituted_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase
