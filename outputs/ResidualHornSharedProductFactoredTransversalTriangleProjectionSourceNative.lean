import ResidualHornSharedProductFactoredTransversalTriangleProjectionSource
import ResidualHornSharedProductFactoredTransversalTriangleProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedJoinHardness (encFrames)

set_option maxRecDepth 19000
set_option maxHeartbeats 3900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Lit := encPair N B
private abbrev MarkEnc := encPair N Lit
private abbrev Marks := encList MarkEnc
private abbrev Ns := encList N
private abbrev Bd := encPair Ns (encPair Ns Ns)
private abbrev H := encPair C N
private abbrev Ed := encPair N N
private abbrev Gr := encList Ed

private theorem target_poly (j : Nat) :
    ComputableInPolyTime (fun p : SourceInput => target p.1 p.2 j) H MarkEnc := by
  let i := snd C N
  let atRow := listGetD_binary (encA := R) ([] : Clause Nat) (fst (encList R) N)
    (binary_sub' i (const (encOut := N) 1))
  exact ((slot_binary_poly j).comp i).prod ((EUThreeSAT.computableInPolyTime_literalAt j).comp atRow)

private theorem opposed_poly :
    ComputableInPolyTime (fun x : Mark × Mark => opposed x.1 x.2) (encPair MarkEnc MarkEnc) B := by
  let l := fst MarkEnc MarkEnc
  let r := snd MarkEnc MarkEnc
  let opposite := r.snd'.fst'.prod (bool_not.comp r.snd'.snd')
  exact bool_and' (bool_not.comp (beq l.fst' r.fst')) (beq l.snd' opposite)

theorem source_neighbours_poly (j : Nat) :
    ComputableInPolyTime (fun p : SourceInput => sourceNeighbours p.1 p.2 j) H Ns := by
  let p := fst H MarkEnc
  let r := snd H MarkEnc
  let mark := (target_poly j).comp p
  let allowed := bool_and' (opposed_poly.comp (mark.prod r))
    (outside_poly.comp (r.fst'.prod p.snd'))
  let scanned := filterWithInput
    (test := fun (p : SourceInput) (r : Mark) => opposed (target p.1 p.2 j) r && Fans.outside r.1 p.2)
    (marks_poly.comp (fst C N)) allowed
  let labels := (map (fst N Lit)).comp scanned
  exact ((decide_eq' (snd C N) (const 0)).ite (const (encOut := Ns) [])
    ((AutarkyProfile.dedup_poly N).comp labels)).of_enc_eq
    (fun p => by by_cases h : p.2 = 0 <;> simp [sourceNeighbours,h,Function.comp_def])

theorem surviving_marks_poly :
    ComputableInPolyTime (fun p : SourceInput => survivingMarks p.1 p.2) H Marks :=
  filterWithInput (test := fun (p : SourceInput) (r : Mark) => Fans.outside r.1 p.2)
    (marks_poly.comp (fst C N))
    (outside_poly.comp ((snd H MarkEnc).fst'.prod (fst H MarkEnc).snd'))

theorem surviving_triangles_poly :
    ComputableInPolyTime (fun p : SourceInput => survivingTriangles p.1 p.2) H Gr := by
  let slotAt (j : Nat) := (slot_binary_poly j).comp unary_to_binary
  let packet := cons' ((slotAt 0).prod (slotAt 1))
    (cons' ((slotAt 0).prod (slotAt 2)) (cons' ((slotAt 1).prod (slotAt 2)) (const [])))
  exact flatMapWithInput (f := fun (_ : SourceInput) i => triangle i)
    exterior_indices_poly (packet.comp (snd H U))

theorem build_from_source_poly : ComputableInPolyTime buildFromSource H (encPair encFrames Bd) := by
  let ordinary := listAppend' (edge_rows_poly.comp surviving_triangles_poly)
    (conflicts_poly.comp surviving_marks_poly)
  let compact := (source_neighbours_poly 0).prod ((source_neighbours_poly 1).prod (source_neighbours_poly 2))
  exact (ordinary.prod exterior_board_poly).prod compact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection
