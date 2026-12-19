import ResidualHornSharedProductFactoredTransversalTriangleProjection
import ResidualHornSharedProductFactoredTransversalTriangleNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open SharedJoinHardness (encFrames)

set_option maxRecDepth 19000
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := encSystem
private abbrev Ns := encList N
private abbrev Ed := encPair N N
private abbrev Gr := encList Ed
private abbrev GI := encPair Gr N
private abbrev FI := encPair C N
private abbrev H := encPair (encPair C Gr) N
private abbrev Bd := encPair Ns (encPair Ns Ns)

theorem slot_binary_poly (j : Nat) : ComputableInPolyTime (fun i => slot i j) N N :=
  binary_add' (binary_mul' (const (encOut := N) 3) id') (const j)

theorem outside_poly :
    ComputableInPolyTime (fun q : Nat × Nat => Fans.outside q.1 q.2) Ed B := by
  let v := fst N N
  let pos (j : Nat) := (slot_binary_poly j).comp (snd N N)
  let d (j : Nat) := bool_not.comp (beq v (pos j))
  exact bool_and' (bool_and' (d 0) (d 1)) (d 2)

theorem neighbours_poly (j : Nat) :
    ComputableInPolyTime (fun q : Fans.Graph × Nat => neighbours q.1 q.2 j) GI Ns := by
  let ctx := fst GI Ed
  let i := ctx.snd'
  let dest := (slot_binary_poly j).comp i
  let p := snd GI Ed
  let out := bool_and' (beq p.fst' dest) (outside_poly.comp (p.snd'.prod i))
  let inc := bool_and' (beq p.snd' dest) (outside_poly.comp (p.fst'.prod i))
  let rights := (map (snd N N)).comp
    (filterWithInput (test := fun (q : Fans.Graph × Nat) e => outgoing (slot q.2 j) q.2 e)
      (fst Gr N) out)
  let lefts := (map (fst N N)).comp
    (filterWithInput (test := fun (q : Fans.Graph × Nat) e => incoming (slot q.2 j) q.2 e)
      (fst Gr N) inc)
  exact (AutarkyProfile.dedup_poly N).comp (listAppend' rights lefts)

theorem buckets_poly :
    ComputableInPolyTime (fun q : Fans.Graph × Nat => buckets q.1 q.2) GI Bd :=
  (neighbours_poly 0).prod ((neighbours_poly 1).prod (neighbours_poly 2))

theorem exterior_poly : ComputableInPolyTime (fun q : Fans.Graph × Nat => exterior q.1 q.2) GI Gr := by
  let i := (fst GI Ed).snd'
  let e := snd GI Ed
  exact filterWithInput (test := fun (p : Fans.Graph × Nat) (e : Nat × Nat) =>
    Fans.outside e.1 p.2 && Fans.outside e.2 p.2)
    (fst Gr N) (bool_and' (outside_poly.comp (e.fst'.prod i)) (outside_poly.comp (e.snd'.prod i)))

theorem exterior_indices_poly :
    ComputableInPolyTime (fun q : CNF Nat × Nat =>
      ((List.range (q.1.length+1)).filter fun k => k != q.2)) FI (encList U) := by
  let f := fst C N
  let positions := unary_range' (unary_succ.comp ((length_list R).comp f))
  exact filterWithInput (test := fun (q : CNF Nat × Nat) k => k != q.2) positions
    (bool_not.comp (beq (unary_to_binary.comp (snd FI U)) (fst FI U).snd'))

theorem exterior_board_poly :
    ComputableInPolyTime (fun q : CNF Nat × Nat => exteriorBoard q.1 q.2) FI G := by
  let pos (j : Nat) := (slot_binary_poly j).comp unary_to_binary
  let labels := cons' (pos 0) (cons' (pos 1) (cons' (pos 2) (const [])))
  exact (map (encAffineEquation_mk_polyTime N labels (const true))).comp exterior_indices_poly

theorem edge_rows_poly : ComputableInPolyTime edgeRows Gr C := by
  let row := cons' ((fst N N).prod (const (encOut := B) false))
    (cons' ((snd N N).prod (const (encOut := B) false)) (const []))
  exact map row

theorem build_poly : ComputableInPolyTime build H (encPair encFrames Bd) := by
  let pair := fst (encPair C Gr) N
  let atGroup := snd (encPair C Gr) N
  let graphQuery := pair.snd'.prod atGroup
  let ordinary := edge_rows_poly.comp (exterior_poly.comp graphQuery)
  let affine := exterior_board_poly.comp (pair.fst'.prod atGroup)
  exact (ordinary.prod affine).prod (buckets_poly.comp graphQuery)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection
