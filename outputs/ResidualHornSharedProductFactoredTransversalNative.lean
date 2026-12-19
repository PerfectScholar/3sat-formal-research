import ResidualHornSharedProductFactoredTransversal

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)
open SharedJoinHardness (encFrames)

set_option maxRecDepth 19000
set_option maxHeartbeats 3100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev I := encPair R U
private abbrev M := encPair N L
private abbrev MS := encList M
private abbrev G := encSystem

private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun i => slot i j) U N :=
  binary_add' (binary_mul' (const (encOut := N) 3) unary_to_binary) (const j)

private theorem mark_poly (j : Nat) : ComputableInPolyTime (fun p : Entry => mark p j) I M :=
  (((slot_poly j).comp unary_succ).comp (snd R U)).prod
    ((EUThreeSAT.computableInPolyTime_literalAt j).comp (fst R U))

theorem marks_poly : ComputableInPolyTime marks C MS :=
  let one := cons' (mark_poly 0) (cons' (mark_poly 1) (cons' (mark_poly 2) (const [])))
  flatMapWithInput (f := fun (_ : CNF Nat) p => packet p) (zipIdx R) (one.comp (snd C I))

private theorem edge_poly : ComputableInPolyTime (fun p : Nat × Nat => edge p.1 p.2)
    (encPair N N) R :=
  cons' ((fst N N).prod (const (encOut := B) false))
    (cons' ((snd N N).prod (const (encOut := B) false)) (const []))

private theorem opposed_poly : ComputableInPolyTime (fun p : Mark × Mark => opposed p.1 p.2)
    (encPair M M) B := by
  let l := fst M M
  let r := snd M M
  let flip := r.snd'.fst'.prod (bool_not.comp r.snd'.snd')
  exact bool_and' (bool_not.comp (beq l.fst' r.fst')) (beq l.snd' flip)

theorem conflicts_poly : ComputableInPolyTime conflicts MS C := by
  let q := encPair MS M
  let left := (fst q M).snd'
  let right := snd q M
  let partners := filterWithInput
    (test := fun (ctx : List Mark × Mark) r => opposed ctx.2 r)
    (fst MS M) (opposed_poly.comp (left.prod right))
  let edges := mapWithInput (f := fun (ctx : List Mark × Mark) (r : Mark) => edge ctx.2.1 r.1)
    partners (edge_poly.comp (left.fst'.prod right.fst'))
  exact flatMapWithInput (f := fun ms l => (ms.filter (opposed l)).map fun r => edge l.1 r.1)
    id' edges

theorem ordinary_poly : ComputableInPolyTime ordinary C C := by
  let attached := map (edge_poly.comp ((const 0).prod (fst N L)))
  exact listAppend' (listAppend' (const (encOut := C) [edge 0 1,edge 0 2])
    (attached.comp marks_poly)) (conflicts_poly.comp marks_poly)

theorem board_poly : ComputableInPolyTime board C G := by
  let labels := cons' (slot_poly 0) (cons' (slot_poly 1) (cons' (slot_poly 2) (const [])))
  let parity := encAffineEquation_mk_polyTime N labels (const true)
  exact (map parity).comp (unary_range' (unary_succ.comp (length_list R)))

theorem encode_poly : ComputableInPolyTime encode C encFrames := ordinary_poly.prod board_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal
