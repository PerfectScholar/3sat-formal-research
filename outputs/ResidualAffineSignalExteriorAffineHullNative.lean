import ResidualAffineSignalExteriorAffineHull
import ResidualAffineSignalExteriorRelativeNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.AffineHull

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context (Phases)

set_option maxRecDepth 6200
set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encList (encPair N B)
private abbrev Ps := encList R
private abbrev V := encList N
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev I := encPair R encUnary
private abbrev Is := encList I
private abbrev A := encPair V Ps

theorem bit_poly : ComputableInPolyTime (fun p : Pins × Nat => bit p.1 p.2) (encPair R N) B :=
  contains (fst R N) ((snd R N).prod (const true))

private theorem axis_poly : ComputableInPolyTime axis N N := binary_mul' (const 2) id'

private theorem selector_poly : ComputableInPolyTime (fun p : Pins × Nat => label p.2) I N :=
  binary_add' (binary_mul' (const 2) (unary_to_binary.comp (snd R encUnary))) (const 1)

private theorem coeffs_poly : ComputableInPolyTime coeffs Ps V :=
  (ComputableInPolyTime.map selector_poly).comp (zipIdx R)

private theorem active_poly : ComputableInPolyTime active (encPair Ps N) V := by
  let q := fst (encPair Ps N) I
  let entry := snd (encPair Ps N) I
  let tagged := (zipIdx R).comp (fst Ps N)
  let selected := filterWithInput (test := fun (p : Phases × Nat) (x : Pins × Nat) => bit x.1 p.2)
    tagged (bit_poly.comp (entry.fst'.prod q.snd'))
  exact (ComputableInPolyTime.map selector_poly).comp selected

private theorem coordinate_poly : ComputableInPolyTime coordinate (encPair Ps N) E := by
  let head := axis_poly.comp (snd Ps N)
  exact encAffineEquation_mk_polyTime N (cons' head active_poly) (const false)

theorem cover_poly : ComputableInPolyTime cover A G := by
  let q := fst A N
  let port := snd A N
  let coordinates := mapWithInput (f := fun (p : Payload) v => coordinate (p.2,v))
    (fst V Ps) (coordinate_poly.comp (q.snd'.prod port))
  let first := encAffineEquation_mk_polyTime N (coeffs_poly.comp (snd V Ps)) (const true)
  exact cons' first coordinates

private theorem untag_poly : ComputableInPolyTime untag E E := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  let rhs := encAffineEquation_rhs_polyTime N (id' (encIn := E))
  let indices := (ComputableInPolyTime.map (binary_div' (id' (encIn := N)) (const 2))).comp vars
  exact encAffineEquation_mk_polyTime N indices rhs

theorem equations_poly : ComputableInPolyTime equations A G := by
  let input : ComputableInPolyTime (fun q : Payload => (cover q,coeffs q.2)) A (encPair G V) :=
    cover_poly.prod (coeffs_poly.comp (snd V Ps))
  let projected := AffineRows.project_poly.comp input
  exact ((ComputableInPolyTime.map untag_poly).comp projected).of_enc_eq (fun _ => rfl)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.AffineHull
