import ResidualAffineCoverSlackHull
import ResidualAffineNonnegativeSupportNative
import ResidualAffineCoverMultiplicityNative
import ResidualAffineCoverPhaseBudgetNative

namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineCoverLeaf (Query bottom)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (Table encTable encEntry)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev O := encOption B
private abbrev I := encIntBin
private abbrev N := encNat
private abbrev G := XORSAT.encoding
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev P := encPair N Q
private abbrev Pair := encPair G G

theorem table_poly :
    ComputableInPolyTime (fun p : Nat × Query => table p.1 p.2) P encTable := by
  let k := intBin_natCast.comp (fst N Q)
  let raw := snd N Q
  let base := raw.fst'
  let constant := intBin_mul' k (intBin_add' k (const 1))
  let head := base.prod constant
  let s := fst P G
  let linear := intBin_mul' (const (-2 : Int)) k
  let singleton := mapWithInput (f := fun (p : Nat × Query) d => (d ++ p.2.1,-2*(p.1 : Int)))
    raw.snd' ((listAppend' (snd P G) s.snd'.fst').prod (linear.comp s))
  let r := fst P Pair
  let ds := snd P Pair
  let gp := listAppend' (listAppend' ds.fst' ds.snd') r.snd'.fst'
  let square := mapWithInput (f := fun (p : Nat × Query) (d : AffineRows.Equations × AffineRows.Equations) =>
    ((d.1 ++ d.2) ++ p.2.1,2)) (AffineCoverMultiplicity.pairs_poly.comp raw.snd')
    (gp.prod (const (encOut := I) 2))
  exact cons' head (listAppend' singleton square)

attribute [local irreducible] Nonnegative.hull table in
theorem envelope_poly :
    ComputableInPolyTime (fun p : Nat × Query => envelope p.1 p.2) P G := by
  let h := Nonnegative.hull_poly.comp table_poly
  exact optionGetDWithInput h (const bottom)

theorem index_poly : ComputableInPolyTime index Q N :=
  binary_max' (const 1) (binary_div' AffineCoverMultiplicity.single_poly AffineCoverMultiplicity.scale_poly)

attribute [local irreducible] envelope index in
theorem tighten_poly : ComputableInPolyTime tighten Q Q := by
  unfold tighten tightenAt
  exact (envelope_poly.comp (index_poly.prod id')).prod (snd G D)

attribute [local irreducible] AffineCoverMultiplicity.run AffineCoverPhaseBudget.run tighten in
theorem run_poly : ComputableInPolyTime run Q O := by
  have native : ComputableInPolyTime
      (fun q => (AffineCoverMultiplicity.run q).orElse (fun _ => AffineCoverPhaseBudget.run q)) Q O := by
    have use := optionElimWithInput (body := fun (_ : Query) b => some b)
      AffineCoverMultiplicity.run_poly AffineCoverPhaseBudget.run_poly ((optionSome B).comp (snd Q B))
    exact use.of_enc_eq (fun q => by cases AffineCoverMultiplicity.run q <;> rfl)
  unfold run
  exact native.comp tighten_poly

#print axioms table_poly
#print axioms envelope_poly
#print axioms index_poly
#print axioms tighten_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull
