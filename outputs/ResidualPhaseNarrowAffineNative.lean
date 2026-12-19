import ResidualPhaseNarrowAffine
import ResidualPhaseProductSeedsNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.ProjectionWidth.NarrowAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair R R
private abbrev Q := encPair P L

set_option maxHeartbeats 750000

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem remove_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => SharedProduct.removeLiteral p.1 p.2)
      (encPair R L) R := by
  let input := encPair R L
  exact filterWithInput (test := fun (p : Clause Nat × Literal Nat) l => l != p.2)
    (fst R L) (bool_not.comp (beq (snd input L) (fst input L).snd'))

private theorem resolved_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Clause Nat) × Literal Nat => resolved p.1.1 p.1.2 p.2) Q R := by
  let pq := fst P L
  let l := snd P L
  have left := remove_poly.comp (pq.fst'.prod l)
  have right := remove_poly.comp (pq.snd'.prod (flip_poly.comp l))
  exact (AutarkyProfile.dedup_poly L).comp (listAppend' left right)

theorem pairRows_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => pairRows p.1 p.2) P encCNF := by
  have eligible := filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains (Unate.flip l))
    (fst R R) (contains (fst P L).snd' (flip_poly.comp (snd P L)))
  have joined := mapWithInput (f := fun (p : Clause Nat × Clause Nat) l => resolved p.1 p.2 l)
    eligible resolved_poly
  exact (filter (unary_le' (length_list L) (const 3))).comp joined

theorem narrow_poly : ComputableInPolyTime narrow encCNF encCNF := by
  let ctx := encPair encCNF R
  let p := (fst ctx R).snd'
  let q := snd ctx R
  have right := flatMapWithInput (f := fun (z : CNF Nat × Clause Nat) q => pairRows z.2 q)
    (fst encCNF R) (pairRows_poly.comp (p.prod q))
  exact flatMapWithInput (f := fun (f : CNF Nat) p => f.flatMap (pairRows p)) id' right

theorem strengthen_poly : ComputableInPolyTime strengthen encCNF encCNF := listAppend' id' narrow_poly

theorem reject_poly : ComputableInPolyTime reject encCNF encBool :=
  AffineCertificate.reject_poly.comp strengthen_poly

theorem partial_poly : ComputableInPolyTime refute encCNF (encOption encBool) :=
  reject_poly.ite (const (some true)) ProductSeeds.refuteCNF_poly

end CanonicalResidual.ProjectionWidth.NarrowAffine

#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.narrow_poly
#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.reject_poly
#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.partial_poly
