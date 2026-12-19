import ResidualAffineCoverGuardScopePairShared
import ResidualUniqueAutarky

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineCoverLeaf (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross_poly)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make_poly shift_poly)

set_option maxRecDepth 13500
set_option maxHeartbeats 3600000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev P := encPair R R
private abbrev G := encSystem
private abbrev D := encList G
private abbrev H := encPair P G
private abbrev L := encList H
private abbrev T := encPair C L
private abbrev Q := encPair G D
private abbrev B := encBool

theorem hits_poly : ComputableInPolyTime hits C L := by
  have offerCode : ComputableInPolyTime offer P (encOption H) :=
    optionMapWithInput (f := fun p g => (p,g)) pairTwo_poly id'
  have toList : ComputableInPolyTime (Option.toList : Option Hit → List Hit) (encOption H) L := by
    let program := optionElimWithInput (body := fun (_ : Option Hit) h => [h])
      (id' (encIn := encOption H)) (const []) (cons' (snd (encOption H) H) (const []))
    exact program.of_enc_eq (fun v => by cases v <;> rfl)
  exact flatMapWithInput (f := fun (_ : CNF Nat) p => (offer p).toList) (cross_poly R)
    ((toList.comp offerCode).comp (snd C P))

theorem marked_poly :
    ComputableInPolyTime (fun p : List Hit × Clause Nat => marked p.1 p.2) (encPair L R) B := by
  let hit := snd (encPair L R) H
  let c := (fst (encPair L R) H).snd'
  let left := beq hit.fst'.fst' c
  let right := beq hit.fst'.snd' c
  exact anyWithInput (test := fun (p : List Hit × Clause Nat) h => touches p.2 h)
    (fst L R) (bool_or' left right)

theorem assemble_poly : ComputableInPolyTime assemble T Q := by
  let records := snd C L
  let blocked := marked_poly.comp ((fst T R).snd'.prod (snd T R))
  let surviving := filterWithInput (test := fun (p : CNF Nat × List Hit) c => !marked p.2 c)
    (fst C L) (bool_not.comp blocked)
  let retained := (map make_poly).comp surviving
  let fused := (map (snd P G)).comp records
  exact (const []).prod ((AutarkyProfile.dedup_poly G).comp (listAppend' fused retained))

theorem compile_poly : ComputableInPolyTime compile C Q :=
  assemble_poly.comp (id'.prod hits_poly)

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (AffineCoverPairClosure.run_poly.comp (compile_poly.comp shift_poly)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared

