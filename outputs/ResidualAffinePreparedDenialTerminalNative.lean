import ResidualAffinePreparedDenialTerminal
import ResidualAffinePhaseMaskSeedBinaryNative
import ResidualAffineSharedEliminationUpdateNative
import ResidualScopeGuardImplicationTableNative

namespace CanonicalResidual.AffinePreparedDenialTerminal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PinSummary.ExteriorScope
open AffineSharedElimination.Update (Book encBook)
open scoped Cslib.Complexity.XORSAT.Dense

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev Gs := encList G
private abbrev Stamp := encPair N XORSAT.Dense.encRow
private abbrev Cat := encPair Ns (encList Stamp)
private abbrev Piece := encOption C
private abbrev Pieces := encList Piece
private abbrev Out := encOption B

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

theorem catalog_poly : ComputableInPolyTime catalog encBook Cat := by
  let p := fst encBook N
  let info := (p.snd'.fst'.prod p.fst').prod (snd encBook N)
  let row := SignedAffineStamps.stamp_poly.comp info
  let names := (id' (encIn := encBook)).fst'
  exact names.prod
    (mapWithInput (f := fun (b : Book) v => SignedAffineStamps.stamp b.2.1 b.1 v) names row)

theorem covered_poly :
    ComputableInPolyTime (fun p : SeedBinary.Catalog × CNF Nat => covered p.1 p.2)
      (encPair Cat C) B := by
  let p := fst (encPair Cat C) N
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd Cat C)
  exact allWithInput (test := fun (p : SeedBinary.Catalog × CNF Nat) v => p.1.1.contains v)
    names (contains p.fst'.fst' (snd (encPair Cat C) N))

private theorem key_poly : ComputableInPolyTime (fun p : SeedBinary.Catalog × Clause Nat => key p.1 p.2)
    (encPair Cat R) G := by
  let item := fst (encPair Cat R) L
  let map_ := mapWithInput (f := fun (p : SeedBinary.Catalog × Clause Nat) l => SeedBinary.read p.1 l)
    (snd Cat R) (SeedBinary.read_poly.comp (item.fst'.prod (snd (encPair Cat R) L)))
  exact (AutarkyProfile.dedup_poly E).comp map_

theorem demands_poly : ComputableInPolyTime (fun p : SeedBinary.Catalog × CNF Nat => demands p.1 p.2)
    (encPair Cat C) Gs := by
  let ctxt := fst (encPair Cat C) R
  let map_ := mapWithInput (f := fun (p : SeedBinary.Catalog × CNF Nat) r => key p.1 r)
    (snd Cat C) (key_poly.comp (ctxt.fst'.prod (snd (encPair Cat C) R)))
  exact (AutarkyProfile.dedup_poly G).comp map_

theorem packed_poly : ComputableInPolyTime packed Pieces C := by
  let yes := optionGetDWithInput (id' (encIn := Piece)) (const (encOut := C) [])
  let allRows := flatMapWithInput (f := fun (_ : List (Option (CNF Nat))) o => o.getD [])
    (id' (encIn := Pieces)) (yes.comp (snd Pieces Piece))
  exact (AutarkyProfile.dedup_poly R).comp allRows

private theorem ready_poly : ComputableInPolyTime ready Pieces B := by
  unfold ready
  exact allWithInput (test := fun (_ : List (Option (CNF Nat))) o => o.isSome)
    (id' (encIn := Pieces)) (optionIsSome (snd Pieces Piece))

theorem terminal_poly : ComputableInPolyTime terminal Pieces Out := by
  let conflict := (GuardImplicationTable.build_poly.comp packed_poly).fst'
  exact conflict.ite (const (some false)) (ready_poly.ite (const (some true)) (const none))

attribute [local irreducible] catalog demands terminal in
theorem solve_poly : ComputableInPolyTime (fun p : Book × CNF Nat => solve p.1 p.2)
    (encPair encBook C) Out := by
  let data := (catalog_poly.comp (fst encBook C)).prod (snd encBook C)
  let encodings := (map SeedBinary.encode_poly).comp demands_poly
  let action := covered_poly.ite (terminal_poly.comp encodings) (const none)
  exact action.comp data

#print axioms catalog_poly
#print axioms demands_poly
#print axioms covered_poly
#print axioms packed_poly
#print axioms terminal_poly
#print axioms solve_poly

end CanonicalResidual.AffinePreparedDenialTerminal
