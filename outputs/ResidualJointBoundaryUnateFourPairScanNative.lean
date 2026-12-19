import ResidualJointBoundaryUnateFourPairScan
import ResidualJointBoundaryUnateFourPrivateNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open IncidenceSaturated.Relative.Rounds (sourceSweep source_sweep_poly source_sweep_sat source_sweep_width)

set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev O := encOption C
private abbrev R := BatchBinary.encRow
private abbrev P := encPair N (encPair R R)
private abbrev Ps := encList P
private abbrev S := encPair C Ps
private abbrev PP := encPair P P
private abbrev Query := CNF Nat × (Packet × Packet)

private theorem take_pair_poly : ComputableInPolyTime (fun p : Packet × Packet => [p.1,p.2]) PP Ps :=
  cons' (fst P P) (cons' (snd P P) (const (encOut := Ps) []))

theorem allowed_poly : ComputableInPolyTime (fun p : Packet × Packet => allowed p.1 p.2) PP B := by
  let distinct := ComputableInPolyTime.bne (fst P P).fst' (snd P P).fst'
  let remaining := (length_list P).comp (isolated_poly.comp take_pair_poly)
  exact bool_and' distinct (beq remaining (const 2))

theorem try_pair_poly : ComputableInPolyTime (fun d : Query => tryPair d.1 d.2.1 d.2.2)
    (encPair C PP) O := by
  let candidates := take_pair_poly.comp (snd C PP)
  let tested := allowed_poly.comp (snd C PP)
  let output := splice_poly.comp ((fst C PP).prod candidates)
  exact tested.ite output (const none)

theorem scan_right_poly : ComputableInPolyTime scanRight (encPair S P) O := by
  let query := fst (encPair S P) P
  let offer := try_pair_poly.comp (query.fst'.fst'.prod (query.snd'.prod (snd (encPair S P) P)))
  exact findSome_poly (offer := fun (d : ScanInput × Packet) q => tryPair d.1.1 d.2 q)
    (fst S P).snd' offer

theorem scan_both_poly : ComputableInPolyTime scanBoth S O :=
  findSome_poly (offer := fun d p => scanRight (d,p)) (snd C Ps) scan_right_poly

theorem reduce_poly : ComputableInPolyTime reduce C O :=
  scan_both_poly.comp (id'.prod catalog_poly)

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan
