import ResidualProjectedPinsSharedOracleNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNative

/-! Share one implication table across all component projections of a scaffold. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)

namespace Table
export CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build build_poly)
end Table

def inspect (rankCap phaseCap : Nat) (o : Oracle) (s : Mixed) (ports : Names) : Option (CNF Nat) :=
  (ProjectedPins.Shared.run (o,phaseCap) ports).bind fun phases =>
    finishPacket ports phases (replies rankCap (prepare s ports) phases)

def packet (rankCap phaseCap : Nat) (s : Mixed) (o : Oracle) (global b : Names) : Option (CNF Nat) :=
  inspect rankCap phaseCap o (piece s b) (boundary global b)

def build (rankCap phaseCap : Nat) (s : Mixed) (out : Layout) : List (Option (CNF Nat)) :=
  let oracle := Table.build out.2
  let names := out.2.distinctVars
  out.1.map (packet rankCap phaseCap s oracle names)

def compile (rankCap phaseCap : Nat) (s : Mixed) : Option (CNF Nat) :=
  if s.2.all AffineBinaryAbsorption.binary then
    if XORSAT.solve s.1 then
      let out := layout s
      Context.finish out.2 (build rankCap phaseCap s out)
    else some [[]]
  else none

def attempt (rankCap phaseCap : Nat) (s : Mixed) : Option Bool :=
  (compile rankCap phaseCap s).map TwoSAT.solve

theorem inspect_eq (rankCap phaseCap : Nat) {f : CNF Nat} (width : ProjectedPins.Binary f)
    (s : Mixed) (ports : Names) :
    inspect rankCap phaseCap (Table.build f) s ports = LocalRank.inspect rankCap phaseCap f s ports := by
  simp only [inspect,LocalRank.inspect,ProjectedPins.Shared.run_eq width]

theorem build_eq (rankCap phaseCap : Nat) (s : Mixed) (out : Layout)
    (width : ProjectedPins.Binary out.2) :
    build rankCap phaseCap s out = LocalRank.build rankCap phaseCap s out := by
  unfold build LocalRank.build
  apply List.map_congr_left
  intro _ _
  exact inspect_eq rankCap phaseCap width _ _

theorem compile_eq (rankCap phaseCap : Nat) (s : Mixed) :
    compile rankCap phaseCap s = LocalRank.compile rankCap phaseCap s := by
  by_cases width : s.2.all AffineBinaryAbsorption.binary = true
  · have thin : ProjectedPins.Binary s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp width r used)
    simp only [compile,LocalRank.compile,width,ite_true]
    rw [build_eq rankCap phaseCap s (layout s) (cross_width thin)]
  · simp [compile,LocalRank.compile,width]

theorem attempt_eq (rankCap phaseCap : Nat) (s : Mixed) :
    attempt rankCap phaseCap s = LocalRank.attempt rankCap phaseCap s := by
  rw [attempt,LocalRank.attempt,compile_eq]

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev W := encList V
private abbrev C := encCNF
private abbrev X := XORSAT.encoding
private abbrev M := encPair X C
private abbrev O := encOracle
private abbrev L := encPair W C
private abbrev A := ProjectedPins.encCandidates
private abbrev P := ProjectedPins.encPins
private abbrev R := encList (encPair P (encOption B))
private abbrev S := encOption C
private abbrev T := encList S
private abbrev Q := encPair O (encPair M V)

set_option maxHeartbeats 1450000
attribute [local irreducible] ProjectedPins.Shared.run finishPacket packet build layout

theorem inspect_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (fun p : Oracle × Mixed × Names => inspect rankCap phaseCap p.1 p.2.1 p.2.2) Q S := by
  let base := fst O (encPair M V)
  let site := snd O (encPair M V)
  let phases := ProjectedPins.Shared.run_poly.comp ((base.prod (const (encOut := encUnary) phaseCap)).prod site.snd')
  let outer := fst Q A
  let rows := snd Q A
  let prepared := prepare_poly.comp outer.snd'
  let answers := (replies_poly rankCap).comp (prepared.prod rows)
  let finish := finish_packet_poly.comp (outer.snd'.snd'.prod (rows.prod answers))
  exact (optionElimWithInput (body := fun (p : Oracle × Mixed × Names) phases =>
    finishPacket p.2.2 phases (replies rankCap (prepare p.2.1 p.2.2) phases))
    phases (const none) finish).of_enc_eq (fun p => by
      unfold inspect
      cases h : ProjectedPins.Shared.run (p.1,phaseCap) p.2.2 <;>
        simp only [Function.comp_apply,h,Option.elim_some,Option.elim_none,Option.bind_some,Option.bind_none])

private theorem packet_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime
      (fun p : (Mixed × Oracle × Names) × Names => packet rankCap phaseCap p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair M (encPair O V)) V) S := by
  let args := fst (encPair M (encPair O V)) V
  let scope := snd (encPair M (encPair O V)) V
  let component := piece_poly.comp (args.fst'.prod scope)
  let names := boundary_poly.comp (args.snd'.snd'.prod scope)
  unfold packet
  exact (inspect_poly rankCap phaseCap).comp (args.snd'.fst'.prod (component.prod names))

theorem build_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (fun p : Mixed × Layout => build rankCap phaseCap p.1 p.2) (encPair M L) T := by
  let external := (snd M L).snd'
  let o := Table.build_poly.comp external
  let names := (CNF.computableInPolyTime_distinctVars N).comp external
  let common := (fst M L).prod (o.prod names)
  let ready := common.prod (snd M L).fst'
  let head := encPair M (encPair O V)
  let input := encPair head W
  have each : ComputableInPolyTime
      (fun p : ((Mixed × Oracle × Names) × List Names) × Names =>
        packet rankCap phaseCap p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2) (encPair input V) S := by
    exact (packet_poly rankCap phaseCap).comp ((fst input V).fst'.prod (snd input V))
  have batch : ComputableInPolyTime
      (fun p : (Mixed × Oracle × Names) × List Names =>
        p.2.map (packet rankCap phaseCap p.1.1 p.1.2.1 p.1.2.2)) input T :=
    mapWithInput (f := fun p b => packet rankCap phaseCap p.1.1 p.1.2.1 p.1.2.2 b)
      (snd head W) each
  unfold build
  exact batch.comp ready

theorem compile_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (compile rankCap phaseCap) M S := by
  let thin := (computableInPolyTime_all_length_le 2).comp (snd X C)
  let live := XORSAT.computableInPolyTime_solve.comp (fst X C)
  let prepared := (id' (encIn := M)).prod layout_poly
  let finish := Context.finish_poly.comp ((snd M L).snd'.prod (build_poly rankCap phaseCap))
  exact (thin.ite (live.ite (finish.comp prepared) (const (some ([[]] : CNF Nat)))) (const none)).of_enc_eq (fun _ => rfl)

theorem attempt_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (attempt rankCap phaseCap) M (encOption B) :=
  optionMapWithInput (f := fun (_ : Mixed) g => TwoSAT.solve g) (compile_poly rankCap phaseCap)
    (TwoSAT.computableInPolyTime_solve.comp (snd M C))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold
