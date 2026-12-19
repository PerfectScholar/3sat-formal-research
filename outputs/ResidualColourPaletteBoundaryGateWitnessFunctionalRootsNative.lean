import ResidualColourPaletteBoundaryGateWitnessFunctionalRootsSolver
import ResidualColourPaletteBoundaryGateWitnessFunctionalReachNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly precedes_poly)
open Support (Scope Setup)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

namespace PairCover
export CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair
  (extras_poly check_poly)
end PairCover

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.encRows
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev A := encPair Z Z
private abbrev As := encList A
private abbrev J := encPair D Zs
private abbrev O := encOracle
private abbrev H := encPair D C
private abbrev Q := encPair J As
private abbrev K := encPair O A
private abbrev Result := encOption B

private theorem option_name_poly : ComputableInPolyTime WitnessBinary.name L N := by
  have bit : ComputableInPolyTime (fun p : Lit => if p.2 then 1 else 0) L N :=
    (snd N B).ite (const 1) (const 0)
  exact binary_add' (binary_mul' (const 2) (fst N B)) bit

theorem reaches_poly : ComputableInPolyTime (fun p : Oracle × Row × Row => reaches p.1 p.2.1 p.2.2) K B := by
  let data := snd O A
  let left := data.fst'.snd'.prod (const (encOut := B) true)
  let right := data.snd'.snd'.prod (const (encOut := B) true)
  exact precedes_poly.comp ((fst O A).prod (left.prod right))

theorem before_poly : ComputableInPolyTime before K B := by
  let uv := snd O A
  let swap := (fst O A).prod (uv.snd'.prod uv.fst')
  let less := binary_lt' uv.fst'.snd' uv.snd'.snd'
  exact bool_and' reaches_poly (bool_or' (bool_not.comp (reaches_poly.comp swap)) less)

theorem roots_poly : ComputableInPolyTime roots (encPair Zs O) Zs := by
  let env := encPair Zs O
  let arg := encPair env Z
  let prior := fst arg Z
  have hit := before_poly.comp (prior.fst'.snd'.prod ((snd arg Z).prod prior.snd'))
  have hasEarlier := anyWithInput (test := fun (p : (List Row × Oracle) × Row) (u : Row) => before (p.1.2,u,p.2))
    (fst env Z).fst' hit
  exact filterWithInput
    (test := fun (p : List Row × Oracle) (v : Row) => !(p.1.any fun u => before (p.2,u,v)))
    (fst Zs O) (bool_not.comp hasEarlier)

theorem emit_poly : ComputableInPolyTime emit Q C := by
  have offers : ComputableInPolyTime (fun u : Row => u.1.map WitnessBinary.offer) Z R :=
    (map (option_name_poly.prod (const true))).comp (fst R N)
  have topology := build_poly.comp (topology_poly.comp (snd J As))
  have kept := roots_poly.comp ((fst J As).snd'.prod topology)
  exact listAppend' compiled_poly ((map offers).comp kept)

private theorem index_poly : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs := by
  have pair : ComputableInPolyTime (id (α := Row)) (encPair R U) Z :=
    ((fst R U).prod (unary_to_binary.comp (snd R U))).of_enc_eq (fun _ => rfl)
  exact ((map pair).comp (zipIdx R)).of_enc_eq (fun _ => by simp)

theorem fold_poly : ComputableInPolyTime fold H C := by
  have data := (fst D C).prod (index_poly.comp (snd D C))
  exact (emit_poly.comp (id'.prod arcs_poly)).comp data

theorem foldPrepared_poly : ComputableInPolyTime foldPrepared (encPair B (encPair H R)) C := by
  let s := (snd B (encPair H R)).fst'
  have scope : ComputableInPolyTime preparedScope (encPair B (encPair H R)) H :=
    s.fst'.prod (WitnessSplit.trim_poly.comp s)
  exact (fst B (encPair H R)).ite (const ([[]] : CNF Nat)) (fold_poly.comp scope)

theorem foldCNF_poly : ComputableInPolyTime foldCNF C C :=
  foldPrepared_poly.comp WitnessSplit.prepare_poly

attribute [local irreducible] PairCover.extras PairCover.check

theorem solveFolded_poly : ComputableInPolyTime solveFolded C Result := by
  let bound := unary_le' ((length_list R).comp PairCover.extras_poly) (const 2)
  let exactDecision := (optionSome B).comp (bool_not.comp PairCover.check_poly)
  let fallback := CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.run_poly.comp
    ((const (encOut := encList N) []).prod id')
  exact ite_decide bound exactDecision fallback

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (solveFolded_poly.comp foldCNF_poly) FunctionalReach.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots
