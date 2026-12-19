import ResidualColourPaletteBoundaryGateWitnessLatent
import ResidualColourPaletteBoundaryGateWitnessPairDemandsNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows build_poly)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2150000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encRows
private abbrev O := encOracle
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev Frames := encPair C Zs
private abbrev Fr := encPair Frames O
private abbrev BoardCode := encPair O (encPair Zs Zs)
private abbrev F := encPair C (encPair O C)
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

theorem node_poly : ComputableInPolyTime node Z Z :=
  Semantic.demand_poly.prod (snd R N)

theorem active_poly : ComputableInPolyTime active (encPair O Zs) Zs :=
  (map node_poly).comp (Semantic.minimal_poly.comp ((snd O Zs).prod (fst O Zs)))

theorem reduce_poly : ComputableInPolyTime reduce BoardCode Zs := by
  let p := fst O (encPair Zs Zs)
  let rows := snd O (encPair Zs Zs)
  exact PairDemands.trim_poly.comp ((PairDemands.rules_poly.comp (p.prod rows.fst')).prod rows.snd')

attribute [local irreducible] active reduce

theorem selectRows_poly : ComputableInPolyTime selectRows Fr F := by
  let raw := fst Frames O
  let o := snd Frames O
  let latent := (map node_poly).comp raw.snd'
  let kept := active_poly.comp (o.prod raw.snd')
  let selected := (map (fst R N)).comp (reduce_poly.comp (o.prod (latent.prod kept)))
  exact raw.fst'.prod (o.prod selected)

private theorem index_poly : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs := by
  have row : ComputableInPolyTime (id (α := Row)) (encPair R encUnary) Z :=
    ((fst R encUnary).prod (unary_to_binary.comp (snd R encUnary))).of_enc_eq (fun _ => rfl)
  exact ((map row).comp (zipIdx R)).of_enc_eq (fun _ => by simp)

theorem openFrame_poly : ComputableInPolyTime openFrame ScopeCode Frames := by
  let seed := (fst D C).prod (index_poly.comp (snd D C))
  let binaryWithRows := (compiled_poly.comp (id'.prod arcs_poly)).prod (snd D Zs)
  exact binaryWithRows.comp seed

theorem prepare_poly : ComputableInPolyTime prepare ScopeCode F :=
  selectRows_poly.comp ((id'.prod (build_poly.comp (fst C Zs))).comp openFrame_poly)

private theorem combined : ComputableInPolyTime (fun q : Prepared => q.1 ++ q.2.2) F C :=
  listAppend' (fst C (encPair O C)) (snd C (encPair O C)).snd'

theorem foldedScope_poly : ComputableInPolyTime foldedScope ScopeCode C :=
  combined.comp prepare_poly

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  Semantic.solveWith_poly.comp prepare_poly

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem foldPrepared_poly : ComputableInPolyTime foldPrepared Raw C :=
  (fst B (encPair ScopeCode R)).ite (const ([[]] : CNF Nat)) (foldedScope_poly.comp scope_poly)

theorem foldCNF_poly : ComputableInPolyTime foldCNF C C :=
  foldPrepared_poly.comp WitnessSplit.prepare_poly

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) PairDemands.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent