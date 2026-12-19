import ResidualHornSharedProductFactoredTransversalTriangleForestComponents
import ResidualHornSharedProductFactoredTransversalTriangleForestCycleNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (mergeAnswers)

set_option maxRecDepth 19500
set_option maxHeartbeats 5000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev E := encPair N N
private abbrev S := encList N
private abbrev Ss := encList S
private abbrev I := encPair C S
private abbrev K := encPair R U
private abbrev O := encOption B
private abbrev Os := encList O

private theorem names_poly : ComputableInPolyTime candidates C S := by
  let count := unary_succ.comp (length_list R)
  exact ((map unary_to_binary).comp (unary_range' count)).of_enc_eq (fun _ => by simp [candidates])

theorem scaffold_poly : ComputableInPolyTime scaffold C C := by
  let name := (id' (encIn := N)).prod (const (encOut := B) true)
  let singleton := cons' name (const (encOut := R) [])
  let edge := cons' (name.comp (fst N N)) (cons' (name.comp (snd N N)) (const (encOut := R) []))
  exact listAppend' ((map singleton).comp names_poly)
    ((map edge).comp (group_edges_poly.comp source_graph_poly))

theorem parts_poly : ComputableInPolyTime parts C Ss := regions_poly.comp scaffold_poly

theorem piece_poly :
    ComputableInPolyTime (fun p : CNF Nat × Scope => piece p.1 p.2) I C := by
  let idx := unary_to_binary.comp (unary_succ.comp (snd I K).snd')
  let list := (zipIdx R).comp (fst C S)
  let keep := filterWithInput (test := fun (p : CNF Nat × Scope) e => p.2.contains (e.2+1))
    list (contains (fst I K).snd' idx)
  exact (map (fst R U)).comp keep

theorem answers_poly : ComputableInPolyTime answers C Os :=
  mapWithInput (f := fun f ns => Schedule.solve (piece f ns)) parts_poly (Schedule.solve_poly.comp piece_poly)

theorem width_check_poly : ComputableInPolyTime widthCheck C B := by
  let len := (length_list L).comp (snd C R)
  exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => r.length == 3)
    (id' (encIn := C)) (beq len (const (encOut := U) 3))

theorem merge_poly : ComputableInPolyTime mergeAnswers Os O := by
  let no := contains (id' (encIn := Os)) (const (encOut := O) (some false))
  let all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) id'
    (beq (snd Os O) (const (encOut := O) (some true)))
  exact no.ite (const (some false)) (all.ite (const (some true)) (const none))

theorem solve_poly : ComputableInPolyTime solve C O :=
  width_check_poly.ite (merge_poly.comp answers_poly) (const none)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components
